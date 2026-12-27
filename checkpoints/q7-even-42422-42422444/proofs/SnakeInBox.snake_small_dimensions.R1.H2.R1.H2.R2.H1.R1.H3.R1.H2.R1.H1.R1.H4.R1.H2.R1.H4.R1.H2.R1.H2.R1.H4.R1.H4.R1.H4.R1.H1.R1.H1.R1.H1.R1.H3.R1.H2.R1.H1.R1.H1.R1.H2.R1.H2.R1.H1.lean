import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s40356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94564040146955) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 15033172026) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 1026943867054456922) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 7453223273088327909388) (lf 2056437) (lf 2056437))) (node (node (lf 79174032212100) (lf 1117015860944044043) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1035922479140732972) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1130500273425743892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 1026937269984591896) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1080980466318344244) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1130507971215212582) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 1116978477548388380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953868503918561476612) (lf 1080980466318344250) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108016365720846534) (lf 1130512371275055172) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342703))) (node (node (node (lf 1335429) (lf 126450682724363) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 125358016593996) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 1117024657037197418) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 7969759133148945661972) (lf 2007269) (lf 2007269))) (node (node (lf 95118293082253) (lf 1116978477548142616) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 8855355984270085161004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 134702523662358) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 104465953325118) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 1117024657037197336) (lf 46731190542357) (lf 46731190542357)) (node (lf 532525) (lf 1117018059967332404) (lf 532525) (lf 532525)) (node (lf 1008928926440472734) (lf 1130512369530224682) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375437)) (node (node (lf 14832345237) (lf 85769021243420) (lf 14832345237) (lf 14832345237)) (node (lf 8412670172895966150788) (lf 126450951569466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545428901930) (lf 134703731245130) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 126452897726522) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 126458199326806) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502292496) (lf 137997836746760) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781943) (lf 828753600967917590) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 3892740120) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 1035927976698888244) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882073) (lf 138001058578458) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522841) (lf 111063023288394) (lf 3522841) (lf 3522841))) (node (node (lf 47830836387863) (lf 774704901707366428) (lf 47830836387863) (lf 47830836387863)) (node (lf 96111964126363120197550110) (lf 7527136373262611120182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 138000521101360) (lf 15369789635) (lf 15369789635)) (lf 3178841)) (node (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (node (lf 14564253833) (lf 1008911876090445888) (lf 14564253833) (lf 14564253833)) (node (lf 7449960527) (lf 630578719991365640) (lf 7449960527) (lf 7449960527)) (lf 954848892238331932))) (node (node (node (lf 13221798021) (lf 963886874261880843) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 136354743648356) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972369429) (lf 134702523580428) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007261) (lf 828753601236353050) (lf 2007261) (lf 2007261))) (node (node (lf 1695903) (lf 7114014744) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 105559156588596) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 1130507971080994852) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 13745439023113) (lf 1026906483658752028) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 954868679756480570) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 134704671424600) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375461)) (node (node (lf 1335331) (lf 16643981364) (lf 1335331) (lf 1335331)) (node (lf 113263389532354) (lf 8486511196778003169364) (lf 113263389532354) (lf 113263389532354)) (node (lf 1657386792662138928) (lf 6051198665889813790732) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12885426183)))) (node (node (node (node (lf 548869) (lf 94565113888779) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 16107044922) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886822541) (lf 1080989262411497562) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 855785093665898508) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 774704900767711256) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 954857684640153644) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1130512368053829652) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 7453376409769309945894) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 117653784674328) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1026938369496236084) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338135) (lf 137999850012710) (lf 6510338135) (lf 6510338135)) (lf 3227973)) (node (node (lf 86871888846986) (lf 7896161312436369653788) (lf 86871888846986) (lf 86871888846986)) (node (lf 15369543875) (lf 125351037190202) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720617126) (lf 134703328591940) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359091))) (node (node (node (lf 1335431) (lf 918834388870463542) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 136353133035596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 1130488177992351752) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 891813891221798932) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 14227767320) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 1080958476085837868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571270) (lf 1130512368188047382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293455) (lf 1071961177267748926) (lf 3293455) (lf 3293455))) (node (node (lf 83418980732527781374738436) (lf 10469457948) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 368669) (lf 1117024657037197364) (lf 368669) (lf 368669)) (node (lf 1585320401457315920) (lf 1130525563669954602) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178833)) (node (node (lf 2080595991) (lf 1035913683316555804) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 136347495776314) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177901) (lf 138003608223824) (lf 16175177901) (lf 16175177901)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 9329000506) (lf 4630618117) (lf 4630618117)) (node (lf 95668988559498) (lf 15435874394) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396716473473078755344) (lf 137997836943368) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1693419988264484952) (lf 7969786155846221561878) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1187979) (lf 6040223768) (lf 1187979) (lf 1187979)) (node (lf 3557187619) (lf 112155286782004) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 1130514567479771162) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 118759604682840) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546404981246148614) (lf 7895981168451274506268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565935550638) (lf 9150449851752004452406) (lf 105565935550638) (lf 105565935550638)) (node (lf 1035953273856082082) (lf 134701986414640) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835)) (node (node (lf 12953313437) (lf 12214255668) (lf 12953313437) (lf 12953313437)) (node (lf 13289160840) (lf 1035933474525855808) (lf 13289160840) (lf 13289160840)) (node (lf 132507192058031) (lf 828753600028393480) (lf 132507192058031) (lf 132507192058031)) (lf 11543085063))) (node (node (node (lf 319495) (lf 1008923970718318603) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 16107044970) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 1130512367516958732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 210014640652382) (lf 855785095276511268) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1140957193) (lf 105559156588568) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 963882476215304244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275482) (lf 134701180911652) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178801)) (node (node (lf 1261056275853262868) (lf 1116978477548339228) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13356277955) (lf 1080969471201902650) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 16443179112) (lf 57731273252903) (lf 57731273252903)) (lf 3506533)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (node (lf 112163810721930) (lf 1080980466318524500) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507124990128) (lf 828743704692031500) (lf 132507124990128) (lf 132507124990128)) (lf 14228217940)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 12885639232) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464460) (lf 131948912394330) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056419) (lf 999900281742016524) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 954848888546885656) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1026915279751823404) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 134700107366420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 1071957877793341482) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 1117010363385823256) (lf 10403111059) (lf 10403111059)) (node (lf 3959775259) (lf 125351037190196) (lf 3959775259) (lf 3959775259)) (node (lf 6376087583) (lf 137999850209318) (lf 6376087583) (lf 6376087583)) (lf 3211591)) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 136347495645242) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 138001997496390) (lf 66528037642343) (lf 66528037642343)) (lf 3252619))) (node (node (node (lf 1597579) (lf 100064887128118) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1103478674856214536) (lf 16040714443) (lf 16040714443)) (node (lf 974903) (lf 1071957876316946452) (lf 974903) (lf 974903))) (node (node (lf 7527046280383705464964) (lf 15301640216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 1080958476085968940) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798002144061472918) (lf 1130525562327777302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227925) (lf 107764488405060) (lf 3227925) (lf 3227925))) (node (node (lf 954848892909928580) (lf 10469720092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592315) (lf 963870381587251254) (lf 4362592315) (lf 4362592315)) (node (lf 15101321433) (lf 134702523875376) (lf 15101321433) (lf 15101321433)) (lf 3375445)) (node (node (lf 6375596055) (lf 11543199788) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 8855355995265201438784) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 138004682096720) (lf 1957999) (lf 1957999)) (lf 85771235328024))) (node (node (node (lf 10000343173) (lf 954868679756480523) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 125359358771296) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1130485979237498892) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 7969849206241004863510) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 131948911951896) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 123151745237044) (lf 3557187621) (lf 3557187621)) (node (lf 123709622509781) (lf 137999044902938) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 107759119499332) (lf 3309861) (lf 3309861))) (node (node (lf 118208171532435) (lf 8855211860285916020764) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015575691422) (lf 8855401025763917086774) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603338648727339076) (lf 134702926594110) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3211615)) (node (node (lf 15100780689) (lf 14227767348) (lf 15100780689) (lf 15100780689)) (node (lf 50032947060803) (lf 8412670172889455689804) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317645164718) (lf 891813890416492552) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 425991))) (node (node (node (lf 1368199) (lf 7114276875) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 94561892728876) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 1130525561656688652) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 999889284209819684) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 1008918473160097816) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 1080976068271767604) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 134701181108260) (lf 15101305045) (lf 15101305045)) (lf 3326257)) (node (node (lf 50029725442067) (lf 864776894657544220) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 1026932871938015290) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1130512370872401982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309929)) (node (node (lf 11476983971) (lf 126456051843126) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 117654858448982) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947)) (lf 15436144742)))) (node (node (node (node (lf 548899) (lf 116553870114827) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 12885770304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 9150666049822886068324) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7969669061156398088212) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 1026906483658555416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 7896071249239915102252) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881943) (lf 1130493676490096662) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 972878686393663536) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 1035951066443415576) (lf 14161240211) (lf 14161240211)) (node (lf 483381) (lf 1026943867054456884) (lf 483381) (lf 483381)) (node (lf 123160269340878) (lf 134702523826218) (lf 123160269340878) (lf 123160269340878)) (lf 3342663)) (node (node (lf 10537361549) (lf 8265105201110486532124) (lf 10537361549) (lf 10537361549)) (node (lf 15369543813) (lf 1080987063388209210) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 134703731048522) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 9060433978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 136353669906516) (lf 58827831861283) (lf 58827831861283)) (node (lf 1071978770998051014) (lf 1130507969201946632) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 81370840432660) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 16643981336) (lf 647185) (lf 647185)) (node (lf 132504104607917) (lf 954863182198259764) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 1130494776270176282) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 1071965575314260038) (lf 3227927) (lf 3227927))) (node (node (lf 116558702747780) (lf 10469851164) (lf 116558702747780) (lf 116558702747780)) (node (lf 4228341807) (lf 1035927976698921014) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 1103490772168654896) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 1564831) (lf 117659287601196) (lf 1564831) (lf 1564831)) (node (lf 127008023044291) (lf 9150539929242110165056) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211047) (lf 1130534363252768862) (lf 7584211047) (lf 7584211047)) (lf 123151744958475))) (node (node (node (lf 11074117765) (lf 105560230330379) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 136354475212896) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1130494775330652172) (lf 14430134467) (lf 14430134467)) (node (lf 136905573990584) (lf 8191327228716233981974) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1302663) (lf 116553870163992) (lf 1302663) (lf 1302663)) (node (lf 34638307680295) (lf 131948912001076) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930391) (lf 1103478676735262756) (lf 136904298930391) (lf 136904298930391)) (lf 3260711)) (node (node (lf 963857191810515078) (lf 954848888547082268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575609) (lf 8486529194683838267446) (lf 12953575609) (lf 12953575609)) (node (lf 1099008066820260036) (lf 138001998348358) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408225)) (node (node (lf 123155906789520) (lf 15301640244) (lf 123155906789520) (lf 123155906789520)) (node (lf 99739700883462732043010058) (lf 8265105231896812109908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 1071957875511640072) (lf 62129856913457) (lf 62129856913457)) (lf 12214255627))) (node (node (node (lf 9739988966106397196292) (lf 136347495645195) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 963864884029063212) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 1103472078591655956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 1117004865827602456) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1008922871206674484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 1103478676869480486) (lf 14832803997) (lf 14832803997)) (lf 3211583)) (node (node (lf 50031738707987) (lf 1008892084880883740) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 963886874261880890) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1130525565012131902) (lf 135805726941383) (lf 135805726941383)) (lf 3457387)) (node (node (lf 15235113123) (lf 13690830906) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104460) (lf 8486511197877514797142) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 666609717644263436) (lf 811059) (lf 811059)) (lf 94561892663303))))) (node (node (node (node (node (lf 90117) (lf 1008900880973791243) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 15301640250) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793849485) (lf 1035951066443415642) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 125351439925259) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1080958476085526572) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 134702523645972) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 1035944469373550616) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 1117009263874179124) (lf 12886417590) (lf 12886417590)) (node (lf 6510338139) (lf 1130512369261789222) (lf 6510338139) (lf 6510338139)) (lf 3547567)) (node (node (lf 87421711769747) (lf 8855301932278463594524) (lf 87421711769747) (lf 87421711769747)) (node (lf 11953940561512599404548) (lf 117653784674362) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720846502) (lf 1130514570298343492) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408241))) (node (node (node (lf 1597573) (lf 136347495333899) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 126457528238156) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1130480481410842632) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 828759098391920660) (lf 2007253) (lf 2007253))) (node (node (lf 112710479126669) (lf 11543085080) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 135804653068487) (lf 138001058545686) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 972881985465417790) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 94568469331996) (lf 46732801155093) (lf 46732801155093)) (node (lf 532509) (lf 1080990361923141684) (lf 532509) (lf 532509)) (node (lf 122609909481630) (lf 1130514568553513002) (lf 122609909481630) (lf 122609909481630)) (lf 3391821)) (node (node (lf 14832345229) (lf 1080949679992815644) (lf 14832345229) (lf 14832345229)) (node (lf 1630279) (lf 1080990361923141690) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 138002266128458) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 126450682773515) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 131955757547606) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396716465226540220432) (lf 1130522262853320712) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577650871) (lf 7969741119849947774998) (lf 16577650871) (lf 16577650871))) (node (node (lf 647199) (lf 105557411659800) (lf 647199) (lf 647199)) (node (lf 8855301943827497320592) (lf 100062672109620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 118759604551760) (lf 3162395) (lf 3162395))) (node (node (lf 47832447000599) (lf 7084324429206577840156) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372719) (lf 864791190053584950) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 1103500667773452336) (lf 15369789603) (lf 15369789603)) (lf 3277145)) (node (node (lf 12819095703) (lf 11543593004) (lf 12819095703) (lf 12819095703)) (node (lf 14564237449) (lf 1035933474257322048) (lf 14564237449) (lf 14564237449)) (node (lf 7449927759) (lf 828743704423596040) (lf 7449927759) (lf 7449927759)) (lf 1026906483658555403))) (node (node (node (lf 7231862348606289805445) (lf 1008922871206674443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 15435907174) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 138001058463756) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 972878684917268506) (lf 1941725) (lf 1941725))) (node (node (lf 1695919) (lf 136347495383064) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 1080969471201902644) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570708) (lf 1103489671851704356) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244331)) (node (node (lf 48929945346069) (lf 1035913683047710748) (lf 48929945346069) (lf 48929945346069)) (node (lf 4765294659) (lf 963875879145439290) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 138003206307928) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 2617548835) (lf 12214288438) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 9150593983432754987092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657386792259289136) (lf 6124985642184786214924) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 13690830855)))) (node (node (node (node (lf 155655) (lf 94567328989228) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 16643981370) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 1117018059967332442) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023651) (lf 882806691430170636) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 85765396856856) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 963864884029112364) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 1130514567077117972) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 909818391173873702) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1008923970718318616) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1080981565829988404) (lf 16644571321) (lf 16644571321)) (node (lf 6510338079) (lf 1130522264866586662) (lf 6510338079) (lf 6510338079)) (lf 3260741)) (node (node (lf 85772310036618) (lf 954848888949997596) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289283) (lf 126450683035706) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1130534361507938372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859))) (node (node (node (lf 1597575) (lf 954863182198259723) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 117661971955796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 1130493675550572552) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 972878684514615316) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552966797) (lf 14362001432) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494649641645491191824) (lf 1116987273641672748) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8191327264458147414166) (lf 1130514567211335702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326223) (lf 909834889216999492) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 864791188308705334) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 134701583761450) (lf 193520556818520) (lf 193520556818520)) (lf 3211601)) (node (node (lf 4228112411) (lf 8855473069064303984668) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504854511622) (lf 7896125303430559924288) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906676941) (lf 16442523728) (lf 15906676941) (lf 15906676941)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 131948912001031) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 868442) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 972878684648833046) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187975) (lf 123151745187864) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 116553870164020) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565912) (lf 137999044706330) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293467) (lf 1071975470918910040) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279848181766) (lf 774704903854850076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565935550622) (lf 918834385582129206) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 138000521297968) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 15100797085) (lf 475188) (lf 15100797085) (lf 15100797085)) (node (lf 14497136776) (lf 8855473088855513284672) (lf 14497136776) (lf 14497136776)) (node (lf 131957436235982) (lf 7969759126551875895304) (lf 131957436235982) (lf 131957436235982)) (lf 11543830572))) (node (node (node (lf 581639) (lf 1035945568885194763) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 16643981418) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 1130514566540247052) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 210014640652350) (lf 999900283352629284) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3288473613) (lf 1026926274868150296) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 112156226453556) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 137999715794980) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211569)) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1116998268757737530) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 134706147819630) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (node (lf 113263322349706) (lf 9150666041026793046100) (lf 113263322349706) (lf 113263322349706)) (node (lf 132507124990128) (lf 7010429357724455305228) (lf 132507124990128) (lf 132507124990128)) (lf 15033171975)))) (node (node (node (node (lf 548875) (lf 3892740107) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 123158187999296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 9150612004428334268512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 1071957875780075532) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 963856087935844376) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1035922479140782124) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 137998642249748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 909820590197129258) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 123151745499160) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 126450683035700) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 1130534359494672422) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227975)) (node (node (lf 1946378253) (lf 954848890023739420) (lf 1946378253) (lf 1946378253)) (node (lf 13758931077) (lf 1026943867054456890) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642341) (lf 1130525565549002822) (lf 66528037642341) (lf 66528037642341)) (lf 3375481))) (node (node (node (lf 1335443) (lf 1080963973643681803) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 126458065109076) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 1130500272620437512) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 7453367392674450538516) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980976582794) (lf 15435874328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 1116987273641803820) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 137998776467478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326229) (lf 1071964475802632260) (lf 3326229) (lf 3326229))) (node (node (lf 116558702747794) (lf 123155772080156) (lf 116558702747794) (lf 116558702747794)) (node (lf 4362592311) (lf 100061598400566) (lf 4362592311) (lf 4362592311)) (node (lf 15101305049) (lf 138001058758704) (lf 15101305049) (lf 15101305049)) (lf 3391829)) (node (node (lf 6375858207) (lf 105564659515436) (lf 6375858207) (lf 6375858207)) (node (lf 14430101703) (lf 7896161332227578953792) (lf 14430101703) (lf 14430101703)) (node (lf 62129856929895) (lf 1130525566756962392) (lf 62129856929895) (lf 62129856929895)) (lf 9328558104))) (node (node (node (lf 11074084997) (lf 105559156588555) (lf 11074084997) (lf 11074084997)) (node (lf 3020251173) (lf 126458870415456) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 1130488178260787212) (lf 14430150867) (lf 14430150867)) (node (lf 136905708437720) (lf 7969885235038023893014) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302667) (lf 136347495333912) (lf 1302667) (lf 1302667)) (node (lf 3557072917) (lf 125351036928052) (lf 3557072917) (lf 3557072917)) (node (lf 14564384981) (lf 1130534358689366042) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 909835983359918150) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 85765799706652) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 1008906378532306998) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339044) (lf 138001461477438) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3293535)) (node (node (lf 15101075613) (lf 14362001460) (lf 15101075613) (lf 15101075613)) (node (lf 58829979623499) (lf 112157300310092) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 972878683709308936) (lf 131407076245678) (lf 131407076245678)) (lf 1105972))) (node (node (node (lf 1630343) (lf 9329000538) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 864785690750517292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237781) (lf 134699570495500) (lf 121510599237781) (lf 121510599237781)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 1026932871938015256) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 1117004865827602484) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 1130534359360454692) (lf 15101305037) (lf 15101305037)) (lf 3391797)) (node (node (lf 50031738724379) (lf 954848888547131420) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1035940071326974010) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 1130514569895690302) (lf 131407143526599) (lf 131407143526599)) (lf 3342697)) (node (node (lf 12013854883) (lf 12214681654) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1080981565830021206) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 666609716033650700) (lf 974931) (lf 974931)) (lf 15435874315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561364532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 131954281152576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 1080990361923174502) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 675621314945531924) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 1035913683047514136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 8855301941074556616748) (lf 12819226791) (lf 12819226791)) (node (lf 119311441649815) (lf 1130494776001740822) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 101166881767472) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 123152416636952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483373) (lf 1080987063388209204) (lf 483373) (lf 483373)) (node (lf 1008928926440472734) (lf 138001058709546) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162443)) (node (node (lf 14832345243) (lf 8412679153700431380508) (lf 14832345243) (lf 14832345243)) (node (lf 125908377247941) (lf 125351439925306) (lf 125908377247941) (lf 125908377247941)) (node (lf 58830516477995) (lf 138002265931850) (lf 58830516477995) (lf 58830516477995)) (lf 3473785))) (node (node (node (lf 1089541) (lf 6040272907) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 14362034262) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412365) (lf 1130512367248523272) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 8781650059574266019860) (lf 16712130775) (lf 16712130775))) (node (node (lf 253963) (lf 94561490010136) (lf 253963) (lf 253963)) (node (lf 132503030833297) (lf 100061598367796) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603545) (lf 1130496975293464602) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 111063023091786) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 100062672142390) (lf 4228341791) (lf 4228341791)) (node (lf 7181475939) (lf 1130512369932877872) (lf 7181475939) (lf 7181475939)) (lf 3539285)) (node (node (lf 1826975) (lf 11543461932) (lf 1826975) (lf 1826975)) (node (lf 8486466157489704943750) (lf 963875879414054976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897071) (lf 134706147213416) (lf 62129856897071) (lf 62129856897071)) (lf 774704900767711243))) (node (node (node (lf 13221601413) (lf 112159514902604) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1130496974353940492) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 972859989864153110) (lf 2056429) (lf 2056429))) (node (node (lf 1433735) (lf 117653516009496) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 136347495383092) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 1130500274499485732) (lf 16711885015) (lf 16711885015)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 963856087936040988) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575601) (lf 1035927976967716918) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260004) (lf 138002266783818) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440993)) (node (node (lf 123158188507292) (lf 15435874356) (lf 123158188507292) (lf 123158188507292)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 8781650052977196253192) (lf 62129856716849) (lf 62129856716849)) (lf 475143))) (node (node (node (lf 1188959098322862084) (lf 1026943867054456843) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 94564040212524) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 1130494775867523092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 891813892429758502) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 963886874261880856) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 1026937269984591924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 85231410240267290920763402) (lf 1035913683047759900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 116554273030202) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 138001460822078) (lf 135805726941351) (lf 135805726941351)) (lf 3506539)) (node (node (lf 8338730055520019054755) (lf 14227767354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 1008923971389489238) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987)) (lf 94567328596012))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 15435874362) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886871693) (lf 1080987063388209242) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 7453250294686092181516) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 1080989262411497483) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 819749694074175532) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 138001058529300) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 101166210678822) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 1080980466318344216) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 117653784674356) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034719) (lf 1130514568285077542) (lf 53332690034719) (lf 53332690034719)) (lf 3178821)) (node (node (lf 711654513434574986) (lf 8412634117704157593628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11953940565911115702276) (lf 117654858416186) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1071983720075411622) (lf 138001863278660) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457393))) (node (node (node (lf 1138823) (lf 100059450884103) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 13691076684) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 1130484879457419272) (lf 7449731147) (lf 7449731147)) (node (lf 991351) (lf 855785094202769428) (lf 991351) (lf 991351))) (node (node (lf 95118293049477) (lf 426008) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 1035922479141044268) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 1130507970141470742) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 999903583229689918) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 10469408796) (lf 46732801187861) (lf 46732801187861)) (node (lf 434221) (lf 1117019159478976564) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 138000118448170) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 990878240020267148) (lf 8412724189696705167388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664488512300269574) (lf 1117019159478976570) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177957) (lf 1130534361910591562) (lf 16175177957) (lf 16175177957)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 7114014727) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 136353804124246) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553901350691461298487312) (lf 1130525561388253192) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1117028512710705334) (lf 7969759134248457289750) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647215) (lf 116553870114840) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 1080963973643681844) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287332377) (lf 1130511268944838682) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 130854232637520) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 7527046286976412385308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 8486367065097252634678) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1130522265537675312) (lf 15504007363) (lf 15504007363)) (lf 3342681)) (node (node (lf 14966579351) (lf 131952938975276) (lf 14966579351) (lf 14966579351)) (node (lf 14497136836) (lf 105560230543424) (lf 14497136836) (lf 14497136836)) (node (lf 110620845065368920025317422) (lf 828744803935240200) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85769020735499))) (node (node (node (lf 73735) (lf 116555346771979) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 131956831289446) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130507969470382092) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329968348) (lf 828753601907441700) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7600842271574581133446) (lf 954868679756480536) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 1116998268757737524) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1130512369127571492) (lf 52232909840411) (lf 52232909840411)) (lf 3260715)) (node (node (lf 48929945346057) (lf 85769020932124) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 105559156588602) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 134705074077790) (lf 61029942616135) (lf 61029942616135)) (lf 3424613)) (node (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 1035944469642133588) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192107185) (lf 6272559594774731063308) (lf 132507192107185) (lf 132507192107185)) (lf 13690830859)))) (node (node (node (node (lf 286727) (lf 1080958476085461003) (lf 286727) (lf 286727)) (node (lf 94569074278532) (lf 112163071557696) (lf 94569074278532) (lf 94569074278532)) (node (lf 990904631520952460) (lf 126450951569498) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 909828289194442764) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 819740897712504856) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 94564040261676) (lf 11879702699) (lf 11879702699)) (node (lf 65427317907527) (lf 137998642053140) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211529) (lf 8781559997477323096102) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 117654858416152) (lf 12013707411) (lf 12013707411)) (node (lf 4228341803) (lf 1117010363385823284) (lf 4228341803) (lf 4228341803)) (node (lf 6376087639) (lf 1130525563401519142) (lf 6376087639) (lf 6376087639)) (lf 3342661)) (node (node (lf 86871821664394) (lf 8265096193911231774748) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182403) (lf 7114276922) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 1130514570432561222) (lf 62129454243941) (lf 62129454243941)) (lf 3424627))) (node (node (node (lf 1204363) (lf 100064886997046) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 14227816532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 1130494775062216712) (lf 13893198023) (lf 13893198023)) (node (lf 974951) (lf 999900282278887444) (lf 974951) (lf 974951))) (node (node (lf 6346382602072256233604) (lf 737304) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333678096) (lf 8855446056262632734764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571222) (lf 137998776270870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178773) (lf 107764488208452) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244535) (lf 918834384642457654) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556769360) (lf 138000118644778) (lf 193520556769360) (lf 193520556769360)) (lf 3244369)) (node (node (lf 6375596059) (lf 1080949679992946716) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 8486421113790339317824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 16845176912) (lf 15906676909) (lf 15906676909)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 131948912001035) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 16107044954) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1103463281961631756) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 999900282413105174) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302673) (lf 125351036878872) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 117653516009524) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495457816) (lf 1130522264061280282) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3178789) (lf 1071978769453793374) (lf 3178789) (lf 3178789))) (node (node (lf 84023517546408279781031942) (lf 8264916049926136627228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 8486421108292781178934) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264549) (lf 1103512762401538096) (lf 57731139264549) (lf 57731139264549)) (lf 3473755)) (node (node (lf 15101075615) (lf 12885426228) (lf 15101075615) (lf 15101075615)) (node (lf 14497120392) (lf 1080969471202246720) (lf 14497120392) (lf 14497120392)) (node (lf 131957436235950) (lf 828759097586614280) (lf 131957436235950) (lf 131957436235950)) (lf 11543085067))) (node (node (node (lf 1122439) (lf 117654858416139) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 136355548954736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522401300) (lf 134699570298892) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 210014640521278) (lf 101166076461092) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5435957261) (lf 1116998268757737496) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 1008918473160097844) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558295504352788506) (lf 1103500666968145956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337)) (node (node (lf 32437673631771) (lf 819740901202378780) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161584323) (lf 954875276826345530) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 138004682702958) (lf 65427854647335) (lf 65427854647335)) (lf 3408231)) (node (node (lf 12013838499) (lf 123157516910646) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1026938369496268886) (lf 1679437) (lf 1679437)) (node (lf 16175186096) (lf 7231790286609372577804) (lf 16175186096) (lf 16175186096)) (lf 15033171979)))) (node (node (node (node (lf 286739) (lf 9328607284) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 125357211287616) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062970472097415308) (lf 9150666047623862812768) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056371) (lf 909804097522712588) (lf 2056371) (lf 2056371))) (node (node (lf 24740152582149) (lf 85767946993688) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452199) (lf 94565114003500) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 1130534358286712852) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326217) (lf 855785096081817648) (lf 3326217) (lf 3326217))) (node (node (lf 14161207443) (lf 7114276888) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 131948912263220) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 1103478677137915946) (lf 123710025162959) (lf 123710025162959)) (lf 3260743)) (node (node (lf 1946329101) (lf 8855392004271011168284) (lf 1946329101) (lf 1946329101)) (node (lf 15369674949) (lf 1035951066443415610) (lf 15369674949) (lf 15369674949)) (node (lf 13282196226605860044900) (lf 134703462809670) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408249))) (node (node (node (lf 1597587) (lf 105557411708939) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 14227947604) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 134702523547656) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 882786896194338836) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 868376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 100059450884148) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 1130534358420930582) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 999907981276201030) (lf 3162391) (lf 3162391))) (node (node (lf 116558232961156) (lf 125354795368476) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576148527) (lf 1008906378532044854) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709958095064) (lf 1130507971886301232) (lf 123709958095064) (lf 123709958095064)) (lf 3424597)) (node (node (lf 1302683) (lf 112161729380396) (lf 1302683) (lf 1302683)) (node (lf 15503843527) (lf 954868681233039424) (lf 15503843527) (lf 15503843527)) (node (lf 7584211051) (lf 1130534362850115672) (lf 7584211051) (lf 7584211051)) (lf 3892510731))) (node (node (node (lf 13221568645) (lf 1008911876090232843) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 15033253984) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1103472078054785036) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 909809595080851478) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433739) (lf 918834384642424856) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 126450682773556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762043093) (lf 1130494776941264932) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211559) (lf 8781560015069509140550) (lf 3211559) (lf 3211559))) (node (node (lf 118209782210711) (lf 864776894657495068) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592305) (lf 1035927976699183158) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727093284) (lf 134703329247300) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3318163)) (node (node (lf 15101075601) (lf 737332) (lf 15101075601) (lf 15101075601)) (node (lf 58829979639883) (lf 9150611993433217990732) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 999900281473581064) (lf 1974385) (lf 1974385)) (lf 425995))) (node (node (node (lf 1122313) (lf 131948912263179) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 918828887084269612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 1130534357749841932) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 1035940071326973976) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 963886874261880884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1103475378334548006) (lf 15101304989) (lf 15101304989)) (lf 3522869)) (node (node (lf 50029859659795) (lf 963856087936090140) (lf 50029859659795) (lf 50029859659795)) (node (lf 15235342531) (lf 112157300195386) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 138001460625470) (lf 131407143526567) (lf 131407143526567)) (lf 3391851)) (node (node (lf 15235080355) (lf 131953610063926) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 1117010363385856086) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899)) (lf 16107044875)))) (node (node (node (node (lf 1138821) (lf 6040223755) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 117661435084876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 1117019159479009382) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 828752501322055700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 85769020735512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 918828888023990316) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 1130496975025029142) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 1071957878195994672) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 1080987063388209176) (lf 1220629) (lf 1220629)) (node (lf 483357) (lf 1117015860944044084) (lf 483357) (lf 483357)) (node (lf 123160269340830) (lf 1130507971483648042) (lf 123160269340830) (lf 123160269340830)) (lf 3195211)) (node (node (lf 86322065875085) (lf 963856089278496796) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 1080989262411497530) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 1130522267282505802) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506553))) (node (node (node (lf 872488965) (lf 9328869434) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 123159664394326) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192783) (lf 1130514566271811592) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130743) (lf 7969687076654419230742) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 94561892663320) (lf 385035) (lf 385035)) (node (lf 132504104607889) (lf 1008906378532012084) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 1130500273828397082) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 972888582535184458) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 136349911810076) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228309039) (lf 1080963973643714614) (lf 4228309039) (lf 4228309039)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (node (lf 14564253893) (lf 8855401031261475225664) (lf 14564253893) (lf 14564253893)) (node (lf 7584210991) (lf 138004682096744) (lf 7584210991) (lf 7584210991)) (lf 85771235524636))) (node (node (node (lf 11074183301) (lf 112157300195339) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 15301689444) (lf 130304007577771) (lf 130304007577771)) (node (lf 963886882651390098) (lf 1103478675124649996) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056413) (lf 8781623039076013375510) (lf 2056413) (lf 2056413))) (node (node (lf 1695879) (lf 6040272920) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 954868679756480564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 134702523777060) (lf 15101272277) (lf 15101272277)) (lf 3326247)) (node (node (lf 963870386419851398) (lf 85767947190300) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526449) (lf 8855473083357955145782) (lf 12953526449) (lf 12953526449)) (node (lf 1099004218327990436) (lf 16443179088) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 123158188507280) (lf 868404) (lf 123158188507280) (lf 123158188507280)) (node (lf 99740291233317385855918090) (lf 1008922871206723668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454063665) (lf 5534689831825006821388) (lf 62129454063665) (lf 62129454063665)) (lf 1105978))) (node (node (node (lf 1188963496369373188) (lf 123152416636939) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4228259887) (lf 1008900880973856812) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1130496974890811412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3285391) (lf 909828290939273254) (lf 3285391) (lf 3285391))) (node (node (lf 11879456905) (lf 116554273030168) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 1035944469373550644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927826794610844) (lf 134702523793446) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3277119)) (node (node (lf 85232590831888008332066826) (lf 85769020981276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 1008922871206674490) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1103512763341062206) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 1351717) (lf 14362001466) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 8855446079352376918102) (lf 121509793849541) (lf 121509793849541)) (node (lf 1666396739890462770) (lf 7969669056758351577100) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864785690750451723))))) (node (node (node (node (node (lf 286725) (lf 1035922481624170540) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 868410) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793800333) (lf 1117015860944044122) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 792710505600253964) (lf 2007219) (lf 2007219))) (node (node (lf 352267) (lf 131948912394251) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 918828887084318764) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1130507970007253012) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 1117009263874179096) (lf 1812127763) (lf 1812127763)) (node (lf 16644513974) (lf 1008923970718318644) (lf 16644513974) (lf 16644513974)) (node (lf 53332690001999) (lf 134701315129382) (lf 53332690001999) (lf 53332690001999)) (lf 3195205)) (node (node (lf 711654513434574986) (lf 918820093004709916) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14295802051) (lf 123151745499194) (lf 14295802051) (lf 14295802051)) (node (lf 1108012517094375590) (lf 1130525565414785092) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3482023))) (node (node (node (lf 1204359) (lf 100064886734902) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 131955086458956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 1130485978969063432) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 882806691967041556) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 475160) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 94565114265644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804653068439) (lf 1130511268676403222) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 104465953521726) (lf 3260687) (lf 3260687))) (node (node (lf 83417800140907063963435012) (lf 100066027552796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434205) (lf 131948912394292) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 1130522265135022122) (lf 53332690018385) (lf 53332690018385)) (lf 3490125)) (node (node (lf 1302559) (lf 1008892085552283676) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 131948912394298) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177933) (lf 138003205521488) (lf 16175177933) (lf 16175177933)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 7114014731) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 15301640282) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396716473473078771728) (lf 134699302060040) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2039929) (lf 828759098526138390) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 117653515960344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 105557411708980) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 1130512368456482842) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 999917876880851032) (lf 3244315) (lf 3244315))) (node (node (lf 84023517438318590189256710) (lf 7822194192156302082076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144030826654) (lf 864791191127326774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 1130525564072607792) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 118760544960648) (lf 1008911876761583680) (lf 118760544960648) (lf 118760544960648)) (node (lf 132507192058063) (lf 7969669054559328321544) (lf 132507192058063) (lf 132507192058063)) (lf 1116978477548142603))) (node (node (node (lf 188423) (lf 1080980466318344203) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522516036) (lf 1130511268005314572) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7449862207) (lf 7453250307880231714852) (lf 7449862207) (lf 7449862207))) (node (node (lf 1187857) (lf 963875879145439256) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 954875276826345524) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 1130514568150859812) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867)) (node (node (lf 48929945329673) (lf 1080949679992504348) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 105560230330426) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 138003608961118) (lf 61029942616103) (lf 61029942616103)) (lf 3457381)) (node (node (lf 2886000675) (lf 112162400469046) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532298) (lf 8855473099850629562452) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175186156) (lf 6493920523659648335884) (lf 16175186156) (lf 16175186156)) (lf 14228185172)))) (node (node (node (node (lf 155659) (lf 1080958477897957420) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 117660629778496) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062962225558880396) (lf 1080990361923141722) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 101164465651724) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 85765799510040) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1008900880973905964) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1130525562193559572) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 101166479114282) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 1080981565829988376) (lf 14161191059) (lf 14161191059)) (node (lf 4228341787) (lf 123151745499188) (lf 4228341787) (lf 4228341787)) (node (lf 6376087631) (lf 134701315325990) (lf 6376087631) (lf 6376087631)) (lf 3162439)) (node (node (lf 1286173) (lf 8412670146501176623132) (lf 1286173) (lf 1286173)) (node (lf 14295867589) (lf 131948912263226) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755045) (lf 134703462613062) (lf 66527500755045) (lf 66527500755045)) (lf 3506547))) (node (node (node (lf 1335435) (lf 1008906378532012043) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 123159530176596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 1130496974085505032) (lf 14966972619) (lf 14966972619)) (node (lf 974935) (lf 101165002719252) (lf 974935) (lf 974935))) (node (node (lf 7526974222789667537028) (lf 15033171992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333661712) (lf 1035922479409578028) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076770979996205891734) (lf 1130522263792844822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195157) (lf 999906881764573252) (lf 3195157) (lf 3195157))) (node (node (lf 85771907383428) (lf 117658213859356) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244511) (lf 954863182198292534) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321437) (lf 1130534359763107882) (lf 15101321437) (lf 15101321437)) (lf 3342673)) (node (node (lf 4228112407) (lf 11543150636) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 918839884214009920) (lf 13893165251) (lf 13893165251)) (node (lf 15906480301) (lf 134706147213392) (lf 15906480301) (lf 15906480301)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 136347495383051) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 16643981402) (lf 3288703019) (lf 3288703019)) (node (lf 6107603027) (lf 1130484879725854732) (lf 6107603027) (lf 6107603027)) (node (lf 206716307046488) (lf 1071957876451164182) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1433745) (lf 126450682724376) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 6040272948) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987481624) (lf 1130525562596212762) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3227941) (lf 130854232637544) (lf 3227941) (lf 3227941))) (node (node (lf 100615985488019) (lf 774704904928591900) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144030826654) (lf 963870381855916086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731139018789) (lf 1130534360165761072) (lf 57731139018789) (lf 57731139018789)) (lf 3490139)) (node (node (lf 12953297041) (lf 13690830900) (lf 12953297041) (lf 12953297041)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 855785093397463048) (lf 131957436039342) (lf 131957436039342)) (lf 11543863340))) (node (node (node (lf 1237127) (lf 123151745499147) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 819749693805723692) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 137998105182220) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014103650366) (lf 90166933454884) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3288473609) (lf 954875276826345496) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 1026932871938015284) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 1130525563267301412) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 50029859676187) (lf 8855256896282189807644) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235326147) (lf 112156226453562) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 1130511271360757822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383)) (node (node (lf 15235063971) (lf 125356540198966) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1035945568885227606) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175169712) (lf 7305577262904345001996) (lf 16175169712) (lf 16175169712)) (lf 15301640203)))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1117018059967381604) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 828744804740546580) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 1008892084880637976) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1080958476085575724) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881991) (lf 1130488178931875862) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178765) (lf 101166881570864) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 1026943867054456856) (lf 12013756563) (lf 12013756563)) (node (lf 532539) (lf 136347495645236) (lf 532539) (lf 532539)) (node (lf 123710025162911) (lf 1130500274902138922) (lf 123710025162911) (lf 123710025162911)) (lf 3293511)) (node (node (lf 10537361557) (lf 9150539909450900865052) (lf 10537361557) (lf 10537361557)) (node (lf 14295801989) (lf 123152416636986) (lf 14295801989) (lf 14295801989)) (node (lf 1621357445551800420) (lf 1130534361642156102) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424633))) (node (node (node (lf 1597603) (lf 112159514787898) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 131955623329876) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 138001058430984) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 909808493958610964) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 16107044888) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 918834384642424884) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 1130493676758532122) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 108864000032838) (lf 3211543) (lf 3211543))) (node (node (lf 954848892909928580) (lf 126454307012636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341815) (lf 1026920777309962294) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 1302679) (lf 116559775957036) (lf 1302679) (lf 1302679)) (node (lf 15503909063) (lf 8855392024062220468288) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929871) (lf 138003608305758) (lf 62129856929871) (lf 62129856929871)) (lf 116557561364504))) (node (node (node (lf 10000375941) (lf 1026926274868150283) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 131956428636256) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 82470352060438) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695883) (lf 954863182198259736) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 7114014772) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1130496975964553252) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 1071967769371410506) (lf 3227943) (lf 3227943))) (node (node (lf 819742003734659206) (lf 918820090991247388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 100062672404534) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 134703463465030) (lf 125909316706469) (lf 125909316706469)) (lf 3375457)) (node (node (lf 105563720745104) (lf 15033172020) (lf 105563720745104) (lf 105563720745104)) (node (lf 58829979607107) (lf 963886874530332756) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913489) (lf 101164197412872) (lf 62129856913489) (lf 62129856913489)) (lf 1138740))) (node (node (node (lf 9739988966106397196292) (lf 131950724382810) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 954857684640104492) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 855785095410728998) (lf 3219847) (lf 3219847))) (node (node (lf 1187981) (lf 1080976068271767576) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 116554273030196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 1130496976098770982) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 50031738740763) (lf 85767947239452) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 1080976068271767610) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1130522266477199422) (lf 127008828350631) (lf 127008828350631)) (lf 3441003)) (node (node (lf 12013887651) (lf 12885426234) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104516) (lf 8412724221582542372950) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 8191020978444014092300) (lf 811091) (lf 811091)) (lf 94567328546860)))) (node (node (node (node (lf 1204357) (lf 125351036878859) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 13690945612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 9150666050922397696102) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 828753600833699860) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017453136398098442) (lf 1080949679992307736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 8486421102795223040044) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631447) (lf 1130500273559961622) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326221) (lf 909831590682116158) (lf 3326221) (lf 3326221))) (node (node (lf 29139004497941) (lf 1117015860944044056) (lf 29139004497941) (lf 29139004497941)) (node (lf 532533) (lf 1080989262411497524) (lf 532533) (lf 532533)) (node (lf 123160269275294) (lf 1130511270018580522) (lf 123160269275294) (lf 123160269275294)) (lf 3244363)) (node (node (lf 10537312397) (lf 9150548916650155622428) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182341) (lf 1117018059967332410) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 1130525565817438282) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 125351036928011) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 125358687682646) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192781) (lf 134699301863432) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 7969732112650693017622) (lf 16577781975) (lf 16577781975))) (node (node (lf 253959) (lf 100059182432280) (lf 253959) (lf 253959)) (node (lf 864788446912544912) (lf 1026920777309929524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348761) (lf 134702523695130) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 999910180299456586) (lf 3326231) (lf 3326231))) (node (node (lf 30238650343447) (lf 774704901304713244) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 1116992771199549494) (lf 4228309023) (lf 4228309023)) (node (lf 15504023779) (lf 134701986218032) (lf 15504023779) (lf 15504023779)) (lf 3424599)) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (node (lf 13356277897) (lf 9150548936441364922432) (lf 13356277897) (lf 13356277897)) (node (lf 7449960551) (lf 5460866824533992112136) (lf 7449960551) (lf 7449960551)) (lf 819740897712504843))) (node (node (node (lf 13221666949) (lf 963886877550231636) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 131956697071716) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1130500272888872972) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 8781650060673777647638) (lf 2007277) (lf 2007277))) (node (node (lf 1433759) (lf 125351036928024) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 963875879145439284) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 138001058660388) (lf 16711885013) (lf 16711885013)) (lf 3162411)) (node (node (lf 7896026205551422750854) (lf 1008892084880834588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115624272048) (lf 1080963973644107830) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074083391570215076) (lf 16845832272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 123158188490896) (lf 16107044916) (lf 123158188490896) (lf 123158188490896)) (node (lf 99740291233317385788735498) (lf 116555346821204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662138960) (lf 5682263784414951669772) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1138746))) (node (node (node (lf 1188963496839159814) (lf 1080987063388209163) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7449485359) (lf 1026915279751774252) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1103478675661520916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 101166210482214) (lf 3318163) (lf 3318163))) (node (node (lf 1450129) (lf 1008922871206674456) (lf 1450129) (lf 1450129)) (node (lf 9076653868811560468630) (lf 116555346772020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 138001058676774) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 85232590957989897477251082) (lf 1080949679992553500) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 116555346772026) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1130534361105285182) (lf 135805189808295) (lf 135805189808295)) (lf 3309935)) (node (node (lf 55528894275619) (lf 737338) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886871749) (lf 9150593984532266614870) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 6272631652368769122316) (lf 2023669) (lf 2023669)) (lf 954857684640038923))))))
set_option maxRecDepth 524288 in
private def p40356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e43e74807900e1b4a7c8c1a902891f3e7d082d71f2e08541328d4f1f3e312c077806504be34bc13c8f910f9e0d340eb829b033e344c64a867d007e1b4c339868b00ee35b40b082e519693e8e0cc81889f431f3c1a44f9f9f2e016477f4f9d876a16027cdc2a71e3e08627ccc79f0da53e5e10a8f811f253e563d086c49f27196c1388275011e0a5c7c64f91842a196c06480cd019e0d3415b80f704e23e3e13a8f8d83d60922779c3ed1e4e10046cb8d8b1b6201ac20d83631f1236e4217851f0a4614942418ef29f171e7c3874f89883601ac0d680c70d421a9433986790e521c4c220850107493e1e0638f858d8a3e0e3d086a29f0306e4148835b0699085610a8d6c831302340c44215842a3de27bfc0cd057d3de60dc835906993dc607a80808cef06fc7b34215842a19da53fc10902ad085606780d50f9234bc10a82911a9e0934679825118ea0164056829b1a26037c16b82e5196a016410680331ece067c53f4f138d761df436c4a7f99a6041c0d48069192a3bfc6258161007e03bc4e1c14500ee26e635a88078f3e1a2a357c7a10d5d1f3e1ac8d6c8f971e9c3c447c9811e3dc2337c0911e2508e633f86da842b184c30489bb042a08e40e381bf1b72334c28684e5137236941a5cf27096508e64e189b10f9e3dc469782370472201c53f853b0f921f2c3e689bb06960cac7bc8349069a0b5c067829b0522344c6a782190dae19e4352866f018e03ac0778c7518963df602780808cdf2a941ea866f0b3a1ea47bdc7a30ee93de66b68353138626c43e78f711a5e08dc3e487cd06960d5c6a78f77955e36c27bac2e502ad3dce36d80c70cfe1aa27b8c29704890d2e1a58cd3035232d410acf6f1ad9083e107802104293dbe172867786b20d221a5c1a7017602dc0468189032e063c0cc8c9518ea011404c86990cee1bac0d380c1016e0d2c1a6835306b60a9c6a74f6d811a3db205fc0c1017e19f60f382188697069c06080bf01aa038c14d8291052e3dbc6898d4f1a5e36e40f385230a3e120c7b8834905ae086436c867d0d760d2c669818d020204440858cb5192a05240b185311b690d2e0d4834b19693dc60d380c1017602dc1a98f71054e334c37486730dbe074c11d817702da252a7b8c1d303113dbe0d881ad196a334c7b6c11103193d8e1538ab3818e1ba4558c79f0d412abe07982a70dd219cc35080c70832106c4084aab80ae02b2552c427084620466cb8f271b49201e408865b0c221824195880705360a444e38ee30bd2160c4e285911381201e40381b906a12a866798a9f83d2089a408c8070692196c30486011b7a19541ab8d4f0bd227142ee8db0900f196c30886011ec6201c62583c30ab1201e4038f630cb6184430486010ab6156432a806105ca32d410680331146058464a847502691e16038829b03d208a2342c6850f09203e32d86110c02014c02a855e900f3d8c32d86110c02156440888070bce203a403cdbd0c02196c30885590c12164440383bd0b01203e4078ab115520e441c48f6d1541201e4038aaf154a0e441c48f6d153d204630886010cb620442ac4aa3804600dc106481187220e245598aab10222a8c7b6c3e907a636927b1c34b1ec53da632e86130c023da27b5c0fb01013da61ca84789ecf02340c64f639ec636d432d86150c2618443048601196a0bec2ad85591b7a01847b384ad095e071c7938da51b62179c1c88359069a033c06a82910162353c63a85dd07e22a827b3c9b9090e12246dc8d97038e3d9621985229dc718947714f6385c635b21a5c2e51ad90d261a580df06913d86311838f09ee11e20f9c1f303ea18727afc61f09be194a7aec4690d0f1ce432686870f391a2634487a49eb7028c20a4f598c4a19b2379c7a30de51a2634487930c992a4631e861f0602195a53fca91063229fa7abc6250c993d560f780389ea71cd42344f518e661e8c3ac4f4f889e11a27a6c63b0c3e136c329478d8f1a17f239ac7990e693d2e39887478f4e1d1a37bc0ff057d1a0e30f865285bb1a0c37b82dc9e9313a42fe874b0f321e32248c4911e8f1cc439ec7a70e793d1615e82b501c93d0e01980350a913d0631b84bf1e7f050c2494f3d8c22180c7754f3b852a090a79cc4f70b560e6c2054f378c923cd6294875b8f2e1e643ad4f338c42156433184789e6311342334f2988663ca2797c4a5093a046a796c06d01fa0202795c10d025d0f8e1b883e29e53125c7834f27812210b41b883ea9e4b04240974f23825e00cc1084f2185523c7e369879f0dd13c7606880e103b1000600480050002106c24483a5028e3c6e38a8f198efa1aea78bc0d701ba00e20f7c1ed03de187278ac091188a3c4e21783ea9e2318ec28c4f0f80e6194c31c863b07753c3607d81b703ad3c2e2f385ef05263c2621b80e49e0f06ec28d4f0588321112781c0fb1e0306dc0ec4eff81f63bf603680809df7042409841df89e610520edc1df019a076a32cc4e10cb13be62d786649def187c32c4ef581fe0d741624ef3874a3bc62208eef8e1e12c63cf872887c7024421683e2895712c430684aa8a3b30f42728c448a33147407085189ddb18ac264864c9dd713ec3324ee98c96154c773c7950ec71e8c3b14ee58afa3b6a771c64b1dc319ac3c98edf8f4e1e920c3c119030d3b7622a845700713b6e0f88295045d3b66280845109cd) (ReplayFast.packedGroup 6 0x2ac403c5099819a03647e850978e2642561b383a4a12706dc0ab4f5d889e131c7ae5091851e2a7a561c3191585423e312864a8cef06e47c086771f4600cc00f8f93041922d645a8cfa8e931e8c3a4508d979a1b8a3adc52b0eb619323cbc7990f2d422e35480c6a113330c8338ca4a10f328c842d06719811cce3d18732a107281c840c31913b941ee1248d1c968f0d4c5a3907aa0ff176c5d34fe580d219f410c8fe5197541f61ab8cc0968f0cdc1988b46a0f70ccc59d50798baa1732336c62f0a1219b283bcbcb1ae541d66b984251afd41c60469070a0e706fc1a85071848e091401980df1ecd41be0f08246a0db010c03d506b836a3e8a834c58f1dd1419e0de8f6c833b02340ce5065811a00f401f8c65190e0676085819d03153d6607b8fb68f4b1e9c3d28f58a0c732ec2cc8cc88a3b1474614451182ee144466750618cb610dc8294fad84f209ec67b4c6380ce34a46908c6303623eb282fc367003540ae213842320550b960e182e506a1417607a9000a0b7042c33b505993620c644d7505786322502555c0cd01a62aaa82ac06d0cb6020406890538bde173a7bac06f03863dd2828c5cd0ba6175420b82aa9f3f0a7c13d806903ce3e7c20b85d30b9e158c2ea8f211fc1413600f8f6a9f4f0d6407d81d68b873e9c03486a70db2031c2e1821ea0731e7c36f5023a072408c62d46799a463c9c690467380d209fc06386a50cf21b5c35086730dd24132827c08f052e0914124824b03c23e7a826c67d1fc20b5c2dc834920970d4c1565049884a10a45e58d9aa08f079c2b5821ea08b031c821cfcb0cf941063c886d6a07f327463e8c2f207b05840a2503b81de03ac611503984ae094466b50338f221a3a7b7cc3d1e4e30ea03bc06900ed22d67b788b4a063166468248b583aa22d467b8297204122d60ea88b5193540ae6828f271a0522d604381d52056085413f81b91ef20d6406780db01c60d2416b9031206622d481a9037883e342245ac65b035206c465c8d0d0312065c28f853118f617ac6858163116940d603380c71f9a0532819c483205e148c6818d0d1e4e34142cc850d149540c607780eb185a3df462c502b8202041c815502f8906123c2918d0ca05b03cc063502b8cee32e2814c0e106a12f2e7938d9097932f242dc8bcaa04f1b8437582a8a04b063c0be5023849a315a5afcb5f0b722d6a03bc03f00ed408630a860903723de417d8350a03f34142b58d8ca03b1e8434c4ab395660aa280dc2d70cf9406665c8cc90ad63c9c663501781e6342280acd91201236a2809cc69201231c23e5c5530ec317f43e58760a0230164056500f810e01a40f38fe1047a1b54806c7a10dc13f2e7e586d6a01701a47f0500988663f4a803cd05187a3f840778f20a00b1a843cf8696a007016c05850018116013c0564fff8b6a2e827fecc0f174605cc4d54ffb8cba3fe6027805103493fde01e867f00f6086c34580190ce61c3c1d34fbf884a10a46c646818e32031c34086aa8cff1b4c36d86730cfe1a2c38b8fbe9feb19e47f9c6a5018d3fc67da827f1f7632ec6908d25185e10a42ed8c0f174605dc7f7c0c70d421a9433986790d161c4c7dfcfbf00f53fb63c887129fd7097c1224fe98db61d5438b4fe780d201ac6814c1b810e09fc7f3841f0bb6306c6078ba3046a0aa437486730d421b4c0638fe102ee32e27f3cd091b223f8421486db0cfe1c5c1d383ab06ce120c6cd842f0a453f960f082489fc73dbc6b34fe183ce086a7efc367091e0eb27eec56b074d3f6e01982489fb301a410c867d03c2345c7ebc29704913f3e16b8fcf06913f4e25285229f9f0d646994fc7884a10a47e2cd3d1e4e34ea7d5c59906ce13941ef400d810e0944075800c9f3b3c9c6c941d59f3a3e4c3e48fcf03aa346a66fc6b90289318e08081070cee32ea556ccc71e4e33220eacfd3042a3e747e78f93053606e41a6835105e207546314aa980ee00140a2480b81e6107c7e342ab9f8a031a0eacca304a20a14043807119be06a403380eb04a20d4c1428087101607540728417018e1a8433986e91f560aaa0eac65b01a207542f58d5f0a3e176c6b38aa90a062ab2405c091101616646ad4cdf86a633047b38189003e00cc0c7820d19be03ac0238fd581320a9c34c86eb8f421baa7e9cfcf1a653f4602880809f9f0a6c7bc4f9d83723e727e4cfc9018d2f363c886b897972f342df8bca916b22d42da88b69f9b1ae47e5c7910d493f263538fa79e3205127cec29b01ee3e9c0f4808b00e2039411486110c123e727e3c0c70bb63f1635482ab0ddf19fc3774fc39f82333c0d88c969f8306a40d68cb09f7f00241d3400d84fe0a9c7b186e9001a019c0358673193a32a436f8f27047a3ef62cc8caa9f7702140438cba9f6b03cc0778c409f4f0a6c0458fa700e208540dc834d06a20d4c17182f101ee03947d18fb51a36328c6998cc1050a06a4042841700ce3d8c0798d5e9f7332f40d48c9e9f6b34cc7da8cde9f6f022c0cf8aaa9f6b093468d4fb38f3e1ad27d8c07101013ebe0638ab195621a2a7d6c48f02993eae2ed8d5e9f530a6c03882e3044d1b263be86c89f4f07c41244fa58ac60eb27d0c35705c60d223e7c2d706a63e6a10ac2151f02353a10ac7cf042a196c151826f052e3de46b64f9f84f601a40638f630d4a0d4c33c83490dae3e5e16b82188f9f)) (q (ReplayFast.packedGroup 6 0x34c0328f2707ce0fac65483ed006a008c1b0836b0ad6329c02183a70e1e1c44389879f0f421e4438286750d4a0e0400d80c708be04140748c7718a2067c098434b81be034c0f081e704923272006c6150c1204ec1a58a1f001a0cac16d82ff178a2f240dd82db0d3a041c16d828701c2037c069806514220c545a9821d0432158c0f085d304923dde3338d2e96a7069c36d87550d7a0534284850d226a07345a94b2b808201ea34ecd671a8e0d7489a869d16552f261a58a1f001a0b6c09d86150c120cac17f8bc5050e01940778bc91eee06ec6dc8085050e3f94694831513c53f960d380e101be034c1248245006e092c1f58f63084a367a7bbc065050e0b6c0778bc9178a02140da81a701be034c50886671eee43dc12582449793038406f85d30b9e158c2ea914104392f1614381b501be034c89c8fe50db61d543548693036a069c0328ccb01e21074063800300f528468998b32801b06d48a28cc3069604ec30a860905fe037c0dd9143143e451c6a9800d178a35fc07080df0ba618443048a110b0d2f160da8cc3010a41ec09d81a701be0194144842b17924404808821b0db61d543548717018e453c0748d7318ca13948778bc52297166468e50118ad635c4508cf271ae613945084bc98512019407780c70d421a943cf87910dd21b5c156821b0baa16cc2b18bc8801b06d4661808520f6069c06680df01a601940e4835d220203bc13d914b1afe10ac7b1824b048a3474006824d18ca4044670514b84f6038406f85d30b9e158c2ea821b22833c7c1564a1f827606d406f91410376287c8108cc2943f037c09d914122860d2c07080d30cba1854304865b228a0bfc8a3914b04f60a048808d1d049243bc01b8c6507d635d42088d7307e2139450f514ba0f6041c032914d04361b6c3aa8717229e35cc272914aa29f03840698f2707d635c41b0848f084e0eb28a6c0e101be158c2e98d7f0ace35ea8a5c085034e1b2c8a4c32302f91e2e3d1878b0bf9451e83d8107010a069c032914704321b6c3aa86a90d7a05342478d711e4e35cc21180c701e235d28a3c0e101be034c32e865b04f60a0469a8d1d049243bc01b8c6507d635d42088d7307e2279a8a2c13b01be40828a1d0211af145061a5813b0c2a182419582db05fe44fa34ec085050e037c0698065062a05cc6948249048a43bc0f0824b18e20864074803d01321a7436d513f8662278a89ec1e7062a44ee125823aa27306ec667513389fe04ec30486130a06143459a8b3109ae12b21a5c13b036a038406f80d30c2a18243098cb9204206ec17f8d011a1a0d2c88584e51a0a3c9c1f58d03096600dc247824919ee0c541998b30a2170ccc885434b8376343481580df0276408468086150c120bfc0da8cb9010a069c07080d300ca44cc68985cf0baa0d2c67b8249048a00dc12583eb1a0a139489a82b919f603bc13e82aaa26b2d0c19b8b64869706ec68680df0276408468081b5197218243098315226a2d94272850d1a0a0d2c5b1513581be04ec8108d01050603848998d130b9e17540dd8d0d2056072489a8cfb226f0d7467f5135836a32e404281a7019a034c03280ef0556092c128824d18b2404466a51338376343406f813b2042199c680513180ca01fa897c315068144b681986eca2573ebc03f507b81be034c0f081e720f544a624185250a31449e2b185d2a24b34bc86a8cf2a247174c6a7512180ca01e288fc28304f234d288ec0e101be10842128d931b72446e2be85d2a23316646cf419d807a00fc62c819d18f5445e032804300f144562e9857d1b21444e1458d2ea2230384069806519ce3c9c1f58ce506c2123c1d24fa581c2037c06c80d31ae63c9c1f58d71006e0d842478fa5045d2a7e06f80d9153d2a8616b80df01b22a82887c5630451270e0328aa90eaa1b6c10c8015000e270a554c0650d261af4554510d88562a927e5cfcb0439442e1988b32a2131df437e510786a6092c15f5105a1de3142881c423084e32ac7938ca8a0ef108c20e842720ed440669a82db193d43fe1489072a1fb2f3436350fb968e2d9a7c1c01b018e3e0c33a4f8d8d5208ec373c7550dcd336e66d8d17011e3e3287cc2930ba543de87b8cd2a1ab07ac86a50f7862a34ba87ac3eb1a7943ae0d5808521d51c263c88708a1e707ac13850f18e021c62877c08b04b60912876c19f1e4943ae1a0817b0dfe1d5436550e9a00a031a873c05904be43960f5820ca1c71a8c0634f85862a031c7c2817aa1bb031c86e8440a1c30d7418550df818e111c86ec4b10d41436e14985e6a1b3345c18a8d34a1af023c85050d5811e09641234fa983d23ea25cec3191739434603280e921a1434e0b08c84a1a3026403c90cfa0661a6a866c3150475430e07f90c2a12301c484850cb837e4326148834ca18706d47b380270066419c04686150c123e0486182fea18f113c23350c5810e08ea593cb2706322e9a861c28f058a039411490c18b8e42fe32d85e6a17b059c0b28c76a177196c13a827321730a3412450b786320c7c5b350b580da01447b550b38e260e9a858c72f215f1c0434f469d8eaa1a72856c03d0082314c65b90ab81f2099415f497d863225f2854c08b01f2099480850a79f0232f2852c0531dfd428e036865d034a3fec7b850a183e20a54124509f9962199c65a509d851e089a84dc0c71563) (q (ReplayFast.packedGroup 6 0x319e0838c9c953f3eac54f90250746003486b86090c2606e40dd90771a3a35fc6338ca50966123c6b9859909ca2fc284fcd1d050a35fa7d5ca9f22a640940da800d21ae3eec0d380650276070c8a68d1d1afe0a1406386a30f421c746338fab1ae5319e0da800d21ae3eec8a981a700ca2a7c8128d7f1a3a0a1406380e101be03640699156953f454c81283a3036a003486b8fbb034e037c06c80652226031c35187a10d8a1b848be81b703762aac54f8c6702f645fc00a8105020e08ec63b824b22da3d6464c825518a1319e00690d7036a43dc18a915a95573eec5558181020e427a555d0f7062a456254fc18f036a003486b8fbb22a6069c03290252226031c8be81bb036e1a943c887130d461e8437086c5153e05cc8bf8aab18ce44ec89c916f049608ec88881e5193145be07080cd01a6197432d80ad0166008c02d83eb081544ee8549139a2ca199c63a4c67812606448b2866719292aae06c80df019a069c00681b521ae3eec54f9153204a444c03280c722fa06dc0dd917f220e1a943c887130d461e8437083a301c2034c32e865b22da44e48b8913b22e644441258aab18ce45bc2085111836a003486b8fbb047608fc0f28cf319de1664888513981b2037c0068a9f0746409486b916d019a196c04982732272073415f513981b2037c00683a3204a435c8b6865b012609cc0da800d21ae3eec8a981a700ca409488980c70d4e1df437e86a50f221c4c54f80cd01be03648b485630756143489c517fa2b234ba8bed153204a003407080df01b2034c8b09157a2ae0faa8bdc3ed07cd45e60b08078a2ef0fb4220517582c2051a89dcc9d18a2326455581e5227545ce07080cd01a60f9c0578c6b09ca31c28b8c00d21ae40948899153153e06d47dd81a7019a037c06c805f00ae316c8838c66a2df0dac1f5516d8c2218240f48581045145ae2b19169845a0afc16b83530681441e03280c70d4e1df437e86a50f221c4c35187a10dc20d8c1d38563045208b40f082d70476441c1a05167804208a28b2ccb1191e31c4083819102f5458e2478caaa2c3003486b81b522bf420c8318cd2a2bb16641ef515b837645663338d28a2270a0c88951578d4a1e443898361006e019488783a6a2ab0b5c1135153a04a4546214841b1b6140961d180e101a601d481284210836366c891c3eb06d60f22812d02501c2037c2e98563036a003486b80d300ca448c8a883ab074e123c1b0836707d606dc65551519f76069c38987150f221df435286bb018e0a0c65d81b7193a041c247833d0299448e03280d301c2069c00690d7036a3eec06f85d30ac6409489185cf0baa06ec6948da90506111c06385250d5643c489cc06507560e9c24183670a32454a891c72d0e5e1e4438087130d560e9c063836106ce0a0c87ac3eb1a45409654f800d036a40946618fa11981409654f80e101be173c2ea85d30ac606d400690d71f76069c069806520ee06e46ba81b7194a041c24783ab0e1e1c443cf87a10e521b14221844707da14941f38d531ae60d74272902503b541de0dd81b91af13f1e7d08d669a9740cc3964a9f953e352c0dc8d349a972a7c07080df0cb6352c7e390531a9d352e00690d7153e345c14181b5197a0c547dd81a701c2037c03280c70d461e8436286e11a9634ec7938d3d2236353c7f7c599048208fc00a832902f53e961418315002e00640c083d70481352e0da800d21ae3eec54f8d170506069c03280c70d4a1e4438980e101a6352c7d283a706c20d9c87a4fa581c2037c2b1856522452a7e07080df0cb6414c54f4aa580ca3fba550c68107552a7e0da800d21ae3eec0d3806503aa44cc54f81bb198635fc68e8d79036e2a9465280c7020e1a8c7d287a109ca1b141888180953f41dc00690d703aa44cc5508a9f154b10948a84a9f837600340ea90d7226641dc55081b51f76069c03280c70d421a9c3cf877d0dd21bf433391391a520c541a082d7153e45546774aa1836a003486b8fbb034e019469790f7037636e455280c70d421a9c3cf877d0dd21bf41a08aa122ab0934153507780ca06d400681d521ae44cc1aa9076a2a7038406980651b3e3c9c1f58d9306c20e9a8a8c42b085206ec7b951499e4e367a83bd0d71f76069c0dd8cc31af206dc83b8ca5018e041c35187a10d8a3e9427291489f4b069c83b80c70d4a1e443898d731f4a3c9c16b8d71229f123c81a4cdf8f22337a7dfcfbf1b2e10846d2514d9af207146525147849a34728a2c6a1018d450e003807aa283196c2f75133a23e09f468e400d836e0032882c0e101be174c30886090b0e36a479384191b3d440e7dd8cbb2023079c5e24aad8846109c5564fe58846366a7cecf9d05120a2c6804f9d9a260a1c6bf4f739f3a367a653c0c717931a843cf868b00f51a763338d1c869716645c6400d837600340da81a701be019464b8c9b196202141a591030d3a32745e48cb50512329c5e280ef01d2441464f4ca78ace32ca5e4c00d036a325c0dd8cb101c2037c64d9103069602140d380650ba6158c5a98bc5050e40846524bc59ee6086a34ec00d037632c48818c9b069606d464b8085034e038406f806505021a7465a85d30ac6086c36d87550d52031c5a9c0f119591a760068c9b050206ec6589103036a325c34e8cab143f1394508c59906222e3234ec34b036a325c04281a701c2) (ReplayFast.packedGroup 6 0x1a943cf87a10f221ca43708713074e158c2e685d52353110c1f683d307de0fc411f8d8718e2400e1259002a347019485082491a1a07ac1438a9f19dd42ce03284271fea42ca8cdc0ef01d2317a859c06521651b7e03d868b0f3e1b7c887c24f047505e607784270ad22a9204bc097053e09dc07180d509ca05e48888d731aea0f9c1f583ed06c244720bcc097053a0a4c13b80e301aa13940d6808500ca05e48878f2707ce0fac1f6836106d6466c2b185cb0baa468c6a08d911b0a03bc2138043194d468e0d6808500ca03c420e91a1818e1a843cf919f8e52110a8cdc1ad010a466c6a08d9101de109c552519b835a021403280f1083a44748088d02a21f01946cd8d3d1a0a03c420e81e71ef3031c5e286a10ac61e7c2e586e90baa093c1544097801a197432d910f0b9e025c04883e71ef20faa04bd10f0b9e025c2728d731f024502887c097233e13940d68085001a105c21a84311b1a35cc8cd8d9b06a245cc07882d7020e123c81a8279221d467e27281ad010a003432d919f0b9e4684048919d07d63474015834d1e8a17ba8d0c00d1ae6366c691834d01e2107404790a1048a341415c904f1a79467e04280d7082e10c46b98d9b1a4603c48508d05209e443e7c08d3c812f003432e865b012e024421883e707d6173c7bcc02b06d6467c072409782f20a0c88784e5035a0094042806522e6366c08380f1083a031c35086a30d4a1e7c3d087910e521b1437087130dae05ec04b85cf0ba617542b1918f1b1a446c68282db03ce087a04bcd9b083a03c406b80dd01a210d46c68fab012e08ea0bcc4e5035a02140bc8f79012210c401583eaa21f01bc012800d0cba196c7bc82832346443a8cfd19f0829443e27281ad010a01946cd80f1083a031c35086a50f3e1e4439487130dae443c2e785d30baa158c8c78d8d22363f84682518f883a03c403284470a020eaa887c08509ca366c07881ad00ca107406386a50f221c4c35187a10dc21b14350879f0e5201bc00680d701a210d46c68fab0476025c0bd8101002e43d61d2905f890605627d5c06503c200640f383a7221e341204bc18f0cba196c1258097015a02cc02d840a812f366c20e8c6b012e140c2204f7989ca06b40428179233a3eac33c41799b3610745e4402582ee05e40128f79053e417c6bc4f79a0be35e47bc8d669f1317541564025804a021487a809108620f9c1f583ed06c2463c13b829f1aea3e24888518f8cb643d4048843107ce19741f5836b082a00ac8d050f5804a13946b9829f1ef2356a012c4e5062a463c01480250056036c06e824921e9469e1728d66a08b36a40428419234e34a41409044a34f36a420c8085209e46967c08d46a0bf021418a8d29011e428414c919d049234346cf81e103d60a1c67780411b5201940788419178a031c2b186a30ba61e8421a867520be364a8d1c09108620f9c1f580e506d603dc20a51a1801a173c072919f81f217ba8cdcd73053e0b946ad518f89ca05dc0428315231e409404790a1053209240f0919b233b023c14c8249006e10c41f5519b80ca36346cd8d05086a03c420e82872333174c8cbc5631789463e18a81771f57109c2728085001a197432d8bc9012210c41f383eb07da00dc1b0836b082a3eac07b911d01ca0a646924bc980ca348c6cd808f21420a640788bc8a2c3161c2e9511d810a3e260788f889f5709dc13e80e5049203e468b4bc9849234140f5828716a7339c54fc0c700822f22006c1b5153e03c46658a9f01e2003407080df037206ec5a98bcb223a44548b08fab1af2367c6dc831506953eae8b0911d153e03c45a98bcb0372463c5c691970cce3eaa8cbc0df01c2003454f80f116a644546d8518f83722a7c0789161062a35d28b0c00d153e03c48add0d71a4944765a98a9f01e22f2c6cd84e5153e03c40dd8da898cf36e42478cb496a7184c0dd8609036e0e8c25981b9153e03c400690d716a634946338d751b520c542478b8298cf2a7c07081bb074603c407480d300ea36a463784e51b360f9c20083c8953f00340da80e101be2a7c6338cc71e4e446c8b04c67953e06d400690d71f76069c07080df00ca456c0db81b90376453488e80c70d461e8436286e10e3a465488d919702fa463c6335197a32a3c9c8cc9193232e462a8c9ccb5232635fa8cccc9d232f041c18e8180a32b32a46908d712327041c8c8c3150301463e0be817f020e0c54652518d883e2f2a8c5cca519563e948ae51899f42346a8c3c065001201e288cc667223146168bf8d1ca3071aac063515b953e06d400690d71f76069c07080df00ca06dc0dc81bb22224534812911d062a031c35187a10d8a1b848ad916d1e4e45c48b99183020e05ea8c1d17d2303199c6cf517d862a1664194823ea2e732c42728caaa2e336e42728810a2db365c3338d92a2b706d400690d71f76037c0708a9f037245340d380650376447406386a10f3e1ca406985cf223617546c98d9109ca110c8bd8d8ca2a732d42128caaa273435c690911b227145368a68283050a35c488d8d7ea29b435c68e8d212236444a89dc4191b6144e633c84251a5d427e889909ea23b038406f9139221a364c88e9148a273446c6c9841d1b2144466b88d791e4e13946b950258cf213946944a9f836a003486b8fbb034e01948129153153e334c65d917d050a031a7d5c5991ae5)))) (q (q (ReplayFast.packedGroup 6 0x10945a98d791de634a42cc85111f8f34347e381d48a2300942228db91de634a4042816b1fea351c3398511140d3fd6006829123520d32779c00d00ca023c85082970f9234341248351069a092c14481e105ae0d4c10c86d30f3e1ba415391a496a700942228db9084a021403281ab0516031c35187a10d8a1b845a990d71a52166418a917d048200540bd4b53804a11146dc8425010a06ac032828b018e1a8c3d086e11a1a2d4c6948599062a079c1204b53888a00946dc8425010a06ac032828b018e2d4c6a38ef30bb236da779c28b018e1a843cf86e906aa0ab25a9c08f0d461e8433a86a10f3e1a5c222808500ca0a348778245049231c412581e1007a0f468da809907a205c60b8801a888b00945a9844521663fd477980f1235e35d2779c445004a2d4c8598ff51afe0a1488681ad010a019406386a10d4a1e7c3c887290e2647240ea91111de635d28e4c025221a02140d6844516a642cc7fa8d7f050a019406386a50f221c4c350879f0e520a3c8e491cea37b024403291b30b6646f28d9c09100ca46ca8e7cd7523973e846af51bd888e110c28083ed074a0d841f451b382de0eac1b0850122ef45dc1f450b396a600948d991bd216603bc0788d7505223502859c02516a611148d991bd1afe024407183eb06c209dc793910d035a021403280c70d4a1e4438991cf0522472c859856b1169473e0128d7f00ca44447ee8d00a37b024407183eb06c209dc793910d035a021403291bd018e03c48e6c6671b6146f633386a50f221c4c88680651b2e14341d251b3a36646f48e1c0ef01e235d47c08d40a37b111401291b31afe0a145a98f27221a06b40428065018e1a84352879f0f221ca48e191bd239522d645a8cfea37b1b5c3898ef32379472e6bf8d711a0619cc69d51c3804a443404281ad088a46cc6bf828500ca031c35287910dae1c4c350879f0e522d4c79391c323933c9c0068ef3238f35c41a691c586ae35628e1d1bd1b2147060068ffd9a023ff41a651bf85ae0d428dec285001a01946848d7503ce15ac1a882d7043d46ce0128b53088a3fd60d680850cce3fd288ec36b01f210527facff501e236c27fac283221a019406386a10d4a1e7c3c887290e263c9c6cb910d1b623bce03280910a1a140c1d2844106c20fb41f44445804a3bcc22290d7235e3472222c0251de635fc88681ad010a3fd42228277052e0a348888d011a6a15ac0778aa4888b3fd40128ef31afe2d4c00691b7088a3e7413f8289069a33ec7fec35719fd11160488249006e0fa41f682450496182479386110b1644340d6808500ca196c06386a10f3e1a5c39491b5236643bc05585eb0a0644747fe84451a1215ac6c8511d8b6a16e47ff8173135135fe10a8d7e9feb3bcc5a98f27004a44340d6808500ca34bc67b8d1d051244748db8ff5237944760128d2f19ee0a248128b530122038c1f383eb07da0d8488e51bd8d7200341a882d718c632741728d1aa23b44746924ef39de6038c13b91bd051a46fc07780f11a8146fe0128b5301220fac1b5910d035a021403280c70d421e7c345866720db01948368d8aa37b00947bb4ef3804a46dc77991bba1ae3dda8dcc5e7058946de07780e901e234946a090ef18dd3bce012832b1f3a2d4c88681ad010a019406386a10f3e1a5c3338ef2a36b00f404e51b398b231a48d8c56b15493bce0488085001a34bc1228249049600dc0f583e919e60fb47798041013a31d28d5c48302b9361e1ae8d5a96a700942728da5221a06b40428d9b01e22d4c8d58d231b0e35cc14d82911a0a19cc69e51ab9b4a0a5c3338d7296a713946cd80f1004a369488681ad010a01945a98d23050a031c35287910dae46ac04b8d73235f3e040ea51ab850a003468286671ae60d4416b8f7896a7019404790a1049234140f5828916a53de6032867c9b0f139404bc6671b49009604b802501223c9c21883e707d6364c1f6836106d6361c0218da9010a0194078841b1ef209dc14f8d790356329a7bcc41b01e2173c2e985d50ac6110c777816e99df03bc2108aa4804b025c6cf808500ca36a40788419004a038c13b8293053a0a7c14c8d471a1a35e469481e703563de20bac5cb0baa093c5594025812e367c6d4841901e2003403281750b9e17540128d2919de03040d58fc11af20d441a68f8105ae0bc41a98d471a1a3c7e1568f1f0cf933be2e98563012e367c20c80f1010a01948228d7919de469c6c9911b1a1a0a0480851a7883201941b383a6a08b174c2b1841901e202140328283018e1a8c35287a10f221b1437087130dae3e940b78d9322363f84686416f80ca0e9a012c5cf0baa025c6d480f1004a021400680650cb6023c850824504923434125802903d6039415d8d4704ea09ec55980a102de24a20bac0971b3e36a406b80d1086a364c1b391ab1af205d46949045234e3f028d6c67d0da619fc7c4c79f0ac61ba47c485cca08b00341a680971b3e0d9c20c80f1004a02140328cef074e158c2e685d5208a09e46a391a986ae359a822c419018e1a84351879f0f421ca437091a899df367c20c80f1010a019438987910d4a031c13c91a482eb00341a882d71b5203c404280652142092468681e103d633bc020807b0d161e7c338801b02ea41128d5c097086a364c1b380d101ae10640788025010a01940d591a31a520a0c06386a10d46) (q (ReplayFast.packedGroup 6 0x459e06880e300e202140d58065018e1a9c3be86fd0d4a1e4438986a30f421b14350879f0e52459c8b5816ea2cf03440718085002e05ec0c782c10baa454478e5011847e0e8c1028283010a06ac03280c70d461e8437086c50ada34147f7d01f202115b618a8283035602147f7423f804a196c8b3856d047e369421b91df853a414a11fc205050602140d58065018e1a943c887130d461e8437086c5004a00347d291e1047d15b61028283010a06ac03280c70d4a1e4436b86a30f421b8418a802509fe477c68281e704823f8429e859d0ada1dd63ba87a30f5219a28b3c205050602140d58065018e1a843cf8729004a00348f4828f047e369421b85cf0a3e17546cd91518a4a111a11fc071040a0a0c04281ab00ca031c35287910e261a8c3d086e10d8a1a843cf8729062a00940068fa522a2469c67283a50ac60fb41e983f10906459c424823f0a46092c0688437016231d28f4c3a3004a184430491df1b4a10dc8f3c29322c1477e1028283010a06ac03280c70d4a1e4438986a30f421b8436286a10f3e1ca418a80251f4a4544006806519ca0e941e984830482148c0f384371a254546006806523be44a621b8db099cb01941d29129088108160d58025010a08141e78ce523ca46748a8918da31a20428f2c3cf0cf2476620d8d2499cb00342178523090602441f5836b06c200ac01b8f27065601948ec90a1233a09247ce828d018e1a84352879f0f221a2c389906d23c6339468151e380ca0e928ecc00d085e147c292809107d60d841f383ed079e19e48d5870f0f3e1ca42208d24840b4764102841f084a366a102d1d9051606ac0128085001a019406386a10d4a1e7c3c887290e261ae410290d71a46342c69090090866327429181070906125c0a381651a4d46ae006806523bd342e1b390d700ca34948d383a50906146429285b9088d08168ec828b035600948d78171235600940d5828b010a019406386a50f221ae41028b2b801a019468190090866326c29181070906125c0a381651a150816047828b00ca031c35287910d721a843cf86e90656003410280db01c6148c2418ce52012125c6a28b2b048e092c1aa82a696571a943c886d70d421e7c345806503c207ac10c82db165632626a2c0652202351464f81650295339604786a50f221b5c350879f0dd20a2c00680651a76339412582470066078410c82d705b6055c6544ce585160aa42ed8d90840b023c006865b048a0924125802903c207ac13a820508661b3607b80e4840b1a843cf86e90d9a0a2c69d8ce50082081418f82a6a357023c14580850356019406386a50f221b5c389800d07464774682901f043608740f0801905ae0b6c12483ad1956036c8d551dd810a019406386a50f221c4c006836707a247748f0c0e323bf148c24183a4a3bb023c350879f0d16019412481eb165633521e8c367011e019406386a50f221c4c006856b075a120c29180e3049207845e24171811e021403280c7004a003414690d516a60914124824b005207840b891db07a236328edc43318af03fc07243d18d461e8433a86a10f3e1a5c042806519ca31a402083d082e3021403280c70d461e8433a86a10f3e1a5c62b80412352341462c836702e146a603291a898af1a8c3d086750d421e7c34b808500ca339c62b8367007a05c60b88098a35f0a2c04281ab00ca031c35287910e2600346918cf723b634848048433235e32728edc56b234e34928ecc0251f8e369489d8d2f011e4284689832b1f3a06ac042800d00ca031c35086a50f3e1e4434587131fd6365c8048433196a46be291810705b6120c81a4feb86ce023c0068065074a01ec241803d0082148c63a8cf301c63faa892c6a50f221b5c697808f2142344c1958f9d001a0194892828d03c6092410c802900660b5c16d815719693f1e0d58085001a10dc28f8525235e435c14e911b0b9e34848e985d51f8e1c3c3cf8729088e34928d7c00d086e148c0d58ef3236e46bc8e99009092e425467b8d27193a475e0b291d585b6270a8e9d1c91b1a474620c8d90a393108420d8d9aa36f09f41438cfaa35f003477984370356021403280c70d4a1e4438986d71f8e45f46908fe30532449a8bec4370a46120c0d580852012425467b85111939425632d829920a53f8e0328d031a42023c14c824903c2086a7e3c00d086e148c2418065212a2f22779c4370a46120c0d580850c22182414985d30b0e01cc80480ff01ca023c6918cf71a4a327414384190a23041c222c2db2069009601284450a223c9c6c98ef322fa21046bc8fc71fc63f027e3cdb91f8e0a14214808500ca079c8d4c56b178921068be808503560c546dc82851e4e364c21488411a8e2a946d491a58cb6176c2f585bf174d21067938db91b2610a41428065018e1a843cf86a50f221c4c36b884100e21a8c3d086e10e520a3c6d491a502de158c11481e10b7e09028d2c28501220d8400c83e904820fb42da8442908336e41428d930852003403286110c1234342c581e70ad6087c42083ab05ae0b6c241815d19613bce01284451b7214447938d93085202440428d2921423434144856b23523bcc6bc81ab234946a62228d2901de46dc1468d46a34b3c9c5528d928a231114288917d81e236a2877cd0d1b7218443048d932167162c7fac56b17412d4e14690ee8a2300942228db91b3e) (ReplayFast.packedGroup 6 0x3429184830a3e14948e0828f23e235fc20d808506ce0e9438787130f3e1e4439486a5088e11041e985bd018e05dc42491f381fe47228f8c41b0b9e174c2ea8eef8ac63bba8e0c205238247be7c08d74a35710a41d1800d0a46120c03291ab06c20d9c8f5901f075547ae04883eaa35710a48d551c1840a0e8c0b88d9d1afe47042b58f811a0147060328171004a003429184830a3e149410283a31b3a35fc8f583e108521824308858b010a47048f6c4291ffe3bbe1d58eef088d0f8621483a30d421a943cf87910e521c4c22083a507560fb41b083e1203d47ae10283a302e236746bf84290c1218442c58025001a147c2928523090602140328367074a1c3c389879f0f221ca43528447183647060bb80c704ee0a248e04c1b8baa16e48f14171840a009430886090cb610cc21b8d7f02e235c436f8c1b1a7617ac0ea91c78bb6162c7d0ca650b7e29a260dc00d01c608140128433238e05c61028025086e35fc21986110c12196c0b88d75183617ac0ea8d090b1615ac6afca630b6a299260dc00d01c608140b88d75069a0d5c6af4171840a009421b8d7f085e196c0b88fa10bd6306c0ea8d731a6a16642ed8311174d306e01284370cb63e842f582051afe05c4142842f0866105c042816b00ca1844304858b183616647fe80c702ee478c2dc8ba6983700340328d3d203e306a7fec6a50f221c4c350879f0e5201941b391a7074a15ac2418cfb0a32176c8a84fa1840a00942178ffd23d635cc7d08d5aa3d747ac1028025086e35fc0b884330cb616648f68ba10b72179c5d351ed8c2218242c051eb862205c27fec205004a05c421780e3001a47ac7fe8d73069a0d5c6ad4ffd804a10dc30484330c22162c1028d7f01c600342cc8ba10ad63ff28f5c205004a10dc6bf8171050a10bc20b80e3010a00340328177018e1a943c887130dae47040f3856b234e087c8df8d7282e3009421b820502e247ac86b81d51a3947ae01284370cb605c42f582051afe10bc219841701c6035c0b586110c12162c7f88245049647740bb91e323d315ac8d28cfaa3c73ffc5d151dda312021403291dd1a7a176c559518984fe0a2467d4ff180ca01d468b8cf70ad63fc20b8c20502e2435c8c48d1c82e3081401284371afe10bc21980e301ae003430886090b1605c48f191e923d62d4c7c08d1ca3d708147c08c64a3d3197432d809307e210445b951e39a46407c6b982451ffe0d3415c8ba296e72dd42df8b7282e30814012841701c60214006817702e6478c11f817116a634741a683571a3505c61028025086e35fc217841718b605c462c51e3840a009421b8d7f085e105c6918d0502e30a240b8423f807a0d9c1f8809b0d361a643c887a10e261cac6724205804a003410280e701de03a40788d4121660c54637808b047e1b7c8e48bcb23c5479e16d85991675478e36f832b09fe18543048d911b3640548cc8d0900e60bfc16d8f05167616646d846df8866364211fc025040a03a40788c6f011603bc6a090b3062a039c006807507461b7c28f91c9047e0f9c2008531078d4726038828f01c91b7e012842f0dbd08fe1d18d9d1b3636c42cc823ea16731bc5a98d249b4f34bc5a98c749b3b184430491e68dbf081407880e901de00948948d9b1a8231bc5a98d25062a1664503456d8d8a1b842b6423f8746184430490b31a110816012800d040a0a0c18a823f079e10bc28f8d9d1b4e1b7c0ef8bcb231b196c20f91df10211b7e0488025085e0fac1b58f271b02003401580851a0646347828d3b03ce010c03286dea31b0f3c8c64da79b3a0094006823f085e147c102865b0852106c6d88d85053a077c8294d85812210bc1f5836b06c200d40158283010a00340328d091b0a079c021807b0d161e7c33886d3003619f408382d702ae32b20efc09107d60dac01583e70cb60a3c07280f903bd367611f8091004a10bc1f5800d0a3e0f9c1f683610a46120c1028283010a06ac03280c70d421e7c39486a50f221c4c8f1852508822f2a11fc20503560094006823f082e148c8e48da71b1a402424b8cab1b3a05948f4911b1b4a107c6cd511b853a446a8f4ccab050647546824da7804a081411f91c9062a10641ea800d082e148c27f800d1b22125c470919902ca369a8f0c65b20a53c1630886090526174c8ed8586847f081414181ab004a02140068065018e1a8c35287a10f221b1437086b9047e3c142b68d8d201210cc6558523020e120c24b814702ca3672782c23f040a0a0c04281ab00ca031c35287910d721a843cf8729004a00347d58523090636d48b58b2b1e0a14446c69009195545ae006851f0a4a0a748f090609b6b00347d58523090601946cb916b092e041c0a381651b69478614791150b9e17542234f05804a00347d5851f0a4a148c2418205050602140d58065018e1a943c886b90d461e8437086a10f3e1ca418a84ff1656079c12083d30a2245ac8cb85cb0baa3c148ccd0151959465e0329196a2d7365c8048cb48a2306ac0428510a2cf01948cc50118a4a11027d5c433086e365a11fc205050602140d58065018e1a943c887130d461e8418a8025001a08fc2918483074a1b843628085002e00640bd824f865208ea11fc205050602140d58065018e1a8c3d086c50dc208fc2b6901100e21a943c88713062a038c6cd8fab0476092c8b3824f1a79))) (q (ReplayFast.packedGroup 6 0x940428065005636048298db71af234046b881ad00e63c9c6b991a91f3a35fc06386a10d461e7c3d0868b0e3a1c6486f51a9801a0a4c2e785d323ee158c68e828123f5414e20e84191ee536de6c0802b23fe3e748b68085035601940638f270d461e8438e86c503560094042905323520c540bf818f1b6e45748c04db7801a36dc6b651a99e4e1a8c3d0871d004a02148928667235136de07f8db6a3ff06ac0128085001a01946ce82930b9e174c03985d50ac647dc8ff8d0d19ee0a0c18a80c70d420edc3cf8b830e52142422351ff835647f6042828723f7019406386a10f3e1a2c03d8007178947de0478245238b0aec07251c381fe07626c0c02b004a021403284171b0235e46b881ad1e4e10d46b98f9d1afe031c35187a10d8a1c7486f801703020c740be50dfa2ba0f6468e83f116a631926c0c417005600940428065035636047ce80c721be45b28d4cd9f1a520f645a983f118e144ae35187a10dc21b140d58085102244947d2912aa2ef343489ec6671a25437e79386a30f421c74829912b0cce06ac20b80e301ae009404290dea2571a8c3d0871d0d8a06ac20b80d101ae00940428811224a0f6418a83ed07de0fc40bf8d8b18ea063c02d80aea1bf468c6cf915d1a51414e350879f0d161c626dbc35d03ad36060d5841701c6035c0428431086a36346818287018e1a84351879f0f421a5c36286e10e3a2aac1ec80091f4a34845a9824518d2092c04e4aab850e034406b808507da0fbc1f88d8118d22d4c02d8d21227a02c238cc065001201ea015c025010a019430886090746106c38c8d9d1f3a162c0158d791a0235fc0d6856b018e303435086a50b6a1e7c3c887290e26111c2848d7a80570e8c38c8d9d1f3a106c012808502d6003403281ab018e1a8c35287a10f221b143898d7b090603fc6db809107d600ac01a80e5051a05645554db78d4a1e4438986a30f421c741d1841b004a02146db816f20a6407c2b583d9215f45741f88cf716a63162829c6a50f221c4c20d8db702de3f3e6898dbd8ad236f26dbc367012f025c6cf4d7b87460e941d5836106ce47ac80f8da48e33106c1d18025010a019430886090e3235e468081ad1af635fc7ce858b0ad6031c60686a10d4a16d43cf87910e521c4c2238509075535ee20d8025010a01942188d7306ce36dc8d385691af536de38887130f421e4438e86a507b2031c1f88281179331945a98d1c8e33106c1d18085001a01940d587191f3a10e406386a10f3e1ca46db84831f9e037406b8159179200d429291769f9f02140d58065018e1a8c3d086c501c6035c012816b1556319c8d18249091e07848d48c9a9b6f1a943c887130d461e8436286a10f3e1ca40d580d101ae106c0128085001a01941d28361002e0fa40be83ed031e1104659c52503b11c660d580e301ba035c20d8085001a019438c84831966031c14182871a1a33dc2478249193600cc0ac4cb38e32120c21880e30836003435086a30d4a1e7c3d087910e521b14389817102de158c2e685d5088e08142928bc981a2037430a860902ba07741ae82f68e3310c40d580e301ae106c042806507c2031c1418287179233dc1b38b53048a0e9462c824b0e320fc485791b487c3019435186a50f421e44362871302e20e92102c2050ad234342478c9a840b36dc2478cb282e306ac0128085002e0d9c0c083151791009610291c3004a05c41f09053053641840ea43e19f9e08148f741719f9e0f8401284ff02e2437c8958085001a34246a08d9123323c9c0d48d9b084a19cc8278d24a2573e0486fc1710b620f841028d7123ee3c9c83a41719f9e05c41028d7f23de47b4829c2051aea3f3e1f08171040a3f3c8298d7f083e437c0ea8d3504fe44aa86fcfcf051e3e04102817107c23f3c8298d7f083e45348955053801a196c14e911b0b9e35c41a691c50bdd3f3e1f08025001a05c428f85250a46120c102865b20a635fc20f91f71f0217ac8c491c720123f3c2ed90df02ee282286fc5db083e021403290dea3f31ca42234fcf810a05ac7dc8c9f020e3f3c81a51c78cb617ac3088609238e34ea8fbcf9d225535de6b89009092e32946bb8107035205948f8c0c71f9a051a829c171004a196c2de91f104ee414a8f8c025040a05c42de83e123da35c48958f27083235ca8f6c65b234b0a7c829512b87c2009400681710a46081404280651ae2402424b8ca51aee06a40b2912a8b7b00342918d9d05260edc2e943e182e208142de83e1234a477c0ea8d74a3bf196c8ef51a587c216f40b88205004a021403291a51afe10a48d591890e261e4435280c702ee18241d186110b16196c68485eb0ad6478a8b0c3a322c146961f083a302e208148b0829f1ae94586308860922c10f862de8025001a05c428f85250a46120c102808500ca106c1f090d723d235fc0ea8d1d1a6a0a142ed84470e5a1cbc3c887010e261aac1d580c702ee46928f4c29d23e10f8620d85bd004a00340b8851f0a4a148c2418205010a01948e78d7f231247a40bb80c71ffa0f828f4c609074618442c591e923d9473e20d806523e209dc14f82991a3a34040f391c1074a0d841b391eb1ae5470638787170f3e1d5439486db088e086c2ea85630b9516f610291c10b7a473a8fac2f106a116f68e0800d004a05c428f81df040a16f47c08d728b7b08140328171004a) (q (ReplayFast.packedGroup 6 0x31946b9816d047d1c667c087189423148c28f884189ae12ba38cc16f00560a3c0388025010a00340328841229a031c35086a50f3e1e4439486b91422342c7e58d7f1af235c479391db0e3235ca7e5c28f21ae01c4012800d0696148c28f8db503be349c18a8b8d107a16648ed8d8c9a4f120c0328d21094a125c64e8d27020e05940a3434b9b2634a46dc8f27062a0d2c6cf4d0ba23645ac6c94a118056210486b80251a1640dc5084d0b82de00ac14790d700e20094006911b1ae2348418a883d18ad21060b7802b21ae0094042800d00ca3f947e5909f018e1a8c3d0871d108234746bf8d791b16147c0ef8d7290831a943c887130d461e8438e86c50056435c0128085001a019442085230a3e120c0ef83a51a16005c8c84841804a02146dc8d291082362c6cf4fcb874600ac14790d7208a3f2c6bc5045801a0194291851f090614948f44fcb804a01d46949045062a3f2c6cf4fe582de00ac14790d700e2009404280651fca427c06386a30f421c7481b8d1d1afe362c6b9809122ad40de0b7802b051e435c038802502d6003407f80e5107a199c87b4fe582de00ac1478071004a003432e865b1fca03fc072808b012231942088d7310b70fc442d4fe580560a3c0b785d30ac601c40128085001a019407f80e5012220f40b88339018d3f2e41e912282df3e040b74d59886a35626c5c36722b936061d2801706ce05346554d7b970e2d5e2848b8282df05bc5ab81ab178610cc6b84b5782de00ac86b8b57004a35ec508cd1d1ae235fc7938a111ae535ee01590d716ae427c0428065018e05bc012865b2256199c68d8315171a16d42f38b8e9a3734a42198d2082df2d5c0158025010a0034032816f035606a45e18d7f194a10bc6b9836721be1c7c3c887131a3505be01590d716ae427c012808500ca031c6bd86a30f421c740b78d791afe10bc6b9836721bd05be01590d716ae427c0428065018e1a9c3be86fd0d4a1e4438986a30f421b843628d7b01a20a3c03880251b020c540c08017002a05bc11d8563049645a26c0d0d71a5210bc685c6a50f221c4c350879f0e52435c8928d0b1a4535ee5ab802b004a02140068065018e1a943c887131af635fc6c08d1b9a36354a6c0c4ff0746182430984b3194a123c5f885bf075535ee0428065018e1a8c3d086c5074613fc21c80d101ae00ac1478071004a35ec18a910702fe06043338d8b031e0404082836b192a0fa402f838f026135ee8dd802a9a370a3c03882e7213a08b4019856302be120c1d54b578056435c012808500ca10dc21a8bc316ae35c4690824f862a0a0c06386a30f421b14370817f030200541274bc3835606b46bc4b57810a01945e180c716ae346c1418d529a3700ac86b8b571a352f0e5ab8431086e00ac14786a102e21e7c2b187290b9a17542238d670862354c1f0c50907c12d5e21a8431086e0344015828f21ae01c4012808500ca18243098bc3018e0d7416285c7045a0b9c2598b571b020a0c6bd8ca49b0332746bdc48f14752f0e015828f001a1a840b8879f0ac61ca42e685d5088e14941ae81dc96af35e41418d2882e31a943c887130d461e8436291a702de05c46b9402b9f0200aa439cfcb018d1b7e140867c805700ac36f8d748e33023c8a588728dbf00ac012800d0c2a182436f84170e3236045e18d911e4e402417f91531b6240dc16d85c116ad2f0e2148db08e331c648868db9085210948a4916c8e33105c6ce8f271fca36a236fc1ab00560094042800d00ca1c6436f8d811f3a031c35287910e261ae45e191ab16561c6401586df03560214032800d004a36047ce80c70d4a1e4438986b9178646ac291848309fe14448cc4bc3801a148c24180651af636d236fc0250c22182406b80e3086610dc21791290dbe34246cd858b0ad630345c58599066216d48d78bc3181e42be15c82448e3306ac042802b0e3236b40068d9d0526173c03991f71a12349414381e722cd1c6601587191b5b47346d44d77849e05fa38cc1ab005602140328431086a366c6848d9106ce0a1c06386a50f221c4c1d385bd8ad236b2015c02b0e32105c20d841f083216f440847198e3234040158025010a003403290af0a46147c2de84830a4a3e746bf8d770c2218241d18db70ad6162c3878c0d0f3e16d48fc50af804a02142198437085e35c46bf8d730ad60d9c8d390df0e222aae3d0871c8e3300ac012800d0e32105c20d841f083236044084719835600ac0128085001a01945558523090636047ce80c70d461a943d087910d8a1b8438e87130d7236dc38c8db5165601cc79390090a22462c8d780ff1de7023c14680e48e3300342918483004a360404281ab00ca031c35287910e2636dc35187a10e3a1a843cf87290d16147c2928d9708820fb438c8d8d18d302441f34719804a021438c83f122ba31a45a98d209b6f01946bd4d819b3a0a4c0398f2723b63bcc672c31510792aae0d5802b004a02140328433086e10bc7ce80c70d421a8c352879f0f421e44394871d0e262aac6818d051a260d9c8578ce4955702140d58065018e1a8c3d0871d0dc21a843cf868b0c1210dc30884330b1610bc06e80251b023634555871907b1360604281ab00ca031c35287910e261a8c3d086c5004a00346c0831503022e2c0808017020e15ac1d2905f1969360604281ab00ca031c8d891248057) (ReplayFast.packedGroup 6 0x340c6b88287018e1a84352879f0f221ba436b8d330ac617342ea8ab3055a092c885824505ae19f46904d339a0601947f08fe29a1700ac042865b1a6a34ec0d58435212a446c68b8cfb236e079c8cb816d8bde172a03fc02b004a1844304865b074601fc2f5816d03aa08542c58d8116ae33ec2b588778b6a30320b6c02b0cb601fc2f5816d004a00340328d0b21ae1a3c43b81ab178635fc291851f0bb6360424185251ddd21de03f8d0b21ae427c012802b0cb617ac347816d010a019406386a10d461e7c3d087290e3a34cc6bf8d1d0bb6362c43b844322f635ca699c07f1a16435c84f808500ca031c35187a10d8a1a843cf87290d160094015865b0bd61a3c0b6800d1a663de618a8c629a6734bc2ed84470cce149428f8d289a1700ac32d807f0bd605b41d18025010a019430886091f3a162c68580c7035635fc6c08d349a170e8c30486110b163e7432d85eb001a1a84352879f0f221a2c38986d71b6e120c2918d0b1b02319c0378d329b03176c5ab4d33890600340328d1318ce01ec003821905ae0572685cd35046f353c0b8c6671a8d01fe0b6802b0cb64694015816d23be003403f81ab1786148c28f84830a4a473a03fc16d00560214006806502e2447c06386a10d461a943cf87a10f221a2c36287130dae318c18a8d0123f619f403d807f0ac60b5c00485d3074a036c241814302ba32920b8c02b046e05c48db827b1a0105c611b816d010a019406383df233a0a64893817087bf021403280c70d4a1e4436b86a30f421b14350879f0dd21a2c0128cf71a3a47ec03d8563000a001c2e581810432175419682ac846f00ac69a8d17233a0a64685416d8056009432d816d21ae08dc0ea85eb0d1e0f7c0d58bc31afe347421785db19b735cc2cc8c1087bf0094015816d21ae08dc0ea909f010a019406386a10d461a943cf87a10f221a2c362871307be0c44631c025010a01940c0800500f51a3e86c8d4f171a0f862da8b8e87bf196c2f58d1d1a2e34bc2ed8c110cce16fc69491a7085e348a11bc16d01c6003421b8237178647d47e04237886210dc0b690d701c60e8c0158025001a0194304861307c20d341a8835305ae0b8c17884b30d1e0f7c13c88b517e208dc5c143df8056021403280c70d4a1e4438986b91b0222d46b383df22c522d66a3848f193d1a3e1d18d291a4632741b38c63091e1afc87883a487c310c4071802b010a019432d868f223e0f82347c43102da435c071802b010a019432d8d1d1a2e09f41f0416d874600ac01286110c12196c0b685eb0b162a7c34781ab1afe2d5c2ed88b51a692d5e60885bf181d22d60328cfb1f1215ac33f468f805605b454f80e3010a003403280c70d1e1a943c886d716ae0d4410a82d7208e22d25abc02b02da2a7c3478231010a019406383a30c1218442c5865b0bd6336c5ab8d0d1a02344c21783151ffa407c8f14cdb846200ac54f8b57227a34025abc08500ca031c35187a10d8a1a843cf868b004a05ac8fd807b0ad600146bf90f703012a7e7ce918904291a3e32d802b01c6035c0b5816d153e091412481eb04ea092c01b83a3010a019406386a10d4a1e7c3c8868b0e521c4c3478b57087247747f58da496af0fa41f684010886176c8364a9f87461824308858b0cb617ac7f88d2e8d1f33ec8d88d4e82db038c015800d00ca10dc0b680c1035a2f0c6868d47069a0d441a982d705ca46b469442e581c6035c124824503c2092c7cd416d886e038c0158085001a01940b6835105ae0b946868d4704f6031c8218fb685cb00ac347823105ca3eb41408cfa85cb1a3c00680e302da0d4416b834d06a610c4015808500ca031c35287910e261b5c17283df1ef234121efc08500ca031c35287910e261a8c3d0871d0d421e7c394802506ce469c1ef83a50ac6120c2e690510baa08d45ab844685cb038c0328d3d06ce0e94699848f05ca327a347c0e3001a05b41a683530862035c015808500ca2a7c1248245006607ac1258fb719b609ec6828cd5008201ec345868f0f3e1e4438786ed234e0abc7e5c56320f1336e07180dd005600340328d3d19b60d9c020807b0d161e7c38783a50906123c0ac8c9e9f6f038c06b800d069a0d4c54f82450496019406386a50f221b5c7b18f89801a038c1a882d701ae3f6467d4a9f80ca345c67b827b018e47ec7c486a082db10dc07180d7004a02140b68d79234634a40efc31513fd05b621880e301ae00ac042806503be05b412481eb1a16340469a8ce104f62a7a685c02b010a019432d91b707c3031c0b885630bde17320efc43101a2038c06b802b010a019488f80c70d4205c43cf85630e5217342ea844708860f841f68d731a6a0fc41f78ab318ca400c6b7416d81a2038c015808500ca345c68e8cf704fa031c8fd86a10ac61e7c2e6868b0dd2175403d82a9007a00fc1258c5b1f6e31f2015c00d005601c486b828f02da105c0b78d0b227244548868fcb1afe10940ef4fcba21a0094006834b062a364441e91da9a1705bc20b8421084e077e6d48d9b03be147a0b7c4170836107c20c90531022147c88d81df1b1905b60b6816f035647ba38cc4351b2105be0b6802b239605ba127c4371b5105be0b6802b21ae009403280851aea093c692416d80560a3c0388025010a00340b78719035606a47c080ff178632940728523094a022c048883d1ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0128d411aea077c859402b80561a3a03fc0651e3d00ae015807f02e20f7c1ee8417018600940428d4123be34247cf89ff046a292a1eec3dd1a810f7e1ef868e9073094454643df87be05c420b807f0056009400686150c1235d48ef83151a1220e46c88f271b36108c8cc901505b60bfc5994839805605c420b91df00fe10842138d9b1b0a36a238cd10b22690f7e1ef868f82e201fc8248db087bf05c4015817f1a3a476433c83cf08463f1c694417f882e42520b8c02b004a05c40bf83df042a075454f868f00ca01d4308860913fe292c2df82350b3216d452490070d533c9c2c5468f82fe05c403f83dc85cb019417243dd9a4a0a5c1ee43df82fe05c403f802b001a0a7c1a883df04f21a3c16b80851a120bc48ef8cad0e32093c08381a9229d1a3e0b883df04f200340bf829f06a20b5c1a6835300fe0214032867d0db61b4c3aa879f0d521ba406382ad035a175412785ce87bf05fc14f817100fe0f76006835105ae0d341a980651a4a023c85087c90492342412581e104f63e6a0bfc07f1aea0f740bf807f0056009418a83de87c3120c29143df971a196c2f583e11b610f761ee90d700fe34920bfc07f07be0214032817100560f7486b9133018e1a8c3d086e10d8a456c6ba807f005600940428315107a06040bf8015020a063c11d824b04a209346468c6f19d6477c02e80d101590f7603f83df02e2021403283dd1f3a031c35086a30d4a1e7c3d087910dd21b1436b868f165635d4012807f1f3a0c545c68bcb1072303e8188d12907301fc1ef8085004a0c540c0810110720034032867d1fc20b5c631815723252cae03f8d750d1e01fc1ef808500ca0f747ce80c70d4a1e4435c8c0f1a262cac6a24c0f80fe0f7c042806507ba3e740b8802b004a303a631c5bf0b72342c5c64c0f8cb634942f58db110ee158c2dc8b5690ef023c06386a10f3e1ba44398bc505ae0784885824704960a9a347c07f07ba00ac012868e8f17091c1258ab28d1f182430883a30b16196c68485eb1b6215ac43b8c0e87bf06ac6ba43dd87ba01fc01281df1ae90f760b8807f1a1234946ba8287011e0a641248245035607841258d3282e301fc0158d4080ff00ac012800d0c2a182403f84170836107c20c9053102246348f683dd1e4e40246b98d0502e23f1a1eec41f0836106440880251ae236348ce81df23c905c617f8cab016b0c5416d8b3280ff00ac012865b07ba17ac05a821500fe176c526407f80fe00ac1ee80b503aa08548e38a9f010a05ac006806519f605c406381ad1f7240246a34171801a019435287910dae05c468b808f052e09241a881e11f2d05c67938d3d004a166452540b58056196c1ee85eb00fe0094042800d00ca05c463180b521ae427c66d81ab018e1a943c886b907be176c3338b8f06960c54693852287bf0f7405a90d7213e0214032802500fe00ac32d85eb02e2336c0d580c70d461e8436286a10f3e1a2c0b5878a816b318c0b8802b0cb60f742f5807f004a003434780b5035606a41ef8bc2816b0f747ce81710056196c2f5807f004a021403280b51afe340466d85db1b02023c2b18ab3178a092c83740b587ba3e740428065018e1a843cf86e902e200ac32d85eb004a02d42ed8b8f1a170cc415640b59a16023c1ee8f9d010a019406386a10f3e1a2c03f81711022344c03d808500ca031c35187a10e3a1b14012803b00120014003803d07b205f46998c7507da063c12580b49a170f747ce808500ca031c35287910d721a8c3d0871d0dc21b14012807f0056196c2f581710d1e3c9c631800d1a16148c5958db5235e129424185112315318e0b8802b0cb60f742f5807f004a356486b909f19b606ac6314cdb9afe35c468e85db1e4e336a631c08500ca031c35187a10d8a1a843cf868b21ae00ac32d83dd0bd601fc012816b1b1610cc6314d8b9b2e34842ed8315171d35660b8802b0cb60f742f5807f004a1a3c2198bc3004a01fc1ee802b0cb617ac0b8868f1e4e3e7407180d7010a01946ac8d7f1ae6176c6088ab30b32092c1228d1c9ab3009403f83dd0056196c2f5868f0866038c06b8d0b049209140f0824b1a6645da6a2c6671a1934ce0428065018e1a943c886d7004a3d8c10c82d72215342e0428065018e1a8c3d086c50d421e7c34583dd00fe00940b58c638696199c3c5d0f718c51a3e30886091b2e162c6c041718056196c1ee85eb00fe009404280651a6a34ec6a7868f03560a2c04790a1018e33ec35287910d721e2c0b8800d0a46129424184971a891e2e015843302e10f7603f802b001a0f7414f83510f16477c1718d588f1700ac3c591ed001a0a7c1a882d7010a019421b84351a06364c13d81ad209e031c8218d208f1734ec21a91ec87bb01fc0158025010a019468583dd21ae477c8998437086a2f0c6b88d21018e0c5435187a10d8a1b840c08015221d0f7603f8d0b001a34cc1ee81ab03522f0c6b883df9fa632921eec07f1a1634cc0158025010a01941ef8d711a023c9c84a827b1ae6347406381e70d46465c3d085d30b961b1438e80d5019e1754559824b04a209346328ce100b202c405683ed031e0f7411a817e87bf00ac32d85ef07bd1db63c5876c87bf0214032807f1a1609f406386a30f421b14350879f0d163de403f8d0b1a66173c14c83de9a670094042806501ae038c21b84351786) (ReplayFast.packedGroup 6 0x420c0068a4920ce0634019810b0492444c0b782290ac611142178db51e0b03c420b80e301ae0194015868f1deb32ac6458eef810e00fc0b0909a888b185430480791492419c0b780dd01ae00340c680330746038c84e82f90492444c01a80f1082e009403283dd08720fa41f69185010e031c350879f0e52110c2ea8ef482df038c06b800d031a00cc124810b0202419c841816f085e11146dac1af196a32ac607c5991939111688980f1082e420c03284451ab2021c06386a50f221ae460780650ad632d464a8d8b85b640f2222c0f1082e038c06b806500563694682868f19561114645416fa0ce18241d186110b16038c06b800d031a00cc12491130216040401a8189031e03c420b80252106019430983dd087212cc1f483ed0b8605bc8c28087018e1a843cf86970e52110c22085251af608d404f8d8b0b6636467d18c749b1714245f745c3804a0f7488980651b7234a46868cb1191e111604381e705b605842e1416fa22603c4841806502de356404380c70d421a943cf87910e521c4c22091bd0a0232d42228d129ab334bc2b58cf682df444c07880651eee021c0b74a49804a420c6698a4921ae3562524c02519a60a2c0788417210632e42b58a491ab3418c699c42f04092926012806516a63fdc629424f99a608163338cce82df031c35086a50f3e1e443948713236501e6012800d0526349c0b78cc3011a06340138c57004a4224661808d001a06340858c8702c241940328417086210dc21a8d731af235c41b3807882df0a4c012800d040a3564102816f0526009400683391492093c6ce8d3300e6476c8294d33852608142e785d30ac605bc6938025001a019430a86091b3a01cc8ed91f71e8a0f7438c82ff20ce32e4143910294930e8c1278d9c8673197432d808d01160244629841110b63322127c00d23e508160b78d27004a0034304861301ae105c2188437086a0f7469982051996093c6cd9067031a022465684b30202123c5c18339149134ce012843707ba10d420b80dd01ae349c149800d00ca2a7c66380870506419c0c680c71952040408586a519121e440b086b9028a34cc16d8d02840b009421b83dd086a10c420b80d702de349c149800d0c12184c102868f1992367c043828320ce063465584b30202123c5c18a49866e40d2102c20521ae009421b83dd082e037406b8d27052600340328a4920ce06340198101021608a42b191a700561c54141877d1a52327463e86bb19b7123c8ba4a498112081486b8025086e0f7420b80d101ae349c149806519760a0c0ef802b018e0fb41f783f10ac61a846628c530b9a1e7c02d80b10d160ae4856807a840b009421b83dd0862105c06b8d27052600341028d050d1e33246cf8287010e2922102c025086e0f7420b80d70526003466d9067031a00cc1248205050636161438cf6840b0d9c0448d2700ca00ac06386a50f221c4c10283a499b7009421b83dd082e349c65c8287005616f62b48cd082df349c1498025001a05bc661808d031a009c62b80252112330c046800d031a042c643816120ca420c0328417086210dc21a8d731af2336c6b8416f9a4e0a4c012800d0b7a05bc6accccb07bf02340c6802718ad05be69385bd004a00341ef816f2236331c04691f282df0a4c69385bd0ba6158c0b782830462009484180650cba196c6ce8f271ab202340458cb91992104420c83d3106e0cec8814d599a4e16f46ce8f2700e60f7c14985cf0ba6158c0b78283010e009400680651e0a0f7482980c70d421e7c3948d5923f634126acc5d51a4e420c1e9844287bf0a4c69385bd0b9e17542e9856302de0a0c043802500ca0e8c20d8d9d208a0f7406383df0d421a943cf87910e521c4c8c78443199e367c1f6808d07cd349e012800d01d203c46378fa3199516f6012843707ba10d4218841701ba035c0b78283010e0a4c0068065018e1a943c886b90b7a34cc6938ccb049e419c0c68cad0202042c6a2c48f22ea3232699c025001a01946639067031a32a40198101021632240b0814505ae4272693c025001a01941ef8cc91b3e419c0c68cab0202042c2479175191516f60b780870506009421b83dd082e019406386a30f4219d421a843101ae0a4c6938b2b1a1216f46cd4d27810e0094841800d00ca331c6818d8d031a079c1eb81010216006c01f8c889657009421b83dd0862105c06b800d07be33246cf8d051493419c0c68cab02020b6c8a7416f852600940068b2b1492435c6928cbb02de02348f98d0b804a32ec8338c9d011a00340c6810b18fa058401f908300ca10c421b84350d1e34a454f8cdb87ae01e6247807918c70e945e5cf8b0d151a06012800d19863474046868094932cac1498025001a29246ce85d30b9e01cc1d1856323ee19e46928cbb19ee022420c808d050e476c1ee91fa94932cac149802501ae10c421b843514922a7c34783dd050e16f2595c0e901e242ca2dec089082e0a4c0128065018e1a943c8871307be332c12785bd20ce3f7c6564a9f804a003466386811a412926012800d19721a0467b468f804a00346648d230d033f6c0c643dfa1060f4c0ef43dd835e06cc6589067199d077e04480650056031c2b186a10b9a1e7c2ea919e805701940448681234d009601580ef01e235047c0802482e334046bf86110c12162c6b8856b1819009601580f101d2)) (q (ReplayFast.packedGroup 6 0x3740bc8175011a419c006867d031a042c8f08299020246dc0328aa90a46120c0b68cf7193631ec682808702c2051c35a86bb0f3e1df434586a7088a031a0b6c0dd00f2196c647816c999b26cc658c3311361323e06e800d1552148c241807902f205d404690670cfa063408591e1053204048db80650ac633347f0808703ce1b6c8cb87550d261af42228cab05b60532222c41908892aa603c80dd02f205d40469067001a19f40c6810b23c20a648db8065155233dc0ce8c9b18f6343404381612056426a554c07901ba05e40ba808d20ce003433e818d0216478414c91b7199a323c5548f04991f45042e54c89995235ec6444aa983ce021c0328563232e3f8421186db1962323c3aa82db02c22aa2666cc7d1af632720bad1b7004a003465e8cc9198e32e407781750a46129424b8c97199a06bc8eb4175804a425465d81e7011232f4077806507ba333c556919702e905e606e807923be03741d1817920ce323403c867d011a00340c6810b236e458414c82351e3f3414782ccab191635ee16d816113853236012800d0c12184c50883dc8cfb00347d1919a846b0d9c2108089236e0234006818d021604048338065018e1a8435186a50f3e1e843c8868b0cea1ae436b81df046a0f7e64d8c7b205e45d211ac08d001a0634085810120ce01940f3801b007e31dc16d867c83bf0234006818d0216419c63e8c9d046a33da0bcc0dd00f2009466491df06ce108403c8025197a09f40778cb922c20a6465d81e702f2003428f85250a46120c0128065074a47046654179804a32e4044827d07ba333c0bc8cd081bb01e4012800d00ca035c06e80e3082e10dc21a8d2707ba0f7c833818d00660404085824919de077c6c68ca9191202240b080c70d421a943cf87910d161ae403b814522aa340a0efc07901c6035c00683df031a00cc1248cef0216419c012843707ba03740ef82290ac63232677d11f2266345a646cf051a4a366c6a0808719dd2cae693806518fa32742e1c03f22f1077e07180d7001a01e41ef818d00660924085810120ce009421b83dd1a4e105c03291b71e3e021c06386a10f3e1a2c22281df1a0a32ac11a8c8a888b349c6848cad191a08d60b0807683bf0d9c20b8079236e009421b83dd1a4e019407180d7001a0f7c0c680330492419c080810b1e3e021c06386a50f221c4c30a860905fe184c21a84b30312420c7828b2b03be0e942b1910b0e320fc445a9051046a3e8c0e98d7b18e10f7e012843707ba349c21a841701a2038c06b800d00ca32f46648ccb198e09f404481df0056031c1f683ef07e2158c3508cc518a617343cf805b01621754394824b088e4144292824f86a6077203cc025210600340328079049e330c8448d7f011a063483280350216321c0b083df010e0a142cc8d7307d6105c2178d271af206c484d43df849e1a041468d1c849f01e4006865d0cb6111412790d7051e0f7c54f809107ce0fac88e91c8849f1114012800d049e170c0488f2707d6331c01a818c8b87093c03c8f9d088a420c00680650b860234833818d07be0404085828d1f12148c2418f971f3616646828cab1916079c16d816102921aec3be86d9043e159c6d14f9ba0ce348c64e81af19bd3e5e0328cb51a5e344c0d782db1eee1aec3be86d90cf93e26146802507ba19e466f8f738cce3dca66fc08d001a0634085810120ce420c0328089084a166467b8c7d193a058416d81450d761df435380c701d221067d18c5a8cf300941ee808d001a0634085810120ce01946978db91eee021c88686bb0efa1a9c66f80c68b8700940068cc719a62a7c039808f051a476c102424f80f23e742228025001a019412785230906170c1e7809107d600dc01a83611ece334c65c901908520eb438b87550db642e401280651fc232ea2e1c445001a093c29184830a3e0e8c03c8f9d0c12184c2e190671081170e1d18fbf004a01946698cb919922a7c2b5836721aa0eb465b871703c61d5436d821a849f01e42228025001a170c04883eb006a3d9c12745c380f20e8c7ce8445210600347df85c30cf20f7c146917f010e44646dbc08d001a06340809067004a0f7465a8c671a260b6c81a8cdf81d236422e1c07907463efc01283dd1f3a1114841800d00ca03c466f808d20ce06341ef810102160a348bf85c3010e031c35287910e261ae46db8f77091e3ef266fc0f107463efc0128cd3197233242b5802a953f00948af4679804a332a222c4450cf2292607180d7004a420c0069129085e332c6cd818d0b3200cc1248d248cf301e46d68445882e038c06e80d700f20094006806501e2111454f83dd1f12435c8898a4920ce06340198101021608a47cb83cf1e4e19e46548c89010e0584063909d0d4a0b5c66f4f97876a10e27c4c025088a2a7c1ee80791f3a3e2254fc0e301ba035c841800d1f56476c2178a9f0b3236327c4c0f1082e038c06b800d00ca2924833818d0066040408582491ef20f3c79386791a0632a4644808705b605847e44f79882e420c0328f1f010e031c35287910d723ddc2cc8d051956362c6454f7780ca32d464a8d8b1a253c7e20b80e301ae019403a868f19ee327404482db018e3f3481f4a4981e2105c07180d7004a420c0328cc719a63c9c8318cc921aa2d4c1228089196e314c12580c700820fc4802809c888b038c06e80d700f2) (q (ReplayFast.packedGroup 6 0x9484342359f0201da0efc0770176003414d835105c6009466040bb80ee185430480bb03be419c33e90cb21fe0d5c17d41df81de01dc01290a6817701dc05d827703be419c81041df80ee003413b834d004a32e413d907d197902ee05d80772106077c2e0821483bf02ec20b807700f247b205dc0bb00ee067414b81df010e022469141dfa10601e403b80bb033a0a5c14f816d042a019406386a10f3e1a2c0ef85990ce634120ced067204201da05dc079004a32f46648cb90176106466540bb804a33240448077001a0194063904f0d4a2a7c65d8791053e1b5c80d835080f301dc012800d0c2a1824148834d06a20d5c84282fa80ef0094006806500f202ec6618d3521120234833818d0cfa00cc01a8101021601dc6b98f2707d60fa46b880e3082e10c421783ed0d02092484f8d7f1af2021c0d8825f018d01de01280bb2112330c046800d031a042c64381610202009c01980790cfa420c04480771a02435c68e8cef0b3235fc14e819d02de06c46bc8205886e477a0b7c06502de031a0cec4170842446c6b8416f80ca1a943c886b922aa051203bc089004a02ec8448cc3011a00340c6810b190e05840c4818f00f219f483280770d1a1e8434c8d751f4631941f8809a817701e4012800d00ca02ec0488f2702de01c486b8cef02ea067405b80c307ba10bc29191eb07ce3234241836107da419c65e8cc719a60e94665870f096208fa0cecf2701220f3c012800d033a2044663818d006a0fac2178f72833b02440068065040a06740c6867d006a040408583eb07d2105c21783ed046e08d412f80c7010e020c420425f80ca1a84352879f0f221ca435c823f195a35146d4423f8bb6110a11ac0651a5e32d47778c94833b00940068065197a325c7dd8cd301de10a406386a50f221c4c0ce91eb06c20e94241848f0a46333a102c025001a01948338cbd1f76334c0778429018e1a943c88713033a47ac01a836121e906760128d3319a505d621891de82df02ec7938025001a01940b780b701860f74217852323d63234241836106d6419c6628cc70086318c03d416f80f246dc05d8f2701220f3c012800d02de3f146638d0301de419c0c6810b191105be03c80bb236e0374048800d02ea063401a83eb02de10bc6d64175a36e03741e7802500ca334c65e8cb9203210a407791fb0cfe004410d40dd9e4e00940068065086246748f5803506d63d9c6628cbd198e32e465d804301de01ec345879f0da616f47f040bba10602ec0ba90d7153e419c6da80bb02ea435c54f808d001a063408580790cfa419c88980dd00ca06746558c8b1a4600fc0b08087040a031c20b918d1b3508160328ab0833b02ec0ba90d7153e0234006818d021601e433e906722260194044819d046a031a0ced08321ae05e403286a10f3e1a2c0ce85990b8631f20cec6a10f3e1a2c03285c3192905d606e80bb00f20094006865d0cb63e740ba808d20ce0634085819d035e0f7464f8cb5195232ac21985231f46125c2f58cad0822314465785db07e242f447b419d80f202ec06e8f9d02ea0234006818d021619f48338f1f01763e7403c80dd02ea419c30a860905fe08140ce8235884a44ea0ced07101120234006818d0216040433e906700ca031c35086a50f3e1e4434586b91eee08d411f819d193645e463d423f8112019406386a50f221b5c350879f0dd21a5c125908305523d8c2d9910b178a08741e9800703c60b6c04e8c9904be314211ac065193e32046c58cfa840b0234006818d021604048338cdf1f2d05d6012800d19a62a7c65e8cc9198e32e4044842502ea06bc1ee9009192d05d6077808f004a420c03280c70d421a943cf87910d161ba436b8175192e0b6c43982190b6607843c5417581de023c01281750066091c12582a90bb6332a0bac00d00e601940ab82d72286086206ec0bb00f2420c06e90d7153e419c33e8db5153e0234006818d0216419c88983a31f7e01940ba82051dea348a102c00d20ce0e8c30486131422444c0328089018e1a843cf868b2106419c046800d031a042c0c4818f14922cac11f85991b2105d654f808d001a0634085810120ce0e8c7df908300ca05d404480c70d4a1e4435c8179040a16646339175192908160328c7d19b634a20bccc0f196905d60328d231956322c6cf808702c2123c8f8416d9a7a345c2cc8d4e81bb0e8c05d8079004a3e7406e906702da0f74646816f149105b603c80bb1f3a0374046800d031a042c08080330c12419c33e83a30c2605b450880bb1f3a01e406e808d20ce19f4006818d00660404085816d07463efc0328235018e1a943c886b907be02ec03c8f9d01ba419c11a808d001a0634080867d07463efc0ba817920e2092c10242358c2618241d184b30c22162c0448da51956367c80f848f10d508161d186090c22162c0328db71ec62acc2b58fff065a21ca0bccd3d2202327c45a8089206905d606e808d20ce19f4006818d00660404085816d07463efc032823522fe19e40438fee82db038c1248f7881bb0e8c30486110b163efc012865b19a62a7c6648cb90ad603742f5833b23c503760448025197a03bc1e88204817701e406e91df02f2037403c8025001a05d40469067031206340c7810b23c20a640b680bb035e0f746468c9f18ee32742918497007e3e8c6578c51217a0944868416d80f2) (ReplayFast.packedGroup 6 0x2ccc59d83d509ca05e42cc83d7020e344c6dc8fab03ce148c2418511029a1aec35c877d0f2219ec37286c7003608ec0bd803b012a092c0c780ad18e908de05a807922be182400686110b16097c61c8d731a0235c46bf806d01fa15ac2cc823702e1097e30480790c22162c05a915f0c2a005417f831504be34146558da5203e0b6c59c425f816a01e48af86150c12005417f831504be1824308858b05ca0cee6898599168e33fc19cc35d16cd0b9616d8ca9196a05e47fa425f8c1218442c58b3b167216646898dbd1b2d02fe0068c2d184e479c62540b580f2457c30a8609002a0bfc03b8d1d1a4633dc64e8d2f05b6109405a91590866148c2418511001a30bc32e865b1a4a03b462d80bf03bf0efc20540bf809e022c07e80af033e428a05ac6110c1234842c58d59061e2ce203cc6150c12005417f800d0cba196c14980792106330c6648c29197232ec64b8ccb00da03f416d80b5086a039404580bf067102d665c8c9705b6182430980bd198e12cc667848f061a2cc203cc293002a01e40ef8073074610d42e980b5076e148a05ac2930c2a182417f865d0cb602d407e80e50116104412f8d73222235d442d8c6484bf0c54413883d109220dc8b983d305b634120efc6150c120bfc30980bd096602d40ef8d731ae235e4652848f09ca28ea0efc6130c1202f4259831504be45cc0ef8d051b1a367c16d848f1661097e38c8b3317060d7446e81431945077e30986090966197432d917309ca34346c982db16762cc41e98489165a36cc1e1840a816b185430482ff001a30b46138c390a3a02d203cc2930c2a182417f800d0cba196c6178d1d1a4633dc64e806d01fa0b6c03c843501ca022c418882d017f10441e9882880f332743048613017a34842598d29091e13945a7401580f200548af80bf00de077c0bac1751e19077e03786150c12077a11bcba102e626a411acffb010108ce18a82330b32199c87742338c1218442c58d971b72139418a86671f9e2e2a05fc00d0c2218246168c39187a312c18a8599171a1474804858b1fea30ea00ac07900de003414980ff002a36742e980e5201208cc05f8c2884670edc06e40bf801a14746728c38802b03fc037800d0c2a18243098437086a005461480dd095202fc0efc35d05ee07568268156802b10d421b80ff001a182430981d5002a311406e84a9017e0d746b341d581fe00343048613187a03742548d87017f135c0ee4015882e01e403780771f76139400a87a10e221b543a880bf01ba120c28985251e0605d67fd8f6a81bb01bc8268158817f139421a8fe7082e01bc0068c2d1876079c1b380bf0a26120c0ae82d7043e15a462440bf8a120e9200ac4e5086a10dc20b806f0e3a005405f8d751ae20d9c1ec83f10176319205fc437017d005637086c509ca003400a8c38817f1b8436284e5002b0c5400a8d7680f301bc03b8fbb001a30bc6918cf700d201e4697842501ba02fc0ba8d2281bb00346178d231a5e109467b806900de01dc06e80bf818e02fc692419d8bae2d720bacd2f084a33dc03486a50f221c4c8c290090a46348424183671ab20eb206ecd2f084a33dc03486a50f221c4c34e8d1b06ce35641d34079801a30bc07e806f052601e46ce85d301ca00b41db815880f3348c692841919ee01a40068c2f00ee3eec21b843500f2031c05fc0ed18b602ee0278f7080f3348c6908367197634a42728419001a30bc7dd86a30f421c741ec83ef07e2347c62d80551ee101de03b82830502340203bcd851a3900966ad84e51acd005600a81e7030234142728d0c801b01dc7c0800d004a037403b400d80ee009400690d700f208d47d18f930176416433b90228177009403b823503aa003403c808d053601c40c4834d06a2073c072843705e202ec64f81b11a8d01e603b8025001a0a6c1a882f121ae02ec7e18a9f1f020812012c077001a02fc048802520ce063401a83eb01c64082012c0bf012201e405d80b7018201dc012800d197232f40ba8cbb052e0d341a8824906a60b5c01b82e507d505d603c8025197a32e405f8f27198e0f3c05d80c3016e030403b806502ea085480c867f1fc105d605d80b7018201dc006829f08620d341a885cf06a60b5c2ea807e817f01dc00680bf011a06340198fd7017e0234006818d003e00cc03c8077210605d40b68fa31f264164106902282eb01dc833829f204102fe03c80bb016e030403b8025001a019465c8cbd017e023c3e482970492092c1a6835103c21f3a05fc025199202ec05b80c100ee003454f8cbb053e0d341a8835305ae01fc05f85d50db6173c2e68755086a158c38b8ccb234e331a05ec4371b3902ee03b80bb1a4e02f411a80dd82ea075205ec0bb0122003405e818d006a0fac071819c817b02ec03c8f2700ee009403286110c1232e46638cbd04f6037410a858b085215ac88187f3209d02ee69380770176003414d835105e20d3486b807103be031411b808d0312416c0c7823503aa3e8c0e780e504be02f413c8c7d1a16058445640bd817a420c6408d1718be00fc0b0823321a1097e64f8279193908de03b8025197609e485341df80ee02ec006829b069a01c403281df011a06240c6905b0202073c0728417046e031c04380890d1d08de03b800d05360d4417182d700ca1a943c886b9046e434c0a2423780ee003414d835105c6)))) (q (q (ReplayFast.packedGroup 6 0x42940ce833b8042013c85d8246833b003477e8c32816b00a405a8233067502d600a83e7001a02d40ce8c2e87cf00340ce8c3287bf344c0348f6287af01a404780e3225209141258aae87a3023c32d8f8f048905fe18a80850dc215b411d825118e901de8db86150c1205b467d8d1721b2353c4228b670cce0ccc2b68b471a8e1e8417f86d52012411c69d40298052005403b829907a100a632d801500ee023c14c8245049207ac13a80f7005200848db81ab010a05fc0728437086a3f9c1eb8f710532023c122824b001a30b428e8fb510ee3f2c55943d7801a3dc461943d181c2478203bc07701c2037c2e78015228101de00a91b7035602140068077187a3414691806903ce0c54119834b9a4634f40068c3d0cba196c1388c6b04a203ac11d86e10f421a8c0638d9b0822106c5438d8d07ea0efc6c140b5862a00548db81ab010a196c138834b016a09440758a8d0ff22a5427283d51a1a031c0f38f8c8697003428e883918450b9635380c680ef005403b82e519ee0c541198cfb19ee342432e865b04e2104462c83f104a22a1a172c01500ee067411982e48673106481642e5886e148c241851f0a4a13fc03491b70cba196c138841105ca0c5419c8d4118de094454a8a8d07a62a1a19cc0690356021420c833918be03cc06385110d4a31443c8909720250ce620c80690356021407683f121b90b9621b8523090646dc0d580851a2e316c69280eb0832031c8be86a51a421e4484b419d8466067212fc10502f508ce027806d1ee1067632e865b04e210440ce8315016a08cc6a08da904a2139454640b58cb609c462f8c7109ca02d4546423387e22a1c5b7825109ca351a0cec65b04e2345c62d8d291a4a13941f88a9d016b42948114077a36e06ac042800d185a31046178c3300d203cc20c831503ce031c35187a10d8a1b8411d824b04a209346118c2b011601647ac80f7184a02b4082818f02f5005600a80d301be069c03b8cc3199232e40448069050e02d48af8cd321aa2d4c1228425196e314c1258047033a01e40768cca833b0fc466540b599720a1c0348cc90112069c07080df01a6174c6658563083202d45a9824918a607840ce40b59992332c20c80df01c2174c2b18cb9001a30a40d3823301da02d46294233850e01a4881419d81da2f1203bc01500ee06dc30a860905fe354c1ae830282e3014c79640b5809e3cb203bc01501be034c30a86110c1201dc05a8d051b4a05c417f8cab05b608cc2c18da30ace097c0ce8d9a846736943088609062a2cec2df8583167105c603b80b51b4a08cc00a40b5802a06ec05a40bf8b3243ea05ac6150c1205c417f8077016a0e8c05f823116a60e8c30886090b060f4205fd17f062a0b9459d8b330b3245c203bc015034e038406f80d30c2a18242e985cf0ac601dc68281b705fe32ac16d825f017e06ec6cf425f9a46091415c81dfa27e279205fc2db020e0a1c034831503ce2ccc10f850d017e1b6a03bc01501c2037c2e780d30c2a18240b882ff00ee2d4c12282b90e3206ec27280df01c2174c2b18085034e0ce4638825f220a34346d48067050e03b44394077802a06ec30a860902e20bfc05a83a3002a003432e865b00ee0d2c38c851d204a097c18a81df01b10d2e07080df0b9e072415c916e80ef197432d833908220d2c18a80d904be0b6c03b434b9a4a33dc62d902507e20b6c5a54171836e005206ccb3b16660f4c59640b5810a00540708fe71b3a3efc05a8d731a0235fc6b8907b06ce15ac0db8ca5020e03642cc8d1d179243546708047003619d43d087111fbe41da06cc0e11b3a05c427281bb1af102d6304801501c23674308858b01be034c30a80d91a0a369480f80b501c236746d28233838a460206cc015037600540708d9d019a037c06c80d304660cec8c280bd049102d617f8cab05b62ce45ad8315066216d46918b45215e2d7203bd1370e31005600a800d069630a200ac015001a0d2c61c4015810a01dc00a808f051a09141258b5321aa06ac1a580b487a3196c2f3865d08220ce41eb83d104be0b6c5ab8d090bae34421e8c3d10b7e2d7a1ebcd1305b636c46d3917107e22d2a05ac00d016a30f21a5c015011e0a341a58248816b00346258425185a01a405a43d196aa2d6c1e98b4c869703f40bc433b801a312c11bc667188901de00a808f051a0924006823701a201dc0bc8c2880ef005411b843501a2023c1468249001a01dc0bc8c38846f023c1468249005247dc2e74077810a01dc00a808f051a09141258b5321aa3f9c8e982371b3a0344047828d02f2092219cc65b0cba10448b98cad18a20fc45b78337169508de00680b5187905e601480bd8042020205ac00d185a31046158c23050e011c1f880ed00f343a404e40158c22182400a807722be06ac0d48bc31ae6340468e8d7f194a40242cc858b1ae205c42b58177174101de03c8cc3035e0f7403b8c9680f306ac0d48bc3194a01de80480bc802b3eec006801500f2457c05a823700e601dc61c8d5301fa0d7404ac23503ad01de30a860905fe01dc18a80951a0a32ac6d2806903ce041c16d8b3b0cce16fc6cf821f0866148c36d8483017f1d5435e814c812b185430482ff00ee0e8c18a80bf01fa025419d831505b605e46518b4706710b9612f834b0e32199c1ae8d6c84bf13948b982db1a19025618a8825104e) (q (ReplayFast.packedGroup 6 0x42940408ce104de01440278ffb00aa09346438c65017635ba04ac00d187200a607d90d700e2196c0144025817a025400a80710c2a18240ce817f040a05d417c8025017e35b2012c29d0c2a182417c871920c20092102c0fb0c0218240408ffb03b60c2c270865282ff067407d80bd062a005486b809519de06ac038865b06a60d7c852808104de0084028804f1ff6081411d82d7225e1be43d0817f1a7a322c6359023032225020bfc56d1a9e33cc0f2817e847701c430086110c120c1c11586530782160211ac071036e0b9c0ab4205833a005403880fb012a0d7c040804f00a2008486b90a506a602f418a8cef03563eec14e80770452089c3ed856305ae0b9c830912f0df61bfc37e87910eaa1df438986cb0dca45941028ce703ca0d2a102c1ab1f4a108c27283a72329067605e8315012a005486b819d13fe0034102851c833b00346198c3d0cb6312c2f58246817b005486b809500e2003461780fb1a46345c32e865b214a02041378051009e3fec02a8c7d18b6408c68f80bb882606441f98944812b005486b80710cb603fc04a80bd0053031c01480ba817f02fc6ad40bb81fe0a3c03886150c120b0415f80bb06ba067205ec0ff051e196c0b691b8812b03fc00a8071001a025411a8c3c812b005407f8071017a025411acf7d01fe0a3c86b865b046a0d748528273057d08d607f828f21ae01c430a86090cb6031c13982c101760676010801d213a08a417c90c102ef06dc07240c780e2014c7b54095862a01dc04a800d1876031c1b38077001a30ec0358315050603fc14790d71f7605b415f90ab049630ac0f290cd0dc61e4438983a70ac6174c21b851d13fd05b6006835d186d031e0068c4101fe197432d8c2308220fc441b8b6f0a3a06ec21b91c8817b005486b800d0cba196c6178d25017a0144029804f1ff6203c02a8c7d19ae104462d8d1f07e20644696854f130902f600690d7185e02ee07f8fb0816b07a41084097876e12ba04ac42123a101de21a911a80533df41394015802a00a4664809500ee457c006833b185101de65e8ccb001a30a407d8cb900d201b40448cc3236e025c03b8339035e325c11a8f0c80ef332c07984190376003461486a10f3e1ca403b80b4812f06ec21b851f0a46120c2928cbd199603cc20c800d185203ec034808919860d4c0e990a5196e078c05d81af192e402404b8cc6817700346148f63088a092c8008c52812b00a46648089002a330c65c91b7012a32f40068c290cb6429419d8cb7197609bc1268ccc812b330c1ee8cbd00d2333c556800d185201b41a990a5196e111405d8c5280ef17746684029802a196c04280291ae6340469a80951afe41d403b81bb1aea17ac07985db017a35fc68086110c1206a465290090b1635c46c0856b02ee478a05ec00d18724294670827b00d22acc126833b1a3902566808d35001a30e403b81bb1aea02548528ce0812b10dc29184830a3e1494079841904f601a404281e3012a06a465290091ae2025e1b391c1074902560f180f3083209ec0348339178a1a842b1879f0b96174c37485d50532451c15440779af213940068c39214a0cec69a8ce10cb63474137824d137500a60428015001a06ac8db8029012e06ec03b8c3d1a0a34f46d28d9b00d2107c07985db018e1a843cf86e90e52025405ac0fb22a2077204ad04b1a7901de00a8029012e06ec05a80bd00ee0674212865b0bd646dc0d58085001a05b404a8c2d202e342407d85db03ba1494223872f0e021aac19c83311095025604281ab002a46dc01480970cb617ac05a81bb017a109403b819d02da02540348425001a18543048fb51882031c2ed86a50f221c4c11d82ff184e0b6c1988b3c8477003403484250376402461d83671fb905b619d83d081b30cc406c4077802a00a404b81bb016a05b403b40bf862a02fa0b6c65b0bd606ec05e8247012b03ec0368094817b46dc0d580851a9e344c6d88069083203cc06386a30f421b1437080bd001a0cec62540bd801a312c07d81ab010a34bc87b81e70476092c1288c7520023d640c7825f192902d68db81ab010a0d4c05a842502da06741e8806d0176429407d806d011e196c05e43d1801a30b47da8c4100d2031c2ed86a10f3e1ba4156416d810a06ac8db80b50cb617ac0b68247214a09bc1e88cf719aa342418a824d0bb62a5a1e8c247214a01b421283530356021405d80692046202c637844519d5091e0068c2f18820c542cc907e82db0a8432d85eb037600343088609186605b486c806d01f621245d380e5183608de219858a816b0d4c0dd800d1896353c6898db101f6429420c80f319e60f9c1ef8c75049609348008d2f03a60f5c28f40978052025c11b8029002a003412380b50cce311419dc0fb00da023c852833b0101091e8db81ab010a003430a86091896344c6dc806d01f601a488684e50e32429416b82ff19e606dc78681e303ba063c10c85250db61d54365875302fa144c080905e846f00a400a91b7035602140068353046e30f46828d3d1b3e01b48528069221a339c22280bb18d508de00a8029016a0fac1238233046d091e047865b07a2036c0678237214a02f613a80bd048d111612b80eb1ec508de006823687d706741a991b7035602140068c4b1b7201b4852910d07ce02ec63a43e799e603ac12b83de833b023c0068c3301f6) (ReplayFast.packedGroup 6 0x1dda1fcc43f07f12e0e3a587970c992d9e29d85a296bf113c2764b5d852e41ca5adc0690e2e3fb411c8ff30022086a366c08b0d992d5e00f820c8edb1db42b84b5580b602ba5a9d01d0e212d3e07880e901de381a5a6c36716970e9c5a3cbcb00f5061e21981b5093a061c0e8851a8e4b019c24787251e3605325a2c62104212d060218b3981de01ea598c04f015d2cae0888246956306f40888184955f16bc2094aad81a2033c2e74aa9821606d40cb8184953f03b402483f501391dc612681e50ee12a760db835b03b92a5e2998664951b121c0a64a7f808201ea524c035021a043c06c85738ae615e430e4a118a9218724f2c0ff1eb2067c02b8269015e04e44a2c4f70c4619924a0c08b034923de27c866491bb43c41d248b5810e0a0c7c24877900e086a383c7070e96139a439d08d048121ae403821890b70c94093484b88660362424c06f03860392422c03d07ea4484420d0cf013520f634a88398d86111a418c05d1e4920b60e281569053007c77e417780de05da413c2670cc920961428ff290230c540d5817a901f16a413947cf838e1f3a405c4d308a63d823fcc36307491fce00c83a68fb709ec2b385d90b891f3e14f8f088f471ac480e87a28f4f0fd404d47a3824e0c9404c401b828e3c6400d47a18dfa460c34590f100f600241d2479f8c3e19923cccf2104351e46247814c8f1f1194094478d86d203623c5c4830ac603623c4c26b0cc91e1e27b8664842707bc10946a1900e1a823c0d03300f51dfe0298efc8efb0b5c181477986c60e9a3b9c43501c91dc613c902704791dbe14f834e8ed70e442d58f3d0ab11d9e0d1866486df0dbc1b6861c8ecb0164135840901611d7e0288efc8ebb1be4294475581d6011c12b87448ea7056417ec64305ed0bd617a860f05f91d4610e874f9fd20e9a0b7c07102dd06360d9818c8e8b020c7ea474380d22f1239fc06910e51ce6079823e80571084015407f84f601fa33fc06b0cfd1cbe04390cc8e4f03c4220472588463f7a391c08321a11c7630f8f0e8e3701747914719810646d2389c281201d196630f865880f7019403d407d80ca01f20bdc08502f508660348218813b020c04e423d810e08f20bec08502f906060428180875301ac1d443a780d60e9a04cc08301310f6e04483da874b01ac1d243ad80d60eb21d5c06b0755087e034821e843701a410d421d80d208720a6c0670299051e03381468293019c0a4414b80ce052a0a2c06702890f6604483d88137020c04d409f8106027a387c43f07ed090604382408e1b01bc7e847078f321e32381c7990e7d1c063cc87648dff1e8c39146cf8f221b3a358c7910d611bf63cf91448ce31e7c33846fb8f3e1c6a37ac7030de91b0638186c08df31d7c3ae46eb8ebe1d3a374c75f0e711b963af87268dc31e1c3bc46df8f0e1dba36dc7870e491b5e3c387668cf71e9c33d46d38f4e1daa368c7010f011b2e38087728d8b1c043a246c38e021cba35dc7010e191ae63aa877e8d6b1d543b846ab8eaa1b42353c77d0e8519d63d086748d4b1e8438345fd8f1e17f233dc7890bf9006e33d801a8ceb19d400d46718ce2006a351c31503560a0c1a046a180d21b7a34ec10700ce3e4234cc07121391a3e0dc8fa68d0318e47af467d811e3cea33cc5311e5119de02e8f2a8163022c058455b8c42156a339c0711dc9089e038822687cb02441f243e981220fa2117c071045d08ae038822a845301c4114422d80e208b2124c08f0491090e0478242848b023c122447b8c4611ea0abc06f02ad0576037815c82bf01bc0af40af811602ba056c08b015902ce04580b282b701bc0ad415980de05622acc6210ab1158631085608abb18842ae455f8c42157a240c623090111f6311847c88f3188c23c447f8c4611fa32ac61f0ca9195e30f8656830f02340c34185811a06120c5c08d0315194e1e780948b87023c85c43dd83560f722dec00d1edd15b60388eda8a3b00346254513801a3112288c00d1885143e0068c408963003461e4445801a30ca1f5c00d185d0f9e0068c2c87bf003461343d7801a30921e8c00d18450eee0068c288697003461c433b801a312219cc1b704bf01bc53f424780de424a0eac06f036e075211dc04f00de3dc211ac6eb0dc108161258f58833b16bc205418d8a1a143c81a417f837614c40ec41758a62076a06cc073077502fe0dd8522817b11cc09c40bb8eaa1bfa04acf810029020634b80798f3e1b0a012c08301d6095c0238098802b009400a808d001a06d40c68027003e3dac61e8c39011206d40c48197031e3e8c833800d1866309c81d8c23184a09f403381af008a01e404c86990f421a8c19c8c4080f30034125825120e230ba012c02500e20054833808d0c2a18240da818d0066427417c835d218501de01a83a0804b005404681b5031a007c01380ff20ce185430482ff001a00940408c38804b02340da818d003e009c07f8fa32106419c01280810053003461b402581fe0d740408719001a197432d8c2d187a309c16d83d3082203645a04015802a435c0128cc922be01dc663806b084200a465e8cc31982003461480fb21ae32ec1418fbb00e242940408cb7003e00ec0278055049a08d46298cc5192e03ac1f981af00f100a60128015001a00a46144025804a005404a8d35001a30e407d90d71a3a35cc038865d0cb6))) (q (ReplayFast.packedGroup 6 0xcc00f82109f8f07a41154fc58c820bec7e1c6190b0d3f06662864e9f7f03bc33f4fbd8c360bea26cc35909b13eee1ae8f288cff2d2c33f4fb9886e071c28f4d7f83ce35fa461c319062e230a7dbc4f108f53ec6320853f0b013eb632184a505f51c8e01e87229ecb12747b24b3183c60a1c10c40f581ea2cc27d5c0511df52e7e2a3803896432c8418c8b9e9f4f0d941f783d88cfb07c433e4fa5809a153c1c14fa382223dd27cfc923126a08044924f9d857e16a41624f2981fe075c0ee82bf058a173627a8f288b97172c07185cc9f370a3c1144f979c46370c0b88e1c9f230fd402480ed08360d8c7c887f90e223fb4352872d070213142204f9187ea012407684bb097e0e04613844097c712ec25f84c117c535b631385391ada192a791cf230c95367e2b58d9e8d9f1a6c36782069f1f13dc23f4f8d8c0a17fc2594f89833202ba344c6890cd13e16106855e9f0743143738cfa9efb183430d82fe9ef306c424781469eef0c841544f7386460a9a040c04b01013dc630b847e9edf18fc2594f6b84ae0272787c4071e1d3d4e0f182188adf16e42b74f498c36183c2594f47998a423a79dc1e70e853cce140900a9e571e948474f298b521992329c65309613c8e33d87929e4314fc2ad4f1f8c2e182c2574589850e47522c2c5890c161612787c4090cc93c263128668988b16bc6224c9f8352327a5a5c019000e2d2a782c7330eb214aa77ac5a50ab13bbe021912107061a94346413d827e04f47c14ee58d163e2c1d24edb96a6026a703c63d060219526eac12308d936f689682a89b731a941c04db7843e3c4c0a64c779baa39340b08e2c8f5f31dc3ab475d8eba1eba6dac5ad0ac136ce29f85868f0f169c3c34db1889a36b47a38f409b5b048c63a4da99dfa369e01082269b4b1a4438a9187074919fe33f821a83f7185c30d81fa9b1706f424d8158810303b40d6819109ca1e9c0408d8a9b47078c6cfc289043536762208d9b8f021cb238fc41907de0f641c087090e3d365e14d91f49b27034406785d29b2310046c6c36b07c9362e082819102f9361e27281809b0b06a4083814c9b070de430e4d81804204ba6bfc281043d35ee02f83a108ea0f2a389c1af02990a96044859903ce1d0c10d87130dba0a9436885c49af30c7c56c4d7789ae14d26bac43106f20f926b9c6e10e99263e6b98d751132048c4c74d75823e04944804d73919a25840908afa9ae301bc0ac802d01c935be0388229005e03926b6c7950ec615426b3c2cb02e63d226adc4530c8618726acc4df1ec117e62fc82d49a9f14ec2a84c8b837232a23bac503191617dc2f987750b39322e2818c8b1a75351e31286489a8b14fc2ac4d418c8612a269ec5b50e0314ec380859c9a77140c2734d358b6614f42ce4d338b5e02ac1384d2f87120e6401c4077803e01da43bce731cfa166474348158fbe0c643eb47fb90ee01ea3fbc7f7102a1fea696c7310e7a124a694c4db0cad349e31c86548fef0c6c3fb4d258bfa348e37484669a43022c016801d011a04d40d24d1f89f610423fbc3190fed3476045808f04e209b42d68d0c9037137423c4815864a205204bc63f012d1f0619b8ee28f7b024404584108f6f14ec2a947b3898a3d3a3d8c7b10f7a1ecc09287b68f7b048408f881a8f631ec43de81230f81346e22684bb08d1345e017820c9a272d141394b4d88422d32688c2731a1b0074017821085bb0b743d54d0b807a448486787188caf18ec32b4d09852a07c41144d05851e33da681c05b016134060fb81f90c3933ee0438279211533de0f4822899e714c42904cef81fe0d7415f4c9f820e327a675c28703663fca673c0f904b602c2672c0ff19c306e407243ff87fe199266fc0ff19b706ec0724cd786b60d1a3d2c7a50f25335629d8ee899a33b9c3254ccf87e20fbc6f644d989b20c22666cb8b0b3d332e2f08cc58d0a1e6a26cc63b03721362661cdf502ca377226cc1dd09b20c0c32b4cc181ee37ca5a3c41b168e0eaa3bec3590ef91dc62cc8770997b00f41f8809a993b04140b08c9c996f017409a4cb58afa08ba0bdc1a9020e05ea656cd4b088532ae86780988f1f012c3c74ca9811e0a5c0724ca58206041c6ef4ca38cea1a3264fc06723e132760d4817b21fa051a64dc061007132662a28c978c82187211ac279054e08d4862423d84f20794126823c992b10a42b283a6991f176c1564c8d837e0a5c1a34c8b8dd61ebc3a686e10b6a16742f88668991309a407c80b0990f06843324c8193be27842c989d898fb02bc1384c7b85220d4263bcedf0cd131d622684b708d11f2e29c87ca98e314ac37c87ae98df13c423c4c678c7a1952099c139003e04ca335c5b50cd53196304866498c7185c2ac47018aa21c043bb4c5f8b4a17ba62cc6110cc9314e281852a98a31ccc3b185510bee119a277c50d09dd312e226873308cd31263108664988b02ac20a4c43853a174a620c643096530f632182f898770e5461cc45308f930de1ca8480986703fc29a81bb1e1530be229847a90870e6c2af482190420c6442145a18b6a1682616c3951e6530ae28184ea985302140448b5f089e3d4c3a54c278d4a1caa612c12d08fd308e2a185410071074615991c4839707440e580e49837137429a4c0f857217aa5e4c299178b07ac1214ba18112020c1fc4b678112021c5b34b8b8f2e) (q (ReplayFast.packedGroup 6 0xc8c49f4943863e0c9c4a14f5b89f63d6a7fbcff70c9111a60918468a05b0dfc628502b81ee02b2813c5ff0c061602812c48f1bed256653b832912b1214607e8850a0471ad438b50218a1219a2369c6d30f25407e29c862720d118d616386350cf5406e86d85eea03343e42f750178c820bea80ac53703fa156a360c63b0d0505a639d86c102d1255631f83b70951250e1928942927f24fc1908954a027138434150058c4e40126c1c3771b05403e79085850bda3ec48484379806e008c1bc4a738a7a16fc2ce4323864629ca4a3c325128d3e1621880e494e70ca4539437986f20dac7c2500b8b62179a804cd2f0ab1401e2d885e8a00b163c325500386fe3cc2800c3c500aa0f2a7ffc4030cc93ff61ae8efd00513fde3ca87491db13fd6070834e9fe300d48f54bed8a122fb27f7c4f7073a30925b4c31916d13fae01980350492038c8f54e9381be03847494fe9837e0d327f3c317159d3f9618c8b6a9fc70c7c5b2c31916c93f8618c8b8c9fbf32dc7b381a49fb70b1c16a4fd987221f0a7ebc1231eb93f3e1858cdc9f4f00d401181349ed70de48f54f4b89e614d2791c31d12b93c5629e86271e4507e60fc81eb0ab53a4e124803723d52e0e31284c3170637fa316c5910c5a1eae7e787aa9ccf18fc2c04e318c2e182c2544e2d87223512672c37b1a8917ee2fd84689307260c6724e25864e265270ac7950c9538163ca864e97d314fc70247839ef61e0c2ef462d8c5a16e43344be597ca2fa2702c6390b01260e193831f13052f962dc8be497cf16d42df8be69c03140c2848bd6968f16d45a34dff889e34ea6d4c45b0c3936962278b5f1e96119a5fcc50d17f1367622d81531881365e03082109b173bf41e44d8781e646826b6c0230421356e15c85ee8bd710c42f54d358d0e11b2689c2b704e933ce6798319063e2d82679cacb062e2b723d2c7a50c9933ae284852a92cb25f44b24ce592ce0c8c5714cd39c4a38c43338e2c999306d40eb4cc7836a039265dc2b9100532e61938992996b18947744b8b851a0b12546c7950c9125c64b88a8c8b432e2c2d04c8f95b20c744b34b95897a23ea4bcc5bf1729257e4af8327063225e24afcad1063a257a622cc4506320c9c4b94c4592b20c745654ba18dc234d25a3c5bf164525f6193897c92e30c7c193831912e12b5e14c85ce92c32b4c18e8960951b2a34563c323062e254a54ec3051ac1259656b831d12c92a364aa831d158d292626184c511a522d60788d9c910f06ac45a474581d61d12442c43123d521fe2c78d6c90f7197c689456f8c5a15ba43cc0f11b491c7e1b2871e90eb03cc647486780d233aa431c0f1168d1c960d8872490b310d45244857883e1ce2015c0f1005501fe077807e90ab03fc54e4853808e3daa428c28f1b511dd62da8774908b06b46c348358c46356a40dc1b115191e9e07687a6901b0a446724805837633ca277c45109dd200e2d385ee900303b4422472f85061cba3ffc4f110351f3620c8fa68f8b07040c247c389f631123ddc1b702b11dee0e18d968edf04446c54721853a32d238cc1c70edd1bae0748718801b003478a458b810a02246648f27198e021c65d90d71972467466986110c12162a372c18b006a062407091eb037e0052130c7210faa1eec37587c30f8a3f640418087011238147eb85ad04c222147008b670ef61b941fd854f1c291f1637587c3010602242d485a50faa1f141078e008f8b16942d487c48f871f5439087cd0f863f642d287d50e421f343e186eb1fae0fb404180870ffe31a40718243006e0fa23ffc20f0f8a37fa3fec53d0b451fbe2b5867e8dd71f5439087ef01ee1eec3fe8fd91fae0fb405880571a06198c04280890b4a0c944028b6710021dec37584ed16be112c23f87fe8ffb3f5c331865f0cb6022404180870b5a16a43c48263110a399c5b3877b0dca0fec2a78e928fdf1f5439087cd1fae0fb43f780d118d11fbe7eb83ed0f861ff405847c38f763f5c04480830b5a16a44428b670ef61b941fd837f10ce1fbc43f87c30a0621d23ddc3250f751ff601183e88fdf198c60d47ed819e0344121803707c91f3639087d509fe1f0a3e3c437053203923e2c7ef04021f322c5c56b0b1620823e1c3250f76021404487c3101a16944028b670ef61bac27588008f87021404485ad0b5222145b3877b0dd613ac43a47bb910e16a44044747887e14a2390c7d50e421d1a3bbc31f063220d23a3c777063e2162390c7d50eee1eec43e87771fae2e8439087470f7f02140448c2b10e11eee3ea877703a61eb619387c48f2f20242d688828eef3f5c33180850112020c1928327063e1eec2d68fcd0eee1dec3cb86e50dd62e841fd837b0f5a1f0c1bf87bf0f8e218c3f68479089613b443747ed896a3f6c3f688808f8f198c29a81d3096a13843e387ed8b26351a3dfc66310aa306c42847ad863e3f343bd86eb010a022427f87ad09d6214a3d6c4ff1fae0c94193831f0f7616b4042808901061dec37086e50dd61eb45d083fb09d616d43f684ff0cd23c2431888791fb62a440e987be8f77022404387bb0ffa16843bd86e51742074c40147c38f86215c0e9887a9fbb07a41134fdb89c221ec1bf84df10c53f66192880c9faf0c943e685af0fc93f560918d1a9fa7134c23c4fd18c1a1a0a7e7c797211d3f3604480870b413f2e147822c9f93) (ReplayFast.packedGroup 6 0x3d5c6258794a3230a8c1af518f8b5a3dc42af518d8b4a462e1ca8d44a3130a648c3cd01049146162be8e0090f3106c43c487584fe21d2557c0ab155d444e27b9112908716ac4214ac7863e2b1a429c0eb10a508262d68208881f04243dd413d80ce04f2206c40f0cc610323a7c56b0e9e367a64fc085193d46060298f5496770adc15880e495872b0c59d517f8ec615528bec45102e613a280cc29319bd392e80c85e69ba738ac6e981611c9545ee13a827305620922689c0a11a2545e606f80e10b9d104e0458091082545de0a982fa9b532e1c6d451758c1a183c08d438d8a820e342ac51739f2a1a322bdc57b0c3945c63208586a0870c644f142098a8608242ad41f983f20922603c1b51ecd2fd68218bf5180d10e628c8438a2df150c8b350d18c8643428b6c27304ea0acc12450c3a18637fa5e7c4c9179d0fae4ea83d3139d0f4622283eb07a145ae1cd8414a2d306e477081dca2cf16942ad51638122458a5b1c31916c5459606480d5057d1f2607187c8837b06f40ac505980c215627bfc0df1efd1f2606882be87d71f2482c825107d51e9e02487a69fbf3a4c7f58fde96af00cc5ab516386d600e25c8c3e90a820dac2af4a8f864a2a3a58bcb1706322e428b0c103028d457e15c8274a2bb0a5c124515ba3d600528acc2fb05ee070c0ac51578c26199288ec0cd223943ae14190eaa2ab0a6c11450eb862a43aa8a9c29f0ba5060e0c181b702351d4e3a982f4a29f116c08d514d9d463b1c3338eca8bd717ac6344b498c822e1c30e4b3f967e2d225b0c03f22410cce18d8a0a83bf0ccc0ef4add95ba0c645b0514b85f6452608a861c9dc3033c066834c9b53190c6d44b87859a2e1a547c319151d2e1e167803893ef0c645c3433386660cdc4fb4e01853a08a25b5c6251dc10a9614482a48d1318943444b4996d60cdc5a44bf58a122fd25eece0117b925e60e1834c91cf25e45cb48e591ca239a8a3c64308b60b3c30e514589f23b7401c812b08f52ee65dc8317063e272a5dccbb91399347e0558d1ea2873504321861b05ed2cbe2618b2e97bb2f642868bdca1f743ec489850d1215450602f81349fcb3f9418f831715b53f967f28ae4967f0ccc1988b3ea27b18f489e513f821a043c30e513d859e0bda89dc1b906992abe27d8aae97af0c2c17b47dd86321f725dfc30b20f12ee618c89f68f571eac78448ed89ea1992473c8ed1771239647284b911ca131c4734909977e12e4263890897670a3416048e5976613044724bbf91fa13045eb48ed977e12ec47647038c6e11441e9850d1a4a1c0c2735139895e20b425451378796400477e513589ea0e3c7b0848108aa13d429a819f0cde10322d1c2310b4544ce12b8722a25f42d41e345a3879e168a895c30b05e944a606780cd069d449e18582faa0df14ec2ce4d258a1a34925f9c44f089a2fca54dd06f15353cfe32085829a8f16d46658d469a4b114479f4bb58c62349257fcaff1769449631e901295ff0c7c57f409fa03a027a891caab0e55447e19289c489271144249511d81a2148a88dc4f908f543ae08290eaa2330ee42c051158c7e18745cfc545173d444e2d3838f0815444626388aea0b70dec82d510f871611fa886c5930f56418a4d9c31f064a26ca3d2c6250f49442e13e80f31ec526ee19289baa20f134c61751058b4e1052773cee70c9d3e0e13c8f82a2071924773cee70f6d440626384b91215124e31b8143092517f631b82c70bf9124e24984e8a0df0c7c8374a9b95362b8a87fc62f0b6a1ebe3d7852aa1fb140c2848bf2a1f7140c2848908a1f314ec2cf4a9b864a2a6a249c703092543de217851aa1eb10c46c191ea9ae735cc2ce477380e61dca1fbc3d307ed34a61818d28a1df17bc0b883c8a1bf12b425784330a3d34b62268d2c9dc33b8432650dd886e146a86dc11502b543661d885809db31c0c76c50d3885e31a2868c4590c3943362da9052a1971abc38850c38e961cd486350c1a112016c0d24f4188a214047a050bd8732157285cc1fd06f61582859c5b50c6219a2857c42f07c942b63cd86df0ae1429e29f909c8f67048c3d950958c7e4252851ce67053a089a850c3b70795427e29f855ca13b0edc733509b8b4a3c8284bc5a50ac142561db8586a1271b6c39b4f359e6a1932844c1a501ee02c2843c43f210b16d42ef4c978c4214fc64b507f87a62e0a666cccd0c9541f679384a8a0f714246d8507982b20bd283bc53d0b66167a190ca7906422b7a83ac5090a062c12839c9cd064226ba836d06d11961304583506f95060c84571506d899212f446350698192034c0ee4941811a2502832c0e301a20b02831c5b51e113f4e22984f91fa541861e98774a0bf142425e875d1e113afe2298fd29c233afc75783f31c21416e2258478a0a7332c84750518b7216442ef4e2d8b5638b2827c5ab07361562276c16b09d941361b583e8954f0c9455347038e061d2a825c64d0f3a1be42818528a093015c0564bed8a062fb24dec2011379411e14785e8a08b19042a3861ca08714342818bfea07f13dc053839d082940f633185e6a07708044dd4bf78a1a2fda81bc06100ba11fa607c5a50bcd0de62d28c6907d210c46078378a063169c2f3502f840228c27cec5a9181d348e2d485e699a3179c7ce85ec928733446a747699a461da2191c943064524fe10089b28647)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181415d82b305720c2c7cf90b1205e046c650898901ca060c0df82f91aa2089c44682db19f926268588e150572187c18586211f9233746ae80f1131140be08881b7004e00b40e884170572187c1858cbf1c2a357407880650202198415d82b3205d42c670a82b90c3e0c2c7cf8d5d01e20194080802d0cc20aec1598161194204440bb81b7197e105c817c1d7031e069412d8d19069a3f0e4438d5093133854020841700ea00d400f86210c4616a42ea8fc322421a54361844307da26227e1c4350bcd2a7630f8a9c9f3f187c1858c829ee303c42238d4b2241238e47184609c2b007c15d82b91c29238e30f8f7111c612e452c4f718c3e188c25b84bd14713bae25c8a3e9c2b3bf44e64d77a162110a4e6c61f061630d24c8c61f060a35a243dc037004621ea4b1c0170749226e44d89910246258a0c2c117030924fe4e6893f14290ff61fe91c49ae7042409a4d3d887e14b2624c5ab1891318e1ca8c630ffd312627b839b082530de1ca8ebe963b13c426e8c36901f022c047880e89cf0f4c6b984e6949316bc77549bd8c1e18642c04745807a1d124dbc63d1ebd267e3078fc2932f37842a78dec93130e841e4491789ee0e6c7b8884288231054208837b079e34f2480c38f082923ae2d68c4891bf09cc46bc0f9015d22fe1bf8d4e911b188c45f88d7024a2232465c43502ed231e08181b1028d1fde017808f003a022c43d87f68e330d6438c48c581e203bc69f485fa392160a3f3c10302911ec64de8a5089d313a431189b689d31884311902e88c312d423087e7118a131c42f84c90f62197c46f8233214a03ec46588e309d2231c6bb899f03ae038c4758b3b04e923ae31086231f3e047c4e848e38c4628ba46fc46102ce1f9c62348c58c3e188c46284e9163a28e2465d0a519e123164c4899689d3187c0e9830b1ad11186230861f11a60c6447144618fce12d430f862311be231452488cb08c2485446484ff211e3cac3ca874911820c3e18784e891bf188c45487e708ca118470a87e7096a1884311898f1202130c48b921509fe3cac46f833103a623aa90ac6610a69385631291b31c2927865e591a490bf188c4f0885e8ec31d842a8499f8cc2145407249898c3e131c091812112d1231e31188c7133e131c4c4811f15e9484e0f1921184f6086a907cf8b0e09483620d8ef19de24692905c40107413b6e07691a507e23b6a904c1af22c1481e0789116933f187c586861f0c462f6c092899e963b187c2628123163935de2ff8605037606dc25645158a2a35da5f0cbe10992240a4cbc61f0c462c0c483811f132d246626184c7123130ce4cb812312d11ec608e86610c461ec24f0c5ff0c0a01bc03984ae9283198432f894091f740642f347e78fce23ea4a0cc330bdd23ee30f8623115628ac2638a448fcf12d431087e71282131c45885930b1e22dc47d88b2928312d43f3861f13c2048c45c48fb8bfe180c1db85810c0a12a421b84af038a197c2e488fb128148162e485e8928301bc08e86610c4603943d8c9410f61480e1e587e9a0023bfa3f3c6210c0617fc30f86230cbe18143f38a310fd228e42c9858f146e28cc1db84af0b0212a40e284370b92039447dc5ef01fa0f2a463c623118e224c09288faa343012c8d052018c820bfa666c53d0b66164466651ff836a470a8fcc0a104e9314615186d691ef188c47b437786ee47aa546cc51151947de2d6855aa3eb03ec0ec51f189ee0e6c23c4da99b5200e280cc437203147be3108767081216b468151ed81de17741564f098a063c2279bc6290a023cda8dbc4f9236d47a68ad836b00293b5e31289429dab017c23c44919e621134248459f8b6a167a769c5ab0ac13a3627c847e8ea30d8c2b482870ea11fbe21487ee9d1703a403d4e8985320922533c4f7090129965328e8b1da615ac76b4a6594ca3a242b28e8c94cb15a42b38ed48e9f10a40f183630e9d1b3e3678a6114da16345334a5b94c2278410089c68d9f1b3c52f859114b51b3e2c7859314c9011e02382570d9e214a8f3c0412241479614f85cea3c700cc09751e1807a02628eec107028d476e89f812ea25b44b415351d98dca0eea8ebc36708420e9a8e9c03d224108d60f2824d046947460438279049a3d8a156c27905591aee35d869ea39f16b42ac51cd83e20a5411341bd822206f28e5c0510269368e216837101b11b2e2b38da30dba1b2c2cb51c7802600643a151c586d642ba294c42b083e14a28e0c5a904dd46f6084815a9b7b03bc6de807aa377140429551b98832110a60dc4f118350ee62a283b90b0d19a631385bf0cd11f062dc85910f8146467719053065646428dbcedd08f1442e20e81b3221546d622d84aea32703cc20e8f628daf14ec36b86e12326154a3c1c7830b3941f6337907ca12701848b147a98eb21ea429485d70cd11c3e25b870f21263cc2625c4b918953ade2b585671d6d3efe13d8fbea3671d8c399855505a611aa653c065194d45ce0be9173224146c61f78fa4a35f06c42439160a35b109c3fc51ab883612243fc51a9811e0a5407251a588420d9c1d251a382221f123c8c1b10f2146861b184650701467e1ca85ad1a8919b6384838285bb18bc16e866ca33712f48ccc62f0eb50d0618c83408f4b0cac3d25197872a3bd28cac07300e239ec2478e829947328c03d5193a1f207f4118826e9897) (ReplayFast.packedGroup 6 0x37746fb82db194a206c35e82391ea6318240dc81b078237d290fc29d1bf6038c06f8667243b148c6fb4db7801e00446db4aa18906158c1db8def00d62a826c3c5db1b0d0a9621282a4a437377490cc2f11bd5482e90580fb1b7d482e6fc80e7008201ec34980ff0dde379c13c824d055217746f95149822645228eac3bd1be9201e403807aa2a3454429051cb82ae3772613c483091e309a8d8c1b1035a37745958dde8adb3e2c6b586730ada37bc8cec563075546562528df69f5337a47d48de0a25301b407e80e4a11b021c1418ff2a05f02e4061841b0832107420f8def1be237dc6fd80911b4640641fe8de699370dbc64d50259bd2408e1738ddc9f9f15a46fc4fa581f633046df8d9b80823cea613c15f1bb905e60f48de1184e05e264acde51bc2379c136824d137d309e0fa81f11bca07f407e8de704da09341df8df90aba265c4df46b583723ca22cbc35d1bd103760db80dc8b2b0d8c20d88150b2a19d42a78de701e6177464a85691bc60a742cb83a50d6a10c46f88d11184e46c235ac0fb00da05dc0728ddd037640922cbc54f009a0d8c38886a523623e946f883ed21e21a5438b86b51e7636fc2ca86750862379c2ee8d9b0b2d3cee078807a9b3715946fd85691bc60a7403890f10d2a3fb440a841b00d603cc5a08f3b1b7e03ec07281a703723fcc13e8dea992b366c1d346759bd21fa46fa83c31bda05c46f0804d0b2a01b440a90191bee0a4c1b1841b00d6313c626835d1e5206d40db8ddf1bba0214083848f074a1c443528675236207946f8919d1bc916563f48df5078637b41b18dfb0de2159464a85d71bce1c5c0b886b5132e165432390e11bd11fa61d184b50fd13f0e02a8efe9f4703cc2ee84469eef37d41e18dec9e7702246f886f11bf610c46344e37849a0aa271ac2e71bd1366e811859686ef10bc1bb4d6b85c637a26b2c0871e7535562b584291fda41041d380191b3d1f6e0dd8df68da3159c79986dd0da21f6c2cc8ce39e4e37c23edc7db199f107c6f9488d8ace11244464c9d9f4637a23fdcdf30ac609ec22491fb0836107c20e8def1bf60ff46fb4449800600443fd43fd8ac606ec21980730afa378c13d8815089203946f980fb1b7e1d0c1fe8df08e87022420c91fa87fb0edc07d8433100a0ff41e644499bf215f46f1827b0ac60a646f2808703ce3ccc3a186dd0d8606ec21983b70a4214946f985dd083211246f883ff87da0f8a1fec369215e0ff46278c4d07fd21d66ee8cc323a9091e1238de88e7337e4378c6f10e7221d2630d0a51bc11ce6378827f0bb603cc7bb46f18aca176c079841b0dda1bc47f686c3192a0eac39c844706c20d9c28483ed1be242bc6fb44d9883637ca123c1a7048e04440ae8ddf035637ac1ac912909b1128e2eb8df2893b127425181f298ab33a467183f518a92f46397908d1b092a760aa89cd8c8612b2273c45109cd26466678e3490f721ec71b83f31be521ee1fa83ef1be120e60788d9b1a211e0604a8f2883070ae43c089cd0cc2188430f82b90b52060c1828839153a0f0c85282331c2a31846aa89911aba10542a783f5144120e615c861f03060c140ea8ca110f6320c03684610912121c6ab8d65037620e20c1c61f05720c2c43d86610c42188c15c85a9190605c466e81831ac20f0c1198c611aaa35a46ae84150a9e0fd45e888f302462bba0c1c87b190601b40c1846109061eec2ff860719420be424484870372355c6b28839886620e243dc18310f5238e21a88e2816b188405a48e3a30a15f401b80d890f7188c8e547818c3e0ae4185878104b6022c43d81830c3e188c15d82b3057233247cf8d191f8632846b581db03ba238c0c781990372358465f8d5109c60c542418c9c9ad717547e7852502c201043308d5d01e235ac29a8f7119be106c0398d569f9f14940b080410baa105c7b88d5c9f873464045806502ee06dc20b81d7031e06646ae8cbf069a03c40828fc29ad701942988d65083a35ac34591e69ad735940d88103010e3ecc37e91611ef20a0c1408285232a355c6a88d6b086a2032664c19f026d1e0615c8c610f020aec15c824b0e46063c30f8623061604cc6648f9e8f03482c078887b00820aec15c824b18c23f3c04c87810d353f3e30f830b0c46063c0eb81331f3e05840db8ca0999306446648cbe90f73f3c15c887b18c1342e03083a090f7482c7e7902f04b221ec3108d0d03060aec15982b90496175490d8d0b07ea355630f8d549a1703c430f86231a161bac34f830b196e486290dc0f10c42187c311806107420fb468586eb0d3e0c2c8a092199f3e1b0c0b084431942105c0bb521781d2342a630c61f06163182905c2b9241535561858d54a417187c1858d5c826f015c09b50b180b6188431190b0a3730fbc68885990e562aac1ed50b186d6482a817c2b91c293f3e15c82651c2b187c7e74d1187de46e24c4c9db06322812446c28923f520e631082bb0b520744779808b1a21060e30f82b9061638540c180f11ab9060e013802d111a07440c18e150c423f2466e804105760ae412584170c02188c2ea813313ca07740c78c610a4a02646ae88390d3d223670a86211f923374020818302123284013802d006617fc30386230566092c0708133031e20340cf82f91aa2318411380e9013233f434d82db20822cc20c1c027005a00cc2ff86070c3e)) (q (ReplayFast.packedGroup 6 0xa746f182991bca0a4c6f39185053e37ac07181111bbe04540898c4f189a158c2b992371bdd091e17982471bce0a341478de51bc60b9c36a842b0ac63cca215c2e70daa0bcc1238de7051e378c1468de503ce10ac6cf8dee88570bcc1238de702220a446f5811301c600d406c8f2f11950b9e0888ddf05e6091c6f382911bd60a346f28315051e378c0f380e3050200d480682410b3248c2123c2f301c6045408980350066313c626842b1bc6091c6f7857f01b2054c11542478856378c8c2872f1b7e37a40888ddf02260454140803305ce091c115472f85e6033c414442ba30a1cbc6fb842b0fde450a446c7391be51fbe368888d1bf11cbe667918522861b4403481111bbe02141408ff305e6038c01a872f1aaa37ba397c4a501b2158c8fd46d185e6038c06781111bbe0a04013802d016e06b40d58df71bd61f3c0bc829b1bf636fc6f186d10fde37ba368c1d506231b446fc42f385e637c41888ff086a305e43f78dbe85e707543978deb05e6054c1a842f3954a37bc9148dfb084a00b401381d506220394073872f1bd60bcc6f181111bbe0a0401a80d90ac6287c90e4aa5a45237ec1798de30ad62a92914c3110e5e37ac08a8113006a313c62691530ac615cc6f79231154b00b401381d50622039407382f31bc60a0421081790cfe36fa50fc085035a46fc39f4311a45237940888ddf062237bc219842d086a37dc6f88a1f1bf50c461798de3244a48a46f2841700d204446ef8085050204045528dfb086e10c46fb8df1035a0b94364831110892a960f384170222377c1408d9f0ad61b746b290f1035a2a946fb8367085e37c2552c417074d1cbe0888ddf020200cc552922b0d921cbc21b8431246637da397caa5244a04446ef82f31bc604540898033189e313439785630ae637bc905923783560a0401a8d65246b1084918d1eb1be11cbe01a8aa5244a04446ef8085050206ac1798de300d248c484586e7020200cc1248de503ce221c194872ea46737c44228315241548c69188df7084622146f85231a45a48be26c8deea45b1294365522b954a48940888ddf03560bcc6f18069010a04540898281189e31341728f771bee37cc20d84191bde37c425285731b452a965529225a44637ca905c2491bc9462625288ca9e37159c6fc4aa59bf604446ef81ab05e6378c0348281006a00cc1248de503ce0c5455282410b3237c433788ca954b0214140900d199e438a179ce3505e515fe2bb857f0c39091e6268c4f0af637ec2148563010a091c552477b806608a2179c033044d0a0614082770066089c14082f31bf60a2c63047258ef60532179c28104ee0404019920b086a10dc2188def1bee37c4392822f05ae0bcc6ee848f0f221dee78d91a485e700cc14082770e4a08bc6278c4d022a0bcc1788deb23124892392d20b0ac610c46f884371bee10d46f7828104ee040401981d5049237941418deb06a21dec16b87251bb9482e1408277004e00b401981d501ca09246f282831bd6482c7d4457b8aea15ea140cde30502379413b92298066092264ec1b1035a06cc6ee8ddf193a37aa913c1d502b1142e2b3828904361b74361850aa44b0a0c6f25221883e0a2c7f951fd9f4637e2559c1d5132f0d5c1a747db810e093455941d59be6075420e87da83ab37cc9119221132e378c0d381d5036a06e46df8ddf23fa37aa911c0f1228548862b189971bc6038406f8df90ace174c6fd488d851222328d4c6630bdd4616077914382f236fa4cbc1b7132d3dde20e8df298c335ac6f5499798c2265c6fd4ca59e321a448984c619bba037c7bb8227230a0b5c6f78de9036a06ec0dc8ddf194a37dc6f58c610f213dde06680211dfa36fc3ed81e91bc201040f88de5010e069c0dc8deb050637cc6d3c0f1192b10746534c618d6e1afc80690f118c207840f481f11bc23794397824b049a33bc6f34c61845246142b18def084e2f4624783aa932f06e46f581bb1195004e0098de5075a158c68448cb8cce37da40dd1cd010e379212cc25905811d0e16b82268da301cc40a80e519520a6c1488de51bc61b446f3450b8512105c219842d1bee37cc6f880f10e86142c22347e981e2329a365c43501b1165e07f8de68b2b03fc0bb417982f216546f741799bf2075403680fb02f237dc0dd88150866039414e8dfb2392379c2ec91a91bca42946f0826d049a17b44e2417982f2165a33ac6671bf505e60ea81792309165e6fd81d518c2199c6f544a38bba34420eacde31bf203ec0ea8dfb0b2e379c0b88efd1bc201544cb84a30d95165e2ca8def1bf2176485283bf1bc2265c36541d59bc637e40ea8de70b2a37bc40d8de5214a0efc6f0899704da37cc1268c950bba15842d289c48b2b16543f48df48b2b37e48528df3078237842ca8dee83ab37e40ea8df3078219d46f741d58526378c40a80fb03aa165c1ae835b05ea232c6d3459783aa0b5c6fa806d1bf2205480c8df7052603ec37b824b1be619d46f784351036203489481771bca37ac0da8ddd03ce377c2438bd083ab37d40368df9102a40646fb829303aa377424385970dee092c6f986751bde10d440d880d225237946f581b503ce0b6c5e88dde9b4f01b417a81b71dfe007400f9019228605622cac5950fd23dda630cde905360b8c6d38efe903710d407d806d011e322c14c8deb01ca05dc14381bb036a) (q (ReplayFast.packedGroup 6 0x123c140810103aa0a4c912816b206a0b5c16d8cd71bd505ae01980871d1237920a6d185048e37740d881491bde123c1408fcf16b6471c1d640bb829237bc26c80bb1bd605ac6f3818103aa46fc042814d1bc6091c6ee81a902d6379c8c2818d0ac60a0439f40bb82d6379c0a68de3048e377416d80ba82d705ac6fd8027005a0754149922518ae05ac6fd82471bba06a404281491bde019c1408417086210dc8c18df11bee43c411c418d82d637ec1238ddd035202140a48def00ce0a046f39185043e460c878818d086210dc6f88df704730d9c24783a4831b07540b58dfb1bce060401680270319087e6f3818102d637ec013802d03aa105c0c6cd9301c902ee0c091850066063405d920a831b05249174181a30a05ac6fd814d1bc6091c6ee81491bde00d4071829f053237ac6f282db246a02ea0b5c1491bde06340c0814d1bc6091c6ee82911bd60b6c912816a830348940a48def030206364468de68303091c6ee814d1bc605ac6f482db1bd60604559416b829237bc21482471bba06a4140808500ce460c878908b047205346f1856b02d506060a48def085205346f1856b048e37740d4808500ce0a0416b92252116460c11c90f102d71fcc10f414d806605340b591851f36379a0b5c16b029a0604019818d052a0a6c6f28deb085602ea0c6c14d0ef506060a48def048e009c016803303aa105c21484271bf637dc14e822f01ca0b3c08d845b223905d66b58226817705246f782471bba02140d48101050240d42448df5091e37dc033908b0176438c7ca88110d46063c1a98174829b05246f784d9048e05240b5814d053a48946ee81a9010a37bc0338281020207541728f1905ce1e446c28df7090610dc291414da2ea26f42c08617023505260bc8dbf029a158c0a482d7048e377414081811bc60b6c6f58de9031a02dc0d4813f1bbe0d646468de503ce086c7cc82ad8d1644c20c6c2471bba05240c08de31bd20b6c6f5818d029a158c16b828103aa0ab419689971bcd0cb60bc8dbf031a05342b18281230a11248fd42ad85220a5c6f38de5230a35920c0c18d029a052416b82471bba019c019857d0d3247341138dfb1bf2379c6f2829b0bb246146f581af030233ec19686ef05590f561db921e831b37cc20c8ce2829b052416b82471bba37a40a68de305b61df46f5414d806608aa0a4c2471bba019c14081010292105c219842d086a37dc6f88df31bf606c40449223230640d436184871bea0ef46f68df90bae34420a4c24702923c6434881791b7e05346f1818d1bce087466183bd05e72d046f6421da30a44c20c6c033031a0a3c179414d82f236fc0a48f190d221af411c8281030e05346f380b903190536140814d00f5061e59c814d800e08620a4c2471bba00d40ea8c4f189a0f546f5814d016e030c0d881a91bee377c0bc8117023236fc0c38de30292036410e857319820c461888dfa8293091c6ee81010906125c6618148843b06346f38281006a07546278c4d01b2158c2b9821d1bf61b742ed86c322a1061e14d8186829b0f546f582471bba0a040808035004e00b40a68145090605e406c8dbf0ac6330c1de8de91bda37cc6fc880d0086488c8178de7048217746f18ca70afa0b8c2f6883287ab091c6ee8281020200d401381af0e26051424180d90ac605e46df8cc3077a37b46f98df9205e010c911818d0482379c6f185dd0afa329c2f687f48483112439f418d848e37740338281020200d4120828f05220a346f18deb1bca06bc043818d244a3fca152cf131afd0906013802d03aa315a0c3c02d004e075407282471bba00cc6278c4d036206a46fb8ddf030e045c2bf8228830300b40ea81811bce09046f182a523e50bce6678dfb0afa08a2173c0330e85090615282471bba0b6c0f381811bce06bc04380670502040401a8027005a07540c686e31fe609042e08dfb0526315a0c0c2471bba06bc04380670502040401a8f271be206046f182db054a06347f984191be506060c082a5886610d433a8df68303313462781811bbe045c08c857f1e4e37c40438035006603643648483084a0a946fd82d70e410a961238ddd0502040438986b71e32403434881791b7e0a94120800700f50a962e08c431bf506365e69041029a1e2c6bf418199c604041238ddd035e0b9c0c08281010e108c1798de305b606346fb81e7006a0a9406c8483206a36141ea8872854b158c15283fd1bf5108e219842d1bee13946f842f3810e0a041238ddd035e019c0b5842305ca3c6467d86b9006a00cc1798dfb0d92158c7938df91be217642cc85c48d93091c6ee81af0502040401a803301b2120c363d03508570b5c11542f3853a15f41794423848e00d4019841708461c842be82cf229e0362211cdfb084a338a173c2471bba06bc043806705021b1c3648bcd05ca0b9c6f1842b053a108a368cb411b7d10ae20b82471bba00d401982f30afa108e6678dfa85e708bc06c82d709063612173c6c72082079c16d8218848f0a0408080350222377c04282f30da2091c6fd8293053e0a6414e8de71bd637946f19185062a01a4173842b1bde48b46fb88851be221142118f8688570bcc1238dfb053a378c21582991bca079c1408fcf043510ae17982471bf60a746f180690222377c1498de7230a1b440718085050200d482092351fe50b9e17982471bf6) (ReplayFast.packedGroup 6 0x37bc0028de3004e05e46df849b094a37d46fb852702821cb48fe4239845e06346f781af03660b9a117c2391bca023c05d818d1bde01cc01380051bc609ec0bc8dbf230a01940ea822f1fe602246f8842d01ca0a646fd823d0ac6112211ec0051bc63c6c41042398176009c0028de304f605e46df918500ca021c7f9822f82f236fc01380051bc637cc819821f1bda06346f783bd0281087e0218f3a840f004c0ea815705c237a205dcdf31eee37dc01380051bc609ec8c281791b7e087c05d802b1bd606346f78073083e10646fd8df101221f3a05dc207031a37bc24b8df302f236fc061818d1bde009c0028de3083237c405d8da2843f06346f7801303aa056425282079eee37da09fc2d70026075409f91ca831b37cc01380051bc609ec0bc8dbf230a106c7e7867e800f019437e8ff3194e1e843459041000e44c40a18218800b001414e8dfb004e37cc2ed841f052a3794043829b1bd609dc06a8071230a05e46df818d1bc207a439c8def040e37dc1ea814a840f05e46df8065002606cc64a86fd00761ca4172418d810e0194020824d03ca01ec345869320721bbc11e90c5040e0a9c19785b70df900166f98071004e0a8c0bc8dbf03aa37e440a80e504b2087c6f786f11bf608e421b8431045e37dc6f882d7031a40942478725234a00141d342599bf209641da8dee84b3158c20b81791b7e009c2ee918503aa1bc46fd84311be2469c38b8fed0dde1cb47d1852503ba0d4c8f682af1bca092c33e420784f238da013cde7004e37e20f3c28d04b105d68e6909104e505be293883d1e75036e0f180411e76081c3558692804f05e46df801303aa2054013856301b6378c0b78d05244a378402081751bde15946fd807b086210dc3458df11bee3e2c8d28de9091e408c6134175851e05e40ba8dbe81b7009c40a81d50ace15a46fd8def00df0a4c3b94027804e1fc4013807300e201bc4cf81e70c82036c17d42418082201a06dc0db03aa313c6268fba83cf37a401381e701b62aca0f3c1791b7e01c46f180731bde48946f5828709b219fa013c3131bf620540bc8dbf03aa0cb41a88de30b0a0a240f380e5244a0a446f580271bba06bc16d8ccf04810d461968313102a07548e483b51bde26f46f981791b7e20540098c4f189a488c1a88de1212207a43208c9b1bda091c02183a7a1e21a5479d432d902a05e46df832d1bc605bc1478d051bc248941a88def02eb05d46f9437183e608a21a8c1791b7e010420b801303aa2d3403d8df10d1610bc7c58df707562f448128c26865b0c4c6fd881502f236fc0ea828903ce3bcc0728de5244a0a447998deb1f321a2c1968def085219fa196c1791b7e44c403d8043004e37b41de8cc283cf0a240bc8dbf082e489433f8def1be6175c28581e71bca43540f18de0862707541498c4f189a3eec6f442f180aa3bf2173d1951bb90b9601c836906e237b46888df0854b10c414991288503004c913424788361de211ccdfb086237c421b8df706ce02240f0806b2446105c00981d5042e07a40f88de11bca09e412682390fb6422c7f98f830bba1b9c7f6823d074a0e9c2cd8c27091a122c247876d1bba0c4c90c4239831a46c210fcde70bba461421a842d1bf637c411481e903e237843b88de4831b06c40d9921a82eb052c6fb841d244634146f0804102ea10d42168dfb1be237e42eb807b10721a546f686c3088e149c8ea417581fe07546b7414b83aa10cc0a5828f01fe35ba0a5c1750866313c6268de7031a036424184a5093a3774661821d0d163ecc115822905ae0a6c0a581af1bd50636911803706c20da41b88ded1be210646848e011bca37ec2ed91b882eb10cc1de84971bda03646d18043006237c46fc816f1bce177441c416f83aa47ca0afc041029b039c03d41498026075424184891bba0bc40af414184f6461400981d520664104898818719860b5c0ab40bba30a1fea015cddd035e21d2013c01303aa46240ac4013806a05246f78013082e48d2009c1491bde00ac6f1802d004e02ec6fd80131bee40646f381791b7e3f3c7df40bb829237bc0158de3244a0a041a8402b805602ec14a8de5010e0a041478de7230a091c6ee829b1bd606bc550921e8177004c6fb802b052a37940438281051e379c8c282471bba0a6c6f581af01c6040401981d507c21b1a015c02b029237bc1238ddd020200cc3bd856307561c5478c822705ae1c4c630402b9be6004c6fb81491bde091c6ee82810066120c2448df5029a05040bc8dbf0a6205ac6f880bb005505368a182471bba120c6f9922505020404019814d02de06bc6f5803302e9060621b880482d710bc783414d802637dc01a81d50112000c6f89121085e0f9434a851b07da1b0c8084013806605346f1801305361d0c0a68de3048e37740d881491bde123c1408101244a40d404390d71bc902ee2b18228802737ac0a48def0202091c6ee80bb0f221afc8788bcd029a378c0d8848f00ce0a049129035211a004a05dc14d1bc60b5c123814909fe02ec6ef8119006608ac1138f6f243d05361238ddd02d60b6c0a68dea82d705246f7816b1bf615ac1238ddd0362123c1408101244a36dc81a414d829a379c0a48def02d637ec2b5818103aa0b5c4cb8de8830305246f782471bba040414682911bca37ac16d82a50f2105ae0a68de7048e37740d881491bde)))) (q (q (ReplayFast.packedGroup 6 0x25fa3b6c753159a0c744ad4753864e0c644ba47438c461e1a39fc62f20411ce607791308e5f137489a472588361fe2157c63f055d0a9604882a48e4313dc88743d19f260f4238cc0e923a51c5e15c91c08e2700f474543b98c7e0ee2378c43115ad058e0b191ae8dcf12148d646e389a630ea36ec5a922bd0d460cf83508dab182430885cb0b0e10d479391e5002901b603691808da30b3c8a546c98b5245b2363c62f1a491af6166904486e70da41b9847e8d7703dc5aa46b981ee3e22355c05d1ea91a8e0d491dc8cff09448f0467d8c1a3ef233ac5a50b8e0ed48074673825a04ac5cf46398b560e4420545f986fe130c54645e58b5223da2e2cd590c1a3d7a2e0d18704d90af615e8c5e893b050c165433783d63a2216ec5a9057212748af429d8c722fa46d98f21053a3f72165c33705960b72246c53f1b66160414e848c8b6f332c32544a9876e18fc22984a88b3712d434445998b32307c2df8c208b3316d42dc8c1c8b2f18fc25745898ea6055a2bfc8fb0bdd15b627b84788ad703fc0ee4553895e042489c437185f20bec14d83708a47106c221450b80920e0435d809a89b3003c2c1449d841e08442d490f2891b10dc2e7448b86322822224c31914050cce19989c6885735ec1e444258bca1992211c619059e0b346978ef487fb0a042a48f431b010f861c88ed287ab226c1ea8121024a233a1eac903023e2bf2059c0f701650eb62da90f887530f8c1e34235862a08d21d3cf3b08363b921a8c0f7065f015c057432d8a061eba189c62f18e24082188c43f0bbd0bce3b186f30bf2154a174c5a91ab50b9e1bf855085cb0e747c742df8a7e42f2157c54522310a661db8db2852b16bc13a42898b5217ba140c035004604ba12cc2590242048c4b34259932a047c580424f849e262c08f8af6849f0484091895c845f2f8c11784c709922f62038c09100e20a747c2423d92322f8211cc091085e336a117cbe317fe2f8c2628bda843b076407f835e84332fbc2848c02840f43f460241f1836a47d20c3c187123e241c25b891083ab070487b418d9ba6063470b81671b8906360b281631b85061e0c3910111fd061e2618b94830323bc47884c311f105e6306861b05f105ae72f8ddb02c238ea0afc2b906bd01ce0388072829b0e3c533414b8b5a157a0a4c60b0c1a30b20a2c6b10251050618c8af881b30cac5b540cb8bfe319205dc31b15a101fe0b885ee805707240cd815d22e9009e0e38520802716bc68f400f8c32182c17b4009883a06cc37e4007853e3382002c4012099000e001800501fe379c13e8deb04f2379413f8dfb04f6378c06280091bba001c6f7800f0d1615b42418149091e37d40c08df6801f001407f8de7000609f46f5827b1bc63e947d44007800609f46f582791bca09fc6fd827b1bc635ac33940038012001407380cb02f236fc00184d91bde003c660902f083a107c0038df71bf6378c24b802b1bd21c646f5400f80060b5c0078de31be610746fb84d91bde030c0048ddd000a039c06581791b7e40bc4e184971985003e6f9800789b237bc0bc8dbf083a107c6fb8dfb0afa052a001c003000e0d646f440078006001406781d50699000e0028597000a039c0bc8dbf00ca00246ee8deb035e001c7f990410dfa1a2c0018de305b6061a001c00302f236fc00780411bc207a400280cf044d003e0048ddd1bd606bc0bc8dbf00ca001407380070dfa1a2c06c4007800600246ee8deb000e378c16d87d8800f206c001cdeb000e378c013807f1bda004c0438de503e202246f880050196424c6f0800f00060b5c0048ddd035e039c0bc8dbf0176330c06c868b1f661c4c24183bd1bde1e446fb813f8a6205aa06cc1791b7e053400240bb828a26e48f3407f800a165c01380891be2021c6f2800519820014073807f0d261a5437786c31bf2177422182a907da092c3f6407f82f21b42013c0091bba06bc00280e702f236fc03286fd0d16009c03f82f31bcd01fe0048ddd035e05e46df800501ce032c0648013189e31346f482df05d201cc6f08041194d01ce0f48c9a804f03fc0024007801237746f581af000a039c0bc8dbf000e1622008c691222d001e16b80091bba37ac0d7800501ce05e46df8cc3198203fc6f380271bda0ef46f78007000600444358b38804f010c10f8ca70d1600447cc82188013001407f8281001237bc2528df7093637d40bc8dbf1bce009c6f181410e5a37cc20e852723f900266f380271bc609ec140848300121a2c7c58f991f9e086c00c83a88013004c0ea815702f236fc6f380271bc60a04241800501ce032c0648013189e313416b8643001237dc24f815f00f63784021820703de326c6f6400984f605e46df8005084e330479d81870012237436e40278026075471a8156800b06346f7822f000a10cc64e8df6800b08bc6f9818d1bde01cc0028de3004e05e46df81d5047237740d781a9036237ac6ef8df7195202343e78de51bf6176c05d813f198601fc298824e817706346f78027000a378c11782391bba06bc6f581d50352377c0468073036237dc3e78dfb1be6176c6548de5017609ec8c2821d0d161a4c7cc86ef1e660aa471b85630496378455180d8847302ec140421d82f236fc10e8026817708e46f5822f031a37bc03981d5017637740d481b11bbe37dc04687cf062102ee6f980bb031a) (q (ReplayFast.packedGroup 6 0x285406c82af81c603442e38cd081b30edc320832301b2186c17784b281b30c8c1118a1508ba15d42d8864706160edc15784b51006125406c8c3c907b08cc1394803844a190440a84b30b2a1ad68ef857b09b3197c2f742af876e20544aa86050c260aba22ec323044a28541db8641102a399c64e85950bd90c8e1db899f22e238c425a8647061619042c282f70b620362157d001045d01de50a82af077216c426c88e300ee13fc2cd82af0796400488e8efc80ef285415783b909b2238c2e485c700ee0c8c299836d991a44da191c6070c2a285440a81cb084a0a241914077942a0ee42e484d90aea0abc47186470616190403b865d0cc218741b6913b05f10db65838115019a1174011836d1b1501de50a88150772171c2e481cb055e13644718647061616c432086b505f2165478687bb100601dc1e446b58656116429a44d9942a0ee415785c90c8e0c2c26c82cf22761eec17a44d98c8e0c2c50a83b90b92171c2d882af0c82205417b82fb109244741958c8d08b312d45b543b9942a179c48f90bf0b5217b47bf83b9044a3ca21dcca150c8e0c2c2f6891f217e19042c1800f09b21ad2157c815076e135c1e583c512824004638883d00ee3bf401b83b908b20abc06780fd11f641541778c1880b309bc02c8270994b060c7bf4c9d8c2e15dc2594c9b82a604ba64ac223055e114c40a8153007240f4647481b8b0a206c7d64c8f9daa11ea646c0ff191746a429a4c71902a169c2bf8f4a98cb189482544a18c2e12848b84c618d5611fa05fc0bf183530ce2e383b50b09285661985931412191c50a4c51886e0a4c0724c258c8e318450d491d89f2186c5c383971849243e4878bfd09822472487c4c9097a243a627c12b0d5530ce6278c3289b31904148829309b1313e62881d3189d318618f8c8098a331445284c57844645c2628cc51173a2c7a3d4c5091a361ccc3d44a1586323202501ca03062e28523e9c12b0fa5314652388b10992189428186890bae3cd2627c64719020c7c50a45cf8c82160c8b883b50b9d3136368915898870d140724c3b8a1212f43444c338c8e3204616c3271269233e4678ec2984f13c461347d989a21f62613c4d10a692e562da8b9489db13ec2764bd1897a2f42611c453183130860db815c983f034407081d687e70fcc60f83f107de382a60fceab07ea38321f9ce0f1d760fcc7564c07980e069260ec26f04e603e416248dd83de365a3e9c7d311b91f1e3e987c692231f4c48848fb8fa623ea117c7d3045d1aae3e986aa8fdf1f4c3f747ed8fa61fb2339c7d30ce515fe3e9857e88471f4c21142398fa608e25cfc7d3173d30663e99114982b1f4c84940078fa6001a5a4c7d31691304e3e98c22980b1f4c8db49418fa6250259dc7d31675300e3e9901897ff1f4c8b14bef8fa645125c3c7d3170d2fae3e98d2e97d31f4c6454be38fa6337a406c7d3101907463e981d08d9b1f4c36641cb8fa6072a3e7c7d30f9d2f863e98f4497b71f4c78540e58fa6039201cc7d300712f663e98edc97a314048cc471f8e3e177a5e7c5f705cd1da62d7879e8be70dfc2fc85f10be61da42a84b8b898e2e2a276c0ab155e06941e784ec976f16bc0558272972b1a1462885e08e030f4c3804b8ba05a38122b6c1b5032e075a1c5c7d3011604dc01c8edd071615b25adc351033e04bc099810f1ec11ad61ad86b496a703fc5c54b4184463cfa587c10902b12c1e8a481588fbb0d8c1c047d38fba1f4a56bd1930bbd2b4625e8f3695673c6443c4aa589763cc2550cf990d162ce2546c41b07492a262c886270b6616da14ac0ab0529287e05b9120938f11d48a049c38a7242b24dcc4f10a69265e25c8f3092a325441938a82932b1434281817313310a5e14b877882330464844498b89f212022cec59d0bbd25fe305860d09be30b24bac54303d2156a4aec3f10dd51ec63d889d6923f197c2f3491981ea4174279819c92230234663486ba0ea21ac587490386322a2247fc3f500920d8c123920f070510a621483aa91f7190c2578f1f0c26186c11748ef89ba13c424048dd9dba11fa117d0d11b51061e11781868eeb304c60c8c170eea302a469d0d704e1233e76585db1d31232e2618a36813f027c39548c9872a0842460cbb7063e2c02450c4b9098628f244fc10921320562161c0ff06b60b0a44dc1bb0a69223e3138ccc80b30164108488d863a0c644b4414782ca32940a3488580f61c4c01f800290eb10c41f244a381e6128a439c72516a62a7a3e3c08f0f8d06fe24386a2830b06fc0c2486b8a1a2c1a2cec3ef0b392116193832520ad20f602a83a090733b3c75b8e84824b096444f812511a120ce20f8d869053021c13c8ff28fdf16b43f782091a5d206e30786190b05201e2188d8c8ff7115c09741c1a3e2185c4214189838206223fac43f0bc51fce26981328fe3022c13647ef8fde156208dc15302351fbe611820b0ac11fb610490088cfb05e414d867c846b03bc11a47db835606a4728424f849e23f409288c88efb1f6c3be88c08fb7047c0908aca8fb3114c63747af8f5e30cc090811f16051ebe48388a1024a234a3d0c2c504d91e462dc831086e318641b8478b898e2f3a3c3cc15098a2faa3bec77d12e6048c447477d824a047c46c4283850e0a0c739477b86160dc23bcc60f0c0e185430d91868ee7323c3b8c319064e) (ReplayFast.packedGroup 6 0x35141c48061170e14fc14f422f8a7e19043108815076e08bc1118db29007043c8a045cf804e14fc8fb83d0853f19041118b410b9e0a7c17b47c993b616444ef477b8d6a164411e46b59196295a246c48d1435122e2d687ec818f01b4063848a8ceb037c06682c0894322cc2c888b6891b164450b448b88ba16444c4445d8916277a114c4a10451031e01380c723160e7e2d683d0818f01b401380c70732117477e83bf073d1176013862100da14fc22e8815018e0e641c48b8700ee191c271851107960ed424686410b061576320917923ca2c1c900448d804e18840638399102a14fc1c4806d08ba01dc32384e30a222d247168641044600e489f811507a216b44a0830b06ba234c3b386ba818f009c036845d0a7e1904323855d09c60f340298efd018e2ab42c1445d8a7e190440a83b71b66088c22e8beb091a367222ec45d0ab9194e29f864112ea2d0421a8db2873f2ab47d8406d804e16941cf8e4b00da009c2d283d10c4220543f7801f0bde0aec77e864705d20c2c01485cd183d0e7e01385a500da17bc1e882bb05d220543f785e70846191c6a28641213619d4471839f0616001c157439f89ae42821abc01f073e200c1c68621102a156430b86110c163182039c12b1d1901b601385a50c4220541ab807300da0e548cb838d0c2e18443058c4f1d190ebe509831f13ad01ce0398647004e205421185a50c4215842ad83950c2e1844305899f075e01dc28c86530ef60c2c27181091c563b1c87d886b02462f72329c5a50ac20e5415e84e30a43392c2f38495886a44da1d7c99f0b4a26f4290435780e6009c2d2864700da0e548cb838d212e185c308860b0a860d5c44f847d096a26c41d7830b001e0cac8058b6a875f01b40138395232e185c2d2864700e60e3484b86110c160d5c15e8f0086af2054211862106ae1dea036c0730c8e009c2d2891d01a227dc03684e3226e0ebc450406d902a108c2d2864300da0c2c35a81530fde1f242f7406d81a20ecc89b86430b4a0ba462f85e716ae2a8c0b8843106ae194c24a806c93ef034401385a50c8e15844cf839907123bf44de84e311420f2a4dec0e101a220541d98bdb1b3926c61148e01208d01b6310881503de01b45f583c8933f169440a856122de2faa4aac15305fd247601380730a411b463688a2f099222a2368c4c322210d5e40a84230b4a1b4435a835718bd14862d28e4a89430a3c1374073804e16946a286412136238c29f918d102a108c3108647123a14841858029192e128462684e3030e01cc89f8115128314640c689408a43169433a82bd0392148248ec91d03b5250687d8ec6923b009c2d28675102a108c15e8521068a0ba42d28d45057a0e6484d820d12ea3c0490046538ca6317a47dcb6315bd238e1df80c71b65228636585e6913f0424097805d100521264ed881b864e24da3d2c64308a603f2368c8150da23bd40308b870f4a0bfa368c5a50c321b42401c8150ac2156c1cf8c128f4b16944ba8e011f3a0832368c54305fe380468285e88d6b0bec17c897522a9128629f86410c42205464b914700e612848934689870e2fba2cbc8150b5207442f740278b2e009c2cdca030b1e26222cbc459142915ee5fb8c008aef134c1d9913685df0c941774575a16a0f32290c81517c248140724027942a009c22cc2e907a30bbc18c83b9864a26c2177c9cb063626ba175d03b13a90abe32082f705f208940a78d70838b2a3c4eb40fd8c46187432e847a817f194c1e840278c8e285401383b90b9216c41858623102a02fc19581c501fa088c175834d055e2f6422c9000855f171c40a82af0af63dfc014823302e242ea07ec1c5102a285401386470a420ee42e385c9017e0cac2d8830b22e23f1430b81c3109205640848459079611ec07e91a8838b205450a8641004e191c29083b90b8e172405f830b0762238c77088490b2e0bea05fc815142a009c32385210772171c05f859b11c6088c2d882ef17b2071480042ef942a190401386470a420ee42e380bf0b360c2c47185750b620bbc17c86150d12071625a81c50aed1a263118815078a40041c38b4885df188c177857b0cba47a4014889f08fd166e32380270616190440a82f7133e0ec42cbc91d12e116063118bd9169115161cb83cd00a21202290c815076e114c269830b0b2e055429085c70b92039407d90a08a43114c2698955076e165c64a881a88bb031c1e442af8d6a17b20e2c68910d60366286850913ed01de4508a2b097a28ba013ca15055e036403b8f07004e036427f83b7038a186c17789bd0b2e16c42cd41c5876e009c06c80770c8228540e2858108ba1904323830b1f720be222ec225102a055424f849901ca1ad407e90a0838b03640138a150a8a12d422e84ff0c82191c18587a505f1009e06c80770c8e1b440138521038a44aa368c6410c8e0edc8b8899f224e11761db881502a612648008b9e81b301dc3208a150c8e0364271845d0b8e0ed461985450b0115de5078b6b066227f222ec0d900ee191c0c384e3061611742bb88e3240515de50a88150bda20348a645458aee15d41e590011e5a17b222ec0770c8e0364271830b030e358c6b08a150c8211742c186d10b9244ec17a81b7177d117676386410c32151400782fb037a070c73191eb02b23af408484e510d643ec715812314590c8e85b89dc81b3))) (q (ReplayFast.packedGroup 6 0x27e44fe830913fd0fee4e989dd13ae273c4ea830987a61c3a04fc4b300e6009c18485750b5a12346318d4503960dec1fd88c11896027a1fdc0270c4a12cc1fd864d0f2a1e4c399873d08da27a44548a2b0d8e28b2184c027096601cc2ba85ad091a467c0e58d450612230414c890f06f60db6343836c861312cc0138647061215d41d78e2d233e072c03b84e30a8a10fc7614545939e0c7c50641198cc6196c30e913f0231145e28b8a7706362b2a28bc325120512ce259851703a6052228bc0730a8a3092259c0730a2e254428b84b289db0dec276451780e6191c36780730c8e05246408545116e295c2648eed0f261cf42cd8a431e82145a2cdceed0f2a1ccc3158027128228dc32987b31811151632380731902164c22445178c56081c3ad44d789ae2da457144d7862e35e2259c593004e27ba254c5b50e7d0fee2c8807305c60fec459820c87f7135c85383b7155a44da0c9c4d30951052603985170f92145c4ee84b300e6009c3238c811c5a14fc4928149065227444e789af039616b44e98d4509720dec4cb89d50e6e0f4c36d8da503260fea0a4c62109ba13c458e8f69029215148ed451780e60c9c28b893b0b2224da28bc327096601cc3b884dd09e215142cd851712691dc62b18325064e01cc013859b126a248c0e585ad12dd166e2c9893a8a2f13743118b1d0a7e3da40a491da896701cc28b84b30b361f248cf88e28b371e64259c4b30b22206c28b84b30b3638b48cf918b0cc630dc1938325136a253421f89488b3712cc19385931269145e03987710b3601cc323892f0b3624944a7859b13ba12cc013832913ae273c4d7843f0396145c4e9494f8b361e62497ce2d190121164eb84c313a1166e03987710b360c9c25985931c5a24d22cdc0730ee20c9c2598593004e166c49a8845039601da2cdc02709660c9c19289270c5619343ca879d0e661be42cd894f0b5a351449681cb06f63cc4497494f936a34f44a6459b864e12cc2c98985134a10fc2cd4947864e251a4a4c327064a25244a78517126525be193892d125e24dc6728c4a92a3009c4fa48e59616130446848d3864e25ba3b8c7c90ee2164440d477180e61dc43e4479980e61b463238c808b3718ac326879d0df20c9c29689328a2f16d482f44b380e61dca1b6cbf308cd027e04f8bbc853318a43158b5083bf13c428b41cb876e082429f90a30531027e18f8b0a80e7027c0e5807303be234a1a7c4d31871089e1ca909683bf0f44174809f0b52462c2b18623004e191c18281cb09f225d42e481df0692354c2128ea10b52092c2ea8e95044e25440798e7703c209ec3cc41cb87a20ba44b8409f813e0f441b68fd90396166a144cbed0af5027e1b6818f07a2092c2ea80270c8e205417483050396239431087ef041200d411583e90966038c0708417069e00542e682890da242ac0ef8ea11d3e38241f880ed013e110a368c02701c603841a7854b212e1b440ef8ea31d4239dc73483c301b6373a472c1cb11a70f442cdc2e90b3512ce25981cb86da0f4440a89750b8e172414482bb11ca072c46948e587a225d42d882e911c9089e8e6822703d209ba4bacd2307a12546744805891cb077c5b546999632130c57d45978c56189c5ac436d87a20db406680d10b2d0db61e8836d01c20ba40eb428985120f421b6c36d07a211642d481df0bce16c43238b6b158e2392259c3d10b52392a1b6c3d10b52009c40a836d0fde007c7258209053238b48e6869918f90db61e885a91c96009c17483b709660db40ed44b38b5220540e880e50b92399c2c28547239a0162256c4ad077a12ca039c5a5102a13e48cb839506ae185c0398c12843308642818bf8928b3c9c1e448b3898e22ca471c8e31249250627c8516923b247418d831914dd247654283251569145e31f83b709a6114c2a9910683bf009c0ef436d876e135c28b836c91a712d4469807691c70ca418e8a70853318fc14c42ef85de248c19389ae91a70edc89b48cb8b5e2512456d11f073d227e562831916791fb63118c228dab0c9c493455d92a2157419489668ca7048c263864d09221e542a787331ba917ee4df832513b1173e61689d881f303e419742299a1208a2246c48d0f9115d64d99072891b0c7c246455d864a2542288ca8106362b52063c32506322a4a036caf113ba0f4c58a4027804e031c0368b1d072a13742ba446da18e22b45528a3a873f2a0c18d8ad8822b0c645c0406d80da009c08a87c9041a128426381230c4a19343ca8733092207f4236839f0ac1124632687950e661bcc2fd82d488db0dec236420d9466164451b4115804e0e7c2e780270a7e190403688151a8a01841c48b87041a1fb408a84b505c60edc22d8153095d0b8e1718a2b098222a2171c4b9098e22aa08ac6410b9e009c6a280610c4220541c4853f022a238c1bd8e2d092214441f483bd002a0b8c6d944919692112c7ab87950e66119c14fc9d1045f0c644fd420d9a8a018429f86410c4208344ba8b410ca636cc36a83b70ab9045640a80271a8a0e242e78061170e1904471853f00da188414f8beb092212d40148b49045e44fc08a818d115212e445544918c82173c0138d4500c22054036829f17d6238c01480271a8a20541c48b8706f614fc32080c70c422d24117913f022a2a5c0c683cb115222b445583a30c4a1434248429f902a) (q (ReplayFast.packedGroup 6 0xaf436e88888abf157c44f88af054601cc290864f0f361a14447879193ba0c9c4d689a713521e444c348af80e6148444f864f0f361a143ca8f7b05de16b4137823112be2564193893b127241dc49b489f857a1b74177488f9a8e1dca2cfc2a30b3d148644f85208abf14fc8fb82ee8a43223c2af82a30a4201cc2cfc965219a1dca2afc88f0a4201cc45785ad04de09d411886bb0abe423c29b87951ef625942cf8772915f2224447c88f113f0e543ff861702960bba447c2ef111e47dc308853311d5223e17785ad111e04cc79082b905460d744b287731c562a241ea488f98be01cc17785ad04de3c84118864f0f2a1ccc3b988bb111d1f0685390a105be2ab477e437986f202522dfc4f9003e04b4603455d864a22f205dcfc1017514f686b91f70412457400743298c4231642ad43119722005205dc0bb1159031e1948073018e0c445dc822703a62b0c44f853d06322cb459a8f47210d14f64cb855c8623031c2df83110b5a25f403987c112423c8418c853c8f83031c039897d0b7e2b0c44f864f0f3a1be42ae8319165a34f459a455d956e157455e45bf97720ba4188c91d018f25f41e88311044e031a288cba3171e2e642df8f08818f16b4063845c86232ee41e8897d0b5a0c44063c0730c56192c3cd86850baa3c84063431185d228dc5348a27149a41fc52b40c793121f0445740bb81760c641928a8f018e2a541888a868177277405d894b062214424cdc4f902961cf48c749998b5a150c60980a522f5265e27c8c3720d926460368dff162926162d6862111da18448fb497d91a60ca24a5ca7506362b22471ca7b06362b3a469c1d3177122762d2862111da18448b340bb817629f22aec6250c92331484342bd857a2d5484b432986521b542ae832997720ca415e909716aa1b74471455d865215745dc896f065201cc31586490f2a1ccc84b82e906f6252a2aecbb90a4312d484d85a5057a1482194c32911a625bc194855d1c4a2c022aec32913be0ca419389ad12ce0b1c039855d0b5a268c2278f151e4226aa194c329124e0c9c4e4432986520c9c4b7892d065218ac193897d13423f5c44e497d80e62ee432385b5060e46423eac5ad1e410ca65dc89dd00e618ac32587931dbe1e6c34283530fa21f5449283290cd642cc86685b5067a0cfc56b48d391a62b124a5c88b064e0c944a5497b924a25d618e89ca9297431c4a5453d957a2b1455b8ac113ba14f455d496f872a36d41774959939e277c4ee831113b5251e5808f4f1629223e4ee888f07aa2bf47a78b1291770c64193897d111e25ea444c889098e222e4a389589113222c19383251111222e45d8329111508866848221183925463c3832f019e09224a7c4bf19d5253685a83ca8f43023c04580c901aa1e824a4c02f00621522138c23302e209c24a0cbd518160f4c60b478383de28420e8c5a903a114f629e87828bf327ec50085f913f11e0e2d983d3087e1e0a497c9ed087e279a457ca091402281c502831113f11e663cc84c909822662455c8af099212f445548af947a1304457491b97f6130448d49238e6e0f4c5d040ad882a015c056840b01a23daa33dc67b081524865978b348ef7169c236464d8c9a1dec325490f980e02c40668f66920b038c7fa48df97ce2f923c3c8df04dd086610c82068af71e1c49042198af608642c68bec8af708642c6857a9183197432d801523d2230244bc89714d521ee43d89911c65059674081651c811fa63f48ca701d2383a481c9030ace15a475c49039cf6159474342559cca380c12a8e7291b73a9472682db1d052366486850d1229230620a8c68916f033c06f81d89167076406f82c0800700fc01e80029137123c75c4207a1fa081a44bca2907a6293a103cbfd0a1a081a449c0e32051224675c8e870ad23b3a369c6d30c951206278848118de306c897889b1ec920ce64c8b9f169105be20e816e90372f3c8d944ed9e9e431c08e84ec84e7023c04582728dcb14ec4a186e50f6d200e5b28ae083a3203c0e891f901c919ee6d183c68aa314ec2a8905b0cf51f4e2788c368f930dec08e898a8e030dfc38044b9912212e44494799912e12f44494771864a27723adc38f0f851cf6096812b18251b5e80386d68e4314248cd470fa216177a092c12504b22412188c5b306211b960fe837b06ad1b1e29e86348d0f2c24193899a8be7130c2f9467f81d219fa329c47110050b0e14882c28b47115439044a189423fea239c1a108e604ca2cdc65b096709d42e182728943007c372865d009e0144603402b834200aa248c065194505be078816e891b09fc419446d89ee24021fdc5ab08290db607b91ee86af2edc2d18aae861333544ee429f8b56156a14cc2990972131c46d429991b213045bc420d80be0e820e5d08f172a1e6a0a4c63f076e114c269913880c7029c031409f83fa440a03bc4e31d9101ce03984b307a208242d6807702921f240e5829912a218ac106809f116d0a663e480270b2227c43158a330942027e09184c7092242e404f41cb902a0e5427c838d06ae1f4c01c409f83962544106809f116d072e013859113e21284519809f8c56131c69a407780e6009c1e884b30396467c04f85ad0292074c03b8d4506f60a7c14c836d022b0454580429f804e12cc04f83d1039616b40a481d31c5a35141bd919f053e0fec18c8a071402) (ReplayFast.packedGroup 6 0x18841bc86648f871f0c009837b079e430a3e0cc751ea2253a100c9c50402277a23dc61b059a0b3c647847b0d1204ba390c72111451ea6167917682f305540dd817918811e866c183e88f33134c3448791825a0e5c746478ba27a41e23bec6170c36313239ec88d15b60c9c4c041fb83f611e21cecd010f0d018e1ce80628e430804452471f8a1a45f2387c54b127d1b765a389dc8237116c08d45d381be03842e9434d869a05e234cc08f0fe11a263448c048ca73d843fd814c8bf32ee40c0c07303011676119894487270e3c20641818bd6060427d81cf07a216bc0558647060e10541c98efd005235a452444b18dae1aaa184c5a71e79060602681fd0bd6167425a8309030232d42f8864b0f2a0bcc3e4917e83030c242ce86530d3212c40c04309861201322cec04d03fa194c34c864f0f2a1d8c3db85f906322dd45cb859d174d1b5e01b8d6c8d33074c2f545f9809a07f42fc41818c8e1e2c0c046538bd6191c2a5804d0c9a343415c80bb039e224c0038f9c8c9b083c02646498c8e152c64045eb977201cc2f54377871e306c3ff88ef06ee3d6420645eb85de423c3cd85eb0b5e25945ca87730bd616bc16f462b962a2c0458d84c318a5120626e84808bd701cc32485eb0c9a18ac2f081fd1dd20c9c29d89868c9b0c9c4b54649939e17ae03985eb064e1784184c1fd0c4a0c222fccee713b917ae31285e103fa01cc8478ee90f2a17dc29d87630de61d244ee896d0aaa3f6c0a5837b023a264c1a788ef134226744d38ad107de34ea290c52109651786026897089cf1434273446b86fe11aa2dbc8cd064e22622cfc01d01c915de4bf8f5e871712fc3d442af859e0aba1b8c0d10aed0cae02b838a8537015c5ad424f831e1df2110c18f049d0136039804d07a2092c1a9800f06560dc4110850308ba0a6c2ced08f0f361a1429ed0872105140e18c8a0084432e74281908f0f361a1418c82208a070c645b844b1a11e1e6c3428795029628bc258908f0f2a052c51a44b1a10e28da1b8c1d306e10cae1b883d10b520ae425885e50bd6005419590071dc512c62818371009a074c31284b08a070134007844889630c642fc4371847a013215ec7b716e90a6e84787931dbe1e6c3428625144e28943f287e30cd6433488685b50e1d052e3b1814a847b0c9c118c319125108a648d84bd09922432026c07304520f4484787950f361d8c7bd8685046208f41b889dd1a9e1edc02682bd08be0a6c5768af1221a16d4281871f20dd0a6e84787950ec6353c1bd8f7b0a761e6c342829b16363f4c3908b0a857b423c3ca87630f361a1415e89ce86e30f4411481d3046108f61e8823d04510c468038f08857b22fc15e908715f10b7e15c86d6857b2c6c2f98b008463423c3cd86850f2a1d8c11e89dd0a76353c1188f7b0ee60a6e2da859c847b0ae42d4908f0f361b5c4ee423192ae0c74564422980e60f44007908f0f361a1457782310452074c58c89dd210e2c7c2d482b90dba17941198b110bd60f4c2584231801e2bbc84787950e662bec1188b190d322c445c18c6507de431a118c1d30453003c4b042219726421c5cd41c3a10e27720a7c9bf0b2627120a5c37f103504661bf8554818f074c17740bb860e0d7a03bc22d05360d7a007c00f0faa16da007c3710176003c2db8077072a41a44cd4077823202ec03b800f00e6191c2e586b5047a0c2c2cf4077823216dc2d6800f0176031c039864700ee052c11086190c16150c185831105ee0a8c11440778b6e02ec323800f023201cc063862107321e848fb8077182504662db800f0176031c310864722ce203c3f7860b02320b7c0c34119801e16dc40787ef22ce02ec06380730c42191c03bc60b057a0c2c0a98076801f0dc427a80bb018e191c0078395163a30dc3ff830b081e05e433e913a801f178405d80c70c42191c2db85ad0232052c30c860b0a86088418582bd0386003c8ac814f046108a68ae826e82330dc42db80bb0c8e178427a80c7073234848fb8c1323ee182c2d6862106160af4110853d001e053c08c4221844208a22f0c89d06e116de05d85748abf41b419387988a43015c4a84371817625c216fc153057b0c2c1b841c38452190c1b8800f038608c68ae8119a19209ba05dc0c7057a02ec29f909f05be3c848fb86630cb60e241ca86410a7e18846908b49170e194c08c890f2181089e11182fe81770af41188395017616b44cd802f011645ea05dc231072a0af47e9822700e6074c45580ba8a23185c39e8e8c84630af403983d105d208c415189850b6e0af41e882e90462261415180730623193c3cd86850a2108c61e880c704620d0c2d681f904dd08c615e83d10b5a0c4411882b9054601cc2db823107a216b403982bd06220ae4327879b0d0a0a8c288c5110bc2148418c8b730fea239a290d0cd13b9144632787931dbe1e6c34287950e92148459385110632264458d43118c420c444764231857a0f442d6826f1a3a191c0e982e91a1208c406380730c9a18940c3855f0c9119362d6855b0c8618644aa89988b6f189411e86b50b7216da2afc79521063dec4c4907708b9148646f85e102290dc630b861106e10af64b785210c8e157c25a82bd21361f040c3459f8b723b3a15ec55f057a148403988890b3e1894326879b0d0a1e547bd85ad0d6a08f4039826f046241dc3c842bd8abe))))) (q (q (q (ReplayFast.packedGroup 6 0x1e041df84ae8f030dbc307861b05da044c25291388c33045c6e484a789060dbc06880cd019e1b3470187190d163ecc2538e410d4639840c281cf1fd1129e1b782ed022620b208bc48306de1864307861b1cfe034406780c919fa33fc73b80f71c0603ec5f18dc91cea09f42538e810f0206ac0d78e611c82129473d88050e321a2c7c58a8d234a0d8473e90af022e0fb446f480582ce1ef65548e1e8f03372401e808301ce329a253ce77019203440678be31cea09f407b8e0301f6372401e808301ce126472081af194d0dbe44b80fb1b92201474087bd1cfe03341b78e79094e05940b38f911c3e39ec2528b0e894f22fc06480d10f7a033c5f18e7501f6129c6e4436f917e032406887bd019e2f8c73a80fb1b920dbc253c781242d127e20c8e7c86df22fc06480d10f7a033c5f180fb1b9220147408e7f019a33f467f816502ce387c5878109094e127c1b786ab11bd22fe3de8e7f07da22fa466ccfd19fe199245dc3bf1cf5201607d80f71c0639fc4028e7b08361ef406880cf019237245f18e75119a22ea473c4830e49237e73a8e651146433c42948cd87da1ef407b8e031cfe22fe1f88e7d07ea471473c45c7883e171a402c7bd01a2125c40247bd9cfe034406680cf1d06107407d86cd01fe37247018e750f7a22ee73f80e71d0a1c4c2ee8cac8f7b1ef41ec8e7b019a033c0688e7f1d061b3470185271d020fd41de8e7887b3033406780d11cfe3a0c3668e0307b239f445d80cd019e03443668e0301fe39d43c080cd019e03443668e0301f63724375869b0a0340cc38943d99cfe03fc73a80cd019e03443668e0301f6372420e836707e222fc4ae869b0d2e3fb437d91a50a020f6245fc0cf0f011ef674180f71c0603ec45e87bd1cf922f607d8dc9007a39fc20e88b51cfe034445dc3ed07ea363473c48b9888222be1f68d8c9153177474248a39b92366c732487590ea3a1a44dc3bf1b91225e07b8e0290f70ef4740482582ce387a3decdc9007a39fc20e83f111691e06125825704a239945e28e728ebb0fb41f8875b87c639f23abd21710a6092c1288e650e8f2f2473947438932390239fcc9319221992208c0ab08211c7611c80128b3f172c767433785723e7414a83371a65156649689d1023e22a217ecb8705f913d630885ad0722156205fc0bf002912a67498f66857f0afc5d244958d9e3b3a15fc31916490a8e2e78a5f14a228fc15187571dbe12a452e42a394be294451f8509054628843a384bf11610a8e5288a3f0eb628c425b87c3148d0636766889b1c9d03564c785f90f5d008e29a86630bde0afc29a8f4b137213d439f818d078a0f8c24a81330bc20a8c07f82b9079a01d407a8efd00461c743d7830b10f63e5c71780d51c4d0afe29a818d092a198c2f78293079a03fc15f81cd0b3e3bf224ac435078906360c680d10929063629a86630bde3d2c29a84f5137204cc39f85e1052603fc89b8369077e1c740c6881501c906360e681b70616063445c473f9e96485464580ff0e7e0184403817107960a4c21a8743039a2ee23a1c78101ca0ba468b473f991605c41e6470f8a121d7439f47078c4e270c80246a98042478a33ec0871049171e2eb84428963083c52d8cf088e301cc7714455809a225a1a6c4510a1a1c1a184c4c50cf90a766a283bd053909360fe804c849301cc65a422980e64332113c61b0c1a089a001c003224107be2d285e71aea10c46c68ef4822f18740f7811718290896035808908423fca0e8c27b1ea503562a78a611da628a2018c0730bf2190401840a180c2016c2594031814216a4018830909f2188c06a864f0f2a1d8c0e8837b0447455c23f41d18aaa353c0fe89dd009a42da06ac5a909f2188c25a911b131630bc309837b11da3b5c11440a18612152c107804d0ae900c62a585f9061200c42388bb9025604b431182490b92171c0504031861217e427c854b0c8e00c423c861301aa01342f2820e81ab13e423c845508a6184c095812d0c460c2c3be8223044a2fbc78b80c901a635c41a64031825604b418485f90c46152c323846f03a2092418590bf0d7a00c433990d9007100c601880d501ae1aa2124c12b0c46013468690bf0961074631185f9025a04ac23783090a96191c2e485c701420c2c2e385c909f2188c2a586a9006e1b5c1248743019a3b840e8824d09a62c3a126c2f90c2a10947478e6d1d363a9c387824d19611d0e09684f90c46175477e8029084a375c7588e8f1cda3a6c0218279049a36f2354c46f0d52137483446a9825604b43118673170e00e45a4822322b625e480b40a1809a343410784b10dae0b748ad80a118850c2618486a91fde169c3a1833b1e5a17ba354c5a709f2188c309861b207e1ef42fc8bd90446444c87a86a8914322841e444bd897a3fda189c4b70a120c4a0a6c4dd0299227e1db863f0aa5227620c83ef0e4d22667d98f8b091e109c4b18f78911f38846e581611c89203e06a80c922ca203c162488d8ad61fee06f87fa911347347e5826c903727b40a18a3c8ff703fc162447d9fa211f23fac06500d63742031c12d00c5081e2ed82068efb18343be4237886e08da3f8ce7b084e3a0a3f7c0271dc51f96367833a8eeb25043ba47e3872a14442ac47c989be2a4233ec7c918a50d3633e834c8f933d447a747a98c861ea228ac51501c9046e167811a86f3) (q (ReplayFast.packedGroup 6 0x448c2e3402d9b92058472081b702ce3a0424d815d030a1eec742802719fa33fc3be8019011602741da82af0ae6203474385ed0bae319c5364025803233f467f80251c3e059c43d40259e1e0d4200cce03006e06d473081bb1d0602640168e41003239e46e4816502c2387c23a8107037239dc01280d30486019c0768cfd19fe0154099818f03420724443842516a639ca04cc0191cf2011e04e82f0806f00b47208025003239e47018037008e3a040b28dc91d0a0efc04c8c7b1ced026673d8489102a090c03380ed010606bc04c8e8318063a1c48192211fda10a204cce7b01da149c02a82a51cfa0fc477840558cce3a1a023c0191cf200940168e4100ce380c076809d19fa33fc1e18dc902c2387c7c08e77008e075c2b5856d031e06842988e610cca3a0c0838054808f006473c802d1c820f0c6e481611c3e11d402f804703a604e2023c025005a390467e809d003239e41e18dc902c2387c7c08e77035e019c70180ed19fe07640c78197190e398408380471d06015620e88871ce60a3412e8244808f03b4041809d077a39ec20d88871ce60a343e382391d0e39f414590e9197900de7c082f4805b00dc023802d1b91011e0db8159003e07da016c055006e380c01281b702b200b4121815d013a3a1401380471cfa04344818585057e196442a878a808f0fc40234055806e103c70f80191cf20ef404c4037836e006473c803704be387c02a849b01333a040b3889a80ab380c0db8037004a055c016824301da39ec03581b704be387c0228b2b1cc206440ab81010066015473b81ab110e39cc14680c880ab06dc0ab802d06b624144064037804a3e0440a8e03003239e401280370132063c70f80450f52120c0db8589059a062c1b4818505fa3a0402a81671b91062e7428815013a39ec76d8e7d17fe01546e4886312060436149843102ed026670f87a905ae06dc04e81d706a60d6c73b858903160b34730819121d6170c7394037803239e402f87a9004a205404c803702de3c9434491408133017c7c082fc804b04340c78e03013a006473c82f11b9200f473a80991cca00948678f3a813304340c78e03013a006473c82f11b9200f473a80ed00c21c4c346901d0cfe0264739824b21c9043673a88a9021905be08489c6821b3a1404e80191cf20bc473a80191cf2380c041809d1b9200f479d810d0d2a05fc1de86c30fe23e8c29281d9034e06e43f4827d1ced04366e48e8102ca0f2c0b3816f1c3e3a0c086840e811f1ad477b857a810303b46bb809a808f00f479d868d203a03b404d88b5031e32ca00cce0307ea0dec00c804701023e0404740818486372403283f501da020c67e8cff1f0239dc160824b153e1a7c80e86c30e4e110c29285d5111a02048e181a7036e438c72081650506058412e8e1f08e61992040c24b153e1a5c73b824319fa33fc0e48b3b062a0a0c145825d1d0e19946438c030862066c70f8e831cfa020473043159cee03b404186fd035e06ac72090671cc10b067c08e770486372403283f501da020c04e8315031e1e9c34b869f0d86110c2ea82c10cea09dc37e81af035639047b68e60862b3e0473b82431b9201941fa80ed0106027418a872b0e521b0c80e87a706de0e9c16082770dfa00240d781ab1d0639048d18e60874f090c076808319fa33fc1d38e8705161bf40d781ab1c822ac473043a798061094299802286df33f47c08e771b9201940418cff238647fc0d381b70cea39848c1816503220a2c70f8e8708e6109218ac727088614942ea88b2811f39dc046808f01223984739840d062a20da023c0191b9239d4701804707ea1a6c39686eb10a6215c12582511cca1d1c74340478a02372200cce0307ea01240fb801d003e014c0288e651c3e3a142a7836f1cea214c023869b003219b21b7c3f50092090c1b783a71cf61c241e0838508ca3a021d3c3f501da1a6c39687a70882063c0c8852503e239821b7c3f500920e8c1b188ff0706240c3828c031f163a0c392848f09060a5e3dd8e408487107c20e8e8718063a0a0fbc09d1df9051e1fa850a81cf08cc70140cd87ea39fa064c08304863a241258e8701320a2c874409d86de034406680cf0d9a03fc7018e75013a092c1288e7303ee090a04ec0c90d36033406780d10d9a380c07d8dc9007a39fc0738a9f12ba027473c88af1cf9032614b8e1f019a033c06886cd1c0603ec6e480c91d060dbc7f690330e3205840b38e411d02044c3dd8185090639ec1ec91a5028d0a5e0648e83155239840d6836f019a033c06886cd1c06020c07d8dc9007a03fc73a8e7f01923a0c20e87e904fa09e473b82971ce50ce68678a9e830b044c24d87ba828f22f473e40c98192447208bc3c11cf5032673f8483019239e408b80fb1b92481c3458f8b1f661c9473d84a51c82129c3518e771cc248243de411781f6120c0648e791cfe37240868e7b00860d8c1d3410d892e12940b240c9890639fc08680c50186106c73d83bd094a3a0472083bf1d0a39fc07380d1019a033c0648dc90d9a2f8c7018e75007a17740a38dbd020e092c1288e6120e239ca086c48306de39fc08b83391d02125c24c8e7b1c8204341e18dc910f23c6429886a31cc206140e79168821b0f0c1b78dc902c2387c08689c68673045c1b784b50c1e372430c816502ce0bb419c8e1e8c1f12d41b7860f0c36) (ReplayFast.packedGroup 6 0x1b0c03c806f082e107c3c680e51d0e172403982931d0a39d42ee8a6c80df205404e84471f46175c73a806f1d0d01e6740802d1c3e06ec7418163036e390201ec03d1cf2149473f85311d06107403c83c11b9101e600c920700921a5473e86c307fe1c9a024d2071a96227201ece791d0200b470f846500323a1477b8073120d00b6016803d009239e403c8e41021239fc098807d1f56372405b80cc80fb1f6420740799cfe057c6e4807d0216398405c8e7b009239e400c8cfd19fe01e4903841f0d163a1c7d9885909061a8a03ec0491cf201f401e802d013a33f467f80c11d0606ec2978e7f026242d46e480b700f2380c20f9049065e3a1c3c487c7199207ec19540c19552398403e8e81005a149400c809d090e06fc35f8f190d8a1a44265845f018200f400c8719019b04dc70140b9813a01f402483a30ebe0f1a024c04900fa057c1e54049913639fc0248e030eba02de00c87190d2a1b0c346901d01d200b42928441083e10647438e7d01221d5c1218e748093006473f83bf1b9203c402481650e59012601e8e7f013a0cbc016852501e2012203ec02d007a041a03cc03d005a149400c8131240e352c393403d807a067c701404987da100424f8440807b42d40248e79031e00b46e485251cfe00f47424075835200647d980790dfa1a740bd8277066a0b5c1a38e76807b00f4074801900be1c641f683f10d2a39f43618d8d100e105c74385d7088d012602480e9021d012603a8e41031e03340248019013a017c3868dc880eb065c730802d03a601240c78019019a026c34b8079118605ea02fc71901d22102021cdc9003201f2016c04300ea39e402f8d73102a390405b894d1cfe01d473c816f017200b474184330276120c78340b98032031405c841f083610ec21e82431d0e39ec73a83bf1b921ce43468693203a1bbc3ab82a9040a380a0b7c0b71d0a3bdc0398a58827700b474181bb00ea39e473f8019013a0efc2198dc9102a03c40728277193e0612016c043027639040848075005904ee73f80b71d0204ec6e4818b02dd04ee05b8e81090e04ec73f852709fe01d473c8019077e12ac485416f803205ba0c5c0191f6606fc0c2caa91cc105be07882ac80eb043c05b837b00ea0f320b3cdc9003205968199130826302741f683f5065e380a05bce7f0086006404e80b71cf2017c1e183bd1b9239ec0b2817f02623bec74181011c82123c5598f7882cb39fc6e480f11cf600640c7819f1c0600f438c868b0d1a407404d8cbd07da39f40b78e41113204e68e28e82816f02dc087d0b51b9102de02181330032063c0cf88011c05011e2938e8308663c1a021c0b30086195c05b8139072a3a1473f8019008e0f2c850816507c639f41f8810e808f010c05b80470271059647988f90b1e23d209cce811cfe006473c83cd078a0f8c73e83ef11e2149c74181bb0866146c7e991f4816f202c05940439cfe117c04e847508de39e426980b707da010c060c75f1b91010e00c8cfd19fe03c402192070d1a1a5435286c30fba0e041c28e7b06c20d9473e8e850122368c2e3854f1d0e399442c85790d5502de23a8e791cfe117c00c80c11cf60d8c09c815f1b92010c05b920682bf02743af413988ea39e41fa810f86a2380a060c4df08ea39e474280c107de1d6a060c01900e623e205ed20707de0d9405bcdb90d1902ce00c851921f63a0a04ccbf50bf20a22016d1411cf10096099812f021e11e200cce7f003200941198dc8804b00940168019013a02640ec853309e63a041978824813300b400c8cff037206dc09c8e4103b605841af89e51c3d009601680251cf6106c00c809d19fa33fc04c85250272075c06980bd1b9202dc059809d005a026409c81d7017a02dc060835319fe33f400c80d3049619943c482691cea44b44514139803208cc0db8e41005a37240b281611c3e041e26e8132817b0264292802d004a39ec20d801919fa33fc0e680d31b9203c405e80b39eb202cc8158e1f07da007c02d8161088239e4720872d06c605647f68483074902f667f8cfd003200b40698dc901e20d4c0128e7b083601ac3c486651cca098c13480bc81a703d477c905c8133006411980251cf6027401681d9036e39040dd8e83091e06d47308085037239dc0d38f1d03b622dc20d806b003233fc6e480f102c2387c1a88f5913ca0fb40af8e75091a09f47438ff30ba23fb48ce402d804a39ec20d806b003202740cf81990346387c730802d1b9205840b38e411d0206dc04c81dd01a603241e440d3835a3a0c24c851881930d4c6e480f119fa33fc332805b013a1d942048e651a06322413180bd9cea474473940998032067c70f802d1b92059c74080f1033239840d180251cf6106c035809d19fa33fc2988e830cca06b404c8e7900b61d942048c890162228c73a8263206620a4739409980320664730819f1c3e00b46e481671d0214c474181ad0a4a058472081b7007e009408280851cf60d8c078841b00f6329c45a84910d2a09dc1f78b4b0d861b3473e8447086216ec743402d84660062012c0190466006467e8cff1b9200940168e1f06a23d642d7809900ae43b204cc1651ffe00da02ac2831b4d00de7ac8057033e0d4405e819c805b37240128e7901e205840b38e411d02126c3dd81bd006a3984742802d1096368c3658e831cfa3a1c27283ef0f9a))) (q (ReplayFast.packedGroup 6 0x39ec210806b011200648b08f7909123a0c74081bb0786372401f9121019201d43454005902a02742ee85d71cea314474340039cfe01f400c80051cf200246e492070d2a1b0c3458f8b206603c403280110006380c01a8247008a39043dd81bd036e007c7308085009e06b401e404f8836024404e8ff304ee03942188e870cfa16ec13f8e730a4639d41f68ce6808b106c01a8011008600640028e7900123724903868b1f6640cc0788065013a3de4741853103aa08e47308277010a06a47f94043805a387c0808103052d00460028e7900320044345920700123722008c483000a39e401a8f8b1f661c9473d849701723a0a004c0e70007001473c802d1c3e00242418003002239ec73f800b01da0fd4392841b031e06447f68e610e5a40440f8401180060f0401a40038012024c0028e79006a00646e480e90006125c74180b91e320042001cdc90906001473c8035005a387c00c8e7b00061a2c7c58fb30ff2030c3f891610e8500260168e1f001239840c8800a801300d40de8e41027e3a0c0d8802d1c3e040c0338083000a39e40258019013a39fc0768009083a39ec2168911078209dc7d780428013106c7bc848f0d7e43c43fc4005806a00b470f8019000a380c00483bd1cf639fc00580ed032239841e18dc900061a2c0de8e41113200f609f8e82806b01140378035077e39e201ac03d031e011401a8e6100f23a0c0168e1f020a017c7018e8100321e3c04086ac807b01bc02f8e03008a013c03c8e831d0200b470f8019013a02bc2008a671cfe39e42938465011e132c2418487007a3c0c720408f805a387c3a080819f66058c040406f80be380c022804f00f23a0c740802d1c3e027473d848500de02bc1f684011cfe39e4392920f234101be03c8e831d0239ec0168e1f006a3984082805f1c0600640c7806f000a39e2022c0791d060f3c0228e7e810308ec7204079a1a6017c70184050806233201ac0791d0602040c787c5006a19ba040ce7f1d02017c70180791d0610bc6c88e79005a387c00c90671c82040c3c786ad1f1646ac03ecf271cf501e602f8e03033201e402f8e03079e39fc0228e810a4e13fc0168e1f01ea10042018e7914ce119429a898c80f339fc02f8e03031e0f3c02280f5080641742d788cc808b3724078804480bf00b470f8195001501167408e7d005a387c6e4803f003239fc293841d22423dc434586951f161b0c22083ed00f2017c02240799f1639f421684311cf63a1c24285b90851017e7408e7f0a4e372420e8019005a387c01f91210d2a1b0c45c40459cf21b9c1f18e7a802f2784890400b8032005c0478061016e37240058e750e46092c04d400b816e02041258dc9002e023c030802d1c3e01e40828e61011a040c720800b020201f473f80ed008a006404e805f0e320fb41f890331cfa0dac5ff90af03d63a0c739841d021a0b0c7438e77036619f205bc017011e018477f408f802e3f0c03e808f0103372400c872280f301e404083cb005a387c0228019018202040838dc8813709448728e72811f092c049809d016e2ecc12a4081802e0efc73f801700f23a04060802d1c3e011400c8e7b01020fb404781290d661b148e28e83090a149c265408f9cfe01f403c80c1002e0dac04083ed011e3a1404d85d710e9026e73f8e7b083603b40168e1f008a0064223872d0f461caa047c45f1d02149421f808e810339fc73d841b00f23a0406080ed005a387c0228019013a026c040869b0d3e3fb435886c30252110429384b71d060eac11c8e850bba240c1498e74818301e473f80ed005a387c02280191cfa0fc404d869b0d6204a400b8019005a387c0228e7f1d0239f41f8805f1b9203b404d869f0d86106422084b71db622ea03cc0c11b9239fc076802d1c3e01140498019000601e439140c18786005e73f8e790f4e1a6c3588fed003220046e4802d1c3e01140668e81002e118c0848127022e1e9c34d87091fda1a5c1fa808300d603041b18725048e0e0c338863303fe163416487ca821300b470f8103020a3904730876f037a239c73d40178f4e1a6c35880ed008a051c00b8128819b1e9c34d86b101da11943c78017028d01f673f80ed005a387c022801900fa3a040668e7908ca1e9c0a3869b002e0512066c5d51cfe00b470f8045019a39f41f8841901010336066889b005a387c0228019020f0ffc02f40cd80fa175473f802d1c3e011473d841b01020fb41f88e7d06d642bc73f8e7b08363a042ea8019013a3a0c2938f7105e23722060c41b019901f603e81170baa39fc0168e1f008a106c0608e79019b0fd404040c1878601f673f802d1c3e011400c8dc9100239e438c805f0d160fb41f88e7d00120ef473d81390032226472087bb022201f205cc02d1c3e0064241849b118e390205bcdc91cca00648998e7480130dac24180910032027404183bd078639ec6e487f51cfe3a1407887190836059c345872d1f160e941d58017120602dc2188e4109323a0c0bb800704ee002473b40b7803221e478c841b012200b470f809d24123de473b8e83047242bc3e7829107da3a1c11f8e7480fb0fd473c80ed005a387c7308191020a011400c809d05e23724391912100f31a34357885a80df1b9c865878e807b00f41df803d1cfe3724078802d1c3e00fc2928019013a0ef48908e851dee1a2c34a88151f66) (q (ReplayFast.packedGroup 6 0x280c02281d30b6e13043434045808a040c03981070982114446c8f2b015e2382083c9dd06322e12082c1d31531011629d82e3096a01cc022810509f2189484782490f2a1e4c3b1855105a241b2082c55f008b0b8c0828625008904161bd848082072fc4260891481eb114c2a940f19c0e2352076c9dd00e61eda075cb4f01e603ac6e040e983a62802007c1c1001d039e2ac81210246249206ec8a50632229a069c6e90bf9033e2d289d120160c4a066c121061103267e38888818706e40bc4075822601d2060c54718ad02f600c8b28817318bc1c540b7804e423a059c50313ad00b67a6802d07c102be84787950e920c3a04fc24d04910276229879881373b3c0368d5e805b0e44716802c80ef3f2c03b40958b721644829409381d232ac44240918b6a1c3a047ced91e8102362d287e281031574452407d849a1eda012c39509e22c7426e805d004901e62da89dc80eb0b840ad406fa0b2156a011c5a50c42008c299901b00de01e4332913b00e901e603785a5004617bc299837880eb07bc00a406f8b4a008c2f3901b0bde14cc037862100f21bdc0e98665215201d4882407989ea23aa011c5a50c42008c297857f0bde179c04880950849008e2d280230bcd01d67c08015086247a2037c5a50bce0ca4299852f004501b6481883880cb296c66e405f8e4222c202ac4fb0b5e1042027c3b70c7e052426991b4809712fc28490fe809313e461b40439a5a3f5201ad04f073631242884019873e00d45808019009216c436e804306f6312c8538b0a809301cc84787931dbe2b6458a84711e120cc458d804915c5010e00c85ad1a8a1b7200cc6d100862c6c58f8035160201242ba88d1098e2e2c3278af10f2a1ccc3a4801880932c543128035160223447ae81d3024900664688b15128e006412c4043808601cc01a8b0109862c7c32787951ef61d8c2f98af113ba14ec3db8d4f03fa0dec4c183571535010e01a8b010986149458f8181004e193c3ce86f90c5500d63b98043163e13e401a8c37161500d601a8b1b115a30ec8cf86dc808700d458d80431616234426486490c9e1e7437c852b09fe3f4c0c9837b10fe2c8a021c03516362f4458a4035806a23940218b1f0fb20dec312804793ba0116039894280871f4c4728035806a18940218b1f0bf2009c26b804d013e2772021cf570f2a3dec01a89dd00da29cc591919f073d00d601a8772807b18a403984bd079e3ce201ac073211e1e547bd87630c4a277401a8b1f0f6e1b9410040359fb222b2016cc5f02e2169477a90ef06ea228200dc4df1a15006622784ec802f189c3698570800b00147d0401182822df2005c1b923e900263508712800f002475b8890800b16e42da8a628007033c149885e800300141f6800b1cf2000473f80031cfa0fc470186bb19fe0da402d8019001237240168e1f007e03c4890868d0d5e063c35c8e61020a04a422f836d0741001600c80091b9200b470f803f1cfe03c489086950d86000c73e84191d0a001c74084410886149c74181bb0009002e0038e81005a387c0048dc9007e000c73e801908ca02f473f4007805a387c0048dc9007e00040018e7d0112006404e83bd1cfe3a1473c80f1240e01241f7881506ca3bbc34586950a9e1bec3618e650f9a128c2e38e751d0e435433c8435000e3a0c73b850500a9002600083bf00123a0473f8001000639f40168e1f003239e4025836507de11941c0870b0d4e3a1403984cf099a1494241804680130f04000c011031e002c7018e7f0002002407880168013000c73e80091cf6469487886950022063c0058e03000200b470f801916c2005e11d8dc8802300240008e7b000639f40168e1f003239fc0088f031b9200fc0788016802339fc0048e7b000639f467e8cff0a4a004400d8e0301da0fc4906401b81ea034c2038918802339fc0018e7d1cf6108401a8dc8801300040db809d001207640088009090600040db8cfd19fe05743be801a806b000c73e802d1c3e006401f80f10092448473c86950d8611041f683f10d76380a00dc02d1f6e3a040db8e1f003202740eb815d037a2a4473087af097224240b98298802300242418001036e000c73e802d1c3e006404e81bd02fe07647308e8309ca225426e82208013120c00080031cfa00b470f8019031e00246e4803f0022010c0de8e61016614c47418e7f035a1394078917280230f2c004c48301ba000673d809d1c820024000848f09123a0c740817f031e08cc0058e028003000472080031cfa39ec8d2802d1c3e040c0018e7d06ce108400c809d0e221c545558f1907b61f9c7bc86a324120b5c7418e611cee02343e78b5d10ed00267208e7b000639f40168e1f0032372401f801100124692008cdc90002390473d8483091e12247418e810a6206ec0168e1f007e000c73e8e7b06ce108400c8e7f01e2448434586951f161bec36191d707b6110c2d990dd1d0d000672080011cfd002638a90f11e321a5450f916080030fb40168e1f0206000c73e8e7b06ce01ac0448019013a0fc41f78e031cf2016c35d8d030d72063c0d18e610352002407880f31b9239d41e1825b04ca3a047398e65091200040f2801a801306a40168e1f020639ec0018e7d00121adc5e68f95044a05f413b84e51d0606ec36684371d0e09fc1428e7504b639ca004c1a9005a387c08180031cfa) (ReplayFast.packedGroup 6 0x28638d85e08137134c00e80251a5100ce2698033214a0f32036c8a513ae02f426488ce806700740508d29003a202c1a78fd301360284269828100da0f8c85783e5075200cc255406d81f2178403640a181360d3c26982b70ebe0f3204dcebf0cc6202c1a7835104e901b618283f3145100ce068870c803f134c00e880b0cba3afc826801506921b04449860908a6185430880fd1ed2227c07a9153077e3e743f2401d88a6190c05080c30222007440584d3003e0e1c019861101fa0fa400a809b0c861e1403684ad05f612bc21981c70e36147c04ec1d3061501b6030864300d9026e0308643012e01b60a98eff022d00ce00e86230142044400f864308a6237200fcebf069e3f4c32e805d106a0ff426984531936025a00ec1110142190c229862300da0074017808b1292166c30e401d80da007c7e9838708a61e44019812b003a030c32186230072026c68481f30616196c41e80288137114c00f87911fa60e1c019812b00720074269880b018602843218623013612b46a08a9d07c602746808bd721920a6c136409b803a030c0508643224e202c00f8fd3238a114c3c88387006604ac01c806d003a134c08880c30142190c3118155094a0274680864306162f5c86491c10d9e026a04ec117002a3b84386406d803e3f4c1c384530f2200cc095806d018200e2036c01d101e1a6200fc03309a6114c0368479191e007a036c0331016190c22986230cc61974086403389a6202c08880a10c86114c311910702160d3c3d2911b0cc619741cb803304e61fb4087401d89a6202c08880a10c86114c311801d01ae20d403691070216446c331810e80db114c32180d7003a0444050883512920ff404e81f509a601b417f84af139a0d141d9811e80db188c06b8643101602843d08453003a044441a894907fa0274680871703ea030c0aa81cf00da0ecc59d80e5068603ba036c80b009a01b206bc4d31016028432184530cb6184432e827301fa11e4647904d003e00540958d13068a0d0c28a90df0e1a045a00ec4d3101602843218453012e064c0a9801d0c2203f4869811301f61c3200ec4d308a6025c0a9880b0142190c3118c990d7a046c00e809d1066323c331810c803b134c229809702aa054c0c9801d01ae04bc08fc1d30a3d046e883834f0cc60e5c13980388137172c04d406d8b960afc0368a6508aa0c2a08bc11306d641f2086c10d0a41044e0148f750029044622986430dc60e5426987ff1fa6044441890df03762732088c3951fa61b8c40580a1022220d42a185ad0a41044632e8c36803f007c097410f8a921e0c086c0210739030e26a86430d0502a636b84b281430b3406180a909a60282054c4530b5e02a4172805d096502862298c8f0cc613e40508c390cee1482061c81501861344278847a81870b3440a80c3013a076a061c61511960b3408780c311ee22dc3bc82110f0d030e40a8111059a0b3c01c8663022604bc78e810d06e6030c28f8f4882272054166809c8223043c16682cf102a00e430a88cb0c860d7436b81110cc602742298623025e22dc23f86bb0b81044616686150c86114c31188f700b222dc8c3410f8b5a205416782cd071a00e2086c15505da0b8410e410b870e0d3a019c01f0236190c22d8153031212b200fc01f0066042c464813282171fcc099838f0bc21b0439e410982460372060c3b70181041e6418c850cc903be2e582a0819f06ec8fa40c9893a29ba058c14305962b4a03ad0db00ea1872012c10701ba02c40678025097e032427b8f610c261da41bb895e819303244ea80c90162249454889c9019e041c34089db0aee276429c8451021614346b389ca81932a4408380cf0d02042c2bb80b101920c9c1638935126e24ac49889390a720f4c1a640c981622a4436a40258192044406780ef01620a04354810709062a448de80dd0d0208ac08689c913b6050c7218113004a0fa472a40ef9196184c6ac40c98212041c77b80cf01ba043c07781431c32047c4ea8451022232bc4658a9106b2394431b80b10aee1a044ec89db0a7211f41bd83970d760b74064845d1c86163416c8760822715a42b38e530d963972088c0b105dd043e05880e784622492067c0dd0162039c099810709062a44067810d1392050c6108e18821b02c411e4109820e120c5488c20819f0374058810709763112058c10701ba02c425f81d3016502c605885771dee042408380dd152227240a180b109060d7461081d31c92275c06e89c90286274472d8313019e176422e4109845e2a44083810901b9042e319863713e1042618c81030286278a081c12302d23f52077ca91021102c677b810301ba041c2418a910c3e0d4c1ac835d184207240e781d3016203bc0a18109a0862722077c24b031e32bc7288e4904fa03bc71f90a51b8e04243a28dfc821309ac3b340ef84fa32bc0c780dd0eaa37f4119819f03321d9c1318dc71c7a08d444740b1890630840c780dd041e042471f8e511c921ec413e87551bfa08cc0cc80b11b8e38f401d80ef010a1f6c65384170a0e146c72c410982862472081c61f020629241e841078d82274c18c89fc820b0b9c2fb846a8207182434140af84661dfc13a40459f9232da012c3eb13b9003e45582e3008a003c25a84f11ed223aa007c4b5001e009406e84c1015e074c19040af864a0c7c0824045808a)))) (q (q (ReplayFast.packedGroup 6 0xa3c15880030616030a032c621041e01941ae8e1480bf187c49e40378c3e28a2009c01301de017a009cbb906ba017c01b8bb90cc21884301861f0c46197c6b4802700ca060c15b8c8114720edc84e80dd0246041c0998fa7039201c400990b508550196310861f041e019201bc037017e2ee201bc05f0c0600dc4289094806f03c420b80e100be0edc5dc82b70562158c24186610c42180c2ff861f0c46197c302830701ba355c61a809b07561c447ca835b1aa203d465080971f1a058411b842f0e3a041c0ba8fa7041a00da07ac09b031e1984595815704be32fc08081a51022096c68c40f197721fdc30f8b3b060e072404dc6610c42187c311865f0266026a077c6032129035e65b8123020d033e65287fa818717fc303861f05220a4c17b8b3f0b3235f202fc05f0c42187c36780c300be033a06ac6210c3e12c2067c61f0b9616646dd40c380be01cc002c5cb000a36ea05dca5b18f1026e06a810680bf2ee430f86210306083c15a805f14b633bc66e405f830602fc310820f004e33c40c180bf0c46017c27489d080bf009c16b80bb1a1e060c310805f098e0d4c06187ab16d606cc1438b310db2026c8848341135d030e2d8891e817f187c310820f060e337452d81810bf502ee682828f045a060c05f8027017502fe0c186210c3e296c70a835d19b902ee1478cef1ad1025626287c280ff04843e0406f8166280c0138cf30be61512016cb6d06322b9a00dc3d10b5a01fc2b0801b005a0e643c3806f0b5a01fc2b0861104120db4364407f98be0aec037853f0a82082c2ab8f4d0186362a037c0bb0b5a01bc8e7855b00fe00b404a8c0f18be1e7c40388d7017d02ee2bb85ad0ab6008c174906900fe188405d83031a4e00a46078c5f2036174c79440bb9fb23d3401185ad0ab6473c03f82e906f607f405d86210c7a1a0c1c48423096a303c62f83e90b62099405f861d0896037467984670e761ccc37a87590a5621ac09182d50bea0cb47f140c38d96303a05dc023016502560118577005a13f200bc5b90b1a14e416b80b7002e18b404a901f0fde1e6c0e886df0d0a41042b79051083603cc04440a18b0645e458340918b5645aa041c0832325023e041813c8113020c433408781063fca03bc0830555013e0418f6280573f844ee401b841216940fc8e89056617a2005c9bb11c500267f18ace800f021c69382e9000e11742e5808e800f195404380070016349c17482b703ce172c1ad8e0700ee0004027863b1842006c2b38dd91c9e3a447548e1305b6002200dc655004a021c003800b04ce182430f86650a663c44703863b1842182c69382e90b960d6c03b804f102a006c2458473005647fc8ba401b804a137c299861f0dae11cc66983d5149208641f4801b18ee236c70880f08017349c32a860b0c76009417491f708ba030415184df0b1a03745208a3314a6276c09180b8800f013c04386550c1618ec70380251a4e0ba412583c3184201dc85290b523ee137c32c83c100160ac40488001019e3c742e8800701120f5470e8e290e9e389a048c35b000220540e491290a32086420b88db1d4a3abc3a88eb4801703ec77e90a506be02bc136800b0cc62d747fc408f811e3a742ee8ec4811f175c2ec8e96811306347598e131d8a21cc75c404f84660ba469386550c12021c22e80c10c1618ec703861f1842037402781c903720d7c13291f705461634424404f81ee07640d18767033e23ac134804f0b96146410c85d902d5021e69382e9000a167a042c43f0121020e0478083010a189404740858c9601cc0474083810602143ca8f7b018602ea042c7950e92021404480870632023c32380bd00461e5418c89d70e9202140448c2b1039021e4268023140230ac41d40839772021c3ca80ef011e0604441808f0302035c125879501de1e5c4ee86210142020c47687ac81071e5437f8089010621f41fc87ad1fb2217206bc79501ae03be7bd8fcc81af1dc440440c396ce035a043c0870f2a1d2407780c310f903be3a487be810f023c04480870b4202da061c085011221c45af84ef09d6219443684ff184d023e04780c281af420442340c38eee205c18b8812817720fc18c881e8143022404180870b1602ec62d80a118d502ee835858a811f023c05d80c189c20092050cfeb0951023e050808f0177208c18c884e811f02ec06180d70182030c012808909be136c4308e07011e20aa06bc02509be2062061c261004a12d40428089010e2d7c6d2874d06f61b8406189dd16ce207c3fe8d451041030e044808516be1d2c39a87b301830c643da40bb903a0c6441d40a1910221bc01284b51c0e20bc4eb80a110d2135400887b9024630a2050c025096a021428684930f71026e192806d8636272a027ce231c8e05846e640338686310a00fc01d003e064c0ef8149009e05441b8851e803f007c04d801d177201b40c0873c803f007c2f2809b003a2ee4036818100660e542cc85cb060e1252036cbb905d200cc1ca84d308a601b488d85ce80db172c5dc809b00660e5400f880b003a188c23b806d060e1b3c7678599104e0132036c0c1013600cc1ca880b0eea02840198395018201cc04d801d0b2e192c3ca86f3023a172c5dc84d3039e0a6c05d889306b22fa4136806d03fa0c647ed8b36814300cc04d83950182202c0508774818300cc1ca88d30b9d) (q (ReplayFast.packedGroup 6 0xe3c4a2840c80b301641c78233081a47ac85a85a280b308cc0688efd0b7e0bba029c7c90ae901463ce86f918a602ca021c04300a601441198efd0ef62ab2029c043071e0f247938f590725010e000838f09ee202c23f85a30c1a184c30b861b21ea444c1c9823307921b2c1da857d23ca02847be40418c362e1c02b8f8e807f018c339858080772c3c0ac845708fd00ae0008664802f000481b821280130ae42d48311000b00147a68008801711340698fd48013001400484e11dee002400284e1004a449418140098016002458289d7114a2aec24e8ace8013002c0048319166500260028009004a137c51d80d90c62001401284b5002e004448981430085005e00b907b01b9005e47e849d16f500260058519001200145dd8bc115c22d0c28488e9097e050c6d88cf309be308472c400b801200140058e0711d1002e00480170056002c2848bc0805700240158004802f002400280170057381c5dd4017801200140058bc115c2005c4db8adc802f12fc7828dac8017381c0024009863e3f9a002c0050012001418b8802800b2c5c01d81810016005c22e8b17007600fc00283370076002c29c809f162d002e029800b162e00ec0c080b70f2a1d8c0138005005601340fe87b7182230345e9803102962f7a015c041162e00ec0c080b70f2a3dec3b180270c4a0014372802a80a701040058b170076060405b87951ef61d8c0138625000a2c4c58a803115ee22945c58aeb0dca2772020cb17007600fe01f81808017002c58b803b000a292c0c080b70f2a1d8c01387b700aa093201fc0b70f2a1d8c01382eb0f6e2a9c076403b8076002c0028fd9007e014c18c804080a72c5c039908f0f361a1400289dd15d6421c0e989d6808300140e980051fb22dbc5008b1700e6423c3cd8685007e421c5c6403f85d22c5418c8b8e80772e2418c8b10806f423c3c98edf0f361a14312866b04524214859833f067a020a009c5ad053a0092002c00506323c8a002c977064e2b3a001c0f30a59000600086210cbe000c029820f168a07ac13840038076000400186610c42187c32f8005078608cc13a841514b6315401b4005802600fc23084830076001430f86230f5e061c30f809c807f00ec00080030c42187c32f8ced14b608cc13a4013800242d432f8003002609d401d86210c3e02ea01dc005000203ec00186610c42187c32f80af04660bc418584150c99004e1198000800b35a40018d311aba1774002845c80030004002c00309b100060098003000a158c02080011862345467c88c51e663e6434580030c42188c53f807b19b200ec01f8fc9026a31fa000c041000a158c00980030c42197c032820f1f92092c02c802103c2016c46280011a0e09ec90890411f321bb434582a706a60172000c003118a197c310820f00b20784010824b1f9211742b186610c461774000835300be01ec01f81350e7d017e34586931f321bbc90882a704f233d2000c61f0cbe000c310820f00b207840108fc90ac601743458f9924220c2c000405d8c4601ec01f81351f3d016e038845c8083010487381eb168a018402e803b0c42083c12580130006117402d80eb00e2017c6838c6d04f601ec04986930dde3dca02fc5dd1b12087c346901d153e31ca02dc0031a7e30c462e8d370672087a020c0050ac6004c00186210c0617fc30f86230cbe11740328d3f1862336467c804103c6161c02f8d49049609d40778d9b01b60ec434585930a9e3e6451c8a451a6e086c02d83bd018a0e846a183ed096e22d2032c45d00ca01c661f85dd188d0196009845d00ca341c2ee8d0e80cb001422e80650082158c550921280cb33a42ee8cf080bf00142b180130006180c2ff85830b0e117402f80650bba30fc6838ce9118a090490940658c3e188422e85750006198432f8cd914b619342c986f1081601c41de8d4280bf180c2ff8013000a160c2d880030ac6311c6a48dab1a1e33c406a88c52426410477187ab083a0222002c61f0c421b3c00240138006188430f865f042e017c3678d091a9236ac009806519e209bc52d89c5138226fc2ed870680cb000c310865f03d20192009c6210496083c009405f80be311c02f8097013618842ba820f0ac6409c2d88dab1b2a0354678841b009a01041f68863187622d204bc09700be15f46d58dbb0bb6117204dc05f188e017c6ca809700be158c001865f1b560f2405a827519e242c40208b391b422f2c8d3409780be000c6a4405f88ba000c04b8c311a7e158c2eb8d4d0afa34e41e483cb0136000c05a8cd91b36187c3108c810836188c3458f8b0756120c183830b09c6009c0e9805e8137000c69880978ac6025c22e85d90bba36bc2be8d8f0792026c05ac0610169026e00188c50c42187c32f8ce900822d346cc90b118da09d412b814f14b5025e61f85dd08b901c6310861f0c461b3c5308a31076e3baa02fc32700bd019602c820e802734ac1298cf080071fdc30f90e1000601cc6b440038bfe181c00180df01c2033c1ae835b0b2a072417c809a8007187c07f862100ca296c0c1800301ca0b140c1861f01ba004c33086210c0617fc30386010c46197c1ae835b1ad21b3c6408a39076a048c2c3810713ca103c17c817480cb187c06e80ff0cc21884311865f00ca060c00182c506ba35a466e8c8114723f2406b40038306180c2ff861f01c6) (ReplayFast.packedGroup 6 0xdc01e8021005d00a6174802d062e00a200ec01920c200c400e8fd900810076004906100621754014831d003a320402a4041803a00640208027019a0372020d061001a00c201fc03d05d200e2011c319004500260048b20807b00247f2403980120cca01bc0090e7900d60048b0c80630024579402d80122b92014c00915b5009e0048b0280470024505401d801225a200cc00921022ea2008c0790179003e22780048013003c00c8449003208f43b58011003a006400484c3045d0026008802300121172011c07300220064327879d0df20c6469e89f8803b006400885250ed6012403988ab0c9e1e7437c83190fbe27e40468d3d08b9006600c800d003a00643eb897b011a1174039908f0f361a14008853d139d007600789d88033003c4ec80110a4a211400c89cf003a117421f8c65000900760088525108a00267ab87931dbe2ee400483d0803325d43b5892480230044073832712e90046007801108922762008c01d03a60074011845d002215d41258019002202dc3c98edf063e2774312866b06aa08a200cc0b70f263b7c3cd8685004e1f8450c8625003100761d787eb002202dc3c98edf0f361a1401383530c4a29540e2824b05d2117400cd0630cd608a484281b304fa020a008cbb90022275c063800f13b2008c22e89c90fa20d4c1258073006e2772008cbb9063203a411e400f8bf2009c05b87950ec6006400780290bc1003e2fc80b70f2a1d8c01380110062115c1e884f9006a007407682f3023a003c1358c06803b00c430d81fd0c26183400c80390bf2009c002801d0c8e00b419183d306163b0201ac0310c2623dc008400f80620044229800f0bf202dc3ce86f90f2a1d8c01380050f6e1554076837b05e60c7c08e88ef005a23ec8dd8bc6806317e45dc80b70f2a1d8c0138011003201340fe855506f600c474680ed023a0bca018c027016e1e543b18019009a00a60fe87b712c900760148181016e1e543b1801d0b26006402681fd0f6e00fa00ec035002200641e8801d003e00f4018804100e62eac5d6908f0f263b7c5d780050a1a19a2020c0210bc900f600c803d16ed00762f58027003217840fe80b70f2a1d8c3db8b75000a17ac05b87950e9200441e8801d00320c64574871f12ad00d61a98028802300442fc402980321512008c019002200a42a280b70f2a1d8c01382e70be200d2014c011016e1e543998763004e00a4082837f05ce04642f882d3008d00a600c804d0032009c05b87950ec600a40fe82bc805b00640264029802200a405b87931dbe1e547bd8019005a189401a8041062e2ec4335830d0759010618b8bae806b02dc3ca802706fe052c023402da10202dc3ca8763004e006403e4011802200640164011806a00a405b879b0d0a009c679811503a600440e180b70f361a140138029022a00d467981d300220c648438b7e806b009c00c80b70f2a1d8c2f081fd0f6e32e40764029804e02dc3ca8763005207f422c8019006a046401380b70f2a1d8c3db80ed063e2eba01ac459004e02dc3ca8763005207f43db8afe80530f4400c85e108b216a43238041006a0c2c014823309423cb413a4041803211642a5806e807f42045ba40198bf202dc3ca8f7b004e0f4401f801906321d8c31286e5140d00fe11e80198bf202dc3cd802707a216bc4ee803f05be17e44ee83d1004e16bc0e58018807f17e405b87950ec603b40fe8f7b13ba0f4429d80271a9e0dec1ab8970807b0c6400c4021807a196c0108275046600f432d802104de435c13a80a5052a092c222802907ce01a413d835306b21ae400a83bb18d2434c7da8bc3082e013a010c65b007a344c01f84b300423ff201fc23302d900f6852802906a60d641a5801506ba0f3c2de806b0496111413e8fb5007a31a4869850f082e10c41ee80770bb6147201ec65d001a02ac7ef8d328077136c012402b8b5e13cc0154001800201d201cc0010f4100d600085cc80670004524402f800223b200bc24f12e6048c4a9400d8b8a202c002802f006600d400b800c806b00bc39e400d805e003401f873c806700cc2d783768067053427b890100ae1374329802f8e5e00d427b838f005e11fc22b800d180e02ac01d402f806600044058039005e00341c784f71c5a16ac28888430c8a3d6c183877f03da00a430e846f0cf500ce405800d01321464183803d0b5e083c735803314b500f61c784f7033e105201cc38f008213dc01e841307f604b40958039001a02a401d403d8b5e16ac01e4041801a02ac02085ab00750106006880b0a3223dc0208bf50bf200d414440418466144a01fc5f90b9d00f6006803b866600ce2fc85fa802f02cc01e876c801b00342d7846d071e13dc2ce819c801b00343bd8f59000213dc00685a7071e088a006c00100b601640218377071e13dc4058017189238b42d580910c7219ec02091eb01c6038401d803319ee088c5ab91eb20ca11bc065800105fe1aac287800d042a081c22240338b5631241c784f7053e245c28880ac802f01641c7894500b601640218377071e13dc405840b0726196c028801700660ed421c403388ae022c2ba82ef0146029c0198bd9044e07240ac4017800219041c7808b09ee3e3c35e8017007e0bba028c38f00b601640298377000a202c36783cd079212d4425820f00a202dc5fa8a5b1ce1016e2d18f5900b2))) (q (ReplayFast.packedGroup 5 0x1f541bd83f714c5000e00480070602006449381d3003e001400689ed13ce27cc3d9892313e1000600480dd002e001c180800f0002074c00f8003125e002400f8019004a12d423487330eb2004c01d800b087e41ec50e400b83a6006451e800b0a762952001c009002e00040e9801f0032037401284b5001e11a4399875900261cdc3428003001200ec06e800f000e0c0400e89eb017227b200ec0090032009425a84690e761bd400e82c71fb615345da401d8012001c18080190a9e0dfc7ed89e68007002401d80070602009400c84b5002238e42ef85e3237a3e9c022827f1cae0834737881b1da2080c0ff8d3d0a52000c1be808f13cd004e004801f03a6009425a8a511a7a2882000c00900320c9c003830100020b1c49340018012006401284b501ba003c234873b0dea0b5401d8009000e00440998019064e009400983010ca2007449385cf0016050c2a685370002386a00ec7530031006e00c8fdb202a18d200bc0090182002400c83190076020400c83191402002400c83250632001c1808017150a41ec00c401780360062003c0091c0e002432a863b0032001c00b801b86320c9454540178012001c00885170012001c00c80dd002e247200cc01d139e002400c88a50182275c01080230036381c0588abe804700244ee80190182275c01284b5010a00244ee8019114a009425a8e07158a1c0c00240218012006445280c113ae00440108e071572127456540218012006401284b520061ccc3ac80c119d6275a00cc01913a50076004801d003e01b401080c114e2275c4528e070191008600e801f00322b3418d8a78803f0084019401d8012007400880c1197640c44eb88a50b62222c00c801f0626256a00ec0090032004406089d7114a00745858b0100fe259a00ec01d124a002406089d7114a007e00c807f13a5007600488a50022006457a80c113ae012c4ee40198076002200ac009004a19448098932802700240088025000a138401d8519002a04cc00c851323b20f5c4ca80128033002400a86090caa009427082330d1e3c744604015802a128477f40158012381c01d86090caa308419d83df001200ec01284e10a32144c0d8806706b20d741a58015088a09f41e78fb50b7a109c24780871fda0e941d583610aca456c218851c8023004400440178012050c01284b50205002601c80230011004e00b80dc8023137c012400d9c0e004a004c009005202f2004c00d006200142ea801d0012007c013801900223204380400d800a00dc01e80210056275c0068027012a037200fc0310baa00740048019002214ec00f803509ce001200ec03f000a16b405e801d13ae) (q (ReplayFast.packedGroup 2 0x2400c8003000e002c0078005001a24e43d9844f126e1b1c398400f801216b400c801f000a1ecc227800d0e621cec0078a22800f00242d68025096a001c0e98005089e3d3c00687310e76294c007c6f50035001e00a80068017000c21f80050b5a00643d9844f0e6e1cc439d86db0dea3f6c00d81fd0ac2) (ReplayFast.packedGroup 1 0x2ee400c800108ba0c6417483b880030044000822f0031000600c810900320c9c00b80dd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40356 : (runProg 6 (evenMask 217) (s40356,get4 s40356 0) p40356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h63 h64 h76 h80 h84 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s40356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4223 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z882,(R (R (R Z5108 u20 20) u84 84) u93 93),Z882,Z882⟩,⟨Z1957,(R Z5817 u109 109),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6953,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4667,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5203 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,Z6128,Z2188,Z2188⟩,⟨Z3328,(R Z7593 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4862 u76 76),Z387,Z387⟩,⟨Z1427,(R Z5379 u90 90),Z1427,Z1427⟩,⟨Z2402,Z6416,Z2402,Z2402⟩,Z3613⟩,⟨⟨Z625,(R Z4977 u93 93),Z625,Z625⟩,⟨(R Z1734 u36 36),(R Z5548 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2660 u116 116),Z6604,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4295 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R (R Z5142 u20 20) u84 84),Z954,Z954⟩,⟨(R u7 Z1990 7),(R Z5869 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7114,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z287,(R Z4749 u76 76),Z287,Z287⟩,⟨Z1177,Z5265,Z1177,Z1177⟩,⟨Z2230,(R Z6194 u28 28),Z2230,Z2230⟩,⟨Z3382,(R (R Z7736 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z453,(R Z4901 u76 76),Z453,Z453⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5406 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u127 127),Z6468,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3671⟩,⟨⟨(R u80 Z691 80),(R (R Z5032 u109 109) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1763,(R (R Z5577 u93 93) u117 117),Z1763,Z1763⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6666 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4402 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5160 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z2052 u36 36),(R Z6012 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3059 121),(R Z7217 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1231 u84 84),(R Z5322 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2252,(R Z6256 u28 28),Z2252,Z2252⟩,⟨Z3439,(R (R Z7757 u28 28) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z500,(R Z4923 u93 93),Z500,Z500⟩,⟨Z1574,Z5432,Z1574,Z1574⟩,⟨(R u121 Z2541 121),(R Z6516 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3725⟩,⟨⟨(R u71 Z746 71),(R (R Z5068 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1853 100),(R Z5625 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2839 63),(R Z6726 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4555,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,(R (R Z5181 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2140,(R Z6062 u28 28),Z2140,Z2140⟩,⟨(R u126 Z3205 126),(R Z7322 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R (R Z5344 u90 90) u109 109),Z1370,Z1370⟩,⟨(R u100 Z2285 100),Z6368,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3519⟩,⟨⟨Z548,(R Z4946 u90 90),Z548,Z548⟩,⟨Z1659,(R Z5511 u93 93),Z1659,Z1659⟩,⟨(R Z2612 u116 116),(R Z6554 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3775⟩,⟨⟨Z811,(R (R (R Z5086 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨(R (R Z1918 u109 109) u117 117),Z5769,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6887,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4137 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4239 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R (R Z5112 u20 20) u84 84) u93 93),Z897,Z897⟩,⟨Z1969,(R Z5825 u109 109),Z1969,Z1969⟩,⟨(R u121 Z2954 121),(R Z6992 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5225 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6144,Z2198,Z2198⟩,⟨Z3341,Z7612,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4868 u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5384 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2407 63),(R Z6432 u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3635⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5012,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u100 Z1741 100),(R (R Z5560 u93 93) u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2664 u116 116),(R Z6622 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4328,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z5146 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z5968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z7130 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z292,(R (R (R Z4758 u20 20) u76 76) u84 84),Z292,Z292⟩,⟨(R Z1205 u20 20),(R Z5289 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2236,Z6208,Z2236,Z2236⟩,⟨Z3388,(R Z7740 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z462,(R (R (R Z4907 u20 20) u84 84) u93 93),Z462,Z462⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6484,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R Z5047 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u36 36),(R (R Z5582 u93 93) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2813 126),(R Z6680 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4408 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2056 u36 36),(R Z6024 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7244,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R (R Z5329 u90 90) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,Z6272,Z2261,Z2261⟩,⟨Z3446,(R (R Z7764 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z517,Z4928,Z517,Z517⟩,⟨(R (R Z1601 u93 93) u127 127),Z5441,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6526 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5643 u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2858,(R Z6808 u28 28),Z2858,Z2858⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4595,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),Z6076,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7522 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4830 u76 76) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R Z5364 u90 90),Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6382 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4950 u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1689 65),(R Z5518 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z6562 u28 28) u116 116),Z2623,Z2623⟩,Z3782⟩,⟨⟨(R u65 Z840 65),(R (R Z5092 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5783 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6891 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R (R Z5832 u109 109) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2958 121),(R Z6998 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5229 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R Z6162 u116 116),Z2210,Z2210⟩,⟨Z3355,(R Z7651 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R Z4874 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1455 30),(R (R Z5391 u90 90) u109 109),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u63 Z2417 63),(R Z6444 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3644⟩,⟨⟨Z657,Z5016,Z657,Z657⟩,⟨(R u100 Z1750 100),(R (R Z5564 u93 93) u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2671,(R Z6636 u104 104),Z2671,Z2671⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4356 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5151 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7136 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z296,(R (R (R Z4762 u20 20) u76 76) u84 84),Z296,Z296⟩,⟨Z1210,(R Z5307 u117 117),Z1210,Z1210⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨Z3415,(R (R Z7746 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1557 63),(R Z5422 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u80 Z2487 80),(R Z6494 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1794 100),Z5605,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2825,(R Z6688 u104 104),Z2825,Z2825⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4431,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5172 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6036,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,Z7261,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4796 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1293 30),(R (R Z5333 u90 90) u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2269,(R Z6288 u116 116),Z2269,Z2269⟩,⟨Z3495,(R (R Z7810 u104 104) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z532,Z4934,Z532,Z532⟩,⟨(R (R Z1605 u93 93) u127 127),Z5478,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6534 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3752⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1876,Z5711,Z1876,Z1876⟩,⟨(R Z2876 u127 127),(R Z6841 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R Z4125 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4635 u109 109) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5194 u90 90) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z6092,Z2171,Z2171⟩,⟨Z3317,(R Z7564 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),(R Z4852 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z5370 u90 90),Z1384,Z1384⟩,⟨(R u126 Z2386 126),(R Z6394 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3551⟩,⟨⟨Z606,(R Z4966 u93 93),Z606,Z606⟩,⟨(R u65 Z1698 65),(R Z5536 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6576,Z2635,Z2635⟩,Z3799⟩,⟨⟨(R u65 Z849 65),(R (R Z5097 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R (R Z5792 u109 109) u117 117),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4275 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),Z5860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7049,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R Z4745 u76 76),Z268,Z268⟩,⟨(R u71 Z1171 71),Z5238,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2222,Z6180,Z2222,Z2222⟩,⟨Z3373,(R Z7693 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z4884 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5397 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6454 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3651⟩,⟨⟨(R u80 Z680 80),Z5022,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1754 100),(R Z5569 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2735,(R Z6654 u104 104),Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4390 u93 93) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R (R Z5155 u20 20) u84 84),Z1041,Z1041⟩,⟨(R Z2024 u104 104),Z5996,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3046 121),(R (R Z7165 u104 104) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1223,(R Z5317 u90 90),Z1223,Z1223⟩,⟨Z2245,Z6244,Z2245,Z2245⟩,⟨Z3425,(R Z7753 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u63 Z1568 63),(R Z5426 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2509 57),Z6506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5064 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1805,Z5615,Z1805,Z1805⟩,⟨(R u63 Z2830 63),Z6708,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4455 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5176 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6052,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7287,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4816 u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1352,(R (R Z5337 u90 90) u93 93),Z1352,Z1352⟩,⟨Z2274,Z6358,Z2274,Z2274⟩,Z3503⟩,⟨⟨(R Z541 u76 76),(R Z4942 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u80 Z1638 80),Z5494,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2607 u116 116),(R Z6544 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3759⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1893,Z5754,Z1893,Z1893⟩,⟨Z2885,(R Z6847 u28 28),Z2885,Z2885⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4643 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1132 7),(R Z5199 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z6114,Z2183,Z2183⟩,⟨Z3322,(R Z7589 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),(R Z4857 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R Z5375 u90 90),Z1390,Z1390⟩,⟨(R u126 Z2393 126),Z6406,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3608⟩,⟨⟨Z618,(R Z4972 u93 93),Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5542 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6592,Z2656,Z2656⟩,Z3806⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5797,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z6899 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4227,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,(R (R (R Z5109 u20 20) u84 84) u93 93),Z884,Z884⟩,⟨Z1959,(R Z5818 u109 109),Z1959,Z1959⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5205 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z6130 u28 28),Z2189,Z2189⟩,⟨Z3333,(R Z7594 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R Z4863 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5380 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2404 63),Z6424,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3620⟩,⟨⟨Z626,Z4988,Z626,Z626⟩,⟨(R Z1735 u36 36),(R (R Z5551 u93 93) u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2661 u116 116),Z6608,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4307 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5143 u20 20) u84 84),Z958,Z958⟩,⟨(R u7 Z1992 7),Z5956,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z288,(R (R (R Z4751 u20 20) u76 76) u84 84),Z288,Z288⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨Z2232,(R Z6196 u28 28),Z2232,Z2232⟩,⟨Z3384,(R Z7737 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z456,(R (R Z4904 u20 20) u84 84),Z456,Z456⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5409 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6472,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3672⟩,⟨⟨(R u80 Z693 80),(R Z5033 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1765,(R Z5578 u93 93),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6668 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4403 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z5162 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2053 u36 36),Z6016,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3060 121),Z7223,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4786 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1232,(R (R Z5323 u90 90) u117 117),Z1232,Z1232⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨Z3441,(R (R Z7759 u28 28) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z503,Z4924,Z503,Z503⟩,⟨Z1584,(R Z5435 u109 109),Z1584,Z1584⟩,⟨(R u121 Z2542 121),Z6518,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1859 100),(R Z5627 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2842 63),(R Z6738 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4099⟩⟩,⟨⟨⟨Z87,Z4563,Z87,Z87⟩,⟨Z1112,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨Z2145,(R Z6064 u28 28),Z2145,Z2145⟩,⟨(R u126 Z3207 126),(R Z7358 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4824 u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R Z5349 u90 90),Z1372,Z1372⟩,⟨(R Z2291 u76 76),Z6370,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3521⟩,⟨⟨Z550,(R Z4947 u90 90),Z550,Z550⟩,⟨(R u1 Z1663 1),(R Z5512 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6556 u28 28),Z2613,Z2613⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u109 109),Z5772,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6888,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4145 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4240 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,(R (R (R Z5113 u20 20) u84 84) u93 93),Z909,Z909⟩,⟨(R Z1971 u104 104),(R Z5826 u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6993 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4735 u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5226 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,Z6148,Z2200,Z2200⟩,⟨Z3351,(R Z7621 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z4869 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5387 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2411 63),Z6436,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3637⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5013 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1743,(R (R Z5561 u93 93) u109 109),Z1743,Z1743⟩,⟨Z2665,Z6628,Z2665,Z2665⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z5148 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z5976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7133 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z293,(R (R (R Z4759 u20 20) u76 76) u84 84),Z293,Z293⟩,⟨Z1206,(R Z5290 u109 109),Z1206,Z1206⟩,⟨Z2237,Z6212,Z2237,Z2237⟩,⟨Z3390,(R Z7742 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z473,(R (R Z4910 u20 20) u84 84),Z473,Z473⟩,⟨Z1553,(R Z5418 u93 93),Z1553,Z1553⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6486 u116 116),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3690⟩,⟨⟨(R u7 Z719 7),Z5048,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u36 36),Z5599,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2815 126),(R (R Z6682 u104 104) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4409 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1076,Z1076⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7253 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4792 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z5330 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u36 36),(R Z6276 u104 104),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3447,(R Z7765 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z518,(R Z4929 u109 109),Z518,Z518⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5456 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2560,(R Z6528 u116 116),Z2560,Z2560⟩,Z3737⟩,⟨⟨(R u80 Z788 80),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5644,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6825,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4603,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨(R (R Z2161 u46 46) u58 58),Z6080,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7528 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4832 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R (R Z5365 u90 90) u109 109),Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6384 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5519 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6566 u28 28),Z2632,Z2632⟩,Z3784⟩,⟨⟨(R u65 Z843 65),(R (R Z5093 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5786,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6892,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4161 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4259 u90 90) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R (R Z5120 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨(R u121 Z2959 121),(R Z7000 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,(R Z4742 u76 76),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5230 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z6164 u116 116),Z2212,Z2212⟩,⟨Z3357,(R Z7676 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4876 u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,(R (R Z5392 u90 90) u109 109),Z1458,Z1458⟩,⟨Z2423,Z6448,Z2423,Z2423⟩,Z3645⟩,⟨⟨(R u30 Z660 30),(R Z5017 u117 117),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u100 Z1751 100),(R Z5566 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2677,Z6644,Z2677,Z2677⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R Z5152 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u71 Z2021 71),Z5988,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z7146,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z297,(R (R (R Z4763 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨Z1212,(R Z5308 u117 117),Z1212,Z1212⟩,⟨Z2241,(R Z6228 u116 116),Z2241,Z2241⟩,⟨Z3420,(R Z7747 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4914 u20 20) u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u63 Z1560 63),(R (R Z5423 u93 93) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u80 Z2493 80),(R Z6496 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3708⟩,⟨⟨(R u7 Z725 7),(R (R Z5060 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1796 100),Z5608,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2826,Z6692,Z2826,Z2826⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4439 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1081 30),(R (R Z5173 u20 20) u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2112 121),Z6040,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7274,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4797 u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1305 30),(R (R Z5334 u90 90) u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u100 Z2270 100),Z6292,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3498,(R Z7821 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z535,(R (R Z4938 u90 90) u93 93),Z535,Z535⟩,⟨Z1606,(R Z5481 u109 109),Z1606,Z1606⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6536 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3755⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5079 u20 20) u84 84) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1879,(R (R Z5728 u109 109) u117 117),Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6844 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4636 u109 109) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5195 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2175,(R Z6094 u116 116),Z2175,Z2175⟩,⟨Z3318,(R Z7568 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),(R Z4853 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,(R Z5371 u90 90),Z1387,Z1387⟩,⟨(R u126 Z2388 126),Z6400,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩,⟨⟨Z609,(R Z4969 u93 93),Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z5537 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6580,Z2651,Z2651⟩,Z3800⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z5793 u109 109),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6896 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4276 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z5124 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5863 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7051 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R Z4746 u76 76),Z269,Z269⟩,⟨(R u71 Z1172 71),Z5244,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,⟨Z3375,(R (R Z7695 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z436,(R (R Z4885 u76 76) u117 117),Z436,Z436⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5400 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2449 u109 109),(R Z6456 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3661⟩,⟨⟨(R u80 Z682 80),Z5023,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1755,(R (R Z5573 u93 93) u117 117),Z1755,Z1755⟩,⟨Z2738,(R Z6656 u104 104),Z2738,Z2738⟩,Z3862⟩⟩,⟨⟨⟨Z35,(R (R Z4391 u93 93) u109 109),Z35,Z35⟩,⟨Z1044,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1044,Z1044⟩,⟨Z2032,Z6004,Z2032,Z2032⟩,⟨(R u121 Z3047 121),Z7171,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4768 u76 76) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1224,(R (R Z5319 u90 90) u109 109),Z1224,Z1224⟩,⟨Z2246,Z6248,Z2246,Z2246⟩,⟨Z3427,(R (R Z7754 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R Z4918 u20 20) u84 84),Z493,Z493⟩,⟨(R u63 Z1569 63),(R (R Z5427 u93 93) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2512 57),Z6508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1817,(R Z5617 u109 109),Z1817,Z1817⟩,⟨Z2832,(R Z6710 u116 116),Z2832,Z2832⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4524 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5178 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6056,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),(R Z7288 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4817 u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R (R Z5338 u90 90) u93 93),Z1358,Z1358⟩,⟨(R u100 Z2276 100),Z6360,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3505⟩,⟨⟨(R Z543 u76 76),(R Z4943 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u80 Z1640 80),(R Z5499 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2608 u116 116),(R Z6548 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3760⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨Z2888,Z6882,Z2888,Z2888⟩,(R (R (R Z4133 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4651,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R (R Z5200 u90 90) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,Z6120,Z2185,Z2185⟩,⟨Z3323,(R Z7590 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4859 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1391,(R Z5376 u90 90),Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨Z620,(R Z4974 u93 93),Z620,Z620⟩,⟨Z1712,(R (R Z5543 u93 93) u109 109),Z1712,Z1712⟩,⟨Z2657,(R Z6596 u116 116),Z2657,Z2657⟩,Z3808⟩,⟨⟨Z859,(R (R (R Z5105 u20 20) u84 84) u93 93),Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5798 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1960,(R Z5820 u109 109),Z1960,Z1960⟩,⟨(R u121 Z2952 121),Z6976,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4683,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5208 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z6132 u28 28),Z2194,Z2194⟩,⟨Z3335,(R (R Z7595 u28 28) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4865 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5382 u90 90) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2405,Z6428,Z2405,Z2405⟩,Z3632⟩,⟨⟨(R Z646 u93 93),Z5006,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1738 u36 36),(R (R Z5555 u93 93) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2662 u116 116),(R Z6612 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4313 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R (R Z5144 u20 20) u84 84) u117 117),Z961,Z961⟩,⟨(R u7 Z1993 7),Z5960,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7128 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z290,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z290,Z290⟩,⟨Z1198,(R Z5287 u109 109),Z1198,Z1198⟩,⟨Z2233,Z6200,Z2233,Z2233⟩,⟨Z3385,(R Z7738 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z459,(R (R (R Z4905 u20 20) u84 84) u90 90),Z459,Z459⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5410 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,(R Z6476 u104 104),Z2454,Z2454⟩,Z3675⟩,⟨⟨(R Z703 u94 94),Z5036,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5579 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2809 126),Z6672,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4405 u93 93) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5163 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2054,Z6020,Z2054,Z2054⟩,⟨(R Z3069 u127 127),Z7234,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4789 u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),(R Z5324 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2255,Z6264,Z2255,Z2255⟩,⟨Z3443,(R (R Z7762 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z514,Z4926,Z514,Z514⟩,⟨Z1585,Z5438,Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6520,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩,⟨⟨(R u71 Z749 71),(R (R Z5070 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5628 u109 109) u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2848,(R Z6754 u28 28),Z2848,Z2848⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5184 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2151,Z6068,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7491 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4828 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,(R Z5350 u90 90),Z1373,Z1373⟩,⟨Z2310,Z6376,Z2310,Z2310⟩,Z3522⟩,⟨⟨Z555,(R (R Z4948 u90 90) u117 117),Z555,Z555⟩,⟨(R u1 Z1666 1),(R (R Z5513 u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6558 u28 28),Z2619,Z2619⟩,Z3778⟩,⟨⟨(R u1 Z817 1),(R (R Z5089 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R Z5779 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2908,Z6889,Z2908,Z2908⟩,(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4243,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5116 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),(R (R Z5828 u109 109) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6995 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4736 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5227 u93 93) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2206,(R Z6152 u104 104),Z2206,Z2206⟩,⟨Z3352,Z7622,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4872 u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1449 30),(R Z5388 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u63 Z2413 63),Z6440,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3641⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5014,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1746,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1746,Z1746⟩,⟨Z2667,Z6632,Z2667,Z2667⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4340 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),Z5980,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7134 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z294,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z294,Z294⟩,⟨(R Z1207 u20 20),Z5295,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2238,(R Z6216 u104 104),Z2238,Z2238⟩,⟨Z3412,(R (R Z7743 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z484,(R (R Z4911 u20 20) u84 84),Z484,Z484⟩,⟨Z1554,(R Z5420 u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6488 u116 116),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R u7 Z720 7),(R Z5051 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z5603,Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R (R Z6684 u104 104) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4411 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7254 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4793 u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R (R Z5331 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2266 u36 36),Z6280,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3488,(R Z7767 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z519,Z4930,Z519,Z519⟩,⟨(R (R Z1603 u93 93) u127 127),Z5459,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2564,Z6530,Z2564,Z2564⟩,Z3738⟩,⟨⟨(R u80 Z794 80),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5647 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6829 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4607 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5190 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6082 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7529 u28 28) u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4836 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R Z5366 u90 90),Z1379,Z1379⟩,⟨(R (R Z2320 u46 46) u61 61),Z6386,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z602,(R Z4962 u117 117),Z602,Z602⟩,⟨(R u65 Z1694 65),(R Z5532 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,(R Z6568 u28 28),Z2633,Z2633⟩,Z3786⟩,⟨⟨(R u65 Z845 65),(R (R Z5095 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z5790 u109 109),Z1924,Z1924⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6893,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4260 u90 90) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5121 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1976 u104 104),Z5850,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2960 121),(R Z7025 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z259,(R (R Z4743 u76 76) u109 109),Z259,Z259⟩,⟨(R u71 Z1167 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2219,Z6168,Z2219,Z2219⟩,⟨Z3359,(R Z7688 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5394 u90 90) u109 109),Z1461,Z1461⟩,⟨Z2432,Z6450,Z2432,Z2432⟩,Z3647⟩,⟨⟨(R u30 Z669 30),Z5018,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1752 100),(R Z5567 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2687 u36 36),(R Z6646 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4371 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z5990 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z7147 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z298,Z298⟩,⟨Z1217,(R (R Z5313 u90 90) u93 93),Z1217,Z1217⟩,⟨Z2242,Z6232,Z2242,Z2242⟩,⟨Z3422,(R Z7751 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4915 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1564,(R Z5424 u93 93),Z1564,Z1564⟩,⟨(R (R Z2501 u104 104) u128 128),Z6500,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3710⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5062 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1797 100),(R Z5613 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2827 63),Z6700,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7281 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4802 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5335 u90 90) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2271,Z6352,Z2271,Z2271⟩,⟨Z3500,Z7822,Z3500,Z3500⟩⟩,⟨⟨Z538,(R Z4939 u90 90),Z538,Z538⟩,⟨(R u30 Z1608 30),(R Z5483 u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6538 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u80 Z804 80),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨Z2878,(R Z6845 u28 28),Z2878,Z2878⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4639 u109 109),Z141,Z141⟩,⟨(R Z1128 u94 94),(R Z5197 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z6100,Z2177,Z2177⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),(R Z4854 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R Z5373 u90 90),Z1388,Z1388⟩,⟨(R u126 Z2390 126),Z6402,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3570⟩,⟨⟨Z612,(R Z4970 u93 93),Z612,Z612⟩,⟨(R u65 Z1701 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R Z6584 u104 104),Z2652,Z2652⟩,Z3803⟩,⟨⟨(R u65 Z853 65),(R (R Z5099 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R Z5794 u109 109),Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6897,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4179 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4283 u90 90) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R (R Z5139 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5864 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z7085 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,(R (R Z4747 u76 76) u117 117),Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5260 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2226,Z6188,Z2226,Z2226⟩,⟨Z3378,(R Z7696 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4886 u76 76),Z440,Z440⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5401 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6460,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3663⟩,⟨⟨Z683,(R Z5025 u117 117),Z683,Z683⟩,⟨Z1756,(R Z5574 u93 93),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6660,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4392 u93 93) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5158 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨(R u121 Z3048 121),Z7184,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4770 u76 76) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1228,(R Z5320 u90 90),Z1228,Z1228⟩,⟨Z2248,Z6252,Z2248,Z2248⟩,⟨Z3428,(R Z7755 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z496,(R (R Z4919 u20 20) u84 84),Z496,Z496⟩,⟨(R u63 Z1571 63),(R Z5428 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u71 Z742 71),(R (R Z5066 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1846 100),Z5622,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2834 63),(R Z6712 u116 116),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4539 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1106,Z1106⟩,⟨(R Z2131 u109 109),Z6058,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3198 126),Z7289,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5342 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2279 100),(R Z6362 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3506⟩,⟨⟨(R Z544 u76 76),(R (R Z4944 u90 90) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u80 Z1649 80),Z5500,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2610 u116 116),(R (R Z6550 u28 28) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1895,(R Z5761 u109 109),Z1895,Z1895⟩,⟨Z2897,Z6884,Z2897,Z2897⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4659 u117 117),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),(R Z5201 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z6124,Z2186,Z2186⟩,⟨Z3324,(R Z7591 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4860 u76 76) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,(R Z5377 u90 90),Z1392,Z1392⟩,⟨(R Z2396 u109 109),(R Z6410 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3610⟩,⟨⟨Z621,(R (R Z4975 u93 93) u117 117),Z621,Z621⟩,⟨Z1720,(R Z5544 u93 93),Z1720,Z1720⟩,⟨Z2658,Z6598,Z2658,Z2658⟩,Z3823⟩,⟨⟨Z864,(R (R (R Z5106 u20 20) u84 84) u93 93),Z864,Z864⟩,⟨Z1955,Z5799,Z1955,Z1955⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6913,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1968,(R Z5821 u109 109),Z1968,Z1968⟩,⟨(R u121 Z2953 121),(R Z6987 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5224 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6136,Z2196,Z2196⟩,⟨Z3337,(R Z7596 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4866 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5383 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2406,(R Z6430 u104 104),Z2406,Z2406⟩,Z3633⟩,⟨⟨(R Z647 u109 109),(R Z5008 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1740 100),(R (R Z5559 u93 93) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2663 u116 116),Z6620,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4316 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R (R Z5145 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),Z5964,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7129 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z291,Z291⟩,⟨(R Z1203 u20 20),(R (R Z5288 u109 109) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2234,Z6204,Z2234,Z2234⟩,⟨Z3386,(R (R Z7739 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z461,(R (R Z4906 u20 20) u84 84),Z461,Z461⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5412 u90 90) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,Z6480,Z2459,Z2459⟩,Z3677⟩,⟨⟨Z705,(R Z5038 u117 117),Z705,Z705⟩,⟨(R Z1788 u36 36),(R (R Z5581 u93 93) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2812 126),(R Z6676 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4407 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2055 u36 36),(R Z6022 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3071,(R Z7238 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4790 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5327 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z6268,Z2258,Z2258⟩,⟨Z3445,(R Z7763 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z515,Z4927,Z515,Z515⟩,⟨(R Z1600 u93 93),(R Z5439 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2548 121),Z6524,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R (R Z5071 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5634 u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2857,Z6760,Z2857,Z2857⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z5185 u20 20) u84 84),Z1115,Z1115⟩,⟨(R (R Z2157 u46 46) u58 58),Z6072,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u63 Z3231 63),Z7506,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z334,(R Z4829 u76 76),Z334,Z334⟩,⟨Z1375,(R Z5363 u90 90),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),Z6380,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z561,(R Z4949 u90 90),Z561,Z561⟩,⟨(R u1 Z1672 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6560 u28 28),Z2620,Z2620⟩,Z3780⟩,⟨⟨(R u1 Z823 1),(R (R Z5091 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5780,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6890,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4244,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5118 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R Z5829 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2957 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4737 u76 76) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5228 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨Z3353,(R (R Z7650 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R Z4873 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1450 30),(R (R Z5390 u90 90) u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u63 Z2415 63),(R Z6442 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3642⟩,⟨⟨Z652,Z5015,Z652,Z652⟩,⟨(R u100 Z1749 100),(R (R Z5563 u93 93) u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2668,(R Z6634 u104 104),Z2668,Z2668⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4343,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R (R Z5150 u20 20) u84 84),Z969,Z969⟩,⟨(R u71 Z2018 71),Z5984,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7135 u28 28) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z295,(R (R (R Z4761 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨(R Z1208 u20 20),(R Z5303 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2239,Z6220,Z2239,Z2239⟩,⟨Z3413,(R Z7745 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4912 u20 20) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1556,(R Z5421 u93 93),Z1556,Z1556⟩,⟨(R u80 Z2484 80),Z6492,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3696⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1792 100),(R Z5604 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2818 126),(R Z6686 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4415 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1078 30),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2089 57),Z6032,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7256 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4794 u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u36 36),Z6284,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3491,(R (R Z7768 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z531,(R Z4933 u117 117),Z531,Z531⟩,⟨(R Z1604 u127 127),(R Z5473 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2576,Z6532,Z2576,Z2576⟩,Z3739⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1871,Z5710,Z1871,Z1871⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6839 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4623 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5193 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,(R Z6084 u104 104),Z2166,Z2166⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7559 u104 104) u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4849 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z5367 u90 90),Z1381,Z1381⟩,⟨(R Z2321 u61 61),Z6392,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨Z603,Z4963,Z603,Z603⟩,⟨(R u65 Z1695 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6572,Z2634,Z2634⟩,Z3789⟩,⟨⟨(R u65 Z847 65),(R (R Z5096 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5791 u109 109),Z1925,Z1925⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6894,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5122 u20 20) u84 84),Z917,Z917⟩,⟨Z1977,(R Z5858 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7043 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4744 u76 76),Z267,Z267⟩,⟨(R u71 Z1169 71),(R Z5232 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2220,Z6172,Z2220,Z2220⟩,⟨Z3372,(R (R Z7692 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z4883 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5395 u90 90) u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2434,Z6452,Z2434,Z2434⟩,Z3649⟩,⟨⟨(R u80 Z679 80),Z5019,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1753 100),(R (R Z5568 u93 93) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6652,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4380 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5154 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R Z5992 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z7158 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R Z5316 u90 90),Z1222,Z1222⟩,⟨Z2243,Z6240,Z2243,Z2243⟩,⟨Z3424,(R (R Z7752 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4916 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 Z1566 63),(R Z5425 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,Z3712⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5063 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1799 100),Z5614,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2828,(R Z6704 u116 116),Z2828,Z2828⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4447,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5175 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),(R (R Z7285 u104 104) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4803 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6356,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3501,(R Z7842 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z540 u76 76),(R Z4941 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,(R (R Z5484 u109 109) u117 117),Z1637,Z1637⟩,⟨Z2596,(R Z6542 u28 28),Z2596,Z2596⟩,Z3758⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1888,(R Z5753 u109 109),Z1888,Z1888⟩,⟨Z2884,(R (R Z6846 u28 28) u116 116),Z2884,Z2884⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4640 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R Z5198 u90 90),Z1129,Z1129⟩,⟨Z2180,Z6104,Z2180,Z2180⟩,⟨Z3320,(R Z7588 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4856 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1389,(R (R Z5374 u90 90) u109 109),Z1389,Z1389⟩,⟨(R u126 Z2391 126),Z6404,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3575⟩,⟨⟨Z615,(R (R Z4971 u93 93) u109 109),Z615,Z615⟩,⟨(R u65 Z1703 65),(R Z5539 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6588,Z2655,Z2655⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5796,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6898,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4291 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z5140 u20 20) u84 84) u109 109),Z943,Z943⟩,⟨(R u7 Z1987 7),Z5866,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z271,(R Z4748 u76 76),Z271,Z271⟩,⟨(R u71 Z1175 71),Z5263,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2228,Z6192,Z2228,Z2228⟩,⟨Z3380,(R Z7735 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z452,(R Z4887 u76 76),Z452,Z452⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5405 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6464,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3665⟩,⟨⟨(R u80 Z689 80),Z5027,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1758,(R Z5575 u93 93),Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z6664,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4399 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,(R (R Z5159 u20 20) u84 84),Z1047,Z1047⟩,⟨Z2044,(R Z6010 u104 104),Z2044,Z2044⟩,⟨(R u121 Z3058 121),Z7211,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4784 u76 76) u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1229 u84 84),(R Z5321 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2249,(R Z6254 u28 28),Z2249,Z2249⟩,⟨Z3430,(R Z7756 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z499,(R Z4921 u90 90),Z499,Z499⟩,⟨(R u63 Z1572 63),(R Z5429 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2535 121),(R Z6514 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3719⟩,⟨⟨(R u71 Z745 71),(R (R Z5067 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1848 100),Z5623,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2836 63),Z6713,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4554,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R (R Z5180 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2136,Z6060,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z7291,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4820 u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5343 u90 90),Z1369,Z1369⟩,⟨(R u100 Z2282 100),(R Z6364 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3517⟩,⟨⟨Z545,(R Z4945 u90 90),Z545,Z545⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5503 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2611,(R (R Z6552 u28 28) u104 104),Z2611,Z2611⟩,Z3763⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z5085 u20 20) u84 84) u90 90),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1897,(R (R Z5764 u109 109) u117 117),Z1897,Z1897⟩,⟨(R (R Z2899 u54 54) u64 64),Z6885,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4663,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1139 7),(R Z5202 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z6126,Z2187,Z2187⟩,⟨Z3326,(R (R Z7592 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4861 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1393,(R (R Z5378 u90 90) u117 117),Z1393,Z1393⟩,⟨Z2401,(R Z6412 u28 28),Z2401,Z2401⟩,Z3611⟩,⟨⟨Z623,(R Z4976 u93 93),Z623,Z623⟩,⟨Z1729,(R (R Z5547 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2659,Z6600,Z2659,Z2659⟩,Z3824⟩,⟨⟨Z873,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z873,Z873⟩,⟨Z1956,Z5800,Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z6947,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40356 ok40356)
