import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 747685506053357600) (lf 57349)) (node (lf 15235113123) (lf 7822239228152575868956) (lf 15235113123) (lf 15235113123)) (node (lf 14497161412) (lf 15435874362) (lf 14497161412) (lf 14497161412)) (node (lf 131407411962027) (lf 630578719320277000) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 109960827576454) (lf 128652189450280) (lf 7969786166841337839658) (lf 109960827576454)) (node (lf 59926672416805) (lf 954863182198259752) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396576851988690042896) (lf 8634031101774372962380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991351) (lf 909801896486158344) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 1026932874555457612) (lf 11879456905) (lf 11879456905)) (node (lf 3691405351) (lf 11543199788) (lf 3691405351) (lf 3691405351)) (node (lf 136903762043081) (lf 1130522262853320712) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195149) (lf 909804095509413900) (lf 3195149) (lf 3195149))) (node (node (lf 981870491076804746) (lf 475160) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624713411) (lf 8486367065097252634678) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 137999447556128) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 828750302432985110) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597573) (lf 94567328481304) (lf 87966299504672) (lf 1597573)) (node (lf 56628540153895) (lf 8043645193033766928412) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 8633995066380284166208) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 828744803935240200) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000834017453136196747268) (lf 963870384875814966) (lf 96764003221552) (lf 81000834017453136196747268)) (node (lf 1062946280693907596) (lf 900825483422728232) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8043744303020015894674) (lf 117661971955796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872496543863466164312) (lf 738667307118788620) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182728842672787832836) (lf 15435874315) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953526455) (lf 7822338316140471222316) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287955625001034) (lf 1130534357749841932) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162391) (lf 765696601867108372) (lf 3162391) (lf 3162391))) (node (node (lf 120956816408716) (lf 954875276826345496) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111478853827) (lf 8043744286519220420662) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 137999849930790) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 792716003158392854) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 85771235426332) (lf 765702103586127908) (lf 4630585349)) (node (lf 26940786663433) (lf 9150503880653881835548) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 8634103152771341254720) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8191075019440519381000) (lf 16040911055) (lf 16040911055))) (node (node (lf 647215) (lf 475143) (lf 107759119417412) (lf 647215)) (node (lf 16040468655) (lf 1026932871938015272) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 125358956118106) (lf 52232775720983) (lf 52232775720983)) (node (lf 761917) (lf 7969669056758351577100) (lf 761917) (lf 761917))) (node (node (lf 819742003734659206) (lf 918820090991050776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 6241869909) (lf 1130496975025029142) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 999887084514967572) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 15704342552) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 963875879145439290) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 1130514568956166192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211615) (lf 1071939182069088278) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122439) (lf 100064618266664) (lf 101166210400294) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 819749693805658152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 8634058121173113978952) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 828755799051681800) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7600842271574581133446) (lf 1053947875249963072) (lf 972888577166475338) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 1035953265466703912) (lf 12953460881) (lf 12953460881)) (node (lf 1108004270019068054) (lf 16845283408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162371) (lf 7453205258689818394636) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 900814488306286616) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362477601) (lf 900819985864540214) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 137999044624410) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 6979895316) (lf 3309867) (lf 3309867))) (node (node (lf 105563922088080) (lf 1053928081825529884) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852103) (lf 13690830906) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 138002265931850) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162479) (lf 8191102050933888303130) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548869) (lf 3441021) (lf 792721500716531744) (lf 548869)) (node (lf 10773096719422698307588) (lf 8412535038512355262492) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14497161352) (lf 1053968763756265530) (lf 14497161352) (lf 14497161352)) (node (lf 9224444023324234498218) (lf 630578721601978376) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 221195) (lf 94567328596012) (lf 909820588183830570) (lf 221195)) (node (lf 90673421238057828838834188) (lf 1035927976698888232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 119860458373196) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 74773770584072) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 1026937272601968724) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221012) (lf 137998104690700) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326221) (lf 972854492306014220) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 900825483422728216) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 7822320307239519846454) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130500274499485732) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7969714098252183502870) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 105557411430407) (lf 7969903254934091546656) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 8633941003393546321948) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314784459) (lf 9150539929242110165056) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 8191029983444245594120) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 12214951990) (lf 118759604551750) (lf 95118293049477)) (node (lf 3288719403) (lf 1053947873035026472) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 125358553464916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775325369) (lf 101164465160204) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47830836387863) (lf 16644104312) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 8412634126500250615852) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350171) (lf 137999849668628) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 84667764260884) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 1026932871938015256) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 8412697182392592056374) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757741859012) (lf 137999850209318) (lf 129757741859012) (lf 129757741859012)) (node (lf 3260753) (lf 999900282413105174) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630683653) (lf 864776899690758172) (lf 101166076461092) (lf 4630683653)) (node (lf 57727649128485) (lf 8486457122796149047324) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 9150639008433912496192) (lf 130305886871749) (lf 130305886871749)) (node (lf 1076488969238724782) (lf 6493992579054663139336) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302673) (lf 125353654517818) (lf 999910174259494982) (lf 1302673)) (node (lf 1450033) (lf 14227767336) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 8486529214475047567450) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056413) (lf 6272586616372495335436) (lf 2056413) (lf 2056413))) (node (node (lf 7896026205551422750854) (lf 1026906483658555416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362526767) (lf 8412697176895033917484) (lf 4362526767) (lf 4362526767)) (node (lf 6241820701) (lf 1130514567211335702) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 972868784883023892) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 774704900767809564) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167501956) (lf 1035933474257109050) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135255904018658) (lf 138002266783818) (lf 135255904018658) (lf 135255904018658)) (node (lf 3375461) (lf 7231844337501482516506) (lf 3375461) (lf 3375461)))) (node (node (node (lf 40133852209157) (lf 9328607272) (lf 999900283486847014) (lf 40133852209157)) (node (lf 783720904639398026) (lf 918828887084204072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 128656283091016) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 7969786148149640167432) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 954873081494143048) (lf 999917871512141912) (lf 3288473613)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 48934106603593) (lf 1130485978969063432) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 7969732107153134878732) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 1026915279751708696) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197695649) (lf 12214288438) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610177982622) (lf 137999044902938) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178801) (lf 6979977236) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 7379472334386467536924) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 14227767354) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196222757368004680) (lf 138003608223824) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359091) (lf 972878684917268506) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 909828290536620064) (lf 286739)) (node (lf 15369281699) (lf 918820090991296540) (lf 15369281699) (lf 15369281699)) (node (lf 58829040083011) (lf 7896107289032050409536) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742797) (lf 792708304429285384) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269899) (lf 11543863340) (lf 8191327239711350259754) (lf 1269899)) (node (lf 95119232770189) (lf 116553870164008) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 125358016593996) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 999873890375827464) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 14362001419) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669463) (lf 8486367059599694495788) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1130491476795719692) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 101165136265236) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663781805736280076) (lf 981890277923356696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55530505183301) (lf 9150485880549023481910) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1130514568150859812) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 828753600967917590) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 117656804573208) (lf 8191327234213792120864) (lf 1335443)) (node (lf 819750800901554310) (lf 7896107269240841109532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 8412697187890150195264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960551) (lf 693629116385280008) (lf 7449960551) (lf 7449960551))) (node (node (lf 6346382602072256233604) (lf 1035927979182309430) (lf 972888582535184458) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 13422362664) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 8486529211176512684116) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315055288) (lf 76971182817292) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84023517438318590189256710) (lf 1053967666459263076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840811) (lf 7896161321232462676012) (lf 3959840811) (lf 3959840811)) (node (lf 122610245001371) (lf 138002265882644) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 765699900402040852) (lf 3244315) (lf 3244315))) (node (node (lf 253979) (lf 1053958868151468056) (lf 253979) (lf 253979)) (node (lf 125908377215173) (lf 128655075131446) (lf 125908377215173) (lf 125908377215173)) (node (lf 129757741613220) (lf 1130511270018580522) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391829) (lf 82470351978518) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 981870490002604060) (lf 7453250308979743342630) (lf 13221568645)) (node (lf 10920940888539839889416) (lf 119857237147676) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 130305886822541) (lf 8633995070778330677320) (lf 130305886822541) (lf 130305886822541)) (node (lf 140753462198448) (lf 6494001586253917896712) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1433739) (lf 900825487650652224) (lf 6979977286) (lf 1433739)) (node (lf 11215841098488869093392) (lf 1053959967663112232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 136354877866086) (lf 135804653084887) (lf 135804653084887)) (node (lf 140754267504860) (lf 693631313797922828) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 18143619768329) (lf 105557411561496) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873583) (lf 126455380754476) (lf 3959873583) (lf 3959873583)) (node (lf 14832853149) (lf 1130534358420930582) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 96764002959380) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 900805692213231644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821732469624815622) (lf 954873077803057210) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135255904018598) (lf 138001863278660) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359079) (lf 7969714100451206758426) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364520) (lf 91264834388006) (lf 79791760533807327459983364)) (node (lf 1053937981793255562) (lf 11543085096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731143) (lf 9150611991234194735176) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 972878683709308936) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 13422911560) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8043600165833586163756) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 1130494775062216712) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 6494019602851450667020) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 900819985864507416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140750441873568) (lf 1116992771199549494) (lf 140750441873568) (lf 140750441873568)) (node (lf 1859683) (lf 1130496975696117792) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 6051225692985136201750) (lf 3326257) (lf 3326257))) (node (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 14362001466) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084331) (lf 138003205652568) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375481) (lf 8191327230915257237530) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 85770966892568) (lf 882793492593016864) (lf 1106053)) (node (lf 15369281669) (lf 1026906483658801180) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 9150485886046581620800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 972852292208459784) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 100064886734902) (lf 909823886718713904) (lf 42334217805837)) (node (lf 130304007577765) (lf 125351036928040) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 8486529206778466173004) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 999873891047030792) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1026940571136852058) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685277846) (lf 7896107278036934131756) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 52232909905995) (lf 1130500272888872972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 82470351585300) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 1053947873035026456) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 112162400469046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 1130534359360454692) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 747680008495218710) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 125353654517784) (lf 828753601907441700) (lf 1089541)) (node (lf 8486322024707295297670) (lf 112160655638556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 125357211287616) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 7231844327605877866504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 109960491499578) (lf 118759604682840) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 954875276826345512) (lf 7449468967) (lf 7449468967)) (node (lf 120960574963908) (lf 126458199326806) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056411) (lf 1071933684510261260) (lf 2056411) (lf 2056411))) (node (node (lf 100615985488019) (lf 85764591550488) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575931) (lf 8486457131592242069548) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029609626) (lf 1130488178931875862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 87965628104724) (lf 3391773) (lf 3391773))) (node (node (lf 778271) (lf 1053959967663112216) (lf 778271) (lf 778271)) (node (lf 117111747289221) (lf 8634112154473037873206) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 1130525563669954602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 82470352060438) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 1035913685262712860) (lf 7969786164642314584102) (lf 73735)) (node (lf 58826892337187) (lf 125354795368476) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062970472097464460) (lf 8634031099575349706824) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17181802672) (lf 7969741112153366380552) (lf 17181802672) (lf 17181802672))) (node (node (lf 1695879) (lf 1026926274868150279) (lf 130849266532422) (lf 1695879)) (node (lf 11879702701) (lf 15301640232) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 137999045009434) (lf 135804653068439) (lf 135804653068439)) (node (lf 210014640652382) (lf 6272613637970259607564) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48930482233365) (lf 125351036780568) (lf 48930482233365) (lf 48930482233365)) (node (lf 450607) (lf 8634103141776224976940) (lf 450607) (lf 450607)) (node (lf 995415378645057692) (lf 1130496975293464602) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3162411) (lf 107757508788244) (lf 3162411) (lf 3162411))) (node (node (lf 864779649745649808) (lf 981870486713860124) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 1026930672914726970) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 16844980294) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309929) (lf 6272640667264605274138) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79174032212100) (lf 327691) (lf 91266445082662) (lf 79174032212100)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 8043735291414593568844) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 7453367386077380771848) (lf 991349) (lf 991349))) (node (node (lf 9731940489) (lf 981896878281670732) (lf 9731940489) (lf 9731940489)) (node (lf 12349489316) (lf 8633895976193365557292) (lf 12349489316) (lf 12349489316)) (node (lf 66526426865689) (lf 1130511267736879112) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 7969786150348663422988) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 105557411708952) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 7896071254737473241142) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 137999447277600) (lf 6778806307) (lf 6778806307)) (node (lf 3277119) (lf 7969687076654419230742) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 819740897981153308) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 1035947767908483130) (lf 48933703852041) (lf 48933703852041)) (node (lf 58830516477995) (lf 630578715964833800) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 828753601639006240) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 6494019613846566944800) (lf 90117)) (node (lf 8338730055520019054755) (lf 7896026204447548293148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 15704342586) (lf 118760746287240) (lf 118760746287240)) (node (lf 131407411765419) (lf 7453115184498247565320) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 109960827576452) (lf 136348770959400) (lf 792726999885283370) (lf 109960827576452)) (node (lf 59926672416781) (lf 981884780365135912) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010252525584) (lf 8043744298613848326220) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147495) (lf 74772159971336) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 1053954472319729740) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 1026915279751823404) (lf 3691307031) (lf 3691307031)) (node (lf 136903762026697) (lf 1130525561388253192) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 76972793839628) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 125351036928024) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 8633941017687197483062) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1130534359092019232) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 720658408449245206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138823) (lf 100064618266648) (lf 999887084515278880) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 105563585773596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 7896161332227578953792) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941733) (lf 675614715594063880) (lf 1941733) (lf 1941733))) (node (node (lf 95118293082253) (lf 981884783653765174) (lf 8191327243009885143088) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 963875879145439272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 8486466160781729382484) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 747674506507747340) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83418980732527781374738436) (lf 15436177510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 7896125292435443646508) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 137998775795732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 882790193923571732) (lf 3211543) (lf 3211543))) (node (node (lf 120957017759884) (lf 963882476215304216) (lf 120957017759884) (lf 120957017759884)) (node (lf 125907571876035) (lf 117659958689846) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 1130514568285077542) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178833) (lf 8191147084731138834454) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 774704907143184412) (lf 828759099465662500) (lf 1409392645)) (node (lf 57727649128487) (lf 7896161312436369653788) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458639373) (lf 9150611986836148224064) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 720650714149552136) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 1105978) (lf 972885277557784644) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1035940071326973992) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 126458467762266) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711431637323710524) (lf 675616916899020812) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 963857191810515078) (lf 963856087935844376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 8412679162496524402732) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 1130500273559961622) (lf 6241869901) (lf 6241869901)) (node (lf 3326241) (lf 87967909806100) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 16643981336) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 981890277923356730) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 138000521101360) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277151) (lf 6051252716781923729434) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 100059182333963) (lf 909828290939273254) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 94561892663336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 9150566955237920948296) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 765686710423339016) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 118754235842640) (lf 1187857)) (node (lf 864788446912544912) (lf 1117018059967332392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568621101206) (lf 138003608412254) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3187075) (lf 720652911562194956) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 954857684640038936) (lf 50029725442067) (lf 50029725442067)) (node (lf 1441187618913386528) (lf 918834384642457654) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245099679) (lf 1130514567479771162) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326251) (lf 111056043720724) (lf 3326251) (lf 3326251))) (node (node (lf 105563922071696) (lf 6715389547731715719196) (lf 105563922071696) (lf 105563922071696)) (node (lf 57729796874311) (lf 1026932871938015290) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 1130525565817438282) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 6494019610548032061466) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3473789) (lf 7969786161343779700768) (lf 155659)) (node (lf 88255274378863047984037892) (lf 8486322014807327686684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746287240) (lf 1117019159478976570) (lf 118760746287240) (lf 118760746287240)) (node (lf 9224444023324234301610) (lf 693629111150739464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 352267) (lf 864785695783780396) (lf 972870983906541610) (lf 352267)) (node (lf 90673421238059478307602444) (lf 1053942375476805672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 8412697194487219961932) (lf 6107603027) (lf 6107603027)) (node (lf 974935) (lf 909801896888844296) (lf 974935) (lf 974935))) (node (node (lf 1812111379) (lf 1035944471588290644) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 8043645201829859950636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117012018962530504) (lf 1130485979237498892) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162383) (lf 693636807732150292) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 918839882200645656) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 7896107283534492270646) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15772442819) (lf 138001058660388) (lf 15772442819) (lf 15772442819)) (node (lf 3227973) (lf 8191075027137100775446) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 105562444922904) (lf 909815092638990368) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 9150449837458353291292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 117660629778496) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 675614717875765256) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 1026920777309929483) (lf 122058139484230) (lf 112710479093893)) (node (lf 3288719399) (lf 1116998268757737512) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 126458065109076) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956054201) (lf 882782497342128140) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 47832447000599) (lf 16643981323) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124083) (lf 8486421102795223040044) (lf 4094124083) (lf 4094124083)) (node (lf 121510733439179) (lf 138000118136852) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326231) (lf 972862187813158932) (lf 3326231) (lf 3326231))) (node (node (lf 270367) (lf 14227767320) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 8486484158687564480566) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757741858980) (lf 1130534359494672422) (lf 129757741858980) (lf 129757741858980)) (node (lf 3293521) (lf 7969876227838769135638) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 900805696709787676) (lf 90166933454884) (lf 4630814725)) (node (lf 57727112224777) (lf 8043744272225569259548) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 112163608428616) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960177) (lf 828752500516749320) (lf 16040960177) (lf 16040960177))) (node (node (lf 1433745) (lf 126452897726522) (lf 111057654333510) (lf 1433745)) (node (lf 35737416622121) (lf 1026937269984591912) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 8634112174264247173210) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105581) (lf 7231817308207136849932) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768341) (lf 1053928081825431576) (lf 18143619768341) (lf 18143619768341)) (node (lf 532535) (lf 8486484153190006341676) (lf 532535) (lf 532535)) (node (lf 6241755165) (lf 137998776270870) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 91266444738580) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732825) (lf 819740897712603164) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 1053947873035026490) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 16845832272) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391845) (lf 720660607472500762) (lf 3391845) (lf 3391845)))) (node (node (node (lf 22541666230281) (lf 105562444922920) (lf 101166210678822) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 954857684640038952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 136352864600136) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 792708308187611144) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 963880280748900424) (lf 1071975465952804952) (lf 5435957261)) (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 1130488177992351752) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 738667311682322444) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197630113) (lf 1026920777309962294) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610177917086) (lf 1130534358689366042) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 999917870841004052) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 7527046286976412385308) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 1035944469373550650) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 16845176912) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391859) (lf 909811792090808346) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 101165807829024) (lf 548883)) (node (lf 11611185285) (lf 954848888547131420) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 109964048269376) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 101164196724744) (lf 7315742765) (lf 7315742765))) (node (node (lf 1400971) (lf 1026915282369413164) (lf 972870984980430890) (lf 1400971)) (node (lf 130303739125925) (lf 117653516009512) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916739) (lf 126457528238156) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 74773770665992) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 1035945571099918422) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 8633941012189639344172) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 1130494775330652172) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293455) (lf 82468740972564) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 12885426200) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 7822338321638029361206) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 137999715794980) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 747680006213517334) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 117657073008664) (lf 972865487422292000) (lf 1597587)) (node (lf 1035923583015338118) (lf 109961632350236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456714) (lf 8486484164185122619456) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833871) (lf 6051252706886319079432) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7526974222789667537028) (lf 105557411708939) (lf 122058139484240) (lf 7526974222789667537028)) (node (lf 385067) (lf 1026930672914726952) (lf 385067) (lf 385067)) (node (lf 990910679573217476) (lf 9150621005030519259220) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905708208312) (lf 972854491231715340) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84023517546404981246148614) (lf 1117018061242564708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840795) (lf 8043735273822407524396) (lf 3959840795) (lf 3959840795)) (node (lf 120410684874907) (lf 16844980244) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 792721498568917012) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 14362001432) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 136351656640566) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 138000118366250) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7969903249436533407766) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 10470088732) (lf 8191120071929467584550) (lf 11074117765)) (node (lf 10920940892388331929608) (lf 8412697168098940895260) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1062970472097464516) (lf 9150503904843137646664) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15973843120) (lf 828753600028393480) (lf 15973843120) (lf 15973843120))) (node (node (lf 1695883) (lf 981890281211904064) (lf 999917870841004102) (lf 1695883)) (node (lf 11215908654132681342992) (lf 14630469672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881943) (lf 9150621013826612281444) (lf 122610110881943) (lf 122610110881943)) (node (lf 974959) (lf 7969687071156861091852) (lf 974959) (lf 974959))) (node (node (lf 48930482233367) (lf 109955994943512) (lf 48930482233367) (lf 48930482233367)) (node (lf 483383) (lf 128654404042796) (lf 483383) (lf 483383)) (node (lf 14832804045) (lf 1130491477735243802) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 12348686356) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808763408) (lf 918820090991149084) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98531217821735768226848774) (lf 963880277192015930) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 1130525565414785092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408231) (lf 720660609754202138) (lf 3408231) (lf 3408231)))) (node (node (node (lf 79791760605864921497911300) (lf 117656804573224) (lf 999890383050162214) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1026915279751708712) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 9150620998433449492552) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1026930675263766600) (lf 3288604689) (lf 3288604689)) (node (lf 12416606373) (lf 100067101294636) (lf 12416606373) (lf 12416606373)) (node (lf 66526426882073) (lf 1130496974085505032) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 7453250294686092181516) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 918834384642424856) (lf 87421711769747) (lf 87421711769747)) (node (lf 140750441808032) (lf 7379562420672666271798) (lf 140750441808032) (lf 140750441808032)) (node (lf 6913040483) (lf 1130500274231050272) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 6125012669280108625942) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1026938369496236090) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930564976683) (lf 138003608305758) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 972862188887408666) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 85771235328024) (lf 882793493264105504) (lf 1138821)) (node (lf 1026915284114751620) (lf 1035913683047759900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 8043699256020504772672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941739) (lf 999873890375335944) (lf 1941739) (lf 1941739))) (node (node (lf 80999653353768227677749252) (lf 864791188308672523) (lf 96762392526896) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 126450682773544) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 8634103159368411021388) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 675616911396077580) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1035947770123173978) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 109962706092076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 137998105100300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 720660604922314772) (lf 3227925) (lf 3227925))) (node (node (lf 87971467575436) (lf 1116998268757737496) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681115941660810297348) (lf 8412634131997808754742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 1130496976098770982) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 7453250300183650320406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 126452897726488) (lf 7969741127546529169444) (lf 872488965)) (node (lf 26940786663461) (lf 8412634117704157593628) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 126456722931776) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 720650711867850760) (lf 16040943847) (lf 16040943847))) (node (node (lf 253969) (lf 112159514787898) (lf 122058139566174) (lf 253969)) (node (lf 909359) (lf 963882476215304232) (lf 909359) (lf 909359)) (node (lf 120960776315076) (lf 128657222615126) (lf 120960776315076) (lf 120960776315076)) (node (lf 958557) (lf 5682272791614206427148) (lf 958557) (lf 958557))) (node (node (lf 118208171532435) (lf 774704900767711256) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 8634031084182186917932) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1130491477466808342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 909815090625380372) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 14630469656) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 900825483422728250) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 138000118644778) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 8191327228716233981974) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 1035913685531148316) (lf 792724800862027814) (lf 188423)) (node (lf 58827831877675) (lf 126454307012636) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 117661166649416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 8191102041038283653128) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 1026926277485690944) (lf 999910174259544138) (lf 1433759)) (node (lf 12953460911) (lf 15435874344) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621101266) (lf 137999716098084) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105593) (lf 828750301761896460) (lf 2105593) (lf 2105593))) (node (node (lf 48929945329673) (lf 126450682626072) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732417493144888000542) (lf 8634112148975479734316) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 972885277557686292) (lf 3195179) (lf 3195179))) (node (node (lf 88521290514576) (lf 10469310492) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166964805) (lf 1053952271081603130) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 138003608223814) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851)))) (node (node (node (lf 900799099506311300) (lf 1138728) (lf 8191327237512327004198) (lf 900799099506311300)) (node (lf 59926672416811) (lf 100059450884136) (lf 59926672416811) (lf 59926672416811)) (node (lf 130856783569098) (lf 116561923440716) (lf 130856783569098) (lf 130856783569098)) (node (lf 958565) (lf 882780299124572168) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 13691314252) (lf 10805715085) (lf 10805715085)) (node (lf 1458340) (lf 918828887084318764) (lf 1458340) (lf 1458340)) (node (lf 66526426767385) (lf 137997836664840) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 792710507210866700) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 109955995090968) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130514567882424352) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 8191048005539336503318) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 7084369465202851627036) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 1053962166686400570) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164705535475786) (lf 5682227753418909384712) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506553) (lf 747685504442744864) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 765699902952259616) (lf 155653)) (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 13490487432) (lf 16643981370) (lf 13490487432) (lf 13490487432)) (node (lf 129207851638955) (lf 630578719991365640) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1138699) (lf 819749693805658123) (lf 972878685991010346) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 12214255656) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1513254010252492816) (lf 117661435084876) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147479) (lf 972852292208869384) (lf 8121147479) (lf 8121147479))) (node (node (lf 792721505079361672) (lf 14228185172) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7986405415) (lf 1035922479140782124) (lf 7986405415) (lf 7986405415)) (node (lf 1117012018962530504) (lf 137997836943368) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260685) (lf 76972793921548) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 126450682773528) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 9150449851752004452406) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1130494776941264932) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 7453205264187376533526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 100064886702104) (lf 87967910117408) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 8412580074508629049372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 116561118134336) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 675614716265152520) (lf 1941709) (lf 1941709))) (node (node (lf 112710479126669) (lf 12214919222) (lf 972874283515314224) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 12885426216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 8634040113371674230868) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 765688905285664780) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182981044251920580612) (lf 15704580202) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184567) (lf 8043699245025388494892) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765561280206010400794) (lf 137999044263956) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 84667093172244) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 981896874993221656) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 8412679167994082541622) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 137999850012710) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 792716004769005590) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 819740903416971292) (lf 7969786163542802956324) (lf 2483134469)) (node (lf 57727112241161) (lf 116558702215196) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939107644646129676) (lf 8634112159970596012096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411994831) (lf 6125057697579801018376) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187979) (lf 1138746) (lf 107759119499332) (lf 1187979)) (node (lf 16040452267) (lf 1053954470104891432) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 128657491050586) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105595) (lf 6051225687487578062860) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 981870486713761816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362559543) (lf 9150548925446248644652) (lf 4362559543) (lf 4362559543)) (node (lf 6241869853) (lf 138001058545686) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 792724797103849492) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 1035953265466703896) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 12885426234) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1130525564072607792) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 6125039693076896153626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 100064886702120) (lf 101166210482214) (lf 1368199)) (node (lf 129204361732267) (lf 864785690750451752) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 125357748158536) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 828759097586614280) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 918844284206678088) (lf 122052770775120) (lf 1140957193)) (node (lf 1466419) (lf 1117019159478976552) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1130480481410842632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 963864884028997656) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 963870381587251254) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610177982670) (lf 137999044706330) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391789) (lf 972888576092618772) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 774704901707366428) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 1035940071326974010) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 138002266128458) (lf 57731139051561) (lf 57731139051561)) (node (lf 3309935) (lf 792718201510559770) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 882806692772347936) (lf 286731)) (node (lf 11611185315) (lf 864776894657544220) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1117021358502264890) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 720650709317615624) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 614411) (lf 900814492534374444) (lf 93465468256298) (lf 614411)) (node (lf 97318390292645) (lf 105557411708968) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 8486484170782192386124) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 909801898499457032) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1035944471856726100) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 105564659515436) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221000) (lf 1130488178260787212) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211535) (lf 720658405899026452) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 954868679756480536) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 1130511269615927332) (lf 15772442787) (lf 15772442787)) (node (lf 3342661) (lf 720658410730946582) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 109960223064088) (lf 972865486348484640) (lf 1335435)) (node (lf 127005875298467) (lf 7527172387765978988572) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 8412679173491640680512) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 5903651732698609958920) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1026920779927552054) (lf 12348883014) (lf 112711552835717)) (node (lf 401455) (lf 918844280247222312) (lf 401455) (lf 401455)) (node (lf 102762974726248130400518164) (lf 128657088397396) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754200477912) (lf 76970511728652) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 47832446984211) (lf 16644137080) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124075) (lf 8633995055385167888428) (lf 4094124075) (lf 4094124075)) (node (lf 121510733373595) (lf 138001863180308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 738678302235164692) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 1026937269984591896) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 125356540198966) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909249589412) (lf 1130500274902138922) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342673) (lf 82468741365782) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 918820095219302428) (lf 1071946878650482724) (lf 9463472261)) (node (lf 57727649128457) (lf 117658213859356) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793849485) (lf 8412634141893413404744) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248936113) (lf 7969732104954111623176) (lf 17248936113) (lf 17248936113))) (node (node (lf 1695889) (lf 128652189450298) (lf 118753162035270) (lf 1695889)) (node (lf 35737416605737) (lf 1035944469373550632) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110882003) (lf 126459138850916) (lf 122610110882003) (lf 122610110882003)) (node (lf 2105565) (lf 693631313126834188) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 532527) (lf 8634058105779951190060) (lf 532527) (lf 532527)) (node (lf 14832853205) (lf 1130525562327777302) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 792726996127137812) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 85765799608348) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 1116998268757737530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857387704486) (lf 138003608961118) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424613) (lf 7453205266386399789082) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40134926082057) (lf 109960223064104) (lf 1071957877524906022) (lf 40134926082057)) (node (lf 1053937981860438154) (lf 963864884028997672) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731147) (lf 8486529204579442917448) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 101164197134344) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 981894678989979720) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 7527091331768779194412) (lf 1466515) (lf 1466515)) (node (lf 48934106603545) (lf 1130491476527284232) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 828753600296828940) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 100059450884120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115221553312) (lf 1035927976698921014) (lf 106115221553312) (lf 106115221553312)) (node (lf 122609909481630) (lf 1130493677161185312) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260721) (lf 118754235842580) (lf 3260721) (lf 3260721))) (node (node (lf 3422904355) (lf 7822194192156302082076) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852101) (lf 1053958868151468090) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 138004682096720) (lf 1925227) (lf 1925227)) (node (lf 3424627) (lf 84667764621338) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 972878685319921696) (lf 548899)) (node (lf 15369347237) (lf 981870486714007580) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 8412616123096857378880) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 74771488473096) (lf 7315693645) (lf 7315693645))) (node (node (lf 1663115) (lf 1053936880133685292) (lf 101166881767472) (lf 1663115)) (node (lf 130303739125901) (lf 119852807700520) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 128656551526476) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 8191327221019652587528) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 828762948696850582) (lf 7527172396562072010796) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52233044189211) (lf 1130496974353940492) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326223) (lf 972859988789870612) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682651) (lf 1026926274868150296) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 7896125297933001785398) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430971973) (lf 1130525563267301412) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 1105944) (lf 999887085186564128) (lf 1597603)) (node (lf 1035927981061849222) (lf 9150485866255372320796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 8634058116775067467840) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 6125039683181291503624) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 105562444922938) (lf 12348883024) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1035937872303685672) (lf 7449468971) (lf 7449468971)) (node (lf 120960776315090) (lf 119861129461846) (lf 120960776315090) (lf 120960776315090)) (node (lf 140754200232120) (lf 999876089398591500) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 84023517546408279848181766) (lf 1117019160754192486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959775259) (lf 116559775957036) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956933029675210) (lf 138003608223764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 101165807435796) (lf 3293467) (lf 3293467))) (node (node (lf 253975) (lf 1026938369496236056) (lf 253975) (lf 253975)) (node (lf 125907571875973) (lf 8486529194683838267446) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 1130514568553513002) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 909809595080851478) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 828759099599880230) (lf 13221601413)) (node (lf 10920940892388331913224) (lf 8486484144393913319452) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 990904631520952460) (lf 116561655005256) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753462198448) (lf 747672309632122888) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1302663) (lf 12886007872) (lf 118754235842630) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1026940568519524392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135804250415255) (lf 137997837049864) (lf 135804250415255) (lf 135804250415255)) (node (lf 974943) (lf 6051252709085342334988) (lf 974943) (lf 974943))) (node (node (lf 48929945346057) (lf 117653515862040) (lf 48929945346057) (lf 48929945346057)) (node (lf 483375) (lf 136350985551916) (lf 483375) (lf 483375)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 118759604551700) (lf 3408169) (lf 3408169))) (node (node (lf 106113677910173) (lf 954848888546983964) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768159698950) (lf 981894675969933370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1130534361507938372) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 6125057707475405668378) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760605869320014209030) (lf 119856096297000) (lf 91266445000742) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 1035922479140667432) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 9150639012831959007304) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 101164197412872) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1035937874518523976) (lf 5436088337) (lf 5436088337)) (node (lf 12349489316) (lf 8412535047308448284716) (lf 12349489316) (lf 12349489316)) (node (lf 66526426865737) (lf 1130500272620437512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7969759128750899150860) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 12214255640) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027619828400288) (lf 7527136373262611120182) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181475939) (lf 138001058627616) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 6493947550754970746902) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 14630469690) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801099) (lf 1130534363252768862) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 6125057710773940551712) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 9060024344) (lf 882793494874718240) (lf 1204357)) (node (lf 1368103) (lf 1053928081825677340) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 112163071557696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726117) (lf 74773770174472) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000833945388945089052676) (lf 900819990360948790) (lf 96764003139632) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 128649974464552) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 8634112166567665778764) (lf 14698569923) (lf 14698569923)) (node (lf 1117028512710705334) (lf 693631310173995020) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 945853788618670227) (lf 15301927012) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1107986675685179542) (lf 8412616112101741101100) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909840411) (lf 137998105182220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 738675003700232212) (lf 3277077) (lf 3277077))) (node (node (lf 120957017759898) (lf 918844280247222296) (lf 120957017759898) (lf 120957017759898)) (node (lf 97926681115943860034904068) (lf 116560447045686) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 1130500274633703462) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244363) (lf 765694407004733462) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 126453166161944) (lf 747687705076613156) (lf 1409359877)) (node (lf 22542605918217) (lf 8486421093999130017820) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 128655746220096) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 720650712538939400) (lf 16040943823) (lf 16040943823))) (node (node (lf 385055) (lf 116557561364538) (lf 107757508804676) (lf 385055)) (node (lf 11879702699) (lf 981896874993221672) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)) (node (lf 893021) (lf 6493929530858903093260) (lf 893021) (lf 893021))) (node (node (lf 118209782145171) (lf 864776894657298456) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 9150539918246993887276) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 1130493676490096662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 87966299193364) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 15301640216) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 918839882200645690) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391780391) (lf 1130534359763107882) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490139) (lf 972859989864153110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 1053928084040663068) (lf 8781442903887011250214) (lf 319495)) (node (lf 90067113590792198824411146) (lf 128653330300956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 8634040106774604464200) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974931) (lf 747672311913824264) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 1035933476740448320) (lf 111057654382666) (lf 1695903)) (node (lf 12953460909) (lf 15704342568) (lf 12953460909) (lf 12953460909)) (node (lf 999917878962176150) (lf 138000118751274) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17249018049) (lf 7231844329804901122060) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233353) (lf 94561892663320) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 9150638997438796218412) (lf 1581121) (lf 1581121)) (node (lf 6376087639) (lf 138001058578458) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 5369282580) (lf 3244331) (lf 3244331))) (node (node (lf 105563922088092) (lf 1026906483658653724) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729259987013) (lf 1117002666804314170) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 16845176902) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441003) (lf 747682205236772890) (lf 3441003) (lf 3441003)))) (node (node (node (lf 900799099506311300) (lf 125353654517800) (lf 972868785957175334) (lf 900799099506311300)) (node (lf 24741897609229) (lf 864791188308672552) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252525640) (lf 8412670172889455689804) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958549) (lf 7969876220142187741192) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 13691347020) (lf 11879456909) (lf 11879456909)) (node (lf 1507492) (lf 954857684640153644) (lf 1507492) (lf 1507492)) (node (lf 119311441764553) (lf 1130514566271811592) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 101164465651724) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 116553870163992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 105565330604086) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 137999447359520) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 693636812966674454) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 7379517370382741323804) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 1117012562409111610) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355929156955920744490) (lf 5903588682303826657288) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539321) (lf 7969741125347505913888) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 7969759139746015428640) (lf 286725)) (node (lf 55528357437477) (lf 100066027552796) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760746287240) (lf 1035953265466703930) (lf 118760746287240) (lf 118760746287240)) (node (lf 9224444023324234498250) (lf 7969624018563054534664) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 106507) (lf 94561892663303) (lf 101166479114282) (lf 106507)) (node (lf 90673421238059478307651620) (lf 1026920777309929512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728595) (lf 8412679180088710447180) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 999873890375745544) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 14228217940) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1053936877918699564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311374647496) (lf 1130534357481406472) (lf 119311374647496) (lf 119311374647496)) (node (lf 3293453) (lf 8191327223218675843084) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 128649974464536) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 7527172402059630149686) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1130496975964553252) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 720658409120333846) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 9328607256) (lf 909815091028377632) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 8486367050803601473564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206375243971) (lf 8634031095177303195712) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941677) (lf 7969669054559328321544) (lf 1941677) (lf 1941677))) (node (node (lf 112711552868493) (lf 12214255627) (lf 12348686406) (lf 112711552868493)) (node (lf 1433647) (lf 1026926274868150312) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 119860995244116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988130267224) (lf 792710503452540940) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1237015) (lf 15704612970) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 112161729380396) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 137999446966292) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 909811792090447892) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 13690830872) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 119858981978166) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 1130525563401519142) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 972878684648833046) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 85771235573788) (lf 792723701350400036) (lf 4630618117)) (node (lf 26940786647049) (lf 8412670146501176623132) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 9150620994035402981440) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411994799) (lf 6272631650169745866760) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187975) (lf 125351036928007) (lf 111056043720774) (lf 1187975)) (node (lf 16040452263) (lf 963886874261880872) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 136354072559706) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 6125012663782550487052) (lf 2056429) (lf 2056429))) (node (node (lf 963870386419851398) (lf 10469212184) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 532539) (lf 119858310889516) (lf 532539) (lf 532539)) (node (lf 6241820749) (lf 137998776188950) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 101166210138132) (lf 3227941) (lf 3227941))) (node (node (lf 999887088878043286) (lf 1117019159478976536) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412670172895966150788) (lf 1026926274868150330) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 1130534360165761072) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 6272613645666841002010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3892641799) (lf 972878685722574886) (lf 1122313)) (node (lf 129204227498147) (lf 900814488306286632) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 126457259802696) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 792708305905909768) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 954873081225707592) (lf 130849266532432) (lf 2214731789)) (node (lf 3959873587) (lf 819749694074175532) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 137997836255240) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 720652913172807692) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 11543085080) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197695665) (lf 981884780365168694) (lf 141300197695665) (lf 141300197695665)) (node (lf 1004422578034032798) (lf 1130525562596212762) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457325) (lf 118753162035220) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 7084324429206577840156) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 1053954470104891450) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 1130534361910591562) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 8191147086930162090010) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 101165807747104) (lf 548875)) (node (lf 125905692565667) (lf 900805692213379100) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 7822320312737077985344) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 747672307484491784) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155211) (lf 11543830572) (lf 93465468338218) (lf 1155211)) (node (lf 97318390292621) (lf 112155286781992) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 8634058123372137234508) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 972852292208951304) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 14362402902) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669479) (lf 8412580083304722071596) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006204616) (lf 720652914045222924) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244303) (lf 792716001010696212) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 963875879145439256) (lf 51129505521677) (lf 51129505521677)) (node (lf 46734412161093) (lf 8633977046484216512566) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 137999715713060) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 738672809240461334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 109960491499544) (lf 87967910199328) (lf 1597579)) (node (lf 127005875364007) (lf 7822320292945868685340) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 119859653066816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 693629114103578632) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 130854232637510) (lf 112711552966797)) (node (lf 7449485359) (lf 954873077803057192) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 136353669906516) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754200477880) (lf 909804095509004300) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84022336846697872777953286) (lf 1035953267949748324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124059) (lf 9150503889449974857772) (lf 4094124059) (lf 4094124059)) (node (lf 122610245066955) (lf 16844898324) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 747685501624123412) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 1035944469373550616) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 126456051843126) (lf 112713432342661) (lf 112713432342661)) (node (lf 1062975421309026468) (lf 138001058709546) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375445) (lf 999881586957139990) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 954848892238331932) (lf 828755801064947750) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 8412679153700431380508) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121509793800333) (lf 8486421118188385828936) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181819116) (lf 738665112659066888) (lf 17181819116) (lf 17181819116))) (node (node (lf 1302667) (lf 136348770959418) (lf 122052099571782) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 14362001448) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748119) (lf 136354743648356) (lf 119311441748119) (lf 119311441748119)) (node (lf 1941725) (lf 7453178237092054122508) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346069) (lf 3892641816) (lf 48929945346069) (lf 48929945346069)) (node (lf 532511) (lf 125355869110316) (lf 532511) (lf 532511)) (node (lf 14832853197) (lf 137998776467478) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 972874282441244692) (lf 3260711) (lf 3260711))) (node (node (lf 10625473221738958618640) (lf 864776894657396764) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98531217785703672605851654) (lf 918844280247222330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135255434215590) (lf 138001863196740) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457381) (lf 720660608143589402) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79790579942186610048679940) (lf 112159514787880) (lf 7969876236634862157862) (lf 79790579942186610048679940)) (node (lf 1053936882281627786) (lf 981879282806915112) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989319) (lf 8634103157169387765832) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 101164197216264) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1130493675550572552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 747674510937079820) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 864791188308672536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140750441873584) (lf 1053942375476838454) (lf 140750441873584) (lf 140750441873584)) (node (lf 1004422578034032798) (lf 1130494776672829472) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309873) (lf 5903651740395191353366) (lf 3309873) (lf 3309873))) (node (node (lf 6644129827) (lf 8043555121041219354652) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874309) (lf 981902372551442490) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084363) (lf 1130525566756962392) (lf 61030211084363) (lf 61030211084363)) (node (lf 3252619) (lf 84669375234074) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607239) (lf 101165808025632) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 10469457948) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 8633977051981774651456) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 74772159561736) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 7969876242132420296752) (lf 1155085)) (node (lf 97318390243469) (lf 475176) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 136353133035596) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 972852293282758664) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 14630871130) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685277862) (lf 7822320301741961707564) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398212635) (lf 792710508083281932) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 999881586956746772) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 1035933474257109016) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 8043699250522946633782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 137999715991588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 8191102048734865047574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 1138712) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 8043699236229295472668) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 9150566950839874437184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 828750301493461000) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046286980976582794) (lf 109960223064122) (lf 999917876880851032) (lf 7527046286980976582794)) (node (lf 385063) (lf 1117002666804314152) (lf 385063) (lf 385063)) (node (lf 118761551708356) (lf 125358687682646) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056427) (lf 76972793430028) (lf 2056427) (lf 2056427))) (node (node (lf 84023517546408279781031942) (lf 1117021359777448042) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584825526706189451290) (lf 8412670155297269645356) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029675162) (lf 138004682096660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326235) (lf 882793492458504212) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 1035945568885194776) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 8634103147273783115830) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 138000118448170) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 972859988790345750) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 1026906486276390940) (lf 792724798580326438) (lf 13221798021)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 8486457146985404858440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17181819056) (lf 747672310303211528) (lf 17181819056) (lf 17181819056))) (node (node (lf 1433735) (lf 12885426187) (lf 122052770775110) (lf 1433735)) (node (lf 11215908654132547092496) (lf 1035947767908483112) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122609976631447) (lf 137998105485324) (lf 122609976631447) (lf 122609976631447)) (node (lf 909407) (lf 6125039685380314759180) (lf 909407) (lf 909407))) (node (node (lf 18143619751945) (lf 327704) (lf 18143619751945) (lf 18143619751945)) (node (lf 483359) (lf 8486529189186280128556) (lf 483359) (lf 483359)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 909834881834975252) (lf 3457321) (lf 3457321))) (node (node (lf 106113677893777) (lf 963856087935942684) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 13422362682) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 138002265882694) (lf 57731273498697) (lf 57731273498697)) (node (lf 3228009) (lf 738675008263716890) (lf 3228009) (lf 3228009)))) (node (node (node (lf 110510650499205) (lf 1105960) (lf 972868784883367974) (lf 110510650499205)) (node (lf 33538393350187) (lf 1053936877918584872) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 7896161338824648720460) (lf 16040714443) (lf 16040714443)) (node (lf 1126035161941164210) (lf 882780298453483528) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436219409) (lf 1117002667811340360) (lf 5436219409) (lf 5436219409)) (node (lf 1507506) (lf 8486322023603420708908) (lf 1507506) (lf 1507506)) (node (lf 48933972287513) (lf 138001058430984) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 765688909446594572) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 1026920777309929496) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 1130511269347491872) (lf 6778806339) (lf 6778806339)) (node (lf 3244351) (lf 693636811356061718) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 8633850931400998748188) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 1026940568519524410) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 138004682096744) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 738678306798600224) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 9328459800) (lf 909815090625691680) (lf 1335429)) (node (lf 30239321546787) (lf 7379562406379015110684) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 8486421113790339317824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 5903633718300100444168) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 918834384642424843) (lf 972874282441506864) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 136347495383080) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 9150639015030982262860) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 720652908340871180) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 9150485875051465343020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 50033349713947) (lf 1130525561656688652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 747682203089190932) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084556) (lf 13422362648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112713432342723) (lf 8412670160794827784246) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678058756990325784612) (lf 138001058676774) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342667) (lf 7453277321781414592534) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 128652189450264) (lf 7969759141945038684196) (lf 2483101701)) (node (lf 57727112241189) (lf 8633995046589074866204) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 136352327729216) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 7969714090555602108424) (lf 16040943791) (lf 16040943791))) (node (node (lf 647199) (lf 119856096297018) (lf 972885277557702724) (lf 647199)) (node (lf 11879702695) (lf 13690830888) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 9150621006130030886998) (lf 52232775721031) (lf 52232775721031)) (node (lf 892989) (lf 675616915288408076) (lf 892989) (lf 892989))) (node (node (lf 118209782210711) (lf 900805692213133336) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 8043744281021662281772) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 972865486348091412) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 15435874328) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 954868679756480570) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 138000521019440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 999881587628425238) (lf 3162463) (lf 3162463)))) (node (node (node (lf 581639) (lf 94567328481320) (lf 882806693175001126) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8486529180390187106332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 119860189937736) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 6494019600652427411464) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 1053947873035026439) (lf 8191327257303536304202) (lf 1695919)) (node (lf 11879686289) (lf 16643981352) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 138002266234954) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105537) (lf 720652910891106316) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 864785690750451736) (lf 1269787) (lf 1269787)) (node (lf 4362575921) (lf 864791188308705334) (lf 4362575921) (lf 4362575921)) (node (lf 12913148743045081579550) (lf 1130511268944838682) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260715) (lf 118753161953300) (lf 3260715) (lf 3260715))) (node (node (lf 864779649745649808) (lf 1035913683047612444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 40136939708425) (lf 981896874993221690) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 138004682096710) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457387) (lf 7453232287984164061210) (lf 3457387) (lf 3457387)))) (node (node (node (lf 109960357789828) (lf 126453166161960) (lf 7453277332776530870314) (lf 109960357789828)) (node (lf 26941055082509) (lf 918834384642424872) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 8486457149184428113996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 882780300735184904) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 1026932874287022156) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 981879282807029804) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 137997836746760) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178765) (lf 101164465848332) (lf 3178765) (lf 3178765))) (node (node (lf 981871590655615114) (lf 119852807700504) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5570617411) (lf 8412580088802280210486) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 1130525562998865952) (lf 15772459235) (lf 15772459235)) (node (lf 3408193) (lf 6493974572352735019030) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 7527091322972686172188) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 15301640250) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411962059) (lf 7231754255613330292744) (lf 131407411962059) (lf 131407411962059)) (node (lf 3187075) (lf 8191102054232423186464) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p37852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfa946c7e30ebd4a2e691925782ae34ea6aecd2524ae462c6ae918b1a7605346934d5d82ae05446914d259aba3492944c7ad250f1df438449878d6e261a942c76125071f14383527f807600fc686927b9aaa49de07e829705c549d604780fd052e482a6aecd5d24f6355493a86b724fe33ac0309277009e488488d9233250328a41a38a1ca4ff49d492f92490d6e261c0a681571a72354c0de830d1aae09046ad927d8206078293dc66f24f3081417d4987930e0d1c4cc527780c21b240d09201244149d6938925ea4e707e41618270a4e319bc19082f6a4df3534936c6d71aa149ae15f8230a4d31a8c933c6c30fe6201c40247578fce1d5a8c2c0c3230a01c2932c01d009a498e0d18180a4bf497c35b8353176145a633c848b09f215048b446f18de21eca930c2bf22f9497e35b8c02a4b71b2406d80c90376496c171525d8d021a8a92dc2970345496633782fa9027204c3dcc8070f71495e35b89c0a4ab1fdc3fa52538e26030a924c6b715b91ec640387b097070d7435b8b832491494635b8b07068e2c4a927cd6b249b1b5c6b3524b80ba1adc8c6822323ea35625c1c3530d6e0d1c5c1524986962dba923c0910d6e09bc136803101b645d2922c1bb2391490e2ea9100a31707048c5524184360bea38cc71910021bd291fcd590bee358a886d10d19d548f615482ab1b3548ee23c856aa4730df400b523788de368291ac0f9240548ce91992351a12061c6865235831a062469252339a4e354c0c58d10a4631b143638658a3c3478431bc05d0e221d3c0618637045546d606191b50eb51d663ff8758a45f1fbc3a6522d829a04ba915c0ef01d23392914d1951a21489e39f92258fde1bda909c05d0482484a911c5f71b45488607c8078a43f11c46d0521d80b6030c8f38136a43703dc06152198b6e16fc6ee521781e603bc67652158d8e1b143285213807a01ba908cda3241f16fc6eb520d90021c028c3d18705a1200e33086c310061fa2407c6c31006203a905c05301614826400875aa3cb47943a651f380ba47ca903c70b0ffe1bfa902c0550169480e047804d01614806364804d03411b8e01d86ed00e6089437980150dc61e3c1e751db88da11c46eb46ef8f32030c37787148ddb1d243a886e30dda1bcc3cb91daa3ff1c3c06146e981861c2c38786e30dd21bcc3c991dba3b601ca8fec0c3079e1c3c8fdc7ef0f2547e602e805f1b4147de23a856ea3eb079413851f383d608928f8c37d098e0f528f7c03104e136fe2388dbea31702448c551ed80de001409751e3a3c6030a8f5c7ef0e4947a60328078a3cf1c948f2c7ef0e1d478e38891e1a25a04ba8efc66b0cc617228eec0c30e260b4c3b7c6ed0edd476e00483cea3b302240458d58a3af1ffc39051d580b600fc076815123a701bc8e8c0c3230b461437951cf8fc61cca6c6cd8d19de0f7c6c751cd86ba07328d0d1a10e91460e8c18deca39706bc09751c9832646ba8e3c7ff0e914716400872ea38707cc13851c188721ae42258ddf1baa37b41ec91bd1bea11d42b551bf8ffe1e3a8dec46300be06cc8ddc0c30e1646e637187a308fd46de39791b590021c328d9c0c32363461439d51af8d7246b6048817ea357032417151a981861c2c371873b039d469e39387e30e9d4696097806f23471c848d0c7ff0de5467e0e6919d8242466e39e919990021c62892c0952249465e3768750a32b013403c47db900e1f6a8c9c75101861bb4389518b8d72462a8c8c3ff00fd463e048918aa31b07ac111518b8226060a8c4c2cf230f030c3b491858ffe1c2a8c1c0f7059e1da4371870b0186118c6ef5181830e34da8bfc46f1bbd45f60f8823080ff018403f517b864e1aba8bcc6c70cd6013c02885aea2ef03fc03c51758d7245ce0488182a2e30eac8b7c553096545b60fd81fd0ced45ae28186aca2d312a43d986a50de31bc43fd5167814a11728b2c2e905ed458e36d86aca2c3123c27f84b4a2bf123c8aec55509691dce4088772a2b719e435251598c4a455e2a786d0a2ab155c8a9c6250da11fb63f686608f6f1ebc40887b6a2a3040c17147b590221ed28a6d14d0ced453e17082db01c1453601880330b1d452e09584caa29319ac8835147858609aa8a2c5530c520edc22951438a9e10a422951418b521b3c259513f803a00cc1e0513d80c2040403c513ba2763a3c1f18e84a27744cc74983e71d0544e63a487ff0ed144de06480cd0ad544d606680dd03b544ce1fb83e11d1144c603080ff00f5000600480050002118c1f084c3079a04c4897c795225b1f8c393512b837e15aa894c0d301b200da893c6c30f9a1fdc40441f783ea07dc33b512588ea10da891c64f0cb20b0423c80e0a24306fc2b346b38d221aca88fc4610905447607f81bd03b5446e07f911980c201e23dfc0ff00c20ffc03d41e38ffe1efa0eec1e30192077288bc0db03bd4456030810100f9444e23f91118f1e443e3ff87a289c7138c33384dca21b33f428e8d028ad306fc0ed45658ad203742b2510b8432084401b51098cda441e2ab86d0a20b148436187b710072044401510383f209a2880c6790d46167487fc7f30f97201c3e550fd850e43ee36187670fce202a87cc67505ed43de3f890f59022203a879c6790d0a13cc35250f18ce2199c2e785c9058e08c2877c493092a00da876c1f9058608e2350c6790d41) (ReplayFast.packedGroup 6 0xf7c1e852db88d2376a96cc73d03860bfc10f8da722fa36541258df2a4db17dc6f1473d8822087c0dd81a501ba036c06780590d721adc93692451ade054491b92c925aa366c923827104e600c401a81f3030210dc6c281851b46023439e88010e02026c68992ab1b3a0d84156824723111cf6386873d01860d240e652d5843e4b2491b8411037635bc0a89245034a016404582b301861c2c3ff86f31b5201c41fd8da4a59300f4694526da4da4afe232846f1bb149b6964803f24da1e3c3ff86f3253610440dd805925aa35c40768151257e01ba96bc2bb1b794b5693687930fde1c3c0dd81a500b2022c15980c325a703b40788d7ca59349b43c987ef0e1e0bfc0dd81a500b245f49648d6d01160acc07680c2a5a30d8416a4d8d81ba033c02c80670d721adc6c884371b1e0ddc1c084c71b1a0f32964d29b22fa361a936d26d25360bfc20881bb034a037406d80d5019e016435c86b7046200c401a8181086e06146bd8db501da054404582b301861c2c3ff873b06960732936d29b05fe10440af86a503760694046926d0bee35c415d917d1b0e475495fc24b1b7545f606d80d522f949b617f841101b6035402c926d257e4b242d991f122fa363a964c0dd01b6035435b82390c9207c46cc52bf811a4a6c20881bb034a037406d86b725921924046929b00b216cc8f88d79257e36ca964cd831b7a4afe15991d4a4db036c06a8059046208dc0f885b323e2363c1258ddc9a870f7c1e746338b6608ca208d18b0386353495e821f1a7e4a6c6a082b3037634ec07681a500b2022c061870b0ffe1e8c6a78d471a960fac242421f8376070c8c581a501ba036c02c86b7043e18cc69d8d4d01da0adc95e8411257e030c38787ef0e9a226c11e8d3d252e35040f5822b0b661924936489b81b6033c35b918d044647d46a04411a31618cc15b81bb1a7603b410f866f0cc6087418f80590d8a0dcc6a1824106c2226c20846338376019c964863301da485c6b94633a592087c0af86a50376070c0d280dd01b601649688241047a35cc6c486330fc64b12968c21f0376462c0d282b7234a495e92b81511a4d4b3606d80cf0d6e463411191f51ae1469602c91ed0f8a1d441118011000e4692964c21f0376070c0d280db019e016435b92c9056e4b449668d7f02a247b43e28751231a088c8fa8db8a3db016437d872923d94b4696482b7043e06ec0d280db00b203b40728d112556349c6b8814d021246348d3812ea59b4b2415b821f034a037406d80590d6e4b343f187110e9e088c114800d0b66030c32492cf88e645fa966c21f258a4b328f2d1e504514b36331821d0376037406d866b0d6e1b5c6c192cb8b9e1922964c0db037608f412291b1043e057c35281c3034a037402c92c30c661f8c0dd92c51b014b1e35c834716cd4b163a08727034a033c02c86b902a204bc0838181030a073a961cd97252e36ea945c6d71b7947366b892971ad946c60768d80843f0c0c10f48b3818646c40e9421f8376462c02c86c51a7603b415b821f06e6496c120836108220d4c4594411a31606ec69d83610386353495e81a501861c2c3ff876905a9087e8c581bb2516462c8e68d0b0076070c6a692bd056e06ec69d80ed034a016406d92bf01861c3440086e50e161ffc39d86f30dfe057c35280c9019e1ae4037821f082206040c281cd01364b061ae827305c510468c581bb1a76037406786b90d6e00cc0838437002e348c6a48411031a02728e6d18b0386353495e82b7037634ec07681a500b2036c95f80c30e161ffc39d86f31a4600f40ab806f047a34f48e69274a57f022c0438d412556342a95ec46f1a8d496e1818d42a39b06140dd918b034a34f469d91cd24b518ce15881eb01161adc388874f018608ac2d986330c9245fc6fa52bb821a06bc0458335060605ac6ae92b9a3d61cc23b0c7c50ec1362635b8d891b5a470e04991c2a56f0b0432452afa55e35aa94bc1f3252d4ad63ff92b38f461212958c063038a134c0a152af866a36f23c5c7ef0f154ab63be8798a557023c35b828f04d9481e90380c2a5532004953c70d018546de19a80c3236e05aa952c4652547030c887c485221e1c2a950c2c10c9d4a7e01e805901da061c03887190241491607680e51ade4914689529d821604246ab918b1a7d4a6e0499272a53303f417152978d6e024c146826ea4af053492b5293a44e073292ec33502d5494602c80e5013601c4924d2250e053576086812e986b0cd412e49878206261a606c06524c1261e0dd9175004a00c48c580910cde198c4c3831e8de3022c12e46a5a4be349435292590de230346ae424f8fea093c3ab87f8981b462c048866f0cc61b1c0dd91752392009418f92730542040c4c3c2bf01c21e0411947f58cf249723c0c64123bd05fe04886c90d720afc17180c901fa068c0bf46a5a4b2349492f866f0d6e4a4c378821b0d4a0bdc938832318920d1c60646f1a31619bc33181f1063d1a966ae92491a4a1a048c5925f0cd61b1c0e492710b521bc43c087f70fea1a92378c6f124a11a9634086790d4a261c0ad81551a451bc61c686790d721adc4c3806d252a30d460b83b1184e13e424585410d4a1bc42535295867e0b341b1529381221b2435c801d00a606040c181bb03454a4615f82e2a4e71adc9394775900e1dd2947c05901da06a40e6812f23d6)) (q (ReplayFast.packedGroup 6 0x18dc6b98d8922720c0c0938d8b021a0c0c15b80dd01b6033c02c86b716d20cd43948229044616cc0f2864904e24a2a394c1a50d721d443e28729026e15745d34d8b825a071c6e68dc506ca34a493d8b5e9b13087c3b6921f0606049c3378663063e18dc6b982b700b203bc6c48d8b227236bc6fa5139860618dc91e8d729b5f022415b8daf1b720cd453d4daf834a037406d80cf0d721adc138826d006a09cc21b918908da378a6c5c059056e0c0c31b80ef1b1235cc044812d034a036c0678b690dae1adc8c192af04e609b26c4c0dd01b61adc32485b3227208a26b9c2b7025a036c067923724961d443e287130df604b40d280591aca35a4078846507f6030c00180728c6f04b41228d69048a08f41208303056e069406e80db00b21adc0448d891ae646c48e681eb066a0d6c3bb87790fde1f8c3a68637045649146c14d89847a090418180db16d20cd46c48d8b06ca2df26c5cdaf252e362a941c0dd0d6e036c324866b0cc6173a89cd13905a91fae40387eb0cc1487e3b681270cde198c18f921ea4f7022415b80db019e016435b833502ca36e4138826d255607941398d1f0446039401d809b25061d4292bc34714f548f618182b724791cf60f5873ca47b06fc08681a500b21ae42b284bd026e1c9c3f1874f259a09146c052379ace06fc6a9521f8606482e1a38b688edb087c093812d01ba036c06786b90cde198c35b866d1aae35bc0df831f1b4e1db48be851d1b4610dc6d084e5006a131c1388d9b066a0d2c5b2517d86964b1a3b6c21f1ade06fc6d3923701b6049c3378663063e04b46ab8089034a037406780590d721adc3b68d9b04e209b401a8273086e368c28e8d2905ba367407782ad23b934a635c8b7b06a62f0a3b6c21f1ade06fc6d38127025a355c35c86630cda0cd43b68bc30aba13945e0476d843e35bc15981bf1b4e48dc0ea876d1b3a0d946cf476d825a355c04481a50192033c02c80ef23ba09cc13c82751a26482c6c242278dee1fbc39f81d2843f06943b68d29043e054407681c901b6033c02c86c50d6e0adc8d2823d048a45f4136921f021a35749478725030a06243f782270eee0dcc1ad83351a2a49d46c3521f825a35a28becd290eda072436282271b7f0b741b94d298eda04b410f81511aae0434694928e9ab70cd41ad476d8392049c09681c70606355c3b68d29830e34a268cd2250ed51db668c8d13025a355c10f815101da069406d80cf00b21adc0e689110e820d4419a87e31b361db4138826d255607cc1398d9d1b0a091c1674d19825a355c044821f02a203b40d280db019e016435b8189039a24443a083350fc6366c382826d04e600ec04d4911821a02240b587218d721cc43f7872502621b8625e8564843f0d2c1ae815101da04b40d28059043e089c6ab80891aba1c8439387ff0fc61bfc37987110dc2030c4888d85007e01bc1258da8922303b406480cf00b2244403780390076344c93a80b11b3a0a4491e4911825a355c044835d01da032406d82cb1b3a49d41718d1304e61d7e01d8dbe8dc3037406d866b0cc61adc90f92cb1b55089e0a880ed025a06948be86e11ab6089c6aa92971ab20ac48d282451ad1089e0a880ed025a069406e80db00b21adc11e81e7234a47b415c87c51ad61d4411346e1834a45f4370815101da01640448d5d0e421c9c3ff87e30de61c443a7875f1a32244401d823d00dd45f60a880ed04820aac8d2475f80b205440d28d5d0e4e1f8c3a787210ffe1bcc07680dd01b61adc3af917d234a01bc15c8007007e365c113c227248b16cc324517d847a09149614dbf8312026a6cbcdbd252e36623afc05902a206946ae87270fc61d7c04480c901b607ac15882e30e7b09cc61a46e182a203b40d280db00b21b840448d5d0e421c9c3ff87e30de61c443a7873d048208f4122891124ee365a488c1a501ba036c35b8d8903d60ac4061822b1b7e16cc3248dc68e7b054407681a501ba036c02c86b7234a01bc15582b10572001c01f8d89044e4aac2d986491b791b860a880ed025a069406d86e1234a0aac1588d5b25563562370c12d01b6090411e8410843f072410f4411a4f6356a10fc6c9033a04b606e80db019e1ae435b81c30376087c208812d0dc249146d38d6f25924b546cd924704e209cc0188035030210dc0c28da3011a1cf41b08d9d258a4aac3f18d130e0a026a39ec151251e4a7469446e18822070c8c5929b0dc2244495f873c9223198c336808b1b66131c27289108e7b1b8494d84110376070c8c581a500b21cf46b880ed24ae45f40615257a536198c33684e51b66131c1aa8bf0a2fb10440dd929b1ae20544076812d034a033c02c86b90e1e1fbc392812f020e06040c2917c8e7b10440dd918b24ae1cf40968411034a033c02c86b925b60604083812f0e4e1f8c38892d8a5b706140d280590e7a45f496cc2b3018545f609684110376069402c870b0e1e1ffc3f7873b0e4a04bc08481cf1a4d1cf60dd92d28dc34a6c09684110376070c0d280591afe36e4076815101160acc37080c30e1e1fbc392812f021234d2370c1c31bb6118c6f4412d8822087c0dd81c3034a037406d80d5019e016435c86b705fe1cf46d38d7f253603b40a88db901160acc8be8d95007e07a496c91d500de1bcc3ff878f0dc24b6c6f184371bb600d41bb83810472005c6e985b3025a) (q (ReplayFast.packedGroup 6 0x3482925c097031649ec36b8d369b1b04b4104929b23b2097413081e91b3236542fb8d8c922336246de463386b2071c104812d01ba036c06a80cf0d721adc92584370c660e046af4637825a082494d91d906b2069402c81c717b2030c38787ef0e4a1c2c3ff873b0c6e4a0c6de89111ae14a0e31b812d04124a6c8ec8359034a01640e38bd901861c34400875b0e5e0cd40b5801300220974139929d07d60f946f54d2d887210ca31bc12d04124a6c8ec8359034a01640e38bd901861c34400875b0e5e48c406480db01aa033c0c28637246635dc19a928302e20044085825d1a5a09cc02a80b09aef4af46b84d27887211fa31bc209253604b48ec81c717b20d640d2805901861c3c3f781630e4a1ae431b81c50aca12f46bb8d3b1a4e4afe0a681309aef061c6918d3580b205440984637838e059431b81871a6e1b5c69a463784124a6c0e38bd906b248c409691d9034a037406480db01aa033c35c86b71b0635c46bf92830c6e35dc1c08436922324446c452bd830e34aa94ec12d04124a6c8ec8359034a01640e38bd901861c443f187790e1e1fbc3c992310192036c06a83cf0b664a3e11b82e305fe0d741ad528380b2030c38887e30ef21c3c3f787930e1a20043ad83df06f20f3c2d98233046e079417f825d25820d6a93dcd4d1a6a347c086818b02d5496e0f781ed0c32200a925c209253604b4922c6a5247b48fc6b5521f8bee107a488c12d04124a6c6ac81a500b207146a081511aba24441a281cc97b30acc96b46338e1e1fbc3c98377006a01641ef8633079d1d4617f823086b3071c23884631bd9071e9188209253604b40d280dd019e016403386c90d7219ac36386b7038e11bc23484631bd236dc6b28deb1bc206fc0e283eb086610dc6be8d4b07020cd40a884050b52374422e891117b206142cb92751b25071e06e86b701b619242d98209025a4a6c8ec81a5019e016435c81c71b7637ac15983e50186487c38784810fde10e43c98433079e0df46f241c781ba1adc06d86490b6604b4104929b019e016435c83eb038e1d441ac83d3079e131c1bb837d086e35240de8d7a86b347640d287930f2a1fbc3f1870f0e4e030c1598d711ab206f46a0810d098e0d6409b475180b203740d28209253604b48ec80db0d6e19242d983eb247a06fc3a88db8a47b071c02c80dd034a082494d812d23b2036c35b86490b660fac6b887518566030c38a92ad0ea1071e02c80dd034a082494d812d23b2036c35b86490b660fac35c81c70ea21e4c3ca87ef0fc61c3c39380c3056635646dc81c50aca350425e8151021a04c23a8c0590d720f4c1e784bd06fa15943a841c78392016406780dd034a082494d812d23b2036c35b86490b660fac90f923101aa156c0e384851b6e0acc374824b1b26372c1869260a43f1ae435b87a70f5a1fbc3be87930e2a0f3c061837706fa0acc8edc4371b6947368ec8d591aca0acc95151b1a44a1e9a8c1c343100545fe1598335002600540b8841704c544e612683eb0dd301643744daf8dde0f4a3a8c0dd019e016435c86b71bc610dc6ed837707021d426c5c1bf1b131b5c6dc4d73898e48726a1c151251d226e8ed8ddf08d2379a3bbc70b01851db61fd84848e9347646ac81eb0e25082694182088e8b0f9424247298a3a18d619a8bf48413082410fc2bb056e36aa104c729043e06f431a812d034a036c06780590d6e1d246d58d6b1b0637d48bf808901861c2c3ff87450eda36f4138826d03ca07cc1398d99047a00fc104476d825a35ac04481a500b245fc061870d10021cbc06e80cf0d721adc19a918102de14746f38433086e377c21c83811baa0f7c8de8dec8e931ca431a812d0dae369c6b387491b720cd43b684711bb51db63a48db903d604b46b38089034a037406780590d721adc061870d0e1e20043f7875b0f26098c2fb8de3086e376c1bb83810b7e1d466a18dd28e9304b46b38089034a037406d80cf00b21ae435b8271006a07940f984371b2a378c11e846d0e2616fc6ed4305860a0c0440146378d721adc31b4729843e06f496946379af60cd42fb851d17f5087e10f812d1a7218d46a680cf01ba1ae435b80db0c6e35041388035086e352428e8d3f03e634f411e8ad28e27464c1124637843e18d46a692bd1a7e18dc0968d390112069406e80db00b21adc15887491aa219242d98729044a1d443e2871301861d7e0788d4a8e93087c31a86d71a9918d610f81c51a7e18d4394c2451a9d1c1e33586630d6e174c6044635843e071469f81bf1a76198c06e80db0cd61adc31a875f0c6e04b469c8089056e03b40d280590e0e1d443e287130186119c2388dd88e0f0adc1a582228c6b087c0e28d3f0c6e0adc06e80db00b21adc31a82250b6619246a885bf1a8d18de06d80cf0d6e07940f582711a8118d602c821f038a04b469c8d3f037e34ec0768637056e1d243ff87690c6a0b5492d4635838a087c0df8d3b01da04b469c80891a7e0adc0d280590ea21f1438980c30e9a1fbc3ae870701ba036c33586630d6e1ca46a081eb066a098c31a875fa5963542394c12d038a34e404481bf1a7603b406d80cf0d6e09b495582730ebe342a31bc089056e069406e80db019e1ae435b889b0ea21d343e287ef0e261ddc061835b066a35041388035086e35242308d4a843f19bc3318127043e1db490f8303063e) (ReplayFast.packedGroup 6 0x9cc13781e503e61c4c1118d950b7a16ec18082811005058e049870d10021b9438587ff0dfe05a404480590d6e0af4955826d04e2347c13981e500760c1404d840f02c6005a13dc6d71bd905a60b0816904f606cc04486d71b8d37461c080fd08b9371e6e380f11bd9371e15992cf00b2030c385870f0ffe1fbc3d187931bbe4b3c6e38dec9b9349bc21b4dc780b20f9404a86b90d6e15746e0c3cd1b3311fc1bb8439086909ee0b480950d721adc13d80df054e10cc21c8d99253636cc8de8db69b3309ec06f82a71b320af46e080ef01e2370a6e0c1610d6e1ae40b48095086e0e0496781b301120164061870b0ffe1bcc36b80591b56377c6e38dd5048201041ef80729b330584945427b82c2145413d929b2515145607780e501e236dc6e192ab1a3909ee0b0821f02d24b3c0d9808900b2030c38587ff0dfe1b5c13d43058076027a13dc0950112019c35c86b71b7a09b41388273006a07cc21a8d990872470401f809f1a4109de1b28dc882d3058428e86d71bcd058635c86b702d2058404a8477086610dc6ed843906ee0e046e9804107be37a4044805901e2118c13b82a705820b1c6e28da7048206c4096427788c603c435b86490b661204888875e82cf03bc234913882c305a46f185170a3e338c0b3808900b237a4078846102c20a9c16082c7058a37146d38db9048207ac0d880c30e1a1c3c40087ef0eb61d348c38263231a09ec13b85f9060905860b48de31bd2118428a81611b7206c40b48dc11bc5146e230805906fa146a6e0c6b70c9216cc23080f10112016415980c30e1a1c3c40087ef0e5e1d6c3c9917f1bb61d7e02c851b87ca0f3a0b0c6b702d237a407881670112019c02c86c7012649cc13682711b4e09cc01381f301c2365416f823d1b8a0a941559187014605844e6451582d2378c6f481691bb60f9406680d308c203c40b3808900b206c40e38db90566030c385870d0ffe20043d1875b090210e4209843b087a09846e98d1f04e648120e3c0590d6e49cc1388da703e60adc0e38d9482d31d7c16382c1054e037c06885150a3614740d981670112016435c86b702d23704219843708720e048dc8da51b8637646e8824101de11bc02083df025b04b406151b98366022402c80f108ca46f40618dcf0e160fc48dc4dc180b2337c6f08dc11b4603c423281eb0482030c389870b0e1a1c3c3ff88010fde1da43ad874d05a2098c111861304ee15ec182475f80ce1b2435c86c50d8e1adc3af809508ee10cc21b802925391d7e0b482b3247105a628e81b301121ae435b81690ebe025423b8029086d4a7607083812506117291cc51d0366022402c8de101e21194061870b0ffe1e8c6eb874588ca03c43a251db897a050a3afc51d036602240b4927b0ebe36ca0b4cde108ca1c846eb416782ce05a48ed9238a4df00a407051db8a3a1ae435b833524de009c011802901ae036413891daa473022435b83351b72024c93982c524f609c46d38de303ca07cc15b8d95007e37a402c80f108c2030c38688010dca48e46ed528381fa1962937c51d066a49bc6d98dd724f7024c35b82c504e200d435c8477086d49be19a81670ebf1d7c237851d0112019c36486b90d8e1adc390809508ee10cc21b8439006a0e0422e926f01f646f407082c51b6d1c8602c86b71b6a37840499273058a03c4390475f88de147404480670d921ae436386b70ebe025423b8433086e10e401a838108ba49bc8de8db7058a09c28dec08901e20f948de526f8d6e0a9c15680e104e203f46d6475f80b21adc6bd8db51bc203b40499273058a1c8613883e51b4607cc15b8d91038f030c11e803f025b1c3c912807280cf04b40e380f11aca071c07880671bb118ce6fa84c71aa108266f686d71bd1019e3368633037e198c0de84e5038e03c4104929b0ebe36dc03386b91bd20cd42638bee80cf082494d81c701e236dc19a8633037a071c06e86b70ebe19b40df866309ca03c407280cf00ce1ae46f48d1d1bd6147426383eb1bc22f4c219844b080918ce96981c7825a071c6b081c7025a082494d91d9034a01643908633037a06fc925876d01861c34400872f24db351c6d9810d066a05c292ec6d724d9496e8c08d828e2b1c540614ddd8dae378a6c6c545066a17dc28e851f22fe0984131841b19c61b4c1a1925a9a5b353428e8d489a471b5c6ed4721825a082494d91d901ba071c319924b034a01640df876d01861c2c3ff87a3019e1ae435b8ddd1bb637641fd851d090234b46eb46338c66348c0e281c7025a082494d91d9034a01646bc8d471b1a04340a88720a4970acc94d8db29b1b351c6d9810d24b9362e3f786e69a47071c6bc81871a5d18ce10481c70eda4a6c319476d9bb611946ec46339b660acc09691d9034a0164061870b0ffe1e8c31946379bb61b5c6ef4633838e0d666ee876d1bb1071e1ac81c7025a082494d91d9034a01645ec80c30e1a200439786330c6e06f40df8d891b1a362c0b5810b021a348a6c5c209253604b495783351b1536268ec8d8902e204349374d89a55e0cd46c44d8d830a04b4104929b23b20d640d28059038e2f6406186330c6e06fc0de870f0fde1e4c38688010eb61cbc91881651222492c941927b253a09cc12e8d8d03d234f294ec0dd0192033c36486b90d8e1adc05880b70042015421b8452a50749d493dd27b0dae)))) (q (q (ReplayFast.packedGroup 6 0x71c6e981610d7219ac33186b701a6037c23c84751baa37646d28de10ba616fc6658bf90bee0d1c6cb8c3312370b7413647219b1a17c48f381b1011201646c685f1043e030c0b080670d7219ac33185d30c6e1c842df891b17f20cd436b929d1b7136760858d369b1b071c6c6821f0c6e19ac33185d323ce06c4044805901861c3c3f7874d01be034c0b086b90d6e37b42df8bf9066a0d4c36b8db923ea08aa6c8c4190be617e436a854b0222043c8c14d8d8362071c044805908ee37846d28dd906fa0adc061870f0fde1e4c6c483cf07d637aa6c4c5b91bd51076400879a838f071c22f846308ce17c46ef41c7838e019c35c841d0ad5346e04982bd01c11cf604a8432883b06c40e3808900b211e423a821f01861c3c3f78793083a36846d1837d1b39107604481b100b2030c38688010f361d6c38587ff0dfe11d406f80d302c21adc6c483e506fe375c39e841d083217dc0048d1a9b1302240d8805901861c34400879b0eb61cbc38587ff0de6198c23c866b0ba611d406c81611b1a375c39e8d890831363604481b100b2030c38787ef0f261c34400872f02c2019c35c8d8d066a05c45fc8107002604342df83cd23b635426c6c08903620164061870f0fde1e4c6c68d970b7e4a5c374851b047a36426e7c4651bb5071e6e781c70be218da94ec2bd25171adc049826d250f0b7c07052398206076a6e7c1c702c201646e78636a3cf369c36b8daa9b9f06c422f80df01a6022435b84771bae368415b80c30e161c343ff88010dfe1cbc3ad879b0e7a1064004917f1a3736cc140826d1a3609cc04f473d856e03340698089087210ec21e8dcf1a360a0402a8db30e7a02d26c4c1b101120164004917f00e636cc11e92971b1d071e0e385f1043e118c0448059036236240614d139b360a046894dc19b5636662dc8df69b131c2c3ff87a307ca1e6623184848e43058435c86351b19071e1f284630112019c02c81b10e42087c23d80c30e1a20043978dc1097a071c3cc80d902c2019c91c41c7811206c402c80c30e1a200439780df01a605840af86b71b1218cc0e3929704e2131c69e81e51b3234fa6e0c70f0fde1e4c38587ff0f46034c1f2846300b21ae435b8dc08e4306c406f80d901a6118c044806700b21adc39084bd23ce030c15982b71b4e366c26382711a7e00c40a151e78e4212f4945847708c6019c386870f10021fbc397879323ce1d7c9398799819a03643378663028e07841b283168e4311dc0d880df01a60f94231808900b21adc94e80c305660adc3908d9b06fa0a0413683cd1a2609cc3cc843d250e0c1294ec0590e1a1c3c40087ef0e5e1e4c8f383cca51711dc0d8846302c2022402c86c90d721b1c94580c305660adc3908d9b05021164689843d19114a2e23b80d907ca118c0b0806700b21c3438788010fde1cbc3c991e7079a1d7c25e923924e749cc2dc8da7098e34fa939cdf3098e353a937c0d92473050c6bbc1b101be034c04486b70062041c138817102da0cd46bb51e783620584044801306fa05c419a8720a373030c8f3813082c3058435c8067237215aa90ac37706fa3784902c6b90d6e470604a8436a37b4ad43c751b982c211e48d2c6c50d8e193a89cc5f716dd444603282bf01c1103e6f08ded0bee103a882cd1d050236da0f6c72f0eb61e6c0f6440f8cd6198c35b840f1b49336e1f8847e8be319ac33186b7222105a60d8808902d10dfe23c8dde83df1d6c3978089002600541bf816b04c609742a283430be244120f6c335056606c404486b70a3e145c8bf85f70836098c46682610872186400881e903de07b413986d302d606141a180991006335c66d80530171444616092ca9bab11e46f64d9d80b21ae46ce4dd380ce371e35c856a9b8b0df494d80590d7236dc6cec3e50dc20f326ccc0590b7e08f43894d97857602240d8805901861c3c3f787931b6a366c6d985bf0a3636da6c6c70f0fde1d346de809324e636ac10f806700b21adc6cb82bd047a079c1388223004e00c417f83030282354268fc3032349232e4658dd719c711846ec48cb88d2118c6f04515855a0adc6ce4169821a058e181921c82c305840b481630a2a1da6465808903620cd43b448cb81e237a23b4d2150ed237d46ed8471056a0164061870b0ffe1c3c3f787930e9a232c032870d10021d6c3d182bf1bd2338c3af85b304660794318826299c7025435c86b71b31232e6fa82b51bb611c403380590cd6198c6d385d303d616fc11588cb07a60bfc18184bd028e353228ac16102d237d40b18ddb08e202540448db924e6369c15c85bf0a2a06c4671451582d236e40778515057a3712671c09524e6369c3b48ddb19c61ba41208dc48ed31da46ed4ce39bb6025415e81c70ed30f946f4416382c205a46fa866b0cc61adc6f1816301de03946e28d1f050236e42fb83351bb617246f985bd8b6a30222ddcda71bea19ac33186b71bb6103e2e9835f8b7e3022140c2bd2555058e0b48de302c205a46fa846d011201640d882bb01861c34400872f0eb61e6c0b1929b1b7217dc19a8d8d04c600440b5416382c205a46fa846d011206c402c82bb01861c34400875b1b4e058c6dc85f7066a07ac131416382d2369c0b08df508da02240d880590576030c28b851f02c6371412080930576030c38787ef0e9a1c2c3ff876919c61adc16a918706be) (ReplayFast.packedGroup 6 0x34bc0458303029a478a6afc0591aa234dc6e18daa8dc705846b0435981be0364069841102c21a9403386b90d6e1b8c8c58183006209c45ec8359046616cc6af84751b8e0f94078845f01be034c02c81c722fa3524698808b007a05348c24d5f8822357c371435981be1adc06986b900ce060c0188271020e462c0b086a51abe11d41ac8dc7836a35446a48d4b8bee35021accbd901e2117c0b086a500b2352c699808b01861c3c3f7872506b201642df8d511a6e370e181922c9a9703c422f80df01a601640e38de71b4645f46a48d4b1a61357e06f86b701a61ae40338183006209c45ec803307ca03c422f816100b2353423d84350872244404591ba9a43360c8e48d209a97022c0f58303029a4782699cdbd0b7e366a371c1610d4a35ac371929b1a651b8e0b08d6b05760f94078845f0d4a355c2df86e31a6748fc23a924c8dc7058402c929705023554686823d0dc5105e0b0924e88230b040b080670d921ae42088dc70822105c0b088f91a6617c40b0806700ca44448a78d6102060b7c0bf4d3388c60f942f88dd31a6523e636486b90d8e024404780951a1a116447c8d629a6705846a6929b00ca34cc03380592222453c08182df02fe4732208c4171a66058403386b90cc619b4069845f08ee11e46a68dc3082235946c68de12316060c0468d4b09ca041c2638bef06aa357a6e1c16108f2353422f80d901a634cc160806700b21ae46f58d6101160acc8c581830186351c083870f1a5e1fbc0a68725025e460c1818da08823058423c8d4d08ee117c06984171a660b0403386b90cc619b4208917d1ac6378c04582b32316060c6a484e5020e131c5f78d5f86a64872208d1052536058423c8d4d08be03640698d330582019c02c86b90822462c0c18031020e08cc2d9851b038e1e5415987e31b7235046958727098e4afa208c08d220a4a6c1f2816108f2353422f80cd01a634cc16082c900b235641598dc3018610e421d843d0e16357c68687ff00aa02d437982dd1ad249fc208824b00e544160b084791a9a11dc22f80d31a660b0403386b923ca368c8be8d631bc60adc0459104a3cb058423c8d4d08be034c16080670d721adc8f2918b030600c413891e723df0acc15b8d9aa3cf0df404683e51a6601640e380c30e1e1fbc3c99273079947960b084791a9a117c6998d57056e071c3a2c5b91ad1105e69982c102c2019c36486b9082e1d146e3cd651b1302448d78183004a479c07047459a66105c0b080670d921d146c48d61012247bc8d74d899a66105c2f84ccb8826447a3a2c6b71a66105c66582b30116058402c86b908c60f946e98d4d0186371c38587ff0f461d142408d671bc610e404884329a67058403380ed01ca03c46be8d1d2392359220bc16108f2353423b845f01b2034c66582b30116019c02c86b901861c3c3f78725082e460c6c48d651b1a462c0c18d4b020e131c95f8d32a307058403380590d7235848c581831a8e00c40838d2f029a04bc17f926a9b13058403380590d72371c6b18de32316060c6a48107098e4afc69844179996022c159816108f2353422f805901861c3440086e508ee034c20b91831b4a36246f0441781160584352806700b21ae46b08da11bae060c0f58417020e005c01e8d2ea307058423c8d4d08ee117c06980670d72371c6b18de31b4644168c581831a92041c6b9c3031ae5332e160816100ce1b248829183253636dc6ac8ccb012246bc8f291efa222479e07e8103034547960b08d59231635040488d2b029a00f4352805908ee11e48be8db91bd6105c1f284c700e20f348edd1bf0de5460e2f8910505820584069847708f2460c6f5917d1a9a0adc6c4510581ca03c48824d89811a117c0b0805901861c3c3f787931b8e35946c68d89231647c46a54deb82c2019c35c86b71ac237ac6d9518382c2019c35c86b71aae37ac6cd517d82c2019c35c86b71ac636d46f5d1ef0305371e0b086a50826370a6a6c1b5037235348c58d669b8702341f280592375071e02c808d0dde146a0b0c1c701e2039407781610d72370c8828335152a071c0b086b900d625fa6e2cdd90d7236946c4864117f134a68be8d2899c317dc6eb4769897a15ba1acd2231b5509ee19a830316cd071e9188067038e332c6ec8ccb08be11bc35c856b1bd1071e0d881c706b237620e3c359038e0afc94d808900b21da46708bd90186460c04481c725360afc1ac876904f6338602c86b70c9236dc2d992151bd60acc1f591fc8ed30d640e3929b011201646708d8d17b2030c38688010f360d646c681c7253605840448dc50ed211d46ea910f1bc1363623c8de899c30d640e3929b02c20164670835904f5338604486b90d6e11dc6f08ce11b6e0df4159833501862fec38685f30bf21b54400872f0eb61e6c0b88dc702dd0d660d8808900b2071c6c6924b01861c2c3ff87a306b1460e38688010f36071c94d80670d7215ac3b4c161011237d46dc8769221e378a47cc43d11f1443e1be921e9bdb1ae45fa4dcf8cda198c27286b91a82131c65a4dc5a53636e423a870f0fde1e4c94d8dc51b69371e20c854b00220444087918304b936360b0808900b236340618d978d720d545fa4d8d87ca443a665c45f08c6371c6e74721a3ca030a31bc2b12319071e03386b9038e117c2b58721259e37d423886368e43117c2f841c78e42)) (q (ReplayFast.packedGroup 6 0x120c6b7427b8606351c6a884110b7e1c1a13bc6630cd6174c35b8b6f16da17dc6d58d991bbd0826087816f0cde198c03d831f1b6a366c6a08303022336f466e86b90cd6198c35b8db30ba634cc5b68bab17720ccc197851f0a2e1b4c2fa85ef1005043e337866300f60c7c0878d631ab2355c69c83031a4a17e42f98cd90d72198c33684371ac213946b384c716ca2e8436a832d06620822087c07b021e19bc331831f23de476421b81110cda198c21b84e50be20cd413b840f1a5a09ec6d18dd71bc60c0c2638b64881f1ae46948b6717de0d944bf812b1a8909ee336866309ca1b2436386b71a5a14746d38ddb06062dbc5b2841309862d8c6f7845908a601343df427788be37b46968277021a368c6eb8de30e8a35ca13bc51d1a5a369c1818b68822319bc331831f00ce1ae46788ce9221a09ea087c66f0cc60c7c6da8d9b1a820c0c6a086b90cc619b421b8db309ca36e4263851d174101ee03d810f02de044435c82771bce1b5c2b58de284ef1ae42b581ec83df36842da8da883db0cd40f685f70dae16ea0f6c6630cd6174c6ef8df50a3a09da0b7d23d1a490446087807b02de0444031871c82df01ec087811108be033403191ef23b21ae4335866308f6156c8fc85d302de337c6d18dd70e8a379c19a85bf01862fe4386870f10021fbc0f787930d4a0f3a0b7c10f23b201ec8f791f908be1ae435b8335081e07b45fd85f71b0603d4061870d10021cbc92d816e881f103c6ec41ed866a198c33585d323f2117c35b86e30bee07b460488010e1a030c07a8d6f0b7e35e2371c45f1b0603d4061870d10021cbc8c08d9d02d5120e07a92a903d909de35c83350dae37045fc411180ce19ac33186b719e233f468383350bee174c1af8cfa821f17c4241810300c6019c3378663021e33ac0f08365062e1b8c0a0410f88f2120c0818111021e07841b28dcc8223040c13b81e0821f120c03d806323de476408788010e961f04088871da23a48048bb46e3803a45da088c51d23f2117c031806719e233ec0f5855f097a051c17f822b0b723412087c45f08f21b8c3cd875b0e5e147408186b90d6e0cd48bf8dc50e3a2fec0b8816f083209cc30986d50bf2044408781850a960d0c21e920319ae200a371c79b0eb61cbc28e806719e233540f5833522fe098c38e81711b2205ba241c2c100c647bc03386c90d8e1b8c6928d6319d635946a9810101ea120c070808f11f2116420988fc8dc717c403d91ef08f2120c3a286e31afe03d46c647459bc203d46bd46e38a3a18d635c86348c67019c67680f519fd01ee8ec863300ce33cc6da8dbd08da366c02e806323de01ec06186e31b6d01ee0338cf31b7a11b46cd805d0202018c38787ef0f2636cc1be8d33079e0f541eb84bd00f600740a14727a32a3452041c051010518ce03185f11b6a36dc2308d9b00ba019c67991ef23b211e431980c30dc703ac68a804d244118ce6da8db306fa35646dc851d08c2019c67991d90e1a20043cd8419087610f46d88d1500a24882241d1f908f2117c8ec80c30e161c3438787110ffe20043f787e30f461cbc3a687790c661b8c3a282ff0e4e34946b18d651a52104c241474f87c612123a2c45f23f2030c38787ef0e9a1c9c6ab8d6103d61d14115472788be47e4061870d10021d6c3978479019a0b041718273066a1c7612e801103d605c46d1851d1b4d1b8e23c80cd00c6019c37182ff0e3a33ac03c801d02811c76066806300ce050400e8d7700f24432371c35d23f2117c06680631ab6355c6b28d6100ce07ac11585b9090a3414352c3d7010118ce38887e30f861c34400872f08be36d46ac8db90a3a157c25e926e8a330484289c7e30e3910de23c85f08867016406180590e1e1fbc3928751025d105e1b081cc8823352c6a8437f94ca0d1c53142098a32144c401406780ce48c20b0c2b3055a36b2033c41100ce1b2435c86c70d6e08240b0929b057e2f641bf8095086610dc6e8911082c308240b080670d721adc20b8633012a10dc6b08033030518ce20b8411043e08240b086a500ce016435c86e30122462c0c18bd9020e0af4319856f097a348467085f71b46352469881eb0606053409987270fc61d3c907822a99c3462c6da8d41036a3382690c0591aa236f46d581b50606357c39387e30e9e46341228df68c670af4691863299c31ae404880670306041c8c581610d4a0164046846d0bee366c6958d41029a0c0c09787270fc61c4406180ed01ca35c48e48d148c6705846a686b90122019c0c18107231601646de8df51abe022c96787270fc61c4467080c2882f082435c80670ad61044104816100ce1ae435b8417012a10dc0199175249d105e208821f0412058435280671136105c5ec82bd1222022c92e86b90122019c0c18107231605846a68d510c6636ac181921d19c303b40728d2097b31b2435c8d8886ff0584922435981164872104c3590412037c06981610d4a019c35c86b71baa11d46b28de1030617dc01882711b6d0826208820906b310441ac837f19c21b8c8c5929b17b205846a680f108be0164488808b01861c2c3ff86f31a4603c402c8d511a6e37dc01e814d07f601c2670c16106b20dfc6a68411043e34ba1bfc0df01a60584352837f08ea33846f54d2f81e2117c06f80d300ce016435c86b70dc6462c0c18031020e09c46d98da11a8e) (q (ReplayFast.packedGroup 6 0x1e4c1e785b30c9211e48868a950bb22fda2ddc06706ca33da28fc06719fe040c36486b90d8e339422c843d11762f7c88681bf08f2444228bc02702224a6c03386c90d8e33cc6db8517009e0134900917900a234ac6c384591a2a36c421e818b1b76165c51d451780ce4a6c679832f820647a2104c1f10435044691891a5004e0afc35b811108f219242d9929b23b21ae40d882091b6a37843a28dd71bca0acc02f846307c6030c38787ef0f261b841e942098362009c15f86b7022211e432485b32536476424181010b7a0cbc17182730a2e0acc19a85bb0412147c6be8d791b0203ac1be83e31a220f3c93b87911ada20040f4875b1869147e15982730b7a040415f86b70c9216cc03280f501ce17cc6ec85ef009a0df40f4807d186a0f5c3b192ad079d082619a82b304e616f40d880c30e1a2004397875b04c230d4008800703d205c420982090a3e17be6c982971a3916ee23c805b00be205c6a381c52221147e19a82b30b7a06c4061870b0e1a1ffc40087a30e5e1d6c1308c350022332c0b845178b7a4a6c0328d710a2e36da197c0270b7a4a6c8ec86b7057e044423c86490b6606c424180650cd61b1c1ae82dd065a16ac28f83350b760cbc2f785f31afa03ac68845f381ea039c68e45ef820246522dec46919c516ee02f8867118e221c1038d8e865f0acc08081b100ca030c38887e30ef2356c17f832f24d5147e080929b00ca35c46db88cb0a2f36ec6d980f507c6017c1be83cf0f1e1ffc3d18481087a1c9a241c06719e618cc67f8cfb1a0a0acc230805f06fa0f8c8fe4111804e4a6c0888db5066a019c67e810100ca01e402692012466285a12ed1b504c504460d88027057e4a6c8ec81110202120c28f85bb04ba0b8c13985171b9616f407a8d748b7b030c38688010eb61cbc38587ff0f46373428e85ef1b661d3c6dd4517857e04041718273253616ec24181b10a2e030c385870d0ffe20043d1872f0eb616f46f48db70a3a17be19a8c35002205c22dec1b1253616f46dc8df31bb60cd461a83e304c20044240841302e116f60d8929b0a3a34a4186926d1bda0cd46e7425da53616ec28f84830a2e09722ddc2b31b7214746cb451f88d21db228bc10100ca145c6be80e7232a347228bc10100ca03d407592288907017c6d9833511810976196810103624a6c8ec86b90cd61b1c061870d10021d6c16e85ab090637a46db8d930a3a0cd40f48bf7152a081c12e44838cd61b1c2d580c30e221f8c3bc870f0fde1e4c38688010eb61cbc38587ff0f464a6c35c84830a3e147428b8ad28a3f0afc94d80651b7237cc19a917f251e16cc6ed83e3079d145e35c851d0a2e0cd40f4825d040e2fda28bc6b91b7612142f28cc089071ae46c387291b2910de162864888230184027807c8667007c910428181fe07820f6c34703d9009e013923084ef1c44061426d88c2486a0b7c04d00c2488203dc04f2235009e35b8027019e036c0d2807b1ac6355c046805d056e09dc0b78d6b252e0a04136846d1aaa343413980450666082407386d7246d0cce21e8d6484ef355c15b805d1ac602340d280dd01b6033c35b86491ad235942d9846104ee4a5c14082711aaa34340f2823f066509de6b18d6508c2036c06e86b70c9216cc6b48d5700ce33ac0d2841101d609dc6864411856e01740338ceb0e9208fc1968d54866703ac389432d809e44f213bc04d2279087e02e92ba83df495c53e41ed8d721adc5b78b6708262d8a088c067221a18d4679410f837e067203dc663004e03742f8866b0ba6036c067866f0d6e09dc01380dd0be2087c331866b0ba6226c8fc8089034a036c06786c90cde1adc03d831f03da06fc196810f04ae4a5c140826d04e2067c13981e5022207bc6d08d3f1ade344c6c2837d021a062402280e7002e0ccc04d41ef8606351c69d8d3d1a1616fc0738d4f047e1c4a088c11103de4864088c6b916da2eac0b28a0a821f198c33585d30d6e043c0888da11b3636a419a85f70b790cb6331866b0ba61b2435c8dab1aa2377c1818df70b722db45d592af02ca0a040cf8a0a83db009c06e85f10192036c06a80cf0d6e07b42078911065e09c213bcda31bce484413b831f1a920c0c5b68335068e36d448d8b8084ef07146ee411186060cb419a8d40821f1adc0888335227101ee01380dd0be2036c06786b7038a103c0f6810f1221009e013806719d601ec04986b7057a043e2088270804f01ec35b8093057a09c40139297050209b4139810f011206c413b8101065d09de44d91f904ed10460808330881f019c683835f8dae340a087c07b0d6e024c15e827100ce0d7c066810f066233aa1afc6b701260af413880272515043e044810f0d6e01ec04982bd04da09cc140929723f2232c13b85f1019a1adc04982bd066209c2199cd8b0e0509de033827719f90cc6013832f803e01e213bc06719e233fc6778ce5056e011421e80eb0413481c04f407b80f6043c0d8816e821f06c421b8d4c80f7198c087866b0ba608240b7866f00f60c7c19a82771b4635246f3921106062db213bc209021e05bc337866300f60c7c8f791d904ed09ee4fc834b141909de19a827b04ee198c33585d30d6e0cb46d585f71706367c1b28bca865b1adc1818d471aa210441af427b866a1ae435b832d17f62d9c2fb827b1b550cb619a889b23f209dc13d8dab1b4a) (ReplayFast.packedGroup 6 0x6a40bf47c3835234d23afc4630ebd0c1604383048f830fe4899407380b201ca037c05900dd01c602c807080eb016403a459f8cf6167a2d0c67b0b4105ae044816a84470174111409f810e027a050c0870141097e045825e82db02240b64171811205c21e8c05f07a10f3e02f83ce8137021c04d441b811a106a1e6c05f07990f5602f83d487a7017c1e9422b80ba08aa112c05d044908a602e8228826f016c09b413180b604c2099c05b026504d602d8134825f016c0974419811a106204ec087013912ae33e84aa895b19f425644a98cfa12a2131c08b04c5107e046841e8d4719e435146a78cf21a9a253c67d094d098604582608b4719ec2d1459b8cf6166a2cec67b0b391efe3fb87ec8f7b1fdc3e64763900e1d8a3b2c8070ec91ce640387388dcf1fbc37347b38fde1f5a3a3c7ef0e8d1c6e3f7871a8eef1ffc3bb47858ffe1f823c1c7850f051eb63e387bc8f431f1c3d9479f8f8e1e823cdc7e70fbd1e4e3f387d48f1f1f9c3e74661902219823c6c8110fa11df63be87ac8f131df43c6477b8f8a1f923bcc7c50fb11db63f187c28e831f8c3a046e590021b923b3c8010f111b0e40686c28ec72014361475b90161b0a375c8090d8519863f48660802f1bac00b46e78dce005a372c6e5002d18d607680590c691d4619a81b105660d6a3a7c059034e03bc0ab8241007a061c31a463780ba18da3a6c10d00b6472a319c1a70c651d26032926a8e8b1a448b547338126451a217c095085d02e604780b8816b023c05a423180ca08c2218c095086110d604a84348c131adc304423980ca08e211ac065046908ce0328232846f019411b4271812609c2134c09304d109ae049826a8e5f024c881426f812609ba29bc6b90a6d183635b860c8a731ae429c453b8d7214ea29ac6b90a6905060318140828f018c0a3414980c60522040c061010102ce04780b28163023c05840b7811e02da0a2c0630289050e03181428c171adc30546078d6e181a03ec06100f905f6048817c82f702440bd41818122060229ec6b90a791cb620680268e531a448b14727809e4452392c0510f7d1c7603290ec8e23019c680470f80ce33f2386c06719f51c2e0338cf88e0f019c67a470180ce33ca37bc06719dd1b8e0338cec8dc3019c67346d580ce3392369c0671a09120e03184828d4b05740e74635a52601ba319c0890216061c0b545f98b1600da2fac7e70ecd17ce07792128a3f018c0de81408a2b140434986ac882b10540c481871d5d060e04581b1066a060c0b54483809a45da20acee103163cea1afc62d08a50cce0d8805d06063572197c6f70fde1cfc0e741838306098a136c56b0ada125c29d41ed8c420a820c1d28d0e6505863e2877a82231df43cf40c38ffe1cb203cc08701d209fc022809a804f0444013809100ce1ae403c81bb0306009400e917719fa02340dd91af030a47248c5806719ea33a49158ce519ce0ab402d81b50086030c04d870110021c341368cfe8187019c1398279248e33ca03cc02700ce0cbc08881ed253605840138079011a462c0338cf5242e33a4676805b036a0d8467381090296030c0e18d0308d622ca061c067231633a402d808d0d7246bc0c281cd0e7e1d043f787e30e4a1c4409880c3097a117c235856f1a0507b6013806703da0cbe03c8cfc83db009c8c5866f0cc60c7c362811106e607b403cc51f00c21b2403c922101920d7a0f6cd2924be1054046851523160cbc0338cf119ea485c6748ced060606d4061870f0fde1c94673817f8212052c09741118222019401380910d7205fc0dd81830062261c935417f82224a6c0328027231619bc33186c50d8e120c1b8831902fe497c930926b05460ccc0f6448382220194013848324be49ac00f803122ea032403c81ed82224a6c013806719fa33cc0f685f71a0d120e08884830202009c28f91e88bdf00cc1e344838222009c0338cfd03da341c033929b19e617dc23682b3231633a402d8ced0356023415f8cff0c66030c38688010eb61e6c190817f04e6097c00a81e9083633bc21e927719c907b60338ced0356023415f929b00ca024435c86b7090616cc324823301ba00c40c14111804e04448c5866f0cc60c7c35c80910376060c00e80252392497c8c5866f03da0bda2dec06719ed07b6081836500f234a403386c90d8e33c467e8ce90606104c22c81ec8a3f024436486b924c90d7e0d191ae8223009c8c5866f0cc60c7c08841ed83da2dd2088c1110202018404886c90d7201e48ca801d24c50cbe02d805d1a7d044692f918b0122019c35b8cf119fa33b467482b703560c0c0888d070bee33cc15e8271006245d40e1835e8223023402e80670d6e0b0467f863308c2030c38787ef0e9a044411581e503d609c4679411180ce34142dc8cfa804f48c40888d63004e4a6c6b084691ab20acc0338ceb23b201940808d651ad20f8c28f832f1aa5147e02f81ab01ea4a8a088d2310222469228bc4b5078d04460888103004e01940338517065e33f228bc0270222040c03285170a3e0cbe8ca8103057e4a6c363832f06ca01ec15182e2865f040c15f80650cde198c197801f003649ac11983190f0216ee0de80e08a3f0cd42de806719f6147c1be806719f633fc68283e300be0cd41598103057e4a6c8ec86b90cd61b1c35b85bb05c649dc1398cef0b5607a461a875d0fde))))) (q (q (q (ReplayFast.packedGroup 6 0x6c10d80d10462023c0488ebb10ca22b42f182071fad3aee75d827d1ee13aee75d83031d8d45060478091228145f66a386eaa22b034c0678095012244342b685389e6319d417d4f218aea167276cc0931e423b640c4818b1e613b66790808f01263a940c38ed89f373e6c47e85571fa93e6e068802d046209cc7ea86cf0aa244547cd51798dd649546b04f9b812a024c45489171f36249a88ac0950036024c01691149207025404986130c2e240a8bbc48b0951451e04a80910a9a451a8bac15506063d22785cf0b1d3606247865171891213b42544f9b84b6104c7cd830320a145ae2ba825b082617f28a3c4910a753f56047809103413dc67ea83031ee145068a083031e163dbc0c68ebaa283023c0488fc51e3e06347634fc78c4e0a82790c08f012602447648fc7031a3c8269ac4691a6944e610a82a2a2670d4c422490392062dbc480511596de183410d910f8ce60bea886c0950122441624b853aa20700ec0389249060943b634986b0a1b700ac06781409da306340c38ed08f431e842534d4d8cf23532864c18b1dc9431e16181f904653dee8d1812e9e770afc6f94ee180aa02d26fbcacb15720e445574df583fe080433b4df383e208ca6f7c10306ca0b8a6f6c5bf07a537ae126906a9bd30adc0dc91fe9bcf055409a4de581fa0a3c05a4de3820637860df80e09bbf0af41468ddd83e609a26edd0ff0d45376603184e291ff15d42d048f380ae2eaa472c8f311ca0e4c47f48f3872a0e3c4794dd7887a10ec7554d299a520f32409c8130a45375607d8eb09a63118c1f28d3107a5374e01d8dd1887a02726e7c51d08311bc613c86f09b9b0fe41f88faa8de3026c94286f09b9706bc086816a9b8f46c424048678092219a38cc3f3094a1c640384dc58212043474e47198e32048a6e1c05b23713706084818b035e05ac95c81309b7b015c01b4db98b0e36de34c86769b6b0aa40f4827504bd36ce23885b5079d36c60e0811302910a6e14d8dad81fa02d26d5c557015e068a6d4c5730b391e363c687c89b4f1b743684da58d2a368e36d86ae9b43125c29b4d9d8966366e33885a89b3312448b84d97892212ca6cac61b0da11f7631386d08f7b1ef43ee43c98c4619621dfc3bf00420f226c9c6db0da1364602a844b1b1f0e041e04d8d8d5a19942d54d8b8ce616ba3d0c7a10d85362631185a90cca1ab26c3c54d092212d26c2c7b10f96166c32f84a69b07188c3684d81892212e26bfc21505f535f634d84e49af71a6c18c4d79876235de24784b69aeb0ec425d4d738eb61e6c2fe4d718ce216ac2d4805707060f026b7c48f096935b61db85ae9ad715fc3034d698a9e10a429a4d678b0216a26b2c3b12281358e2c180368ff71e843fd915a9ac31a048ad4d5f8ece1e926aec6df0da1356e1db84b89ab3160c2c080369aaf124429a4d5585b24a1a6a2c5411a89354e29f86d09aa30b7432c4d4da4ce1a826a5c50322c535260f9826a9a8f49548ad4d45891614926a0c05d0f2e47ec8cb91ff001a0892236c08d08da1dda69fc08f01f6038269ec54f0a7534ee02a80b29a7306d40d881b91ef534de90687909a6b0df41f58d33879e34c68ed80728f9b016c26387cd225e04da37fc04300b6039c698817f23ae1bfa698c18d013534be02080ef049a0fd40394d2d8b0a181a1adc2ad06c2494c0b0835a9a5701041ef83cf1a53476c0384d25809a02ca691c561092e14d2690c1c1022605ea68ec62d08b518e62da86389a2b04640bd4d138382050231ac361035618d2688c21b05d60bda686c0eb008e110404f4d0b8c961b42683c03f00e517e62c685f89a0b14442b24d039a06119423790c69a07436c23190c89a03163c33b4cff81b6078267ec5550da133ee95683cc9137022c15991b684bb022c159833504b90cce085889b066533e61b586d099ef0d9c3684cf5a342088a679c2e905e933c636f837099df11943bb4ced87f201c437e8ceb8efa1212674c1c50281339e0c481ce99cb189432686d099c7187c3064b6f8c362dba670c01d2231337e00d911899bb15fc2d44cdb85820b8a2ddc0630b75336615a91fe99af154c3684cd5866a0acc0618759199600441314ccb866a06c40b54c358ce60bda604c5850c192fee27e848f22e12fbe1bc83cc97b318f40704bb9897a050a5d5c38507892e0e1128015079d2dbe2bf860c96cb46640914a7d8c3618324c3c0c302d9226e44d812092ff110404e491b8aa612d2488c2f30ced005e098912d002d0a7614e86d091f300d41e148c18eee1c5437992ad1181232e0fb821a918301cc00483cc9137475c38b4887898e04da433c4a50245205e8ce81ce9023134c0a3480da44a01ca3f3c0ef07f21f9a405c8010281202607d81e0900f013c88c48058b72200e1bc83ce9003045417b47ff875a18a43fbd1490b511fbe04d87030e3604821c2c385070619da3f6c053053a114405a47e983661dda3f3c46709011ad636d86b48307062c0c1431d863a050a3f2c76f05a91f8e19a82628fc305443a6431d8d360c5a0c1c10b03050c5618a8669063910ce03284328e270174389472180ba1c820b3c08d02cd071e23481c68ddb017c37647df835247520c1c2b303051f660458c348faf03c466d47d588ca12123e8c2ad25a11f3e046910e82d30adc0b447cd88d647c23e3c10b253d1f16043925082ff) (ReplayFast.packedGroup 6 0x38b2358c18d030e37ea347c6250c3610c2255c83b0d62207441a84ab0a0223bc06a80c703c2386c4898e5b02961a3a3d7c0611cda0f8c73a468f80c238741f18e14895739cc71488af01aa20ec063883503c21ac427380611cd23e5c47781570a061014482838d121e1a3c24487af09553e5e06c80d500c63e5a699c015000e34ca7cbc56d1f1538a6739806300c2035406c856d1c5139ce41a8e690256243a734cffb114922be06a881d01b215b44574e5b80c6018471583e31c45386e03183fb07ca3ec40a890249227018472183e31c7521ce03685df07963a2241dc3271c361b74357869110e620ec8558065122641a2720c6230b51388630b919c9a6f34dc04e4e1b8dba0c9c357869110e642ac72d891f122716e485d43258d2a0c948c248af80c220c486b83fb1d0d20c61f283e31d31208e3498e1a8d6320c403088231c4222bc35880651f2e41ea457c6b100c2388474a48318d62207471080611d2a0f94869482d8912129a411c40910d91ac60328ffb105a1b7419386b121da22bc71086911062208c4899015098641ca416ce41103a0fe40308e691ce60554204882c9ff71a5419192329ce7035406381e100c638847c54e6982ba20d2720c81d00c601847208e2307c210244774e41906a035406381e100c2054c720887308122182695c3791a55228611d823d1cd1218641a8fa91ce6228240ec81d10e62184472c0d901aa018c2b688e50ad53ea641a890f09e223ba739c063091e1382450c90509ee23ba439c0d901aa1a4c2b6481d90e60c9c4308e7300c63eec450891301aa031c0f0903102a2019483d881d1f2f09148744e7390c222847398fa91226018c0328f9701aa031c0f08f8b02ba3fea80ac06500c63e5c7fdd18d10393ea603280631ce63e5c4308873064a1ca47c0c8a5123e088443b4823903a492c4114e739142130c430891302aa20740329073048a435a489c06300c23a5471484c31d0d2286031886109c6243a439c8611c42018c2718065216e42ac7d490690986458c34886951226228411088729c43036406a80630ada15ac34988e5892e1382457c0d901aa031c03188af1c4205540ae8fa911ca3e02710c8af01b203540638063216e3e9c0a8901511cb078436e90ed0ad922be06c80d5018e018445781e10dba43b42b68e72915f3fec03180611ce2054c7104861906a218447288aea037052c7104ffb80c238da788cffb02a2055c7884ffb9e6a05347c048f58456469c09b4859a20e2162472c0d901aa15ac35c856d09fe13448118da30d564564032802900320f0481a90b3205e408480d8ffb249e16e447388f5245a2392859c06302a24934477503580c23a4c7418e7b07ba23ba811c0d901aa15b426880c703c2386e1938da2915f035406390b324ba20d443088af1c36054491f903520460fac4364e1b80c63efc7d783eb11dd22be03180611c52386c7204861906a1404457832310c1386e0a58e1a90c3035406c856d1cb6229492b886110ed495e0318061060638a2430ce5b00c621848c6c2451f7d22be41a80d501b214042b68e5b24ae496c457887704422292457c0d501b215b403188af231a244a430c0d5018e054419381e1247e0c8c4304e5b81aa031c032806300c2396c7cb815120d23ffc92ec32703c1496e3488da2a4af01940318314a4a308ec735524fa0360fd4817524d9f5a0fac7dc524b844220ea923c6d10aaa155c1e0524580ca0fac1229070a47f01940308fff1c82091481a523d8aa21b42708cf511c2209147a24861903a21cc0958860a46f090411e9042a467019403182e9063548b6032922b8afa173a914c6f90f2a0f941e6800900e1181630186050b911bb63768224840719c433a8202a44715440d1522186f20f6c1e6521f85720892406c47f101a1e9a8f7c04d23dd46460289190a437037406681e0a43303340658648a42f112c90ac381085d484e085818b02d9484615780e923fd483e8b682308de30cd413c920f02d6001400886f0a41f1cd48e787610e0a1f64003809aa40714740b846f185521bc2900c1af021a04da8fec05b036e494a8fcc3890ced195e158822a8ca7194c3658656a3eb06d409b51f18a9e108469151ef81f201f28f4c4770bfe0e2421851e78fe61f2c2cd51e5891e478634d8676a3b70e4c8ecc5750b35116e214845aa3ab15f42d44d8f8b5616a402b8d8ea39b0bb417d51cb8c5a02bc15051c987460ed401b45ef803a17ba8dcc617067e081c166828aa36f015405c4c09812a024c60451b59ca6417c1ef9060a35f18c42e151a5844241aa8d1c691230922a645488c48f5f1ebc3da84ca9e17047c78551718a92047c8b851a18b5619cc17a519d840e168a8b5c61122d5465604a80910aa214e2454c353115146360958fa8a31700b411851858dba1aba8c1c1db06e1460604a80930c26185c42e8b6f10ad45fe2ab84589207186448151418ec644e63f986a690ff21fc7e38890912b025404986150c22224c5b78894a267023c049862b22713f5e76c8335228122264448fc7811e024c16e8fc69f371b3c150487f90fe23127b8c08f012215540d04ebb8d2e138266fcf2d03123a8243fd0db1f3621fc06780c503b63b64899492f818a337a43fd0db064e24b404a809304b6249c5b783351d7521f6497887d0baa21fa497c5dd0bc624ba75dc273005a)) (q (ReplayFast.packedGroup 6 0x1f6615987d88fab03d43ea47d181e61f423e7c4690f9d1f1e0ab87c68f8b00ec3e2521f83f6487a7cbc4611f2d386e0e18e1a8d1f010c3474e0b8aae382a932c1bd028523fe30788fe9a27044c689417f80b605fa182c0e50609494635c818100661adc8d680dd2382009a6b5c61d1ad5225630c88948e5f0b0c397524f8e7a10c424883810971491e23c82c501c149160f88230a47f13f425952338bb2081c30b8da8a45b0afc11b4125894a049290fc3090469479e0f88234a33b039404e924900e544ee33985cea22715fc30e85aaa19303bc3764fd186ca49f231ac157007a18d2699c37907a11bb669986ec8caf07ac32b4c79872a23fa599cc790c322cca68fcd1f21923f4287bc3e516c9405634c857d0b910ff61fe913a8f830ff474987c11d2d0ff680a83fca18b0e541c98aaca1830fe42424d2581f23492838c1f304353fbe24885369fdb19dc1c28fad8b1200da7d4c6df0ca93e5e1bd843b08311cce0fc87329da7012c1f785970731386e23a8e1a9d03187c2c584270c0d399e31382e29cb70afc1194e3d855a03dc9514e2580aa02c270ac3ed088203ac23183791c2a444c9104e1587da110402380eb09da0e5c6af847e9bfb13b42798cae8b3718542cd49138d0615cc8f386a292172414275890e8e8f1854880432f8b7e487a00cc019065e1d1c1f583e500c63ee23a3c0610032018c72d8e2484171c0c3a3820a8be70ba417d4019865e17cc1ef83e507d6006486248598aa612e240bc193016517ce00c832f00c249922e8c1310e464664092450b8a82122c253401992260f5c40b85f3065e38540308e67106a053439680191c7a12c41eb8dfd0ba10066396802900320f141e09233249e21642be922d24c61aa4285485980ca01847698e811216047c42c4ed380c23a4a740c5b91cad399e9358e149c471b6487b915a92273854935832f07c60f941eb88170be6388c48980d5018e018401480190e5a076c9398e6707820f0c25886d10c5602d47044e678e5a155c91f4e23865e205c2f98e2309620f5c733872d24e648fa733c3e51225388e1eb83e5246600a406c80971c46481400c83c1088e0f5c9284e2387ae00a400c83c101aa031c711855703b6244a711c02900320f0491984589c030f7c8624d438f62129a68fc18d030e3b4a40bc32f202a385440b814f1069205e41a8061065e46740308e15029638fc38885f307ae035406380290032076c0f08369248e0f5c6fe47af8cce19d418f45f380c217cc3d78e6e8be70cbc1f583e52169149e0db84c702610cbe293832f215a0fec853432f9c2a149c19788170be605342f980651a8641d4868909d055603c41208d1e9a8701941fd924520e2426c15580ef1a3d17ce03185f296cb43041f883f521a120660da9022902f0d947cb432f8a4e0cbc81283fb20410cbe29380631c02205c19781a90be73eb41fd8fb0865f149c70a815700ca018c40c90711f5a426c19785f29033149c70a815701da01941fd81cf0e7e489484e85f320e9205e40c852707f6380470a815701da00f45b281090352205a5b2c0631f61206640c8e010a4e3854032806320e23eb40848b6506ba0c0c6a14b6580c63eb4084815701da00f41eb80d7018e00a400c82e31b5643441fa9245217a01bc1e086f509462d9240cce010a4e38540ab8818865f06a40ab80ed065d380670a80d5004a06140c38e0102f63fb2700ce15030a149c1fd8e231c0138be2a784589c47009406a817a9c03061c7f7452780c2018c7118e151cda3ea42938e3b035204240a5813123d61cfc74180f5039e061407a806100c6388c0d48109029604c48f5873f01aa00940e7817b030e38ba347c18d01ce0272293c06100c6388c0848e831f2e01840318e23036a019472a83651cce0aac181927f01ee149c90e8169010e38bc0c98e008a4f018438680d901aa11942308e871d0215ac293868f0ba149fe06a80c703b549ce1b48f96a4df010c0c58122a4db16a492ec67109713ea60308e151cda12f403080631c460f5c06a80c71f523a14286926b24ba38ea935c14b1069499e287850d0aa6123c25c5265a17639fc1ec8e92a4c7019434b85cea1770f8c85d5261a212155c25c525f8d2e13928acc27f013d430685e83fb2181385e31191d49c2b497c70a915900c2385a92fce1500c20f941f18e1c9c2b018470a8f5ca4b7018c92bc6710cca1392928c6d1249f1aac287524d8d0a456a925d205004d47ce0f5871285630ac48f94d1f836a347a91fcdfd0da13a2e0a981a903a51cb606c806100524814387c72d0e1d3816745843f1c0945de2a09176a46700a400c83c50c520f028d3d01307ca403a80ac3e507d640528cece7d07ba3a5a8c6c34711850ff61fe83f907f643521fed0cd07fa434270ace1507f63d828acc3eb1ed143b63ca91fb225a47fc0058130a1770f7473d50b78aea183c2ce50b38afa16aa855c6710cca1382839d2511cb940d62b9859aa0470adc68f501587d2438a2e8cd5d1f2d17362e886650b993f2e2a98d6e9f2f035476fc0c703c13b367668fcb03163b7a766c18d030e3b32739d1d7025d39a63178e2d8d021b62714c4290c0d386e298856a9c1718b4057845c9bfb00a400c86250c460f0a6fdc55509711a3e06c80290d1d22be1be841890771534368481d8d6238346fc81891c151ac63588dfd0316) (q (ReplayFast.packedGroup 6 0x2b7c1108cd0962f127c29b49b9848609347294815902a38b2274cb17137213dc274898e962f308c60784f1131926e64c484ed1821258e59e84eb09f226e24b0c96309ea13e44b04963962e13ec4b149b198d2316427d89b092cb2cc427584f912c92cc659884f312c52cf665284f3136125ae59e8b4509da25aa9ecc4e119d2136a9ebc40925ca4462446c019111917f612b840d0bf917ee2ba85faa7ab11dc6e444cb8d16132a8a5c55d22954f4e34c85caa29712348a553d186520bd2409c68b0aba123440986d8a72f26f42798cb6a5b34e5c96c53cf8a8632529e6c6970cee3eb62c38faca79718941d58452a7934d0401b44cb8f6a12342ae84cb024e0c7a9e3c4f912ad4f163439312a7870e9425c4d6f891e35bc25c84fd2783015c1e193bf806a086a7f6c6971fd94ef63be8742a62715d43079312a5db4bb42ce53bb89fa35ba9dcc05711954c4e2f19312a76f189422e53b5893236e29d9d28908fd4ec62f18a809e43081c79086a6a75f17542f18ada9e4343fc79053ad89f213ac4d953ab86520bda9d4c3950726312a6d1c3231b454e9e13b876d0abd372604a8dc8a2c71a4c2809162a74b155c9d1c6251b25449e89391d8a74308842e151f988ee47e48e04b2d89fe1ca2594cb2916594e7e32c832d080940a67b28fb3029640a2907c2c7241d4e76066856ca7371264885539988f2159a9cbc4750e794e5624c8676a72710341c68452a72346643c8538f864645929c6c21905f54e2e9bb805503414e268e485a88b5b0ed42d6538783e2173a9c2c47508614e0e2be92e6a7030b1c118537f83e64d529bec57d0b594dee34c85cea6f3188c85953738c4616c2987d30f26e532061c793149677320430c861116753206640861316414dde0ce81a101f602d29bac01f006a0f029b9cc7b0a86329a6dbc57d1b6d4dc62ad931698af315c308936f8c262c9a62bcc950c322d4a557cc570bb617745575369a6d2270a9b6c4f526d713e44cf4c5798ae179c566536989ee31aa9b3c541198d4d962a08c2ea6c711d42b647b78a821eda62dd36518b64d8a9b2cca1195e13bc62a4c5b89d613d462d536398d613a465e536182860c528bec67922f94d7e28684b2a6bb1554311926ca6b74d6c27984fb18b54d6e4cf84ef13654d660668566a6af07840cf52d98e7a4b642724809833a20240d05355857a09aa9a9c1232336073a9a8c3b7070210c264fd12916bb033c2b54b2f96ba18443098b2e96bb2d7430c8c9ea69f075c1b9534d8cce12bc356534b8aba38b2962c629258914960af8524a5bb123496e5349a46a10129a3c38108694d163178650a6870afc32853418d32162433b533d8ce2199c99e43b98aa602ac1dc845ca67f30742a18c2e95431784550533d845a174a99dc55d196d4ce61c684b8a66f12cc1c68ddaa66b43fc35051798cf245e2999c6970ced4cc623b8652a65f30742a58a22a65b152c4ed532b9922152c52c53298d323fb2993c54d09224c9602b84b8a5f3188c97c52938c4e4a4a991cca70a8a2912990c62f059219526edc60f1bb6476298fc6170ec54c6e2a4931aa2cf155c8b3531d8a82331298dc54114a14c6602b83c4a62f18c434486d8a62b122c3d04d85872a3612989c20722014c462f18ad2a61f15042a38c88a61b03ec05852e3a5424b8a985c4770c9d4c262638eb4a60f1de43cb530585c6194a921c5730d06490a6b1c5b10b560eec6b152a1a542196295bd2b70cb14c0e28386aca6031a4c8b152ff8206445c17147a18cfa1e828edc5e123b54bf602980b8a5f70b2432951f9870e47e297cc6db0c9d4bde85985cd0ca6405460652f589d632da594c60f16512d662bd86310bf52cb65ac86170c2a2cb25accb590c32326a594c6130c222ca23cfd0fb0511111604c86c30f3e1112979d2f3148a152c63d52f38a8e152451c52f180a602ca977c6110c1e3242976d0ff0d4d44e66c291388b1f0e242c752eb88ee1952974c61512254b9e34b85c8a5cb10040288408a5c711dc32452e1a24e167294ec0cb019a4a72570c5e70bb62b8296fc1cb13794b762ae8520a5b7154c1dc84b891ef006447b48d18032234296cc0dd02814b5e018803304e2037c8e052d581b6037494e52d3806245ca968c38923814b3e34b84daa59b15ec34187eb25814b2e23b82c525394b261c483810b51080610081f30b554a7613880352381205694e881498d313d463452c78ce2199426d52c5875a4752961c1c1022605f2960c7f30d454afe2be8d458d2217223e0c49b0ced0ff61fe87c08f6f122c6a287b7094d4af62ae8cb8a577126c09e8d7ca56b183c61c52af823e45a2955c4771f514aa602b845ca5470ebc22e529f875a101294ed2550fe94a5e0dd80e0a5270b747d4528f8ec61fcc3fa528d8d024402945c7f30d41239e00c88e69ae719ec6b9528783f20b0c13852858c6230026b9c60f0aea35ca406c0f110191bc615686f0913706c444d425d83620972092c0490249430607890c092271754489522981e248a2908c087242146962ee91a4a4ff03dc16a4de980ba37a2352c0ed0d4934c60788d308f9b06dc3e6463988e218e20e3c0f1038d31e63078c78a4df042c937486189ce21828acc04522b142ee1f590baa40706cc90151db8c1e476a22dc54f08b537b62388dec92ff03ac4bf5273837e15b2935c6250cb1) (ReplayFast.packedGroup 6 0x4bac8e046e18422085402986df0c461d3c36886b70dc609bc380850f0e224da44b089b104b61b7c31186d11ace1b843858159094a25f23a7c6df0aae02d407e8372832f00a494881990c4642cc014835d23de15442ab819705f60bf433a86690ce60bac17682e9243e16bc2878d9125a209cc16e93d918b615940a2874f1eca3d7c2348f488e9f1d3c7328e3f9c7e389c0ab8f889c7f052c0a68e3e9a0711ac6814f499e923cfc7a78f651ed6017415581ad01e602348ee474fa1463a547f890310e9e41ea968c623246e3b8430680fd24323ea26dfc6df1b7d4a4631186df0da219ac2d78d91004d437e2fb825e9acf364436f8623004e1b42674c03500621ae48b980dd249502961c3842e805300a40528555097212ec640c48f0a192f6e5aa833f17b52396472909097b74c3c64b8c6b195e331c30c8c8091cb504c9cd4121824246643d2488d81924d62436d3630a7502966b380290c462f6c05284e718b616c424b85510052023c31185a90cca42ac26d88e5038a442c0bb8808814b437c5ed8d6719d200a431185b10aa2023c04b820500a60844436910b2816204c0bb849f111a067405281e090db21b44684635848218d25edcce90052188c86f92910aae02942d4867325a122360b99305033921b6446801910da0b345ed5305837a0472968c6650cd6114c96891f901be4c12948d29100a6437c67480291c2e02d407e9351a432194a948c02926e5498e0e2811ca34f19e48a050df805233763118cdca1a715fc3118d6b0c1a07cca064d678052188c6b3509185d2478218ec31d06293fb68d38e3699d300a4672c623042a16c2409c551093e05dc4098c17a70a14ea409c55118b214dc2188177225109b60ba853682cf4bac39e402984da188c8598055011e503c1398813282e00a400c88ee8053204c8f7808f00aa09b4a0782731b2200a41e08c1718b61c442be86232166084491b80a52216502c6748667022e046c24f85cf0aca34e40b392910ca5059e2b287110aae16cc67283fd17aa424486990df1d2a43a485182b302cd33a617b8db70651305e2be86232166498c34b910b2816126c013867680533644409940f04e609b43118055011e00a401983a707064bdc7708641019203f432c80270d9a305c2b68c5922e64dda60bc69709c23fb426d82e919d1204ea07827304da15f431190b300aa023c2878555076e0ea42578ee1018e032406680fd0ca61964317863b0d8a4d449bb815f182e00dca0581770cee36dc34b920b267e4fa44095417876e3b84063821127cd5046a0582f6a81f5044a0191ef281d5046136862300aa023c28783b7075212bca018ee1018e03f432c86c5281636dca03d20b1619305e01881f522e63fb4a039416970b1a64a028676955f188c10a90b290c32dc45c2426d84da09cc047805527fe169410894111b2248dc5b7850f040a47bc04b8aaf059203f417180b501ae1c3c1d3940b07fa0bdc5ed8c5b10c20ca25edcbdb1ac231aa5edd4190fe61d941458613182e0d1c5ed4aaf84da09cc047805527fe169410894111b2248dc5b7850f040a0e348f786530c5e48649fe8027016a10e41d383fd155e316c9ef886116c30d2c1a38b6090c30ba4a09869b10c2442a557caaf28330cec19f8bbaa82301540478555076e0ea47709377018e033407e80370ca605dc90c842f28214ffe311910e98c300f40384aaf98d647bc04b86790d02388c8ad855b0fe61d943d881b927fe2abc28594190ec6129c309848718b23182a0cc6bd0516304c1668ab097ab304c1a38bd4a7ff438474b90e320fa4294046846100b203bc15b91ba83df4ffc0f752378c4609bca068d6a9a3b347472592372071505e2488c58a1cb045c33b426d80aa47bca01826d01fa02d41db9416a1af435c41890e4a82f143ca07541587c60fec73654138d361f02136d40300aa023c31186530cb21b341368381089611dc77091e9242e031c2d5910b02ee4ddaa08c6230afe1834100940c84db188ca0186590d9a1b14329805523de023c446910f04221694a069219016a0e9c885940b04da0bdc19492bb0a1a503e1fe8b1aa81b183431f8268a21f443c2d5426d84da11e40e181770ad5502e17582ed006d50261d493f2a80b0bbca0253f1861619da966c679259925864b093689a3b4fc468e54078aca1244605540585e200daa01c21527c5500671584c71d114ffe1a58353151921b600c886ca7fb0b1c119536ba6d631529fdd093066a3fca605c5650aa214ec0ba856d08f2194a136c47904da036c32446d98db21a246058347188d388e3408e22a7f31974253410f821e20225c2cbcd06a62e129fbc5810b554da69b48caea7eb05dc29d53f3a39a0bec1758036a7e3091c11d8e52a7df39d484a824120d54fb60b9819aa7d71a6c24d82f10ced4fa61a98bc4a7cf155487784b4a7cb156c40a53e385fa0bec1748328a7c30854152520b8696482a8bfc0af22fd2f565ea855d17a54f7e61f93dd984a13d460953db86962e8a653cca10aba329a732c9bb0aba26ca68ed055246e39925bbcbbf06a62dda5b8c34b068e2dc2652c13f1af922de1a388b696f71a54652481396f2204c5bd4ca585e20c5a4dcc9b920aa09147324c698aae347262cc5510a69308e0f0819a982321dc2ee891e968b24a443b88a5234a247a59ec11509c109760f5825c9663)))) (q (q (ReplayFast.packedGroup 6 0x4b4e3f987b110594b4696888a511870d4c46152d180ca018c34c937b0ce60c7a965c6230762475295bc4bd121624a2948cdf504e148a62319228a4ff0abc93f521f8296487a681c55b1a053fa62a88fe88f6f186c3db4c69815e31a22fdc60f0bf54a0e2a993caa4e34c6c99152378c064b2a8f1c6db24d5476630791d89adb18a46b6515981d2456222dc61f08b52c5e2a88b168b0718ac2c14d978a9a365a8bac05b23c543b60a6917486b706ac1ad445780b643b222ac4570d9e115290fc1a90dc147861f8804100e134a60a8922907ca44b43e18013000a34a28d5c67b263d44fe33d8762a21b150c37550a3840a4732842c2050b4542061608de2a07f4adc327501b8c121cbc2e94d678122023c6b34fd5827a42aa788c13d06353be6a0294129deb024404780c5019e308a76fc64125cd384e33386690239358e07c80b49ab716041d485a89a4703a437841678aa2059a67fc5412629316641b84fb11e123ae27984fb11d531268e286f498171544605496d8b8e19da100c34712d9059e62c853b1a46070c07040298052059c10a8200988f0ef4a0445838b06083c2d54c29819633fa610c1bb22e5302e8868813006d080631182a30b5608042bf8bda97cf1a6c9ca4bdb85460a9416c8270965f0864a0843bb85d236e20b3cb2f07764da41dd816727be4db45eac34717d12f36188867696e33c4471b901b1c250eee1dd8b2f82ce356c01481a1034606ec76f86231ab63f545b883b711ee00a40d181a102ce2cbc5e64b71897219c45b84bcd83760ef4a0482112822442c87793e71026044c194850d24361a6c2b584e4965f3f54311857f16e20edc5974b7191ee12e42d7849522152cbe47b81a31faa0ef4a04910b21a63fa490d842e91ef0ea424984b891a32fd42a18be0901f18643098be68f6f18ec30444dd8c32184c61043bb89ba23dc0b38d5b0052188c3db83bb2166086410888d1101d1f0634b87c0901f35c45ed86b9101e0ba4430480f9b6e21821ddcd5b0052188c1dd845d07761edc26e88f71ab6059c01486230b5216c46b885810b0608645ea8bdb1fd214ec048803687771edc26e88f702ce356c0148623101e0eec887821111a3116431188d1032a358a407c16709ba1edc5aa88f71ab6188c5978c971dea35c477c85a517b61ae462c853b0ab6070c287880f179a302c8488b70979b0654393834b0ada0ff48488b90901f31246148c47179a4c5c33e833b101d2f6e5ed8c3e9df34fdc8424ef5a27e02541c0910b21091ede26e86230afe16a42bf8d5b0c463bd43db8b6f040248da3dbc38d02ce00a420684290342057c61b87b69deb3bd41e0838121a6444a77ac2192225325e6578547192d30de1a38c048f6f30a43db8c36916f4b4c13444dd8052356c85184dd27fe08641088167116e234431184590052356c85184dd27fe08641088167116e23447ea81a1034606ec77a913f1c2e4d440f04ef583763bd42ad8e230c5e194a468c6231df24cc46b148b791a2006445b4ef99b1e16045ea4ef5a2e6442c24e8c589acf0314067935697ab10d42188fe92251239e04a8d6689bb15fc85181671ab600a43118d610fe61ec42d585a921a6363c47384290ca606843178e1b0236044c6e48e230a1e0ff426e8bd491cf15fc2d4838d0b5602546c783810852239c88548ed8d7223b2774cee921023be413e90449dd33ba413a827f1de93ba67748279207d23b6a028f6491cf239c00c850b11d9428e6ad81670052336c85150fd818a034417150a3a4fa068a842c5ab0b6219cc9c683c09ac7358c2c083a70b51358e04a91c11fd2442c6b14fe982ee068258bc177162d3d9624b91e0832b037c0ca4f5f857a0b043044f4f9bbe182278ac2bd04d1356e36686230cb2356c0b3810319b607826e4c05100fd356e6ad86cd079136460e0814298cf319c2ee8ab09ab7059c66d85510aaa155c4bf86cd0052188c0cd9173227e385c4b0864e99b7036c8d5497f9b22444a4b0d21919b51c1e1a58b988e03188c2d54195819a0b8a0b3c029032a1b7c31185550da21ae435b866d0346075c0ea8701004e356c0b347018d721adc36f862305b6009c9ea864e8dab011c4bf41958dbe00a431193ff032a1b4410a86b7034607542878dc900f61c4438386d512c209e43808e3f83e609ba6e4c6b90cc61adc336872705c20b6c01387111b92316c23a84da832b06544d8c6230dbe35420cac195043f188c36f8658832b38fc28793ff00f606540ea85570a7e06146ef836513620bdc8b282ed043d26c64b0936926da26c45f4421f981a05047388fe920ce42147aa8fa7029a087a71fd3ff042a155c29f93ff0dbe38fc9b4896126da2fa41b989b1867619e410282c91b2226c459d825b21f938fe9ff86df0052086403f83710aa208642ab86c905e60c840cd850f1a261d3c4e186df06e60b6c6c88e3f0c5e388c78a86491c2e44fc1e0838522e61a5c0e08f498e9e399278ac0dd08f245cc089874f09c6399271fc6230c9d3646311857f1b1e434a6b3c381006d25f65eb84f517d11d3e71f8f3f1c32054478a46e1821204c20cbc2dd054900a601486df032e188c2aa86d10cda19bc25c938d05f60edc10a92830169065e01486df23de188c0cb8053042a1b840eb81990a1e02d4368871122121adc331866f0d7249c462d82f709c20d9428f80270066) (q (ReplayFast.packedGroup 6 0x22664998898926f024c048905311323f82499c325115124be122824d049640da44bc18b1dad220e49988a9110603440628f2518920b8a441c92f226650ac049938f126e220c467889704b6397c16688e306423982a23d13305c53c9689989329d9b3b34792544581a2188c2be86910b9e4914859513b9082216c2ef884a9b4719a489d48ad811e02440cd88ad10ae3f5c46449359d42165c75549339152368c499938f126924ce45489330bb24e3c4414933926623241929443868e236aa20c34b11b9226619a88b506962262a1fc095012629f26d1cda3125950f68fd83cea8774ab47e44b5d81a62d726d1c8a90d22368a378c1890de150e624b853ca86f19a417a54358c5216a292ec6271b2535b62a983b724ba35b2a19c6110a961d8aa18ca170a922fa2969c033093a34f49698534a66b4cd48ec51db8bc2476aa17cbf50a8a285aa16ca230a8a30ba9e7c54b142d33169e78cc4a857024c04a8b6e86eb0cb41ba50ffa1fe167a890c531224150a6906868ea84f46fc3c34d3781d6223c21e8d36a84b06d4370542382060a92a10c0f123c1449e307912697a70d4c5e9541f89f226faa0ec6430ca1506e07c840890ef012443b54198d320c7aa0bc6210b0a18229d0c68d2741504611b922d0ca12cf659e93d8a81f015c9f1540d840e42daa04c3870a5e470247cc01f11f14fde01a8230a7cf0bac17a53238c5616aa84bc0ff03b542061f890968967154c1db84b29df33be401b507388f2420282dc38f0a8e311630a85e122712f265888c4504b62f2281ed03d20e6393a81ed03d048208f4823503da07a091c82d4fbf835e06cc7df527b81de093493d42cfa646091c167483b8d7220ea9a9c10903524d4a6b1c04d1ac54f569258381004d476e8ed84f526691ede2c287b6a79718a42d8523f891e48fa65fc63b1a5932ce0c681871d8d271e65f89c709da32ca1c5c42507152e065e4835317014256261921ea08703940394fc9835603d438a4f3f858a09c211dcf3f2092425411d906a9e7f3cfc124823f20a93cfe821824320713b762a984ba8cfb19f42a487629d973b2c0c581871db93b2e765818d1f913c967928eac9e3f3c7c7514f2b9d663cac0c48f3e9e5f3c8c0c48f369e4b3ce40c48f249e3f3c7c0c48f2e9fa706340c58fd28417011413f820b22b1462e8c580e0a64700fc991539b849a01d29cac03f00e14e3601783c2a6e300ec0228e4ea6c704340984df59bea09a29acc4750a6248529abcf6907ca3d829a2c4752429035e0d4815101ad0b3e68c82cea647091c037531f848a16e4376531b86fa11a41e75315807601c2982c17b256f007495b52d3838605ea968c1c5028d4b0604580891d914ade01983c2a313022c1548275231149ee15482d48e131e24384525b8c5616a291bc0f5039d489e50389db0442296a910c1f9058608c28c6d24522f7013c8b4c0cb2231202640481bd033936460898d90a2af051c0a280c9003a01f28a0cd41079e432600780150e253fee1f0847e9fdf0e049c248358c3a20d214fc627053d3f9e2148d3c846f0b1c11b4fe588c21202256c11f09593f062c385ce9f2b19c429b853b07124e127c9c475085d137e33a866909bd3e064b384f9166925ae4b2896a9da72ffc1a98bac9bb316142e5442d885a14d26bec49b09c13126190916498230cf43b14b45864233ca494c6df06e5249635c9156923f19e42a583412281247602b88e6922b13ac9698d60921f0aac864490b837605ea482c0f7090104b602c812c8c9749ec326864b058a180c23b923704e200d48ab843091f745b411a48ef807a042c0c380ed02da312403848d588763b4a461c1b709821b82452c46f2441223e234837d07991c6601e8718910f06dc443487786f20f6c252839690a73f947ba84c71fcd20d62bf86088e8b15347f7472d81de01ca2cdc78b073112ae8cb822a8637180c21840d98c5e388a06bc0ed039a489c03840d587623902031c14d0296390a00cc87701aa24a47fd88a500320d2c46a4019914a0354494801911de458c48786db095601940318835025603643a28d4b1f02035c25f8f9281b30354494801911de458c48788a5106a04ac36d890509da45ec06bc0d51252019403186911f023e443548f9481ab4b4448f868318224b043d887cb25a2247c60880d701b22474919888f01aa156c40a862f2526463446a40d58c4e4b4448f857318221a0c35187f90f261a7c03280d51f022d1419485c30dbe0b749a240d5803223bc6ec84fd120a139c031883501aa031c032869b1afa19d424b831b122a45a4285811f072a0c8442988fb03c236aa06cc0d725a2304448f86830d461fc487a87f90eae1ec400c88ef00ca018c0308623253e23ec2cd8e410b560e341d88205120a151c06c8dd91216139c7cc84a71f02121c6be40d98e5a036406a856b092e230c84888a492174b4460880631bb220d427384a7095a121c0a68d7d1f0209422cdc57f24b64dc449240d7a5a2304448f86830d461fc487a87b1003223bc06c80d700c6243c2cd891d121615fc49286490c624c5c7e084c721b1166e48787cb003223bc9688c11123e1a7c2b99315071a4c142cd92b7075623ea98ac01911de018420253058ae61ec43e5801911de0e34489859b0d7a23ec41683ab1209242e48780611c824a7c1c683b111f6241448585471059) (ReplayFast.packedGroup 6 0xb4c139846300be1e5c8fd877b23fe18e404585ed0e663a923c2c785049a09246fc8ea100f60d8474f47858b6a0f8c07b84630f0a46f41e7478581ee0f8c23187850f4e12123c2c3791d56005400482af01ee1dc416882730b6a0f8c2319225245e1ecc03982250bd637e4751859100a2082475082751d4a1ccc2f686390f0a4aca3b8c3e301ee118c6758770926324c474f851f1267044c0d88e9c9263069c6898e9c925f3adc11f832d1d4124b636b8eb4924716fc1bc847107a9246690092b91b95245e05181a2921b243473e83e5218524361ec83df1d1d24269b4936b26da13ec4d5490792d218644d44903891e139247fc4f9195123f64748b7f06a62f1a474c34b068e2daa40fcb810696207a46ed20b27d22df20aac15502b6057478648db888e33da469cf8116a909b62a8826c917f375c7ac48bd917a3d8c21f8eb0917b110421d8eae916b0acc77841fd806a07f438083c691470de46d9489d8352130c09a489388c60f8424248918116228a445c0e52205222621d8fe4910303c4676487d8d2218ec6ec48759b86115c438c013079921be437904920d608f473a486f90de091411f8e4a90df40e41258e5290d748b491087b690d326e49f7485f838614a48d64201840225ba42ec6190ec5216e1a08339142d2146428895690af215c7fa82451c65215e125823f1c6921561a58b6890a32a940e589da909f15ac88a80e0909738444258e1d04823d2a425c89d0486383a422d03d109624bc422903d109624bc724484d909a290c27b8a30909b13c42768a2e8d63056c358484ba07a0924125823f1ca121161218e449087307c04c8a269083186c7af863f0ca120fe60983410672283a41ec18f237120e630a8b1490432d844104837867e0d044f4482196e60d4c5dd481f868e2db23cdc3e507b239fa3c7c10101011dfe6c783be89533a441f590ce88fb15242a58c7e882b123c9994165891213ac2544023804622fc04780910335008e45f81651246008c20a847d10aa1e3c3bf881f0bc620e4a159133107e096c410477f8f1e008c45f8889228e19e4062808f003602440e588370f36446443886b10bc6179c2ee824d121223a4486836322664b143bf479b917e02443cd48378122047c3cdc3351e351e3e01188bf1172451c06880c5003622f4413811f039644644348e0d0bc6093446494471e6511f601188bf02ca10548a389231db2206c423884f067213e423e8345108911f68a3884f0d72210417480230bc6179c2ee88571096216c31191331b6e47549628487071a22543d044159172212476c88b5082a50ac89988e104b6222a20ac8b501261e6c41e88430f6e096c4704165917e248c20a878f106e05943cd884308fa21444238857109a217412d833b082635ca3cdc0231f8e21aa23ec889004619e444a875b0f36210c437885f1232232423e893090bf008c2f18875110245ac43448438046224c2f1885e82cb10543c78837004621bc49b88bf0046025404888430bc621d4440886902ca207a421c095012224644648839126205960b281cb08263f3223ec25b08f920f601188db0baa237241bc0930f6e234a3c7d42b082a44cc48b885511221e3c462825b10f91e3e47e847d812a023c049809101323bcc764841302ca233220ac62500460254047845908aa154c1c68843075a1054481892d0046024c2ea883d0f6e249c30788bf124619e4444875b0f1e23fc10282fb05d222a220ac095011e115431284590aa6210c04a808f07ae189422c8553087222fc011869f012221545ae84150a123b3425e8469111e47ec3d38837120e11f408f893291130d041a1833d111222d2421c01b071a22fc011869f011e00bc0488c590a1e0f145ae913310a2211c421884f0676460467f4b5d9a3e3caa491c08f0a7e2d7449181a310a92d760478091228e066c42a8549120d248e2a2891690fb008c049892728561edc43e4415812a023c048841512463f340c68ece926f215c2f18840907b20f427c890c9267023c0488f3d1e520624758492d903613e44274923812a023c04884151e4d240e41c84f91211240647e8543122d21be01189010bc621ba469c87d00451dfe3bf8763112b240c44a8b26917f033c06288b903c121ae46d85e310d522e662488a883db023c04981ec9163025404783ad08a922b6312864e91470acc8ba489d848a09347a24899864e468a441c6211811219633486730b911bbe1f58b648047220c011892c8a2b337c78e40859daa3f0c0c58f2c80474e3c0118869004624cc432834510d5008e49980d1019e008c06980c523160254016809121b602145ae86ef113243c4a22853b0db615442b681df0a2a22b42f2889d11723f5c4254899a88222c2377cb5d21b60344067802301a603148c58095012216cc2ef86ef0a761b342a8856d03be145444e88b91fae44ea377cb5d01a6033c24b856c810b09341228023019e034c06280d1231624cc04a802d012202148ca853d0ce219d4878943f0c92248c2ec86ef20ba16d482b46ef819e03140ef90db01a2008c069918b05c635fc45640859266008c06780d3018a03448c58245126e02540498091010a3f64828851d117e234c1a288a2810b24cc01180cf01a60314068918b048a24dc86d80911a72016404a808f010a22647ef8fdd1d8e3dcc23583eb01ca131c15986ef111d))) (q (ReplayFast.packedGroup 6 0x5a23b3ceb108c604d475184c30ece3a7c32581bb1bf23a7407881688ecf3ac407a876702a604d4751830311391b5e2dc8eac87cf032404043319d5e180c13842cf8d9e196211bc0f301de07ee74f804b1bf104d609a8a4303f504d674d82370192036c1678233046204d42d982ff1d5a0f9c6fc81511d3e3aa40dd81bf1d3a371475a8331110d0f9e75b91190102013c02883d71d5624d41bc8eb108c628c2167c0c9003e44646fc82cf1d3e0f9c3d942cf859e3a6a1f3c1f11d4200fc0fc8ea5011608dc0d282b31d6e3ac41fd80f108ca04b2198c7230e564824956833103ca07c40fc8ea11d4a1f6413982751bde3a9a198c2330b663ab475b846f07d61c72167cdf902a20b3a11bc2371d36032406d83311bf2446400f8a4304610cc611b8e9b01b63aa43ac830d248908de06d83e705fe0cc46fc823702a201b474f8759037606fc6f98dc51d6a16cc7568887098e11bc260c72b255a0f4a1f3c0c901b608c400f81f122321d646fc43318662032411681271d6e00e47538249100e3a82198c0c901b60cc411942379d6e37e40d280db1a121f84125824d1d6a3a847548ea7248a37cc186830905fe0c3c74d82371d3e06ec6f78e9d1b8a0a343a687b71d4a1c8c19a91c5240605c436b8eaf0a2247e475c413581b608cc75b8ead04620bfc2d981a501920f9c2608df907d61f8475a846f14863a6c263871d225e04d23f0c1c5037e3a6c11b8e9e89833adc88c9191009e4df449a895887cf3ab406d82331d6e3acc1f3823105fe16cc06484c11d6a07140df8e9b1d3e08dc261889d22321cac02892ad1a663aaa260cead01b608c423784bf0982255409f8e9a8eb33a841258eb6898313040d280db046608c42d982ff1d5a3adc09a83e70e564ab438ec4c707a507ee06d81fb04610b3e75b82379bf203b406d82cf046e092c75092451e760bfc2d98ead07d63b5475a81c31d3a1f84395912d255a1be403880090ebe3ac211bc2cf1d9e3ae46fc80ed034a037406d80591a121c7417f8c0d1d4200fc11b8231244201bc2d985c703ca3a94379922522da3ab41598d5f0eb234d42378eaf1d6a50240e185ed0fc63a7238ecdf901da3ab41f58ed500ea3ad437981c323ae1f8474e42cf9d9e3ae46fc80ed034a036c75382ad06c2093416782ff0fca47b2167cdf9049a0d8415680ed248a3a8401f82cf04e609d475281f90e3a09ac75685b30c0634d47574ecf9bf203b47678e9d038624b23efc7df1daf48840458ea49dab03b4263846f1a523ac2767c2bb034a37e40448ead0b6a11c41f586e91d9e092c0f88ea09d9f043404481a501b610ca764c2ff04613b1e078812c9d2344646fc4e49855239247534cdfa4423a923b6c4751d6900e608082bf046600e488c476791261df439540398d323a6c0258e9f03563adc0108039009e014449a8eab1d6e3ac41f7804b1d3e03d402d81011d5a118c1bc8cdf0f221e548fd87670eda357c1cc8ea5087222f43029385086a3ad428884c70abd39fe604824b1d423aa41868c0c9cc3040c2dd44a180ca0c4c33b8385022e43bc2504bbb88c20dec20d477986fa0f3a025c04b1d5a3adc03d8ea10ef23ac25b2c6d71d71192e751864b1d4e3adc121804b9d6e01ec7588ea100963ab2325ceb71d62192c756404b80962eec5b24e45858e3ae406f80db0dae391272fc33502e139460da805b060623d48ff921d245e004411548f58016003447a4daf897a16cc1eb8ead00be36ba725c11521c939267588e351d5a040c74f81011bf23ac407180cd019234a426384bd1c8b15b475a4e3588c63ab2719c15102823a6a0a4c4bd098e0522708c3d31c1f0fac75b4dd98bda09c26dec78f1d4d36ce030810101c135ce0d582ad0eed357e04582b323fd34e6754830d1d45347e1c28dbc99db3aa4675c30d1d35337e1e78db30b6616e475c8ea306624ff263fc0f707b21e9c4444c1f838a050a5b0c3d91d5601441eb807e91ab16e475b414982923a6a0fdc1f103f60bea2f5c3651d5117a600e913080970de45b98463004617a432585971d4e03dc51885b91d460b1c02583cd0bd611dc75788891abe23522f5c0ff00c216ec0708e9b037e4c22025c59700960de43c8876711aa17ac7574779849609246fc864b1d4d17ae95686fd0f2e1de45b98c091bf217a432584771d4e2d842f54c0981e201ca5b0c5b51d7216e475182c700ca4ab437e91fb0046118c02f80f71a5e2d846fc80ff01c2069415691fe946328c41e7464b9d522eec75987251d560cb4750804b0bd2018401190731d6a0de45b9846300be0d9493e81bb037a3a7474d8089021a131c1e687910ece1b9446a81e91d5e192c75245e997763acc3928eab06f22dcc75c86390b6a36cc7538797065a1de449a85e90d3e3aa41b293e2977703fc2738bbb080202025ddc05122352e0607b848496e70f941f083d91bf22d9675987251d552d862d9808d1d5e022c75286391d720b1423b8b158c061922521c30d1d5128c698385ea945f11d4a04471380ba1c543898111002a107a513c08b23e525a61218eb6926f16fc23891fb245e0f3c00a832e8f6706fc75a478588e23ab23bdc6391d6d1dc68638ea48c73118c02f83e30ee21e1493f824d049237e4750807b1d3e06ac31c8db3001e38f231cc7710f0a49fc1248ea1049a37e403d8e9f04863a8c0d580f7055e) (q (ReplayFast.packedGroup 6 0xf3c75083d700da1c9c6fc435b806215bc1ad82371cb63a9a1adc15f0ade0d6c018874b05860afc7528ea70dd205823a5c56f1e890d6e756805d004a00ac018813508be11c42378eb91d6a0b1c11c80e105e2047424f849b1119058602e8e9b011206bc0838ef100b6494c0b092a7238a332c19a8751030a0d6c1ae81dd1d3d15be7568f2500ba057c49782c71bda171474d81af01123ab402d8ef1020e00cc00e8025005600c409a8d0904ee44b43a5888724023ad425e84790ade127c5c28230925f384c43285c90ce20472408c1511d3d0cbe1978eaa8f0b1e1403947d984821cb43c2c00704451d2e0188ec88e6b4874374c2ff046911ce6fc832f9a5e3ada12ec73502c21d84398922f03d60c0c3ec8223059a1d4202ecead04ba0cbc75c82c71d4601741628ea503d63bc400e80cb05823a9c13188d50449098e1208e9080bb09741978eb9058e3a8c02e81131d3a0b14752833503d60b0475382371266037c0448ef1020e00cc3a5922f241247148ff826302e211a42f686e8865f09742398ea7057a0afc7528ea310221d2c19785b3056224bc1f38df8865f20443a5825d08e63a9c15f8ea300ba044c74e82bd1d4a0cd40f5893301123bc43c292a71d5a16fc197892f1bf201ac4c2481182263a7412e84731d4e0af47528335057e3a8c0f5893301be3bc408380332412471413181710bda17dc374c51123823aba239cead08e63a8c11b88111bf224c475481131d3a045408b8ef100620c3437482349263093475b481184ba032c670447392d208dc4088eb508e624cc02e81131d3a022477891ff23f6494c8cb81351d5a16fc1978721002a0bfc1ea84bd028d20463c2805d046e24cc0898e9d01123bc4929876f102237e402587d11d3d2046499805d02263a740448ef123fe04d475685bf126e1c841f482ff10223aca496cea31247397c75b47138bfe3d2a300c45f006211e423b8ead1d6a3abc28e837d126109766ec8ea300ba044c74e80891de2041c01881b1124637b471a91cf04ba117c23c84770e2a3ab475a8eaf02221474901837d066a24b420f425d9c6a473c4918ded02263a740d88dd91d46022408b81151de200ac01881351a1209742d98ead1d6e397c5138ea504e218042f686031d6a3abc237851d0e25289e0d88ef1020e00cc0f58335144e0ac40b884690e9614447579209238217b41314e5f826a090c1228ea71b6637e2300c2710c0219dc34b856c84bb38d48e789231bda044c74e81b11bb23a8c08380330062383c7ac825d1d5e3ccc13891251d4a144472f425d92463d647568ded02263a740448ef103623764751805d022a045c707871502220df4324805d026a34242f6841f0a223d7c33b860104b93d7e26c856e9eb3248c6f681131d3a022477881b11bb23a8c02e8033022e383c38a81111c6a473c08380311d6a3d64757851d24060cd475282710bda107c1be8eac9eb33a747998f4ba38210c42a785369e6701742f6860304bb09747524f2588c63ac271acded02263a740d88dd91d4601740448ef104ee383e71a8eb09247248c6f6c1fb1d6124b62f682711d49248e75c81131d3a06c46ec8ea300ba0224778878523fe47ec49684bd1d5a248c6f68eab07ae37247078df8925b24b43c28ead25a2376475185bf00ba044c74e80891de206c4929919705fe195c11587211d4a079c4b48ea11bbe3a9a6ecca431e6524c66ec841e8dd334244b68eb908e216cc0448eb707d624c43744ef1854e00c4792823105763ae47568ef11e4a030408381351a120bfc1788f4b0b661714322896d1d6e504c08b849f1d3615bc75a88870e564ab438e83e31d613d2e79282a71e8b00c41194f33806208c209bc137225e223a796c3e516c237e23e6c7cd1d353bc6153803104e23bc2795c23312db17144b64f27893e15ba792c2b71d453c7623288809e3704d40a14f0d835a4a92779c2ef267a4d02778c2b31d493b560da922500b607ec6af8ea50de646fc093800b00261ddc15b82ad1d463a9c7788df91daa431a778c1f9007248823b8c1b500b607ec0a88ed91de21bcc91291bf23ae04bc0098ead08c61d7c6af85b30ee13bc60fd87e300e13b660da8009000a00fc0978ea10e563cec9568ed58b661d7c7564ecf88ce0aec8ff4def88e216fc1e7472d84821cb26e2cead1b8a16d475b4dc59d5a0de423183d7079e346e8fd87a70fa917ae7558ead06f2118c02f809507ae07ec09a84751b8a3ae42f58e9f080a018408091111a363a8c75285bf035650f46af45eb826a040c2f581e09b8b11d409a82c11b6610125e6c2f1022e2f32699ceaf117a3f92518c0ed02ba01c249ac2b521bd20160458275230d115e22b83cc8fcb04d415382af1b663a9a3f1c3fb1d6d1d9e37e864b8efa1f521f3c2451d6d07ee07880f503f504d67568eb1026a3a8c02e81a50c963a6c0e081c5037a3a7475a8e9f056e022407a83e71bf20f9495243e78ece0f9a3d9c3d917dd1d9e758864b1d36070474e8089034a04d4751805d037a3a7c07a82b7038a3ad41eb92a48c973ac423181351d4601740d287671d66192c74f80f50f66131c75a81c31d3a371415b8303011247fc8ba91fb02a237e41f387e187ae0ffc75b88051d551ece758864b1d3e118c07a81351d460adc46a8e508c973ac423181351d46192c0dd81bf1bf23a7475a80f1098e) (ReplayFast.packedGroup 6 0x924231918689ab48bc3b587d085873adc16185b51d590b0e7588ead1d6e18e4753878f05863acc7568eb70c723a9c1f181fb00963a7c1ff8eab04c637148fd8eb50f4e17ac69942c389aa24847568eb707c607ec238805f0046012c44987a70efa47ec1e783d306fa12f425f8eaf1d6a0b0c23a87e50e2913567568eb70c723a9c08083e303f611c43178023026a173488884d50ade3aac1ff8eb311261e9c8fd83cf07a60df425f876d1d5d15be756862f0b9a135475b8023026a18e4753810122220f8c0fd804b1d3e098c6e291fb1d6a1e9c23a8d3289ab3adc31c8dbc88670f8c23181d3277a2e0220fc2ab08c60f8c2dc8b810f4e47ec9178b82857f118c0d4815307c2130c15f800f10e90afe0a983e1057d0d6623b82c11b650cc60128f1a85873a7c09a81ad034e3ad420f8e9c857f06a4261845684c7118c1ec88028253118c5b08b8080733ab475182ab03f6117c3bd8eb908ee11e47578eb51e5a00e446a91408073009409a81ad036e3a7c74d804b007237e44478797255a465c37e81290f0909760d68e9e84573ae423c8eb500be07ec22f81f103f23a8475282a903722012114c13502d244420e3c15119d905a691681031d3e3ac40b1cea905fe0c343b88e9a82c300fc0718a3100e63a7c12381031d4d04a617f814080bb050c0a084cf09aa4fc201cc025026a2ee2012cead02c23a74012846f08d23ad470d8eae804b3ac4012805d1d3d009675680391d462dcc015802502d23ae40b18eb520e63a9c094804b1bf22354487412982d23ae401c8ea302c63ad4012802b00ba3a7c02590731bf20904753405d838e05a475c825d1bda04a401c8ea31d5a017474d805b1de2041c00e81a91a52370c8ff8df902a647ec2b741698252017474d80391d4637b477881691d59071e09480391d463ab402e8e9b1de237b40e381691d71071e09480391d46017474d8ef1020e0b1475281b506060d620b4c5bf1ca104a66f6805d1d3606d4756805d1d3612f401c8ea302c63ad4181812902d23ae412e847911aa3bc401c8ea30056248c3904169825200e47518ead00ba3a6c02d8ef10b7e05a48ff872123f648bc4b4822b1d4e00540f383cf1d423ac41f2832d1bf105a60b18eb502c23a74012802b026a023475784750a622234070412982c63ad40b08e9d026a037c094808d06623aba094c1291d4e032c01c8ea300ba3a6c02d8ef1003a47fc91781691d720b1475282630c6d05a67568ef10b7e25a4114412980723a8c756805d1d36016c77882c1057a3ae475285bf0116464c32b403982c63ad402e8e9b00b63bc409a803901be0b0c15f82c71d4a3a9c75c808b036a08dc38a811102521da40e38e9f009637e40b485b300ba3a6c02d8039057e3a9c11b8ef105863a9404581b523fe47ec7088eac838f00e40b481631d6a0b0c75282c71d72022c77882bf1d4e08dc02e8e9b00b606d438a8111025247fc8f580df020e007409a87690f8639146fc8daf00fd05a60b18eb500720b0c75282c71d72022c77882bf1d4e08dc02e8e9b00b606d438a81110252037c0838031026a1da439a412982c23a7475685110a621f3c757403982c23a7408d811900ba3a6c7788107006234246f6812900723ae44b6825d04720bfc0da921c807304a47588ead00ba3a6c0838031007237e41f28f450b660f4c3ca912d04620bfc8fa41299d62058c75a81611d3a3ab402e8e9b1de200c425e84330252180475c80391bf2054474f86e91d5e05a40e3460182c23a7408d81190062342479544339d6237b40b08e9d0236046402e8e9b1de2041c0188d09086637e40258e9f035200e475c896d04ba08e417f917480733ab402e803104623adc01c86391d4d10ce02e8e9b097a37b47788107006218040da84328dd311d4890460182c63ad40b08e9d026a0234757841f88ea0cc6298856682c737b40b141698b6608ca0b1cead020e017474d8169110e47ac0b18ea3036e131c02d8ef1243a357c75282c304ba2d920b4c1631d460bfc02e855b02c23a7408d8031046a08c492f8e4482c7017474d83031d5a058c75c85bf00ba3a6c0db84c71de2041c6f688f52439058e0b48ea700ba3a6c0db8ead098e3bc408382c11bda058c12ec031011602341988ea482d3017474d81b71d5a131c02d8ef1020e007411b825d1bf2012c74f81691d72107c6e1871502a64ab42b7ceb30fc201fa20fc031011602347528eaf06b7180c79f4169846e017474d81b71d5a131c77885bf12d205a212ec23700ba3a6c0db8ead098e3bc4120817191aa05a66a090c907a905860b0856f1d720d6c751805d1d3606bc0448ead1de2041c012802b026a0b046f6816901c236cc0818df91d3e3ac40a88463060645d20b4c56f1d72017474d81af01123ab402d8ef108be11dc23c87151d5e3ad475892ad06fa131c79683cc82c3017474d835b1d460c0c7538171046e15bc75c835b1d46017474d81af01123ab402d8ef1004a00ac01881351c1e4a9c0b48161083a12f42638ea51d6a180413880e10bda180c757837d083e14444464171846e15bc75c835b1d46017474d81af1d5a3bc40838135058a3a94181833504ba05840b8846f0a2248ec75a456f9bda017474d835b1d460c0c756847100ba3a6c0d78ef10112016c38a92ad24a6465c1ad8ea30b7e041c8ba8721045625a400a81e71d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c74d81b5001647fc91787770de60034751830320461f64758806900e5003600380391bf2003401f8ea103e200140658230801b001c0258e9b036a00e46fc8059000a038c00587770de6032c012813523a638cc74f8dd5248a08a4750400b800e012c74d80050196031c012808b011a000c0068ea51d5e002c75081f3123a3aac0b481290de6471c0e392451d45071e181822282d3001406580391bf209041188ea28253001407180391bf2009409a81fb00de3754094400b800e012c74d80391bf2091c0058ea30606218a005ced7000f001c75181c7044a3aac758802501163a940fc808d1d5e0014063891d1d42022474e800b00060bfc0258e9b007205a4753810504521bcc8eb91f5097a3ab444386e91d6908a601c8df9048e01ce00280e30fc601ca112c1c70016000c17f804b1d3606d400280e3007237e41128ea702063ac474f83f102a23dec0384225838e022c752800501c600e46fc82250df61dbc75b824d05a209cc3974225807211ca0e3c04b1d3606d400280e3007237e402c87770de63ac40b481c7065e3a9a0e3c04b1d3606d401c8df9000a038c06380c5004a34240b48ea71d520c2418781711d4200fc12387e3025905c60f88d1e82d3001401c8df90206071a003c04b1d3606d400280e3007237e4003816187ce408a003c2ff00963a6c0da800501c600e46fc81511d3e37540818ea704823ab41f280070006003467a872c8097012c1158ea280973ab402591bf1d620cc425e80391bf20f9423188d507a5012e002804b066200e46fc8d0902e23a8c0b4869702c23acc267916d0e9205c469c41618662001401c8df9009605c475181690d2e1bcc0818e9f1d62038c06380c5004a34241fc815d02c247847508eab181a07c41898d1e82e31bcc01c8df907ce001402581031d3e3ac419884bd01c600e46fc82251d66134c7568eb508c606b415b8170844b0fe40ae807480973ab4753822b1d460aac01c8df904820cc425e804b0de646fc8e3822911aa089400a83d08453012c3798ea704563a8c1558331097a00e46fc83e91d66235426982291d69012e0128135028200e46fc8ea704563a8c1208331097a001407180c7018a009468482ff0d3608dc75a84d709a63acc1f4816100e63a84020804b03ee347c7554237855600e46fc8241000a11bc0b881ad1d3e37545b981490fb2002467d875282e3001407181708457009409a8a43028108a623791bf000a038c01c8df900b20f4c1ea83e5001e375412e8776800b001475641fb80820fc4604404b804a04d40a0830b1d510016758804b000a3a8c15580391bf2090411b83e508c62354376400780b21ddc8ff812d11821bcc917800700ea04ac1114005800a0b1c97d804a800b3ac4032804b007237e409a8eb7004609341fd80e103f63ab431c8eb9045611e423b82391d6a3abc17f81b919da131c09b888f000a4ab437e814883f73adc75685b3007237e41fd804b049a08dc09a86391d7211e423b86451d6a3abc28d879723f61dbc3d387d51d3e07841ae927b05ae3a94139873280973a9c0258eb6838f058c74f414987ca3022094ce331d3d012e01c8df9004a04d4011804b0b6604a40e38ea304523cec6f68ea1007e3ab42da83eb1d7201cc23b84790de63abc75a91bf111e3aa42638ceb0291071e36b804b809600e46fc80651d4609147568ded056e3c94124404b804600e46fc8025026a3424025824504963a8c7508ea9222230340f8830f08be0c246f68d1f1d563ab469581c71fa23a7a025c04b05621734158804b004604d48888ead10ca3ac401c8df907d6008c0128d0903f60b0c7508c0d03e21a6468f8eab04c6010495686fd18110ac601180391bf20ac475182291e763a846f682c31d590d668b68232858700e46fc83eb007e117c01281351a6a01cc75786f308ea46fc75a83d30e3a33b40a442b180963ae401c8df9057237b4756847104930fac376404b804600e46fc813505823ac407081fb08be11dc23c8ead1d5e3ad428d808d23f6012c0948d35007e3a8479d8de91d4504a601c8df9048a092c7518f3b1d41012e09a80231d6200e46fc84771d5e3ab428d92ad0dfa47ec04684791d6a117c1fd81fb1bd23a8c2e3804b1cfe01c474d8ea91fa22042025c0391bf200946848005008200fc7558ea1181a07c468f82ff06261f3201cc2b10b66012c01c86011d4d00e6758804b056216cc75682c31d723adc0118061026a118c1f18039058e038423b81291d5e1e9c1be943c80970ac42d98ead05863ae475b802300c2009468480cb02023a9c758846307c60d6475185c7009609247508ea9009e49140f88309006e25b468f8377070e3aac1e78eaf23f631fa025ceb702023a9c7588ead07c6118c0258e9f17021eac3b787d086b33ab475b8eb102023a9c06680cb0046397c20f42b19d5a3adc011856f1d460ac406580cd0202397c753841f1d610ac67568eb70ade3a8c2dc82c31d72008c09a803906b23a9a01ccea31d6e008c030813504860ac407080391d610ac675b82431d5a16e41618eb900963a7c1628ea509aa0ac2300cead05863ae475b8023026a0d661ac8eb11d5e07ec23183e306fa0f3c8fd87a708fe375c2f5c051223115be1618eb900963a7c16390c727fa37cc0d58ea5003e3a8488c808b1d5a017c75b80e302023a9c75882a904ea) (ReplayFast.packedGroup 6 0x3ab624f811c9d57024c92347e981121fa2754c051078d3a9e1a18afc9d4b423c7828279214133c60de8cf119b51fbe085818b0fdd3a8e93a82fc9d43066c9118d389d3f022c15491fe8b074d6c63542178c56085c2c191c89d3b19a433985ca9c4b116471284529d37185c30a8b269d2311dc90a4e8583024b0c08d84e49d0319ec8934e7f838646b273dc63b1159317e519854518bd39e600d938c9ce71a0c2ee86a29cbf11dc2174217842e16a2728c2650c15305609e811c954330545504e4984ae1eda60ac5e30bce3052550caa1154d085e6ac82170b6138ce2c1938884f738cc13d4e458112147423593a69c6b062c6914e33868e0d4c4fd4e2d823a3eb2714cf4300c63e32708cd15229a05ea707cc250a92288a6fec67305e24e226fcd119080d37de4de860f13812a7654c860f153937b695a8c3c9bd7072c50b4de9a56e12e26f0c2b70566413a6eccc3d14ba072c4e04da189a634846d04dd78cd219bc33a92909bab221c29d44c9891a15742644ce78aa6454a657c1a719cd1a2630a8cae88571a2421548ef834e23ba38ec46f0e390afe07a82be913b054c44e489381ea224a6e7c3271de91e6e1f1879a884b10949694dc581de4e6a482c4671209204e01888129a4706c46914dbd848237aa457c469115d1f6636f87d88f67118c3d946398d2e18e26d7c04f041136562a993c29b17039498a429f85ba0a7a6c2c03b208535ee34b8fc09187053c46148a5897e22926abc4fd1af1065e31381969aa315346ab4cbf8c3632fa6a0c087258134e60e0918e8db338b436c4167892e059a69ac62717b5204e00e88129a671a2c8a54d2f8d723d92695c2ef26812b862f08ae09a5318949554d0b8dbe4a82684c0fb1a75205e07d8816899f14c42674ce781ce339a486c1af26c502f614b80bc91470b143018d4887f30f7445143db8c46190497b43d187a224341f483e107b639ea1e8c3d107f20fcc1f68e8287f342f41fc8e7687a30f4485f4cfb8d2613fc3564cef8c4e33f2676c6df05c20f22675c691257e48ac85982c72489146628c827699bf0ecc25b4caf8a8e361263fc697091e136a5ecc679251d2ee62b993a097070d0c3754b81876e385a5bcc5df044241d22bdc4f520b50f461e890cc8ac71ae4248932711950f9e36f83e6863b0c740a0442b8af646ba136c167085603842b1826c96e70d0c04c854b21f60a2a5b2c5850b1209c25b0c57f00522d261d68e40860f0884095830694873fe47c881511ca5239617488e4944f0b9c3f549e788c61202384c047072e1c2404e4985838a15b24bcd14f125125a62fc8a7c926f134c6c8493385d219da498c6df0e5d24be2318d28925b06a40e749238c9a342a488c159246d23be0ab88ee921f19cc17882ef2392390247ac3ad2795235646a89e70672279246ac33f06762832460c34306822c322d7c4750b5d221e0bd8181038614d2408ce7b087a39e21c7c811071e2b02431c0cb222d0e3e6fb8811071e2aca408d0c51bed201607d80b6900711742a791c108a91f960ac92372336219a38cc10b0e311f8e2358dce8fc3014c0d047df85d20eec9e447d98c4e20ea3e7cd5924b51f36773843f20391f0e3678c471b160bea3d5c9110d5d1e7e24f849d22151e3ea05924b0ced1e169ed8b788ef7186430a8b488ee3187c714476d806a09a413782c51d011dae2c681348ed300c400e821a8eb3013c03f4753867a45f23a8c38908691d2e2a993a28e6b186c65f86050f6d1cbe35b8d948e5b1b7c3138d508e4318fc5ec45ad8afa16b2382c61f0c7622b4376c6cd08b91b5e17482f51af6084c09e80368c73161c2e44637861208b49ea94131a3d1806174857d11ca4de22d7c381238115be1a083391429135e6fe84d709f2328228dd41f195509d604a84751bc100e601c8efb1dd609d477b44d79bfa32f226ac1bb212d11ce23989c2899f070c8fb4473a75a26aa222c6670cea0c6220fd3fd0c110f9e16e836e87a324341f88e84866301940b8432f89221a046c384b909ce0e3499a430b891e12ca168c2ed1afd0b0e1a1861908890ac61a186190132152c3cf425d87563b72125c3b1096e19c472042498c5616ba091c71b024508e61a98be8846f178c567422b89d606e2114c6690cce37ec112c2fb071a4212111c55526bd080628684b483f32eb40e3c5e3150906e624483950a8e129a0b4c33f2355058e196865882c300749bb41358852338a094c21305f504469b38cae818f18b48bf40c188ca06e43bb40bd81fa014c05a92750aae357493b407384020d2c034c35312f1012e23280eb087a14740b68737239e044438284190012027201cc039210609f4823403984fe09e482040258d9a068a006c0f519dd002e30f8d2c800f112c770400580160bfc0348ea300963a6c00380051c92337a005c0070016001475880691d4600340258e9b007237e40128e9f02a2001c06080bd01c63b6403786f31daa39ca034c2b7000d003600280cd0196031449680251d3e001c01c8df9055a3a9c75881630019009600380050206002e1568ea6800f383c0258e9b000a038c01c8df9036a002c75381031d3e054400381611d45001e0258e9b007237e4002800b1d4e040c74f8007181a3a843ef800d807237e460687588017001c01c8df90016091c12081691d4207c4751400b800a038c01c8df900b2)) (q (ReplayFast.packedGroup 6 0x1c011804f2232032c6f9806502a6016c8c6869900c20ba4196923102e2038c06680c902de01ec1ff83d7088a0acc093817f05263c9c4b64293888a40541e382090bde0a4c7178566824f001c011804f2232032c6f9918d0d3201840f8832d246205bc1ff8733024e0f1a0bfc1070ca625b408d849f1d660c640bf843316ba3de47608fb300963eea0bfcebd1f463e7c7ba817f1e1d10ce1b084711e2e3ebc0ac843288e30d843ea87a90e8207440e98f0b194d0c667bf8f831f123e147c58f6f055a017c25f8e44856701840278007004644640658df3231a07c4174832d246209de877827192da194a02dc061009e07c40039119019603346f9918d0d320ba49ea838500b609dc33885c90c7609c213bc02316ca2e12093c60504e1016e8c6804f2232032c6f98699000e008c03082e9019a4f540b881b501c605bc196807b07fe0f1c4b6811b02a61ccc02d846308c23fac780909921121bc480f405ba31a013c88c80cd27aa032c6f98699000e008c03082e902e20ffc196816f024e0f1c18c832312da046c24f87331a82054c24a8107088a06d402d85b301c60bfc03d83d708e209dc26082ad23fe135c8fd90292636422a13bc1b5024e016c07182b3243a09dc8e78e3d111a214c26b8b5d19951306801814b1e9911c6030804f07fe001c011832d231a05bc88c80cb1be603349ea83c705fe06d40978723241a038c260869912da05c408d81531a8245d415688b51fc641fc44e8f4c878f1a6443290150b9205c410486711f3612d4150862d0bdd0afe1b091dc839b13ac567417f830e012a0a9c3c7000e008c1ff83d7009e018403d832d231a44640b782ff0d320334071819b02a6019415f8eb308e205fc0a58ed123d61cfc0e684451286145c1b0909e8a2f130c1b0909a888b1a6475d90ab0c6e1112238ceb302123f3c816902120123b8c0c5814f0986348c4a18137200a3aec24b90270c0a4a7215fcf771f6e3e8475f8f87034e05641b082be82a701ec0b7819b231a0bfc0f8804f00c23ca479e80050312054c7898eb91ea5054e0d38f5d1ece049c08684c302a604dc4a18f631d76126c47343c7800e008c0278061231a0cb488c80cb019a37cc9ea86990ca617141748677023605c2032c1f11d7211c2003c00700ca0f1c7dc4471a2ca0bdc11891e7058e21921e3ceb921690afe0c3810b01ce010c8cf4065800e0ffc02781f100c20cb415f93fd058e171c9228065041209cc1e3829105d201ec88c92310126459468f896d01c63ae408d8f191f7a3df47618f8d008605643f74065857e0b1c92281f127fa17142d985c7065a145c1eb80070e3a118c02780610746169c1d6889101264a6c6fe91c927d6019423884a11e323ed47d28f7d0ef203dc3c8920d113a3b0c1488d62913b010c0c58dd09123224402780c5223122462d383a3057e0b1c92281f127fa17141968517000e1c7402780611bfa47244488117004e2e12448d1c907464ff42e285b3058e118c02f83d71a9e3ed47d28f9d27d60194238808d0ef203dc1548f7d23f647fc0d293991f7d0afe02781f1057e0cb428b83d7000e1c748f3889110ca0bda448d1e70b6607c411882a708c6017c03d8eb91f1a3ed4046943b0ef1145e0f8804f07021ccc28b92210462479c06f88910412505c218844b08920a82448c3811121145e0f8804f057f0afc28b4891875a20d421847338702013c03081f111ce02549fe82c70b8e17149229231170a501424f8eaf23f20eb430283c704111c767d88eb9215904ce2338484800f4634003813300f640ba099c1f1009e04cc28bd169046513060da88908267001c1ff83d700c216cc11784c108c604cc39592ad0a2e1c741e984c3206643a407f827482670bfc00383ff00f63d0c8198109029e130c09944c1800e01ec8124471874602448e4811b1709001e1ff83d7009e01840d48471000e0bfc399929b218e16cc15f85c5098205fc39591eb255a1cfc44e90d5122206140c68f03052248d244ec5b30126118c28b871d07a60e0430184c3170a28bc87444c19eda3d84231889d09861302399c32d22f637cc1eb83ff08e2001c15f86990b660bfc02781f100c2370c6d783ad05d2446491880c51a3e041c75780f503523b240a5817f225e1cca6e1c3d707fe11c4003917b1be60afc55783c68e67145c84690cb08c2224228bc4631db10f1e6f98699009e07c403082e9223205bc91880c505420e144b6862d21de0f1a15fc69907fe013c80a8ed50b920824367862d0ce2161c28b400781ea06a402d81f12442303411891e701960a9c16385b31dae0afc86a909321d6118c04583611d9e47748fd827304f23b640038f08857f03d40d4805b057e423486c808b06c2119c8d98e8a88e306a41ff81f11ed2438c868814b0212130c3999221181a08c484790a1054e0b1c04580f31b8611c4873473387ae43441ff90e309863da484a872b255a223c86e804f05fe0cb488c816f01963c146f986ff0d3209cc75286050e653b661e987790986438276bd09d21420afc8524ed5a02a1a642e4858503e2013c104822f065a05bc13882a09d933db47b48f611ea20ab415f4eb9861a463275bc3cb1d993a66a008e989d6b18842c682670c113ace0da81b103563dba758c67924d101960328037046608c424f8db69d5f11dc9fe9215093e25b218dc4770635) (q (ReplayFast.packedGroup 6 0x3242668cdb025209c488c93d50809133634c85c9045a008c9188f4d04e2133497244018b8e172c2e28653000e1004116822f00461c4c0e18cf319b51c4e34f85c50ca6008c6d98d55080a503c92045cb800e172c1748699130a0c7a2e5c5c726f6368ca0c8401804604f426992e51d79001e2e386990d3e001c28484010c823c9446a85c888031a7c00385090b8e100420483bb27c5100634f80070b96171c28482e926f619c42c3840908024b940b78ea92232189408086590d9a11643898d912831172e34c82e9000e1a7c01185cb0ca62a8ca0c4cf38252054a551c2e91546336c09c81291d792a8e0a18d550ed24f8a46ac5c508124b9489e86528daf2a8c1a38bf08c6f00742f78df880ef230446a40078d32008c0038edf0c823c9432985890b0e3ccc36b8194800f45942e38f2d0d323d4c03b85c505f61a6401180070c6e1012652c347067e2c0203bc6991ea608b411792bb0046477c31c92e7006e19c47998ca5061a038403b8405066233ca7a9c675062613927a6d23112d93cb62e392bb0d3e008c2e6937b0c8619c475e8ca501c201dca0784048daf0c3436b4aa39546178c6164c6f8ada070c29d4c519e5a31446374f458aaa3cfe33884b4954327342f18a188b8f2a841a385c717ad3cf62f18bfe9e7715045fa4f338ce21392796cc510c223132795c5c51d7604fc1898d2f24753c9e338937a9e4b19042e64f1b8c322dca4d6c4f309d626b278bc22d26f534ae35c84911a5637ec1d983ab074200dc5c2858510253c4e2aa93ba9d733af403047df80b61f7a24cc4991d7131560a593528f431e8462a4f0f868646aa2c9c48b0b253c2e35b87dc9e072e341a98bd69e030cec8d54efb97ae0d1c6094ef98d72455277bcec10969191e91085cc8a4b155c29246458c8a191c0704ef580ae3802636c5dd18d93bc630b917c9dc7123c75c4ed99c0212d2625ca330a96312a76bc4b910ea12542498213041a00da76ac1bd028d38160d180550535380e2aa8d87096a12546a748119022381421d84411c05353e6a781a0990312e464084ba9d9308347004ec59b22202209bc1b7021204da760c67527553afe07e80b684ef08146d44019803209da755c0191d550f1e00c83c680c30064030405b8032016a0a9c01902a509c600c8270842f006410b4e33803238ca136c01904d925a600c8968921f00644874601803218023cfc0190f3d1f3e00c87ce84eb006413a4637803218da36bc0190dad3af600c8fac9d7300649e647c380321f0a3c7c0190f1d1f7e00c87de92f300644bc472180321c8268fc0191a3d247600c891c970b00645c24d5980323562427c019109d3abe00c90729817006460541678032059a473c01911cd23b600c88ec965f006459748e580322392752c0192815311e00c8c469d1700649f94e4b80325012722c019265138f600c91c89bc700646f14d558032355269fc0191a7d38b600c914e9c3f00648914e0d8032442a070c01901c100de00c80369c0300648774d47803243c2584c34103960d8a50fc68509d6351a41bc837143e0d0c58448398c2e20e2628c6150c1e31423d0c549146519763d0865d22f937fe344928a8a4b02bc63481a1081a1492513c5852035164e51385930a1537f631680af054537463438eb0956b178c2ea8ab49b87104c22b4daf86763ac26ced1b7097110b600c805b085a00da6c0c6770bf300642fc4d658c3619526a7cc21034534d600c80af0f9a0b6416f85571b5606841e380c70846108469a80311841348e11693d299a7392c0a14811902237fa638c379072d2f9e10a862b23412d9630a910c90eb21d417d4af385f619d46fd4ae585f619d425a4ae384823e62517c6df1b0527e63128d5c92231a0445ac54b1d611ad61818e268a07140c19386b489db13b4416489d8a9a3602448c8571fee390c11e9000911b118c1e648758cea12e2429c0b503351fbe70f814f1c191f36057862d05491ef60d681ce8f3743e46fd4247848e39623bcc7790f36334c2f28c728f37177c2ec8c708ef32adc57185d715c9159e2b38e931c024342399c6730cd219bc33a85cf241e219238ec0571a211bc619d833d13d11816303860d058a37d22e3c5e10bce2a622b3d0f70f363a22297cae7068627e228bc629076e154c93645158762140c35686cb0d9a367226bc2210bbe397225dc5550975130633286670a063592239c35315e511c621e830488af47643de85fa810b021428a4445888a062c0c48f3c888b00140c38ee2886729442ae8a4c878f024494b4085810a06340c38ec48777001c3ac439b8882011c1ec837904c6509c1cc438790ea003c22b40a58a5e11d40524137898e04da18cc7cd20550ace230843d08fe4a2404f42938d3e05fa13bd0ef097109c65f38ef882ff135c23941278a7a1562032c4a500920e6a030c6b90cee016e24f849d006d001e032918d271e46340938309009e44640658df3018a0cb40f88061246209dc003804f22320184196918d018a032c6f981270612016c0f89231080209c408d817e82e30e1c1dd405ba31a049c184804f2232032c6f980c5065a001c0f8806100b648c44b6840121de05c40bfc037276a14220b8c007009e44640658df300b6100406281f100c20cb4918918d024e0c244b690ef02a64fac28441538ce238b2093d1652319016e1968652800f) (ReplayFast.packedGroup 6 0x19e45c48aeb171627f42a48a1f1705334e3d0917c996f001c2f08f028b5315f401185a90b9e08b41dd477f8b4a1dfa653cb350a822d1a1d3c3a7286931b605384589627014c0d144dd89ba2c9c3088b12956b188c5a483ad0b022ad21ddc3a907752b861db94348a6b016c29a49d59926151c655490f9572152c4ea48098a8e274a315c62b27c110263158e32839b073456443bb8afa0ef423d437f95220cec535419b8ec650cc9b7411b8d6e15fc9f54007800e046c0cd80d5076219c425c8c4926e6085429f8cdd096e139c6fd8ae1196d066e1dd869f000e046c31180231946066c35b857f2226337447282111c7a14241bf8ca71ae23fa47508c6c86ff001c0cd91130432085434f811b15c202e41dd8c490c4615fc108840700461adc47285091946444c9eb840901960cb46ee81dd06fe177420f8ffd0486402a20fca2d18750dfe0ee885106fe401c77282792015101e863841e83370eec003811b0d3e31246518ae10c46008c6958219042233cc019890f0a12350c5978d9b1b220c4440481390d92334c2d2840702de01ec0cd4d9b8c4633cc0198813194e31b46b8c16f0811329e03d840898db00940b18565004a1d3c6538e6520f63c1c74a8fbb2062039c1228818921f001c311811b1a5608641088cf30776008c487869b027a31b26a1c0070776046c69582151892328c5708639196f01dc65b4cf3804633ca695d3ff000d33ce71e8d590b51337e31e92148c7318e429185470bba324a65bcc5722f131b665b8c6d0ca532de9fe831e994f08cc9fe93429947146c2ee93c70c7131b672d831e85bf0b7c32946399956177456443bb8d3e001c08d8ae10046243c31191d525961a649bc857d07b60e341da83bb0422018498786390a1205fc3888db7090e40543178c6c8c734f5431c43bb877648aa636cd611c461fcc6a18ca695c32d242c083ad19ba23d4311821518922ad40b7929e956b11544018195266128f6058927526a128b652d81cb137d27a64f486191459275e4fa861914791dfe25786768237046c09b8c668e4f0d9410f44db8046356468f8e40896724544eb44a18eb237242d84331876e366c2594313a5c6193a184c727043d04de2f385db15b5046e34f80070c46008c34c8e1726f215f402b83310a1a4d6c08d8d5b0b9e08b41dd871108f5046e198869f000e188c70b937902364d6c28680570afa1a6417f877f1ae201fc388922b202a36dc3178309062642a48588e711eaa3e9c71183eb026d046e198869f000e312470b937900ae15f434c802900460edc1d3850518b6173c725822d0776018401b87110aca36dc250811b03ba3d248188f6b1fe221440c385e714650cc634f80071c2e4de402b857d0d32188c01185c70662136c6ad848f27aa2e1231cc57d0046239226dc699078235c42878d7b0c723cac26d43319c2e4de41db850f12120cc43ac87108663008c70b937900ae0e9c725857d0d3236dc9f583311e4d26b64d68cb6936f0cfc1a089f2935f26dc65184f3135d26de27c84eb136d2ace2a38a3c95470eec2034985961e0cec5e34959806a008410d48d58a9631f2003c0070f5b4ebc3d68ad890cb4cec66047bf8a8e32a23ddd32d15851eb62ee8ccc82eb07542a8817503391d4628d85dd0baa23fc4ac471395c22ad45708c6d15651b5e44e93050e891b0e19083e68b8f19042e445c58dbe19043218e2d269e0382003cc49000d168636f80231c5a507407045238a8e2afa266c0c927390cae30d863b0c9d054e0eb819c800f054c17480070b8e1a6419584cb0aca123c27e84048657054c00385c70ce212341d5832a891b12dc25c84fd0a9a1592195c0070b8e19c4335815305d2008c1d98e450656159427e8fd48657008c00385c7071a16142b8869f1b0e34ac27386810655102e0948ec8880b19dc36484b482a7001c2e38153046f18942a983ab0e25054e34c800705d2054c26585c708161a7c39a82370e7a009c33b84af27c64dec1dd840482a7001c2e3840b0d02139c34f80230ce215c42c281530a9a34ac25c838d07560cae9f1820522b61fcc3e5832b22b61fcc3e5848d0b4245f45ff8339187112366f692ef068e300a195c6bd0b424caa0a9c023000e16142b885c7081613f434084e705d21a7c24685c50ca60bdc9f1830d065a148c0a9840502be0eac266832a891b1a048ad87f105d21b5c34c848c8a470ecc027840488171a6439a8699000e0ba42e38c7f0a46132c34f802304ba08dc39e80270cee102c78b8e0088170ecc205804f27c5148e17480070b8e1a6434f802311aa3cfc792831f0d9e1b34551865889971ae42488676891b132c3a8432b8d8619e43a88781091a157429187bb24aa1efc879832b13011b0e33c87510f0212342ae85230f761eb492a86c321e637da3c0cacf0bc632da3a8d31119811c4e202816f08b9172e3388cdf02a513364688347267d11ee7008b8488030d1c61c42378c8208dc3a885c8846f190423d40d981b22b242f18ca881b34bd42758236800f171c34c800701b2037c06686410f0211d43298ef30b92219473385870c9e1b3406f80cd1cce06540949129223210142f7845924ee0bea06cc0070ab61a6434f840102fe133433980d90b91133634f84010a12172c11680070b8e1a6401188d50aca4b94030440185d2171c2e5822d000e008c2008d2f0ad6)))) (q (q (ReplayFast.packedGroup 6 0x40fc16480dd08f211dc9eb85092872345417d8205273e0e3414386bf06fe1774256835317ca286c5b98b04895b282c3a98b6c86ff27241bf89cd095a253a143c0070d0245e459d82870bba18de4eb8a8103363272143ca8306a6203c53141638c4619ac3808e410746058c35c84350e1d07e606c87ac838f036436f81370c4a49ac327903f05c211dc712853f038e23d41d6927508a9071e14381c703f10a1e31b835315420d0c5c441c7963245e206cc007026e0a1c06c85550d3e008c0e384e704ba1e0425a81d71d811e0625d8ee11c0517c619d8bc4838f001c06c8287026e1a7c0e380230652172e3cd85c585ee16861d983a11d49071e34085f1026e0a1c06c92cb0aaa4eec59481c70b4245f43c088d08b4335843f887b50c6e172c19d8f3d03ab253c5498d331529071e003802302ea22742e283b3074229ec74540d981b24de409b8e1707460a1c96281d500464c3c4098e0c81b3071c27381d50a7e0a1c00380d90d2e1ccc2d0930f0d72125c27086770b0e16244098c0b05f6147c58945a1850e071c06c84e71396189434b80230dbe44240eb92cf09c2071470f406980d225ba291cb990a8e2e720e3c1c713950f6e2918ac8838f0f6c34080070e66456c17d87f3040a1f2c4bc8ed306a6071a1edc007050e1b7c0ea853f0c4a22b493591490c82357433185cf0e9200d492541fd8cea2cf20eacb9f0be20a1c09b802303ae07f431183db1c2e4de42d083a31dc207549f68e0c83fb0a1c2f881370046075c0fe8a60952314249eb4a7b9522194a0fec00709ce03640fe86970ed22baa530cb0f0c6e1a1c003915b0fe61f2c2f8873305f608141a9897997c22fa45ff8c79180518de530833b14f5075e06480cd03ae25e20fec6970c6e4f643388d470b9e007c0fe8df895cf2ba419f833915cd2ba65af833b15d117c62f88137258a272a2f8c625050e001c36f8d0b115a49ac3209107249600d411885f08613281c2a58b98850f0a1c29f813706124b2c607862514030eac9a4845c86130a1c09b8309258a4bca184c2871402383c1a580071a860c22500c137050e2f449658a01181f4cac2f18bd3a65a2afa5e8c287124b24949794bbf8a92151c51d49258dbe18944929270976f1ccc17b4287850e2e7e00388dc850f0a1c09b92cb258a008c9bc8e17076a0e8c1ed84310c4633b42d0800704221b7c6958a8b1d4a33cc34f9119173e14240bf85590e2235725cfc79f02f2498c29e4b8f9d4a0bda57ccb8f15ea183c57c4b8f8c26185c5db4ad186a62efa532c25b14c90a1e14389cb800e1d6c0f7478186a607e23adc5e311f90a1e143875b06a62a823adc0071396178c5044287971e0a1a2e5ca710bc62d3a143c75b050e04dc5cf8a01165207e434386df000e45f42738ad10ed20bcc6c38373226a147c39e802709ce361c01181810b9610543c084f306a626023adc2870dbe0dba143c137173e28040fc828715a117d65f884f313010a1e1648205165219e43ad85f5050e0d4c5c442878cf22dcc1438be104b62b142f18c9a973f2c3c5c7c343067a2e2653185e316052c3e0fc8b19161d2d6e17582fa9633001c1a98a9d0bc63b4a587c1f90d0e001c568876922fa139c06c869715d74f643388ae1a70e351a0fcc00703f12b460038aaf8e660bea53dc00714f6178c5b54a018dbe189493588ad19ae154c1d5928305c21904902845d004202c2487c90f1726152c500490f8a92151c4ff4809921e15244044a8b8d2e48aa530c00715ea178c5304309800e4ec45cf4137826e0c246334a818c3218445ad4a6d8686277a09bc309026d066e33c915b03361fca184c00706123c0a50fc55511ee2b9425a84951c1927f63168cd68e4f0a5c32946ef8aa611621f7c6ef217639dc1f78e828967505473783eb214d0c2618485e7000e07ba184c6df143e12cc70b83bd0c46356c2be8ae126f2008c752883b06124d1c17b87270dbe385c3118373004e33dc25883fc8f430d0c58745c786522cba259ccb7155e27f425980071502179c607834b171112ce65b80070d3e171c62d8007196e27f42e38e17071a1a7c01487a10d8220dc2f38aeb09651e860038cb70b8e1a0470b838d0d3e00a4536915b0bce1fcc3d08cd30f6220b458c861318b9171e9bc82111c2e008c2be86970e66171c9ea86770936347a536c69f196e00a45688e17071a2a2c34087fb14d92b462a489da94db19744168a6d0c262b42545c00715162a12575c34306822992548cc0d0b9927f60038a9115d627f45c4835317a12bae5578cb693fb001c65b862326f21b7c1088d2b1522385c1c6869f005233fc91586630da214fc4fe891517a527f65c78aeb0c2627f267fc007196e188c9bc86df042234ac70b830900ae15f401186971af63c9439980611c1a470424d870f0ced2a4667f85e7000e2a0654083531521350e2a48a069a7b016c0bc8d3c99ff179c27a8cff196e4de434f83090a0b14141fe4d2b981a50741184cff8e5a32dc36f9379040a385c1c6869f0052188c0038a831517008c65b869726f2385c02b838d0d3e00a42be800704221ccc030927115ba1a1c54589c922fa184c53849c9867a0cec4e44a8b94c6273454a8613068633fa541c6791516298453d89cb0c260cec12d8cff05622a0c4928a7e996f001c50f8f0297070ce419f8b02943f179c65b8ad893fb) (q (ReplayFast.packedGroup 6 0x225e4a286870c722ca444b8dd0928b0d0419f893a9287139c8af49418172092449f83a70c721a1c4a148978d4649543f98679112e376c1c68d97128250cc2a289a4928325148868940874f02e4273869f074d24fe124821712be26549e28950918329342a28cb484930d2c05c84fb09e6085c34384e70c7219e435187f3182630ac5fd915f183a2304a198a22842f1a7ca018249127e085c05c8639128e071c3078993068237442a489aa84931a7c4ce8215226609241d483bd1d4a4f424cec93f042e1a1c05c84e70c72264c4a1848f128e0d044ce8df71ba1267629f933713792636a1989a69287139c9cb860f1bb60e346cb894706823ac42a289ba927f02e427c893f0696309249fc34b017213ec27982170d0e18e46158c1317f64cbc60e8611158920ae4d184ef133917f64a184ef127d085e10b86870c721a8c3f987db0d3e02e427383a702fe20ac0e3860f0aea376c880838d040a17f44d38395135520ae10a8aa127a1085e10b8345017213e434f84e7074e2fa210bc0b90c722a3434f84e7074e4f74415898d0d0e1fd43f987db156a085c4ca4ab58c1e15d46ed9101072a0e3410285fd13152a3634f80b909ce0e9c27c8b76874f155477b40b981722ec41a583a69087185464a47bf83361c721d3cc3d017302e44ba863910861a9c3fe878301720e9c54287bf059a2c2413d47bf8f7e501a1d3c7bf01721a7c1948a850d3e2a343098af90c222bb41d38028951b18e434f8a8d03362b9c8d38029074e148a546c639151a22c45d64a8d8c722bd42ba92ed040a0bf22c0c0350066160435f48b18c263c82421c0b916f91efe34f83130c7202e434f83290d4e1fcc3e582fd040a42dc5d6479b8afa105233ec50f27b1066e3cd8f710752297205cc34b0c721a7c55a88b10172500c0cd4251844210aa0cdc69f06522bac13d89930d0e1a8455287f90eae2c343098343182601b40cd932f234d066e6b683b7040a385c1288221187502e61a58ab50d3e0ca445894030c72077480b88510172288c34386a10fe623045868c250c2619f205cc7bf2596066c10c91e70172469477f8843162129961d48ea491632ad434f80290d3e0ca455a85cb06262bdc71f82110c7242e4843850912ee479c835834b14c90e9e1d388b114b929965e4822114ca2a3257bc6230d3e0ca48d04aeb8a1e42e238ec2fd0e3a1e6a55acab511f92ba61038afa95cb081c5524ac5948e3ac255ac6390d3e1a1c35087f30f9642dc10293e29567375c17d4aa18cd207f254dc34513052966102838d0bf926de07a8c5490a73db474b815720650b460a38db1019206f4429421785a2085a3e7c80f160d09268e687cf049219cc094477994b24b7c61c47138cea26da377c6250ddd1a2e3898778826703dc09944c98d161322530c0f514c1074607a81d0925f03b44974a3d947a4d722e5cf710b95287e7b88a1e951716246914a838aaa2b92212c54f08490e9e2c083a69503124c6ca4a7b80b2474a161c54b058509b624b826c94c70fac98f471982b61c624e3c0f31ae500360d6800c809706cc02549af935e271a530c4631ff507460d681d08f9f44cc3e74a5d965e0bf22fecdfd0bfa31a2509cdd90c1e296496f8dec93db27b419e8ea693db284c19d89ec93ef27dc1a1833b1439278e19e89e293ef2c1c19e89f6949324f41a1895e918323045114a4794460cf45e24a3d9ee2311a4c7c4fb131d286e50d8bcb067a28a250dc3410672287236bc0dd0dad282e34b848f09fa4f62504c8fd0c2e501a4c7c4ef131d28067b889f595e6168417d49f3829a3ef24f0c2052672168a4ebc0270b5e13924e9c5451d61272e33a8d95136d272698e8cac936f4b6c75249a99fe63db481987c71d2d268652e854b1929261631c8bd892f327244e6834314c50dd603d83748a4b0e34292449d893a28641a18b02893b0cec19e89f28717161c1cf849d071525de5459381270525be4d084f318ed253e14b8dac8f5b13f463f45ad843216b223ec7ad17390cc631483308497092c23e8ab291ff27742a58ac091ab2e6c2a58a0891a32e942798976912f25242a589a8902713f46bb47bf87624dca3d6c4eb174518e606c872d1396001c34f831386522f9a0fccf1f1966225c7e241639706261209bcbbf0625036609b816303f203642e3c0d5076219c46fd40d981b21a042e38ca30c72315c8be87ad06a61efc2ee8a968f7f0d4c60047ad800e1eb45b6833b15ed1eb62ee8a848f4325d427c8b9c8f034af4661470f8ce60bac17686bf9c7a39022e3c1f902c604dc003869f0046155c47a8b490cd6160451785c6895b12b454c85d5153512b62f185dd180d0dfe3df8c9086272354523424b88fa29220eac9b70f4228920cdc6250aa628020b1c16301b204dc0cd84e704961eb20cdc16301b21a0409b81f901aa0ec433881d506fe12e429f8077033507560fc813702c6035433580d90d021b7c1898a2f0a7e15340cd915b0fe21ed46ab84ad0c6e17744e481d48c6f18dc4fa833d160918de1a1833b143512b60038a850bba2eba189c62506264a0a0cdd1790c6e1774256819b158a186453b44ad93a618444f04163800e058c46e437f956a23d4143c0531479071e47f89bc82c7058c06c8ca282c71b7c00380d90d0204dc34f8679038e4bcc0fc862319da456c3f987b102c635742ac83c90c9e) (ReplayFast.packedGroup 6 0x18e2b38d41010a07e415b8a7a809738747498e091c622074746810b0095011624784a3097a240c7f788871d66018c13e80450ace10549ab40459c9e387472e8e091c622074022833284fb3e3c7c68e2b1e323df4761804501da3f4c402406380c60544727830304fa398a315c3ef14b1036e72e881101b5174603788190c5622f410a85a70b4a33dc1fe853f00de0c84606927505e60d9419385b905561744358cd1310be138a2e8c5d1121228cc2478405103a07e476686b102aa057415b800509b23d0c7a080e508de298a45ed3ff103122ce4d48b5d12e118ae2dc832110324dcc10a806f24ea0d9c1b283270c56360a40cc06f0f861bc416e93c0900b042c8cf47c3864216e43e0caa105f51bc619086b587a23c0a315cd771212156429f83d10ba2344c29484e28ba32d7450789e9146a1bc48bc45b7947628fc4f58a41278a27fa042c08510390da65c38353179d01be494836924d601ba26fd02f07ca40920a8c1511c510c0e7158e1d1c12390c18186fe82a3055c0a88f188463339c28740efa14a3fcc8498f6d1c6a3c22031c00500c63b0a06dc0ef170d01be1188327064216dc26f8929043e44d406d89090a1e1cb4037451f8afa126226fc21f046216e426f86df0c4e196226fcd6f0d9e1b3432c406f877e49141ae876912b2201428f843109be3c0c459806f048228e2175cecd103a0f7c765800505d6062479145b792520da4270c61b0cb1137e72c85b71c321ad44ff8973023e2e4a037c98f1166137c03790ed029a0e9c53f44df8b6e1ad453f44998f82126401b4415821217421d3c8bd117e3d5a1c7ca67156e186455642eb9e6e0f7c79c42cf8d6e161420a42318dbe49ac118424780660f12118c87f064e0c8417d867505da0bac123850f074e24a41b480db121608c4167838d1a1212c40cb872f04d202e44228197071d0b3e16784b8874f1f0c1d3438f95d618e456f424785f60bac1768327064216e42708909071e24a41b480db226a147c11884df048e06fc69f862b04d229421c7c909077e1b7c1188373048e147c1c78e7d1eb6430c7d5906f01e2053440c44e1864216e417d866905da19d425a86cd06e6147c2704a519dd229c24c7cfb71b9a389a4c5c97b077e39e447c8a831dea12d210bc555033a3dc436f8ce7074a085c6d58ce90436263a4bdc5550aae0efa2dcca510b720c9c4bd850d13152bae3298845007218bc5348a6f14e6370c53b423184621d224bdc5b9064e14344bd4ae780c638aa323c63b0c8e1eda513c63b144d2ade5568a67156e27442a58ad186862f62042c085047a07e2181ce2b060639722dcc98d0b71292604a8381171d22e65688e528b730bf452886df132214342c1871119ce0f9c2dc805727820ea445c8b8e8b7329444c8850d0b71264652491848b07160c9ad89908b7343e425b45b79cfa381c2208e8e825b3b1c09680e51df916d62da85b70b7242ba2dad0610b6a41b2570d07115352b468308ac587ca419255ac2c504d12a6e304860b012a17e2528ca51151b1b7c04082e101fe0dca118c0db04612286193943723091d263a48372848f091c4508e4d04824112123d059048e40ea528c50714a225ee190897a94b30c847814a518a0e0bdc174897a949319a417b497b87fa3c0a4b8c0d914690aae4bd835312e101be2b38a39055601ba51cd081213d280e72a83e31cad22ce72c906f07e241da16ac0e7116503be1108c4e80df03bc12082d51a3201ba4fdd3bf0789274e606836e8bef17dc87540db8196036c0ed49c3851a4dfa4d2c91d070208441e24567807a00ec00241d381da074a1f7c3ef0acd267602b82fc90ff0c8443f495f8ce2199c57044b38966257a10bc3a5042d26464e184f11979263e190887f1d1526363ac82fc93171d646e4898985f619d425b495f9cea42d41f290ac91d7023c04a8454906704ac7c8482f91d620cc277882e92a3150c2a58a508bf72f8c2a58a188a771f2c3ed91d9272617ea05cc49101720e0429d45458a8a150c51c494593b615145694943884a392a4a0cc1d072a309249fc99309f2309249ecb750a9627ea480ca070a8a2e9a468ccad0a8e32522c9c7b10b251496292850a916b024c04782a2912f47bc729482b9a2a0bda389c5751bb6296485b4249994a0922351cca90a8233022fecbe91bfe2f822f8c61115f50e9e47b8875077a3a2a1a0d14712010cc62a38b268617083474542498be22c3210bc71305ed02e62488c170e8901a60348bb1069630f4034c06912ea01a405c87a1017213ec03484e7042e09246bc8b8c849313cc5d14217849202e427d84f300d2139c31c8b7d06162eb45038217068214fc740838d1aed0c2e27d84f309ce280c5c5830b0a9615145ca8d9917410c2e1a088d10c1e2f62124c0b900d20e9c3d0421797464eec5c64069869601a412480b9042e13e41a28be8849302e427c8ad1042f085c34380b909ce18e433c8249112e24fc45a89450d461fcc198830b131a251a198c6870c721a8c3f9894509ce19e449e85fd28660cc4415493d8c72251427389670c26374429f8d74916b24fc44b8249042e1a1c05c863912be24f4524861309ce250418588b513152506273898f13120ec46cb89d3132124fe44b80b909ce287a44bc249042e1a1c05c84e70c7224fc35187f30f9625042478943112e45bc1c691d91535))) (q (ReplayFast.packedGroup 6 0x20244bc8eb10dbe1f0c31c424b96521b7c3e1416585ca05941b3877304962024487924306a6081c2a447738d021dcc4f689490a5d1dce8be8eb10baa26ba1b3c49d026e26b48bc41658d020d9c0bf8e9b02c90c1e1a98aec82cb2eb4483915b0fe21dcc35e8ad902ca047c18346b1955e0bec4a793e3007219d42d086b08e933ac48be93970bc61d22358c68110ea12dc29f84e712e245e424e89790c6e490c10386b092e33a6c769494f85f62bdc3878038929b3ac43a89178929325e431b891324860d4c1ca8ae88f8716143db88410f8524ee9e78be0925320d46b5826901be4852488c6b71b01091612290588fc3033c0488c490fc1242e17d819b0ac5240e2aa82fb033623de3b483a68fc3023c0628c22874f1f846a78053074d236e1c2887e917f2d4c3078b4e917b1b347ca47538ea62d52459c16f065a0a82458c96d27f91d263a48ade910f2b2c2858ad490ff07dc68047e18fc24dda40dc55102ee058234bc20d04260bcc030430b861600da0a9c5550d2e206c6a78825019245cc0a94825816a3b84412486d96ae0cec603484580a6253a41cd23311a51c764ab8ac909f21c72418ccab1bfe324a2fec6870bf9209e5ce8dff173120960298af290371da48e64697807228f42aa8a1f09fa1a5a0cdca3d0336287c9ae82f30efd206627c89808a5f14bc19d89e2902308845fc480597e20cf452645b78b6e0d0c19e8afa8f8709a46ee8b5a8f0b08d48f393e68edb1db44a3430794be293c18389488edb13cc5264165a2b61fcc3d881650eda2d0c59185e30d111db630b8619190d1afe10886be8ea7259c2798b408e932b3c2798956839b073456f471d95b22afc56493af1bfd1afe6ac86be8e231da4570470b8a9e27e2378ccdd0c711b5e65d84f313811ac6580875313e11a5e1088219003238041d882008bef353c2fb938a8c0b473450542ed9292271475b89b485b70bec30f85570cea19a433982ed05b6181405584291a9d007e00f80b08b8b13f424785c5096d19f6338858b078612e2331c82510363f5c413465b891e4eec6f440059d963cbc00243b3829640ca0a4c3b3113900fe01f81488c5715fc30e942b14ba0bd41c083830cd2181213ec5f904fa00da28fd1470a3d18a632d83028c0f15cc2e1454993ca152457e45f780aa0e9a2e8c54717d116e631d858525cd16be04c8d0e8a7b1dec645451f8bf2132a197c99b065e28aa209cc7518a6104c63141fd8d2e13f40fe82ce89c7493c6a844df922210520a8c15115ce3872254c073028a1d3a227c17902390ef61de8a6488930d4c5de4415882a0d4c1a58bbc882b2d8c1a38b74881f4d1c7f786d7249d0e9e1d38d4e863338dc18c900c874f02d40649172874b1ae491e427d8eda09f21c7c78506a64f6c5e0436f89520fec4188e8686cf0d9c30a861716410da641c8c4d0c322c721b3cb370c3231f21b2c61f19c62ad430343338a6e14f4367930b1e950cbe0e58c3e86330f7c80742db9d4a1db416d43038cf64b82170ca2d132d0b6e339827d1d490aae27c896e853350fc138427d884e338a118c86d0a6d085e1c28aa30b9d07e62798c84808b1d6417d4039951a312401c83e7008901be17e8213171d011602280390b7207e4037802883f300e417b8039042e19a433a8769046207e42dc4231808a00e438e421780720bf20fcd1850cf9059e7068d5b0d9e23da022c045007216e4037c69323090116624804505c21b7c01c806f01ba460a037c045115201bc01c85b905ba0b6c17080e119e21b7c1b8850f1bc6138a037c6df007201bc89a837080df011401c85b9091e0b8416e88a905b61b7c07082f70cd233c41b88de309c9011636f836f007301bc01c8045064e16e40b3850f0cda37ec1d292db0cd6198c43f83270052085c1b280271a521e3a0b3d15f12121c42037c039064216e435c866d0d6e198c03780268073011401c80db8aae27e201cc045064e00a401c8365008a18ac4bd8e0519ed03667b689f31d2d00e60228039064e00a201cc0450c5625ec1df92b70b7223e443f832706421b7c3ee872f04de4f049c582fb1a2619a49a783731dc230844818fef02ce194c39982c70d16211401c8a7914ee0cbc5394085891e37ea022c321008a009c35b86b91e0602149ea85af08ee103a042c70d0e160f74369406fa5b200cc21a404580de0d9419383210b72011404280d901b64514314890919ee143c227910f042a0ff46ef86b116de22ca06dc04500de0d9c19380db03f218b466b850e83f301bc022808506ce07e402b8ce713f507e606d804510fe0c9c28789cb05f5036e3968085008a16e43e180571f9627ea06cc44911b50216378804500de0d9c193823080c743842fb9092809735fc10a8673264501162e8804b008a01bc19380630b4e33dc258850e80c74ffc022404b808a33940378045009608442dc887f05e6086428f8321181a0d9c1b283271d7e33743118e4107de193c15591e900c603645ee83531721018e1c7836901b60e9c0ab831880974dcc022c5d100de0d9c31583bf09621b4402282992781011603782dd0ba218ac1df88f900de3c5419083271e060bec2dc836706ca1d2495b87330d1646dc17d86690962139c1b38365064e0c841ae872f008a344c9588da10282435c9a381a51a06012c9ab84df02ae03b403189491276252c49c88b11299) (q (ReplayFast.packedGroup 6 0x36a441841c7823e075c09382050d021a843f987cb0f6242dc0e38cac83af155c4fc88a903ae0f1c36941c7838e325209bc551162e04da24bc3ab0975109631286df22910c1e40c8be883fb1a04413411f823e23720cbc4290a9e445430f849723e244146b481c308b2029c42787211ca1047e08f8639039a1adc2f185d50b221b7c22185751cf6339c93886810ea20c1c0fe8ef08017161430f854f0a7210a4212800b026a099c01b819718da19122bac6df05ba49aa08fc72d023e1fd43f981cd0cf6164422185750c52170c6088f0f117d18a63fa87f3285e3c3c5804575839a110c08f87f50fe61a042ba85c31e0227c22e1c353120115d650e89e52626273229cc0ad075e116a08fc1cd023e1fd43fc87930dbe39ec2ba92930c5e170c19e8a970a72130460045c38d02296c2b992270b8515d608f81cd0d6e187c36f8cd71cf61fd431483430c7a15d459a463d8fea0734221811f0dbe39ec31483430c6f0cf457f46298fe61f2c4f889db2466296a08fc6b70fea1fe43c987f3039a1b7c22189f90a7e154c8d58e7b0c524a4c317811f06a630042608a96823f1e845ce87f50fe61ec45d39177140e047c4ba4629839a110c35b89f90aa62cd45a385758d0227c4957896685cb12443b88d690c5e4f920f7d3b31a1907362c882e50aea178c0f78575039a18e431493ae839b15d42f185d50c72073432381fd94da0c1a0e6c0390aea178c5e98615150a1a1c0e686390d3e1d240fe93ae839b15d42f18bd30bc618e430a869f22f21d442dc81cc8aeb237439685748c5318ec94945758c520c2430a82050d021d1c2ba89a113ee2f62314c9310a7e0c24102861517b2490c32386368c4f103412b860c861317cc1848127062623f22dbc00720650c262f983088893001c5ec43098612216c0938a4706131124184870688930c24093844916e90c262db862706960c22313c1270c4e16dc2a58353141916de2db86150bc62f62313c6150b6e178c093893d17b116de09381ee8ab718545ec4539940e0cf45b44515992218645a744c18bb22ee205cc54d0171065e00e819688871ae4385442d898214521e3d119009e49621b9d2511c210a7e07a8f0c832f033c69e41378a7210b2093c1370886049c18985e30baa18e45a292930c761ac2093c443026e049c949829f058a2aca093c137168a049c0cb82e597c20d4c5cc41978d6e1b7c67783731e621f6401c89310a7e0b7431387f50ff21e4c3f986810cf218545ec8fa90c5e18ec40a82fb096e0b9427e87810ae617043f584c51009049e16e86df0c4e19440cb829f04ca24c4317863d0c0620542ad8dbf01f60f1c17d86750332049a221cb450f75092e3148eb0838f151c1ca93f91bfd04de5a28137038e191c31c41c78072071c22185b707b60c4c125871d06762a5a2dbc44307b60c4c539824b06762a62221c1370b6e1d6c3e08c7b0fea1fcc3e5875b1c42185c3409313040e1d943e786c111a2110c72482888f9f1fd43f9875b0d024c4c780864717d91f063fa87f30f9638841ca87c10a460d4c5f047c18fea1fcc7808be08eb72cd434f88d30d0237fc59345b78eb60c4c1bf87c1173616dc5ec833b17c51f0618986190f9e2f623adc313169d16de1a985b68e3b29a453586811bfe139c3e089648a370e542d1430794e6175453a41c7915227d43ad4137838e1a7c01c88a913ea04da0e3c6810626071c38e86390d6e1b7c30d86d10a7e0c4c2f185dd16ae326465889c50c3213e44369178838f1a04189871d0fea1fcc3e583130d3e0c1c0e388390a350c1e3fa87f30f760c1c3e5880916722fac4ea8f00901348cc577835315f90c1e3fa87f30d121f2c18389d516563c045f24307a4660c1a3e7c33b17fd1f0e57a835316051eee1898ed28a73024404a85388ee735843f987b10ee617542f18ad70a162b323b9c8870bba32c42858cc88eb71a7c09b462b8d72451c2488b848a6b239c29a46058d3604f46be42b381d60aca2fdc61917b117c62bf861d0c1a337c41a44158922153420a84ca8a5f155400e8d4e862b06f418a44ad838a1d12155c96f055613ac4d1449d97ea142c5f443738dbe0b740cb8d0906e50a9608082a4882b345411843b5871e20841e5881e86271a7c17d82e9074644cc387803906250e8e9b985f31152105401c83b507463a2a20ac69f27a201a4194866f0c5505965a293e2826f05944a78137082a12742f185dd0c7216e4666449d826e105424e84ad0a5e1fd43f987cb0be227b42fd8afb0d1213e44ae45fb868638841ca8a108be31fd43f987cb0072181431b9233160112b624e8681095a3ac449d8353061112b630a8617060f0c1c57d449d8d0212742fd8eb10b6e0d4c57a8619173510564bc8415049618e42f885d5095a0d4c2dc8a88895b18e42dc84ac8d6312b41a98a888be32a641a98a86882b00e435e853f101223fc91f838d0c0a244c3dd413783de17c429f84150bce178c78193bb026d17ee2fd835311a917c603b8a090eb62f622dbcbe30c322c0a125c6810fea3ac43f9824b23561854534452f86a614ba26fc7cf101e17c220ac077280e09ec20a861909bd152630d8a2682cb05941b3cc0506a62eca125ca730c322b020b2c2fb129e4f8c358816504961a041b385490dbe1f0c2db896b2626258a2dbc5b725e645f22dbc5e313da37fc2db45498496) (ReplayFast.packedGroup 6 0xcac6c7846f1c5a3834387878f02760c9c17b413b8d3a04ec227446f842a02e43268623259211dc41d8d8f0d72248c2958e4100ae025466d846f0f1e1c3c70982f706220ca48b1814688df02547064409828623b40a040b98c464b247208ddf012a193c23788350d9a1b7c06f80cd08ea02e429b8d8f093e1024171446f886215fc7a741398272113a107c0571dc24bc41078136840315342488200823319dc0fb81191239115e0768074888f2aac1a38a9e8867017c046846923fd103e36586ec87730e3c31c80070c8d0e3e1c783eb0d320ee21fac5551b0e457425d84950bed0ee61dc838f07d615542c8869f18924f8c1fa87690ac60e9a1fac69f071e0fac62493e3040a0ba47b8820d077a04a4700838d22ba139c8c886d30cee15c41fa43eb824e01a21dcc3b90ce215c4335867325b63d142738859071a0fac69a820507eb43fc35343eb8b220f9646582fa87730ee496d862507ca0ee449980c687cb1b14369913d0cb10f1e32085d2877318942aa83b9076a031c700822d0b9d0ed6047809508b10e3e32383c7071e161434c86b712650e3e34c8585287e18ec24885490b0a1adc75a842708f50dce39a86990c8d0dbe74d851484df07cc1378ddd0c7e0af4329436583e609a46ef8364828b05141ee83f51c750d9671f863f1ac90bb61d6802885c315fc5a442c78d72036a151c95709f22b2211fc0e91d3d08d66d28c728303118421d87d682f70f644f34155a3ae46fc263846f10e2149a022c2650545001601c8329000a1a44022866b004e35142e78477058e4fdc902404580720ca40028691008a1aac0bd82350ce215f42c381550302015c1e189fd119506060c0817a846b1a444af87aa82f72abc00241558a0e01120a2d01907d638e2022c03906521ca4002c039000a19bc02283b50e19001601c8329000a373c00280cf007200ac0a2801b00fe00b411a8023018a07640a88662800b00e419483650db600140aa93a502f633bc2aa93c10ed222741d3417b8a0e001401c832902aa4e941b283bf02f5055600282f306ca00e419481550d52060402b838517561d2c1e141818eb200e41f7882082ab00143ac803906520d940c081550e9620840ee838f09510556123814503ba05540394181800a05ee3ac86b4800b00e419486db06ca111c00293a515e633bc2aa91cd0e5e23e42fb855502f6068c4128055099a14d20bdd21b24e6138a002c4471e0600e40bd816f0102372406480ff113a46b4002417b80720ca425a86a903ba111c78186db06ca0fbc1c684b1095e1f7447d817b0c4a272c32c864f254219dc66d862f1bea4a640a386ef081a17fc1b983e503021c74176894b05c2115a0bdc6db007205ea0c0c1dd02a208fc4ee85d713bd05ee1f791b7256e06046ea840f02f6336c270418183ba06042b283e508660dba25ac03903ba111c19486db06ca262427484b509534adc25444e99e0600e41c744b5a69a246a1c7c07309e20e3a223c0390652141c36d82fb0cd21ab20d0c1a3096a06821dec5551dad09ee06c814f02b638aa123c01d048d0016002827a876f1b34356436580720ca427483650d52141c02586db00720ef43bf91130e410d9601c83290db6188c27486ad1b1a199410882151b261d3c42083b712fe111c1b243b7842a0edc6c38ddd0be11d3e31186db1b1a085401c87208e93032468a44e999ca00e419484e90d563374390d2f912c20f22274c03906521b6c6c441558e9e13a40aa884d03961fba38ec95312aa256c75b89388e1728cc0e58c1285c3077442b85df05c108fe0ee806d02a2280c42b85df047e28b45e48e4687cb207422283e51d991b0602c805f1cd90a063668025034206ec14043178cce0c5a358d06108de41a2343c8e3068e233a33eca35163e19ee1668f1a8b6f077442885b715bd00160028ecd07b211162228fcf088a3b44794466d9c9600dc1389251080d12d60dd927c882b1a6c20a440785e212d21b8c6230dbe0eb49cf88f486df0dbc86b41f183e2101a18ac6dd062a0dc2322c61b0e42193a2e1c6990a911506564854115a504160538104862b0c5431e441585e23c420bdc54d082a170c0bd801d0cf918f65bd93608c53364411843178cea0c5a256cd91095a170a2fec91b078612da198c3311669170e2a685c2826b35a43b881351fce13340e18eaa8a8b25442a245c3892208c22a2c5451911164e9b28c248aeb509c63845398d721f7a25ac49b1829109e054852e878f1adc0b88cbe853b151c61240c7823e0a7409380690d3e031c213809503f90a7614e812700d2047c2ab93af0b0a1edc31d86530ee2336c15e929922a222dc0cf429d824e1a7c08f80690fea1fcc3e5861f0b220ca417e820503ae41c43db881f141236a20fec32900dd075e2ab80ab2551071e2ab80ab2545054e9338edc824f047c2c881270baa178c31c86df0e5e15442aa85570c8e1d445668ac3072a1dca093c6df0072047c34f812709ce075c7b885551402361c0e384b51c06054c336829c83af049c18383530f41049e36f8039023e049c2e5855514021cbc10286810d421fcc3e590b7038e210c10282f30aaa3dc42d189e104520e3433684911dae240a0e3c6df0c4a0eac93041278dbe047c0eb8127040a071c39785510c8e1a0435087f30f960f1c0fe861518f619ec29c85930bf914e61a98bde878f))))) (q (q (q (ReplayFast.packedGroup 6 0x10f4220906320be0e0418d8de0801f41b400790550202394c0818ff904fa41943ea87a7026709f491281571b15003e043805f20ca09f407182af026603043d1400da0c241a4006906920c6023407d8ff901fa415402f906504fa003c82781fb85520a7a007c0fd01f24194007803f052209ba01fce531a3a00fc81c400d801a003e37e877d001d0036832846504fa038c0068484801f09f483284650565003607d8ff901f2394c02f906508ca09f407187a70f4647ec0fd800d05da1fa40078a431fb60f341b3c4bd1b2107ee07e9055019a0abc154906d209e180c0fd8431006a0d6a0fdc0fd20aa0aa482782af20da03e47299065014e112c451905f1a3a07ea198cdbd1b090bb602c87a70f464894006800300e10b6e13e90650567038c24241fd9ca600ec82a906508ca09f4065843d05662034139827903fa347214ec3f720d509f61eb9065117241841ec8dc920bd087e1f4906083fb377482741d79146413a0e3c5311a7105de2698f9082eb3fe4729815782ae3d1a088c7a32181043e0878353021e04441a58bc4821f043c5b48347021e04445be410f853a4e3c0ba8111086a14fc0eb91150c4a00a417681c7043e05dc0878b1683af0cc429f911506ce0dd421a8175096a07f413986b90c4a0b6c0eb827c86eb0444601834718790d9e08881fd06ce1a04989838a86cf044427c433182220b1e54b834715490a760888593068e11ea0bac29d02230b1c0ba869f02221ae40fe853f0dbe28bc1bf8127000e11bc3f987cb0e5e0f6ca0688d0858f10d4163811082eb04440ba8443192d05d619881110d7214fc1b38a2f064e468c4ea8823086a04440fe8273103605d40a183db0d760dfc9c785732466148c3c287c905ce1a34110866106ea151c2448c8486eb26ac4198ca086cf10d408886b927490cc608886b9086a30149d284a8822307f4139853f06622d141b383750222049c1d186a286eb0c9c6d3866f05e90d9e312930e86634c3c31283310d461b7c21a930f00720eb43fb43318a7e0cc408886dd064e369c1ba85bc866315040fe853f0d024c4c49889c883fb07f4624833103fa113c0938366889f113c0258ed2889f07f436f844e84fb09f40f9876a86630cc40fe86dd089d0cc619881fd05ba478a198c1fd066214fc98786b924ba325c624812703e20dfa0fec1fd053b0a741a384a888df1fd464b41fd88de138427181fd018e21820fec46f03fa13e6602845b868e30fa0fec46f09c2138c21a80af03fa1af427c85930d021fd43f987cb0fb61c4c61e842908b632fc1c68913187513e623784e109c610d405786bd068e11ec4628fe927c60814109820d248614e460044e380960e2e61c834717fd07f6271804b199e10d42718c97015e044401181fd05d23fa456f85d919a21a6469a8213041a3ae20fec4e3192e04440118adf0bb217946688f03071607f2274c05b27ea00da271c4350a7e18e431084e30b260a74057842908b1138e27184e900960dfa274c4e30bc60f6a271c0070096031c47444e196020d1c58644b582ee127c7f3429d853a3072254c5d117c111be29f86db089e497435c846f08f73cec5f4446f8a7e497435c83470b25113e21a8ca71df20cc221ad431124a0d1c70743c98d2a4c0a1e2c55300310cce5b085f119b9028e36686cb0146508c48b432f84de1eda195c861018e23f2171c5311f250476338867302390a361eb8fb11daa455c8128f6102ae3a22141c4af078908c60458cd8843f3564a1a420f84de1c02100ce2f226d07c610a8312800b1a449c78004832b18e494640058db60014357417998320d1c5ee413793d22f6205cc0950c464b2405c8435085e337488980df019a037423b85f10c8a194c14686df05c502e631192c90172194c23b91e9086216ac31d81f10c4602e432991e90b56390402b92c908ee10c431d83c90db6025409b8179032a12443a2878f1c1a1a7426c8e12832b05e409b8623259202e432991e908ee10c431d80950c4616ac720805707820f2436d86cd0f3e1e3c3878e0d0a6e1a7426c8eac82f304dc31180b90ca647a42d58e4100ae4b241e486db0d9a02544768179078214243cf93d7019208c20bcc62301720f2410f865323d24b2436d8e41026e16ac02b809511da1d141d884cd0a1a104410741378c4602e432991e90b5639041e486db0d7214cc08c866902f234bc09b858301aa05fa09bc623259202e4329831b032a11dc21886b923d216ac7208533023219a40bc8d2f0cfe386c1e486db012a04dc1d88200841f0ff477d41378c460a8417f85ab1c82015c1e486db043e084470681370226077428492f300ee16dc1078243000e35348528f091eda3ef414186fe848730dc197420fa01640cc1218ffc832b02e43298623259211dc21886b923d216ac7208533023219a40bc8d2f1c360f2436d820f032a0354284941a832b188c32991e90b560f2436d86cd1b1e00a410a8d9c82f302e4329862325920f2436d91e91c36087c04a8195162e05e4194882a832b188c70685aa8277159c03840b98c464b249ff8ddf0d7202e42968923106a10c436886df042a065205cc623027616ac05c813b8c464b24338857f270a22f419940b98c464b2404a8e4100ae02e4326883b1b1e11bc09d8ced11da0c94548413b812a188c96486b91c82015c05c864d107611dc21889230a56) (ReplayFast.packedGroup 6 0x9a41ad827320da026c15d92068007003c01f8eed01f205d401f8eed01f2394c07e9055000641a40078ff920ca09f4065904f001a0a4468e876708ad032e02c808b03f5003600680cb01f500fe7a39065000641a40078ff908ca09f40718043031a06d482f803f014b4ecc04e403f814a41940668439087a4854831400f801a033406480cb1a7e040c7769055007e003a07dc1ff04d1003e00787030192032c0668d3f1dda03fc729803b014a41940718d0d08e2027c82f906308724852007cf470192032c0668d3f1dda03fc729800320d2003413e91fb244a362c0a68f91022a499425e9061111e003a052c511014a04047ed80fb1dda062c7a340fb8a2204047ed80a501f63fe40c38f468203003405281850e9102960808ff9020603fc0528eed000641a40fe9061001f003c83141b5888204669d986d48203000c83481ad20ca07240528eed010e119400680e3019204640e781d106c241540808e531486016408a8143097a4e9c15990608233000c834906504fa192c3a140a5a0ca000c834846501c603e407e80fb1ca641547fc8059035a02941b082ad03a21cec0f187e90abe0d9c7ed40a581f63fe407c80e31f22290c496873f244a0462001c003099900fe139827f04f240e482781f504d1000e83284bd007e417c00180a51ca650843798133a37e1ecc830400380060296830803f20be03e47769065088212f43d98791241a0f6a001c03f20be41948308463014a134c8338e1500063bb2052c03f20be419483080cd0192032c5218d3f1dda11041d1403fa0ca029401f41199ca609f46c584571dda03f44344111a32203160998e52807f12f400686730cd219d413e9065019a032c0628d9f00063bb40888ff901fe378c7299055055a06d483381b703623f6c830823f1b161bcc8df888d111e0ddc83182e3023210e401f41b79ca60164043827d01c61ddc379823f1b1506d606280cd019604447fc8de320aa0ab407f8e53097a09f407184d320c23e440da8387026705347a3411183920444729810106da04cc0c4d19120cd04ce0888e53020241541b082ad0356000c776813302bb05647a34133810e20a416a41118356000c7768087097a09f483280e300b200ec099906702ba044451886f30df2475c3bb8741069232bc3528de71fb60614086cd211f21000e13e906501c603e407e80fb1ca641547fc8361035604cc833811100060432099c1d720c104460ae822714610036832800d014b118c830400d801a3bb40999067014a394c07d8ff902ba419444080a51ca600f47a3410d80b2271c088400d83120314066800d019604347fc8de320aa0294729813320ce09f483282611b16222c37e827304fe09e43be9039209e1f9c6a4906d0c0606dc14fc46120c5062606280cd001a032c0868ff91bc641540528e53010e016413e906501c610e421e844120c6417c1c082e31fb606248368467055e09846c586f303621dda130c0a51ca604cc833823f82b63d1a0c4c439001a419421e90630882417c1c082e31fb63fbc2f680c5019a032c0868ff91bc641540528e5304fa0c6c82782a904f20cd413082db0eb904360528e53007604cc833800d04fa4194518815d0dea1be49068741195e3f6c086905f053e10e421e8374821b0294729813320ce00ec13e8a310dea48348328441053d029683080f91dda03fc7fc813320ce003483280c5047e417c02883e9087210f48318381014a3fbc9a282e30a223f6c0c481a707ee05b4083810d12223e4426c8c1e87ef1cdc3be889287d3419407f8ff901f23bb4099906714c21e94906829e87b703e477680ff1ff20a7e3478f46847f03fc7fc80f91dda41942208a610f4e1e2c43b8f468267418411f8eed02660a7c82f805f20ca118c22080ff1ff2040482a808704fa419407182ad035646ea14fd191026708fc776906520c2118c00680cd0196031472981331ff2378c82a829f036d0e8e066906501c605ec3d391fb24e612f43d9403fa0aa40e401f924922b10a7e06280cd001a032c830823f02663fe46f190551ca63bb413e82db0872003411f8eed20ca10f4831844120be0e041718fdb1fde029406280cd019641840998ff91bc64154231805f24e6367c26884d30cee3e442ff81af242241b2099ceed1ca64194231827d01c6072409981750e7e1e9c14f905f08fe32bc21c843d06ff3f6c1bad35920c50a7e2318441090108fe13e80f901fa03ec729905502ea08fc6e2906a847f03e407d8ff901fa415437d876f10d21f420ebc4bd09a624bc7c841b784fa41940718dc7066100368349061001a3bb414f8ff901fe040c00781fd20c5003e07f8e530076040c82a800f20ca119413e80e3036e11fc40687a51a3a4834182827304f2075a0dbc10320aa03fc729808700be4194232827d01c6033406480c50872110418d91e920be413c1c09215055210c42f681b70eba48243b09225254e47f401f81b31f22015c7ed8113081106de13c82a900be097c6da81e52072247416d823f036606dc7ed81131f210b6e9128330853f021c02f906504fa0a7c007906508ca09f41598e5302024154154904f05b61e9c3d291fb083a48341ba906306fa10f444787e30832131c7ed85111a723e421bad0650636456481c81f306b50c6e21c844106360e0482f42b3801e4194232827d01c604cc3d3847f0872)) (q (ReplayFast.packedGroup 6 0x419c7a38d250896417c76e84a51489043608c8eed20ca020c83384651e8e061469284390896417c1f6814308fe1e9c8f588c30219050e83281191dda061407b8ea320a9046608c813181963fe208ccf470232048e7ed818b0025046608c8083024641a2096c18523590466833906120ca0f848308f47001a419400980eb030a062c7ed911d1f22048c08c9068824714c423a912a8233118c0aa92b281973d1c0c680128107419c7a38e53007a003478e9064802741940758f470086003404190670232417c1f684a50daa032c3818013024504660418f4700864194830846320ce003400188810bd6394a041d06120ca3d1c02184630106417c22083d9009d020e08c800307fe020a08cd065001a394c45c8d8b0dfa1df483080eb0f310306001844b012a0e040378ee080770e0425e8095001a000c043811907ae0ffc8308e530d82419483580f11b16118c00486f30f4e46fc1e683d3002616d409684771f22134c834803b1ff203042dd4119a0ca04640928e52823303ac08c906108c63d1c0218381097a003491480710a26473c37986f50dfa46fc906877d079a004c0968f9109a641a40988fdb0366062c9379213013a1f142518511087209cc9a39375077e3a44494403b9e8e063401d4131897a0e04830811901d600347a3804300e21bf43be84630de646fc1e68013025a3e440e084d320d2017c0438095000604c423b80e101830a9c0604131a0c200347a3804301d601c4379805f010e41b415d80c0825b0034914912d08c624342938fdb20d2349c17141258006020a08cd06107c2062445c4117836205b208ac0f3082d0446452939110cd040625e84c71b223e4207dcf47001a07140df81c31f223fe47ed81871259038ea1091b10301031672994210dea46640924041808228c205ec43908960a7c23f403b81ca00346c5803b0df241a43a087bc814b06bc00691d701861ddc3a683511b9501d60d4892d098601d439d407987f2418203ad1bf23ae0f340098130807703d4006803b1b161bd437c920d0e8202746e98caf08720dfa023c7d5035a03d400687a70f520bb491287411b1601d49ca81d31dda0b2c81c927520a900268358e53001a000c6cf91fb244a362c03880751dda0024434886f0ebe1fb42da82c1017900563d98047088215d2007c3d920c10036832800d02de003c7fc800300f2076c0de801480f34184231805f001a003c7fc8003030a064c0cc8f471fb6042c03c8e53117203c40a6815b007a3e4483381bd03c2038c052905f06f2031483480fb079a12f40a38317062a12e428440fb81121e448fd91c523fe3b3c0b682a720da147469f847720c503160de80c481c7003c7fc81bd036641a4062d2b109a6045c3148564814b0d7472980f10112367c0528cf920aa0ab44348ec6814b015400187ed08a240e4770829b052a415468e9189209d01e60b7800c802b03147c8400d801a3e4400a9067029e3d1a00ac00d1f220054088905e801b01e400680e3022a22e40078ff91e8e3bb46c88fdb031606f40a1802b01f6010c0a3800320d6001c0529063020216d42e6823481c7003c7fc81bd02860074071411587ae003c7fc800d1e8e3bb46c88fdb031601e40de8143005603ec0218147000641ac00380a520c604042da85cd0c7a3342052c43d009d0036776800f1ff206f40528f470086344c7ed818b00f2050401580fb003a12f4075800320c2017c00690631a6e0f5c03e88b8801b003c7fc81bd1e8e010c6898fdb0316050408380310362226c82782bd00190296776801520be01e405281851e8e010c20a84bd001e3fe40de831d05de41ac011800320c20f8c69b906311ce2474028886f1ca634c42da8101858211dc2dd40a5801e3fe40de8003010331240ec40798006005482f85eb1ca601e41fd906a80f302040c28eed0006005482f85eb1ca600ec82a80a52072347403c92491811029600a905f00ae02945249062814b02040c28eed0006005482f85eb1ca600ec21e8461009d02068358003002a417c2f58e5320aa3bb4075800f1ff226e404083fb0662274437d86fd0ede1df42b4906908ca120404c81dd06ba0b5a040c3d720aa3bb4043800f1ff2000c72989b9007615a435881db034a0ab4096404f81d6029200ac003002a0f5c1f880811ca500567768441071a00540278101001e3fe407d844101d6045413981ee822b003c7fc80fb088203ac08a8185023104560078ff901f6394c22080eb09021e9c3be92251b0a003c7fc92ff06d6394c02c80872472069438a8de106ca21ba080c091012602547ed904f08aa0cd445d404f802a394c82a8eed05b61104381879d0f4e0c148ac890504e609e481c906d209e07cc45182c504d6418c2f68bba802b3bb4220804701c6006c00e804f207241ac2cb810120aa08ec8ac820b0e0600542cd410182024182081c185031613547ed41018882011c0078ff906f20e6c1cc85b50f0e3abc8df90690f66131c25e80ffa4ca3e4207dc46708ca41b47579068801f003c7c8814b1e8d038e001911881971104384400fa0d6003c0ab8e5301c6032c83240e382ba419a065cd91097a464449b906120be41a41ee8d1b0f65003e0ab8e5300063d1c0ac800f20cd026e001800f99c2464482f8fdb1e8e061c958800f07ae419435880f5036a00fe0b78eec801f000c040400d810e) (q (ReplayFast.packedGroup 6 0x4192008c01101963bb201dc05900a5004602390670022087c01d4053a3a228c2008c01120be0aec830805f20ca06ac0079063011a003400180f51f9246a43be8049830a02f469d40118022010602f90608023003c831808d008e419c0d582bb0082394c7a38011003e3bb4073843f28524a9a008c04720ce004407380f31dda415483580490f0e46fc03c4049801e418c1bd8f47094a012403283970b2e10e442290388023003c831808d03560aec0208e5306f63d1c2528049001a47fc953846d0e361e2c904873b072e10e421f8eed009a34946b1818504e6045443390550022379449a904e808301641f980ed23a20102023c04720c2014c059905e80a7011c8309191158a394a023c00d1e8e41a40238e53007a03b403886fd0efa1bcc06191d7244a014c007906320c211a402f808d20ca032c7768055016e3e4408481a9025e1ddc04d81c31fb60d4431940b7a0d2014c0658eed00aa4194830800d1e8e011c729803d01da01c437986fd0efa48940e281ab0137023c007906308d2017c04680030eee0a9c15680e120aa11e48368231209e0304240404780a6011c0924053801e418c04d905f00a61e9483280f51111014e007906320ca1074029409ba0c2003c83180b71e8d011e830800f20c63d1c1eb809b008e02de25e84d3111e02ec7c8409b87ae003c831906106fa11a402f8f47001a000c1ff90651ca641ac07a803d00e200243798731237e475c1e785b50356357c8278eab038607147ed8f910216061c31980d7068a04ba029cd051f2d011e82f800f20c6419421d80f520c241ac0238fdb038605ec3d387a523f610741318f970b6a14449cc4047a0ca03d47a3800d008e061c08580490241011e0079063087605ea01fcc6f0ac9003e0078eed007e04c201dce53003f0f5c8f7400fa0c200fc7fc90651e8e00ec82f800d008e3f6c044810b034e061c029800f00060a9c15d8de1055a41b482a8603051e007c135400f807e011c007844d0339014e231805f01ea012428c40478136011c832803b20be0f64231803f1ff203d40298095001a000c0e180e1054e133c25e84d31f2206a41c3409b801e419401d905f07b2118c01f8ff901ea10e47a3800d20d2026c0d681cf08fe061c3d38fdb23f604043d94047801e419401d905f07b2118c01f8ff901ea10e47a3800d08ea1084834809b035a073c23f8185030e1e8c7ed815525863e42007c03f1ff200ec82f800d20ca03d40078475008d003e832803f1ff200ec82f80531e8e02dc00784bd09a641847c8846307b22fbc05dd12f243d003e830800f1ca6358c1398d25030a0134832846300be02dc01f8ff901ea3d1c2678fdb033a022408581a70aa21cf444d904f0c063794836905505760afa007d065001e02dc01f8ff91e8e133c3e38fda816f00fc7fc906501ea00ec82f800d008f41a40d6809b039e06146928e5307e2011a04dd0610e76003c006803b20be1cfc91294211ca647ec834803f1ff2014c3d9810102aa020e04d8f90801f00ec007905e807f4194830800d0076417c01f8e5328421bf43be922501e2016405d80b71dda02fc7c89265010606f400e8fdb011203140d9906908ea49ca062c4630076417c04a800323fe0a9c070847720da08c4157904f02f64154060c4391bc902fe23180bb017e003401d905f007e394ca1086f323ae489407880590006149c83484cf04ea3f6c1538089035e47fa05fcf47020e042407f40bb8076417c00680bb0de6508401f8e52817712f401d813320bd00fe01f80b79e8e02dc0818012816f02dc04b8e5301ca394c25e803b20be014c7a3800d20c246d409d86f3237e475c5f780bf0d621b840bb40b79e8e048c01d905f1e8e00340418f9102121ba483490610d62149c263872b255a2fbc059c3dd20d500ee0298f47001a0304776803b20c2419400980eb031a062c7fc8fdb0e4a394c45c813b0de6020c7c881550dd241a2041c11324c9014e08c8eed01060134029906920ce3d1c0019061097e02dc05984390896419482f87b3284e21da05bc05320d2419c8308f47021a3f6c08581191dda00340c281110182417a041c053010641a2029c05302323bb405b80af1e8e04347ed80030176061c2b48ff8817704647768053016e02bc225905f0006051c7fc83e710c609d205bcf4720ce046477680530896417c252804920ca0fb421c810d1fb6042c0068003016e02c40c288670e3e1e241ce85911a220bf205bcf4720ce003402680c480a711d47a3810d1fb6042c08c8eed20ce0034001812d20be014c05b80b51ac606140108e5310ce1c642178717017614444c340539e8e04b482f804908ea04347ed810b011204647769067000609cc08b8021009a014c21793851ca640e428885ed00b20fcc4778ff904ea0a9c132904f03d2097c3ae86e706f2418208bc12d20be11d47a3810d1fb6042c08c8eed20ce003400180b3030a219c38b80c3028e3fe40cc81430e7a144408b41479e8e419c0868fdb0216069c3f29064828717b40c28fdb0006067413a826519aa413a096c11901823bb2086c10d20d214c40e1812d20ca419c08c8eed021a41a423a8531242e417c7a384a50092050c7c88e7f032626dc7fc4143821a071c834410da0ca04647769067001a04340a181931ff206b407a81cf0e861df414e87d48287043408c8eed0106) (ReplayFast.packedGroup 6 0xba410c8211178a2c0470082cd1b6e019c12a409b800a188c9c78ceb013502060408c0517ae260427880a117e102065eb84fb130101365f88cbf081a4b72002cbd717fe2a5c2f2898100da02dc9c78b69000a00241c984f70db602045f086150d1202743aa8c03014a186c6008221009a4c841294005800a026a05bcbd7152e260401c8bc517fe179460284fb0d4e1fcc05b80bb071a0e440a98be0817700e45e28c0517ae2a5c2f2898109f61a9c3f987cb0d0201b44628ddb1c42300c58086b701762f8404082e9025201fc05e82e523ca2fd42b28bf10a1a157474a40bd8ae217e4851859e81771854974891f18020ee450b40b7930213ec3d8868117fe002408783930af6476c2768169093a2f846018bf1032e2c02059c3230d2a0ba46e485bd133a2eaa04dc9810db630040598bff19f62a5c2ec809b0a06237204dcbf118022da45eb83cb013502ce36d8c0116d2188c2168cfb17ae2fc41e58a9728222de2040c0c7180a189404086db152e2da444c83271802504400b4005965a0012058c03911b902763e98b69013a30043468221250a181a04ec5ed07d6027460240a58db6186c31d887d10d61942050c4ff2601027644c88dc813704ac14640999802260454b8bf10c462f5c2508872811b1b6c34986af0646458c5eb8a97130201b43ac8b69010630048f384d68107188c675408190aa2f1203cc06d130101d6812901d07be390a038c3290b95017e1d5855309fa280410488591d8a1eba02cc05900a626f402f80070baa031c0e683b9137d017e02c86b700e2154c4fc805e80e3139c27e89b3249a1fcc3e5805900a626f44d3861500ca264c48f89470772280413b89be80cb3124093405980b226f496589bf01aa1994339857109fa26cc34284e70c721a843f890f50ff21e4c4e0863108564c5c03285c1098a25d418092cc80cb10ac98b821d1cca12b418f405989fa26cc34284e70c721a843f987cb138242dc1028059137e0e3c18485530c4a14ec31788ad0dbe017e4c98347130101664e0863909fa26cc34284e70d421fcc3e590b7040a47642cc87db16b210349418a01061101561d886f080a70ec466e404d89821e3481a40498c262f62023c0d101a61922020c54b0c321baa01ecc53163e28d460c8099059a345c33e403b8c721b4a00fc38d0de1005e11080008027122c29240119bde16fc255879680130034004400f8f0a0002006cc4917aa3092004c2391739000e06781c3023a00da000c27d000600247fc818500263bb48328001001a03c400b400d801e418c0089061111e4ab437e800300123fe40c280131dda00047a3800d18c2005e2418e528007000400180091ff206f4405400380123fe40018001037a0202008c4bd00123fe4000880124c9000683080091ff2000c7c880110002131c8348569030a05bc0098eec800300440008f471f220424007906320c20df4234805f00123fe40468017111e007c391841d241a22bc20d85110bda00ec834851d1fb600f40c281931dda010c04e80e901421b9482a827303ca09649aa904e807b00247fc81bb07ae17a40be403ba0c2003c8318f910002007c391841d115e144490691c5002200247fc8003037e00f4755904f008200ec0238e7f1fb5011e0048ff91e8e003419a8dc11dda01341f3930c808300247fc81bf00063aac8278f47021206140208ccb1fb501060c280091ff23d1c04881931d5e3bb482a804301d2027201ed061001e418c1be84691f22000400b83d5003e1c8c20e841b0c6241b201dc0091ff206fc00181de803f3e447a3800d2849005e7a3800d0f2a44b4a1240119ca6000445c8f47007a003c831906108d2003483280f11b8e01c2000cf9120ca10e47a38109001e418c830837d00be00247fc808d001a000c21e843b1dda417c02a8d091dc2205c0c28fdb035e004407880f71ca64154392828f052e419c8279039098600040f48016802306bc7a3810920c200247fc800f20c6004439191eb238a10cc0b682a70a3a41a40df8d3f08f241b415782b520aa0a3c8274011835e3d1c007906320c211a402f80091ff2023400686e10986419c3928e53117200f403880a50de500260068003002206b483280cb01ea3bb401d905f003e10e469d8185039e002439f401f8082002600480cb1dda418400f91ef1171007e007906306fa48948fd906501ea3d1c006888d003e31847294041a0ca03d400790630f4e447a01dc00901963bb4832800f20c600340718896801341841eb80cb1dda004483280f5035a003c831800d00060df4020905f0012419c25f888d0f2a47ec3a0803a8083003c831837d0022419407a846b001a10ec071847f1ca61e9c00f91fb111900261eb80cb1dda004483280f5035a003400183ff00121cfc01dc7a70092073a00fc011097e0404263808320cd00460079063002211a48304011808e419c008821f1ca6032c00f8eec8023004483681ab008e419c834800f20c602347a380030082394c01e80ed146200ec37c8de10e8203ec75540419e8e41a4008906d0006016402080531bc23aac0e18fdb030e07147c8804720ce003403a906080b303d48324053a0d2004483684790356003c831808d1e8e000c929876f01963bb4047804d00a606140c380b11fb609cc0e180e1058241541b082d280a706ac0079063011a1ddc39d800d246e)))) (q (q (ReplayFast.packedGroup 6 0xcaa051c243023e1de2050c0031152000c2e2872d06521a4c6a5407f806a18842c682670089000e247869b05d2000c27e807f0cd6101203fc5f301420ba4053800310261a6c24781f709fa236c75d813d1a3e451c02b83a122521eb409f856a80eb1b7c6774003800617cc05380a305d2028434d848f00ea00c446d4075812a00e4247869b01420ba405385f30006028c01888db03ba479443f81f70b1e15c41028759150235dc44e84e70d1601fc03a902b18ca3144976841280631a2c3ac86d2800717cc10982e90d3600c400180cc806302a4018862d0aa60ba41da8ee28063123c17480a91b72029c1e18031097101fe121877914260652018c0a101520ba42aa853f0d9a1b3c2478db9014e0f0c00191e50ae217cc102803900fe077401880e11dc6024401180e305d621241a3884681c73194628883f0605038634d80cd827a0c7a018c8450cb1000e24780a905d2000c36686cf12da193a001c0a90d3617cc24781f7007200c4174896d23ca36e42f9848f264a08bc17482f7061a495c00182df109d00c634d85f3091e07dc053932505d236e406680dd2252078495d865b1b5600c2054c5f30142123c36480e1015212e2070c48f0d924f5425c40a98d7219ac34d80cd082216f41e3830d13ad029e1748d7e8147458427f869b076d01163048e5f0c19006e00d86210d6e33f4054852f264e028c022826c80fb47bc152807c8143188435b869b091e0ba40949091059e16342c580a1014e04f42038e1b063e1adc86388b10c15028695d86b7091e42442bf858d05d204a434d89111ee20ba435b848f212204a4310869b01424b1c95d84fd122201fc04981ed1536248c25883ef11e1028635b848f2122162c17481290d36029c20380a10a52065c32d40a79222147c64f4031880e070c2b091ad080d00ae203849b027a1a6c27281c301c6181427e85ef005647c48d6402b803a00ac07184070d36126c92882f107c900ae019813d0056101c34d849b09ca070c05380e1189218140ee80e309fa17bc28080e524a20bc4018862d1cfe217c298845927c60a5c07387270c8621fa053c60501c613f42f7869b027a101c24d84e501d218b40538e1b040103a6071840724a2126c34d801d11961814280816481cf187c0e19251020a0384132831f054222c4225860a81cb0ffc6be40e3a7fe00cc00e802b0062169433640478046143c484804681af2fcc1a38c2c818b035c27386390d3e0a4c06286d7272e287c0f8876d0ea6184c56840c58dae183c14984e70c724d6c07187f50fe61f2c06240e38c1e035c31c8bd90eda0cf42fa40d781c6035c2738d87021d038e08784e71b0e4d6c08784e701c613cc65a8543092e07e2071c10f1376150c24b89a681af139c46084ef18be151412e810e80230ae400840959ee20ef2031c33f0c2e1d9441e913e808f42e425e82ff0122024c04780951fe6424c78480d71f7a0c3483e93fb03d606c47b6810b0316060c0b585ed00c61cc491780470b66195a06bcf6d05fe02447f9808f1e12024c0c593fb1231034e0488093011e43f407740cb817235aa01fc429007e35a2062ca010b9612ec1798224818713d489c4075828a01d200ac3d90029030624f8138817f0e0c14140458c42011205ec5891e2d02ee1a0810e816f161c10b40b18d6e0a62052c6990b51028673f8e84813b1ae4485409b84321afa04cc0571349023600387f481072cc45d94081868e001200fc01f00d901e6029802880db0ac431382c2809b186c2bf820f074a0cca025cfa51cd605347a840139eda429483e8e971e1240cc0c68634800b004c5e2804d180a00140328bfe800b004c5e28c49009a30141898211000a01b4600897717e24b145f08b690432012c5808679118a26042fa90f302561fc492a87b51a662fd40208a170b8e0b4440d85091c7a1bc47de404186860102036c04d180a2a5c5b48313040a012c0098bc51ce6177411087f9049e1e4c164825118061b7c93580678172434a026c013178a2a5c44c832718020c945b48785002d004e42a8a9706ba00149c78c05000e1fd43f987fd0eca1e0c0098bff062607c41028b0104920b3494a804d17b20a2c087818f0b8e285a026c0050c26186460182e117c1004e8b282e924f20ba417d8a97271e301400387f50fe61f2c85b8c030c3626043fe87830f721ec434088c50026285c6f592951602084c106804d180215cc2cf8747071a2f848a18bf5255e0f14004404d918a1a642dc85850d2e2fd4a17804c8027001c85b8c030d6e0ba454b8067002601b42b885730cee1a64600406d8b3e1d1c1c68e0b17c1019e580832f24663002009c6710cce0ba44628697042608345fa8e0104e20024087830717e206e40098be0800b2a5c0368c0500ce25f45eb80791802176c34186a10ffa1e0c0028039062608545e28b01005226046f5929480f3019c0368c0512fa043c0048005118a385c1c68d61122a1fcc5f887b1093a00e435c860111b901b603380050db601b46009379010602341e4406d97ae01e42d98081152e2604002862317ae01b404c84a1011a393a040c20527fe001203cc5df152d019e04d8c0517ae2a5c2f3808100ce300434186a10ff21d5c002803903e20c4c5e28b01040a0b3403c825480cf02c404d8c0517ae2a5c2f38081000a231418982050d4e1fe43ab803903e2) (q (ReplayFast.packedGroup 6 0x17cc003803925fa20dc3ac899f03ba1c2c6258e431dce04dc0a88f4302b63f4c81991a70122044c287816706d1011e60c8a3518a62c7c2d7867a806700e40ee8759133e145c287890910a500b69c785f30eb200b49c78007002600e40bc4031800e31aa017cc6500362c6a016c013133e1b4c5588039005e00b42c1915f121100be286850f0d36123c001808503364ee2016ce9721721f8406c8853061a30a490d8e6100e1004e00982e905f61d641f74013805a004c34c802f22ca0c34915402f85d20bdc009802f0d3200b4174830d26f619ac0198057008e00c44794057802600b4186937b0cd619c434c82e900c500be34c8dc905d20c8c05986b30b7a12bc61a86768027372401682e900724e3c0178029012a0bdc10885a500724e3c01481dd280637241748311061a015c12180070da62f3468f80cf21fa316402e808f0025015e18882110b4a015c01c938f005207746e482e90dc62f3468f84db019e1a1c62c805d206502560ee82e905f20c4c18682431122111a017d38f1b9200b4174868b0da645941888385005e4c6417d402f805a45941888dc9271e1a2c36982e9005e000c2478063a7720bea023c03927c500b601685f2806737241fe402da2ca0c8c016869b005f372428683fc805b37248b2802f064600b401985a505d20c7c6f980d101be4f5404a40338422169402b82e907520c7c6f980d101be38043c7403180061432016c02f22ca0c8c01880571b9200b446580bf07f900b6174803111e6015c1c283c30aa600b4001820d0a1a3b62017c05705d200bc019824701322eaa019c02f22ca015c19182e9005a011c001820d00fe00cc1c0850d0bf9011e02b80bd043500ce8b2802f005a0ba41068033256e009c68f403385d201fc19180030a1a246a016c057005a39e410d85530c5a0ed2017d16506460ba401c85a50422169c10a85c9005e132c5c08e91004e0eec3cd877f014a1a1c41780d2805f169410a805722ca0c8c01c8033005e008c1e08063008e143406940338b4a172410882e90066347c04cc099004d00ce019809d004e11dc925409d8b4a45941918dc9012b2394282408b8006143a044c4990afa086a043c05f1b0501fe0948e0080fb08341168267040501ce1938899001d01c60388241049a41f2038c2452149018e5a48908802f00141a3801680870e3404a401791ae312443c801700861fd473986390c8e2482021c8d70086001400b8c49024e0d4c455405f8afe014c5a4855880871fcc624801703e21dd43b28005002e0c4c102804306a62212021c089010e022c19d833705120a1417386190592227c36f926a802f005c04088d6802f24ac1938899064a1e1443c8921002e229a00ac59100861a7c09383eb00e2017c08f80c7002a3dc4031822300e618541c68913000a01f461d8345175d01f602f83b9023d01c603986150036047c02f804316360e4448983b916a1018e24a8491092601fc213803680bf017c03180c70012010c9d4810f0c2a3c0c2f080c280bf010c093869f27be043c0638c1d128200246228c12808701c402f8043018e049c03e8c1c80bf049c02f8043185501c6038811e8087047c0218071824e1a7c038404380be031c02185e3013a0aac55d924d0fe61ec406385e3021e19e404f83390ec616544168ab8813f031c2f18a8e813b178c04e807d80fa002204ecac70c2a043c1ca8a93067219741a2847c80fb1a1411584eb0ff5010e08780430ab6018a02fc3eb0b72027403e8073021e18549d7805e813b3c4c08f407d823e3c4c00480730c2a049c1ca891307d616e461d4073824e031c60e8063818e1c1a02fcbd900870ce4002401b80ca010c30b82730d3e006c0318007011a1fcc3e580730aaa1644174822927c6027410287691a9e168c055838d0976017c640407380c602343f987cb000e010c00d85550c2e09cc2c8869f05d208a49f1809d11ed018e00d804304e61a7c19487be8037047c04687f30f96185c340800704e601dc7588043003601cc4e7942d00c63882039c01b13b6047c04687f30f96001c02183471c4250bc031c38d1139010e021805186760012021c69f00ca09cc02883eb008618ec3db832f24423a749e84051800e043c30b8bd88087049c0218681021e185c2c8894c8087185c19f8c3b15ca490a00dc185023e006c1038205168a0b1a00dc185023e09cc2c880431892006a021c11f000e0d0c30b824b021e2d1418487f50fe61ff43e58783216e16742b8804300a250b41728c3c8087043c003894505ca2b7200dc3430c2e047c003824b248625643fa810f0c2e1fcc3fe87cb0f0616742b8804300a250b400d8c3a80a3018c94a4043821e251456d801ba64e18aa00ac4bd0006028400d832903ba028c79a80731db6403c00a901106fa010c139901301d610f404f870323f622344c68fec802b000c00d80a303ba0ca4039900f1db6028425e84a300a24adc00a40518006028400d80a303ba0ca4039900f1db612f42518051002b403400a901280a323e447380511fda3c0a039c0030652006c05080031a4a077403980a306323c0a039c1dd1a4a4adc69d80c902822dc4039401b814200e400d80030aaa45840348860803715548b08003065202843108f0b00f2029c00d80211e0612cc03e841101f20a0200dc48f1bf6028400d83c2814f15548b080790006) (ReplayFast.packedGroup 6 0xaa010c021006a0e2401e82710a11009e1cf8e0a801b031c1748007011a1fcc3e5800d002f49e485b400d8036015c11b869f018e001c04687f121ea002c01f8027002e02b401b800d009a00a201bc69f0016006c02b80c7000e02343f890f5007e009c0208017015a00dc0b787fd0f06013c02d8a1b1bb201841af86cd24d60b241b18c3c80c308dc892840325761422027c057018e002c01f869f0036001c04687f30fe243d40138017046e01040568037021e025c17487390c5a153c24f844308a6286c6ec84210182013c7a5815f03224a02027ce1b080e15b200bc00b0036015c11b869f018e001c04687f121ea00fc01380410c5a16445ed8213006e0134087804f0d9a153c02d8a1b089218b40ee804117b6081422a880325ae037497588b3235a005a02dc6c30035013e316845c809b006c109820500ae02343f987b10f96001c1c6800d0b3e168c062865f0d7a1b0c2538bed068e309a013c06f06420ba409480af00b637f43e6913d009e1ae4026802725aa49f2027c0611bfa02bc3168bdb250e155c3e6818507ae0bfc21c89231516018c027846708ca1b62031cf051d2641e49b8823d2339013e0319371009d018e7048eef056e03c403140618f9a02bc2ab818507ae10e437b89231dd64134825937100c1016e05785570346068461491c3239500fe00d808d0fe61f2c003862d116a081485b8926806718b44e18291276e103c22a86c90caa4bac0b88436801700fc0058057003608dc34f85090066015c00d8e0b018e00a65a28028806700cc3db82910e0900ce02d862d00e20a44207845500661952038c8b30805016e1968402807f002c475801b018e0ba434d85b9007e108c020805b05b23554119813f063d016e02082e905f6084c05885ff0ca500fe00d80c70016382c174862d08a61154015927505f500ae366926a8017015c00d8237018e0e340058c49032e004c02d8307068e24fa006c02b0615002e02b839f075e006c11b80c7052600342a7842900e24454274800b007d016e04687f30f62142c004400d818e0e3404687f30f62004c2858057046e003201fc54f0d6e250c02d8fe7026a00fc690866501be0d6418f407184ce1daa00dc06500361382036c23700ad01ae30a851a80bf019c889405d85ba48c2026c6c90d8e1adc5ed8ce9033d012625d8a8322ba0fd44c585a1081501061068b5a807b0f44201805c8073171c02b4029800a00f422d8029068e264a014c8dd046e02343f987b1001a00a48b88347144500a61a38c2a8027011c0028013068e30ba009ccc700ca004a011c6df0099004e01c8013004600a45b0802900460104a1585810afe187410780448053008c0028cc70c721fd43f980410cf2004c01486df0ffe01245a68cc5191e0cec42e40498082331c36f831304de188c5a3825b009236ec6a9404183e2331a011cbf718920212009c013008e331a00fc62300be23d2009c06d003e1894011801300820c4c02fcb49258a0eb42bf8287081e4e7a020c06d0082017c00d8aff068e2c2a02fcbf7068e30c2020cc490047047c011808517ed008e00f88a900ae0dc4020401f8a8a017c184820500da19e40398449130a2f6408f861b0c8e008c56a89d914de2af42bf801e8047008c35b811f0bba179c664805d00d6010202fc05700da01c444a808700be0106020806880bf0c2467686df100e00ec02f8c568077360c397803a810f31240368071112a010462b408586a62ea2036c1f100da047c660406d81021b0c6174041862608142bf861d03e219e4720809b00a62d241c685f106e6095c02089d914de01b455e40418cf201042ee8b4b14aa30cc33d8c8c8083151433c80730fea2f6492a8b33122a021408d8087008227bc30c8a3680832d1c33c80410696306a043ca0515e20ac45cb408594962cfc1588c8280e715bc043833d152a2f0c0428bfd271e01cc44c881116cd0216043833d010a2fdc2b7808b1785021e2b780851442294c0438a570117312408f408793b24e3c0398899140a088452a40858ade02140f88215010e0cf451088a114ad021e5e188a117f90216042863713dd021619d8343142901ae36f8086809317b431c833b0091005e04286c300260f5c00b8005068e28a455488df1332310440e861506ae0d540358d55011e111200bc0850d86004c1eb860f0c22022c4638a19153a260c5e38d55103a1114035845f069e0d3400b408b8c22183c04286c30115023e22f801681170b2400983d7068e23646218a25154e26540038d55103a1114127806b08be0adc1ab8016810b1b0c042860f28862322042c8cd068e2382038c53d0ef6185c592406383ce08f467a8d0680c3119c02740578072015a02ec0131e05012e425814d15c6012a02bc01311b9011e01e8327132100f69c788dc80670b149758b148063211407e8ee10b6100be2be802f01aa004a017c57d0d32001c34f831300260ba40f882110b5a4594190850902fe3db40698df100c202dc2b2803721d22f34732827b1f7a01ec1d9402d85d201f403f4017802e46ea009c0130be600bc016938f0eb2267c01c81dd0e1600cc0188e432066056c7a1403381161432017c02d271e17cc009803d008e001c019802e808f004c9c78c6a807b00b49c785f3040a004c4cf8ab100724bf402b8c19146a00f40e592ff008d015e009802d271e))) (q (ReplayFast.packedGroup 5 0x35a009c01700261b0c00981f100060e2a009c01b002e001c00f802106de004a010c01b0612019c004401f802e0c848b280168037015c00b808d0ffa1e0c00580030036007c5a78c490ef24a5461c401b802e000c0f886c30715005e00d831303e2002402b801f00cd00561a9800480230044323800880230ba400840138006075401040118022170c00440118012188400a85850d321adc33b8487011a004400b810f0026161434c86b70cee127c441807d025214e2009c7f121ea1fcc3dc800300262194290840d1cd234b200bc8830b0a1a6435b802d0ced00562dc80088023002431d8057258a032a004c011003207c400c8009007200640048057046e00542a28016802b0ec444e4009804a002400c81f100ae00542128b48804b00440878009003226c400bc681000a315c31c8daf08e5004662480098032188c034801903e2002429f8011002e11240f88248802f13741a384de802307c402b8557003d002600c81f100ae004400f801100320c4c108800903e2015c00b807703e201a462b8448802f02ec00b401180320c4c0f880270022358c03d81a2802300946b3802700d20ba400c8313042200240f886390da6004490c865300620682012cd67004e00640f883130012015c05a809b00760584012817303c1009e00c831300ae0eb48b38807253e015a010d32b17b1006600c801b80063b4a00cc00318920e2a00ac01f00ad0036034857f00ae2d2402f400b80ae000c0068aa515b221ec18981f104320844538833f002a2b74309800b0a7e005e08783b1003100560018ad90afe014c5a4810f157e18640054011811200ba006c6df00ae000c56c8313136233b41b88a71100e2afc01d86190a7e0144005c6811d6245e402a82a28013086418940038036002c00480030ce219d4249849100220c240068621041a005c022400d80ca0054003808d0fe61f2c00580110612081485b92550012000c2488013001a19e450d8b648023008410280108043003400a808d0012006c3f987cb000e185402185a280233cc4001c01522ca006c004800d0c2a001c04687f30f96015c010805b00160c2410285a3071a07742ce85770af215c46d483d705d21fc43da90f500060bfc4f0889d096e1234364801309ce19dc34c830f083e32e43c08fff2696004426440218aaa27845004017812601fa006c0810012002c00d800d183a017403a400d823e002c00d80810d863072004c01500b617cc1028009000e02343f987cb00d6002c0408c1c8017031c04687f30f96001c00d862d0d3e015c1748237001600fc006839f002e17cc0138c49006622cc0ee8dd90dc6008422a845324ea) (q (ReplayFast.packedGroup 3 0x141a98006801300141a380088007000c0414009800630fa003cbb30007000c0f880188007005c00680070026004400486b70016000c00a8b6b176a0cec2ee834716fe24c406d853f0bf62e6a00bc00d000e000c3e1400d8026002434f8023001a001e00980090d3e001c2bf8b61041e02e453e4007800a000c0098009000e155c4988400800f000c6248163000e02343f98679021e0dbc3b14007800e004c00e855500ae280411b8149074d001e0098555001224c4036800900261a7c03c861b0aaa001c35b800b0006015c5008f131ee20124762876904de08241d3871126ee227402c896912460ffc298804b1d32) (ReplayFast.packedGroup 1 0x238005001231240038bb700121b7c4e980030001001e17a87330006003a002c0090642)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37852 : (runProg 6 (evenMask 217) (s37852,get4 s37852 0) p37852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h93 h94 h99 h104 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7421 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z4956,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z5567 u48 48) u93 93) u112 112),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2758,(R Z6724 u99 99),Z2758,Z2758⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4176 u84 84),Z7639,(R (R Z192 u76 76) u84 84)⟩,⟨Z1089,(R Z5092 u84 84),Z1089,Z1089⟩,⟨(R Z2053 u56 56),Z5713,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6863 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4532,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 Z1352 31),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2276,Z6016,Z2276,Z2276⟩,⟨Z3373,(R Z7016 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),Z5438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z6344 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z7192 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3984 u76 76),(R (R Z7469 u99 99) u104 104),(R u65 Z23 65)⟩,⟨Z926,Z4983,Z926,Z926⟩,⟨Z1899,Z5604,Z1899,Z1899⟩,⟨(R u126 Z2807 126),(R Z6754 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z272,Z4334,(R (R Z7725 u104 104) u116 116),Z272⟩,⟨(R Z1126 u94 94),(R Z5115 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2131,(R (R Z5754 u48 48) u112 112),Z2131,Z2131⟩,⟨(R Z3092 u64 64),(R Z6887 u74 74),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4655 u48 48) u112 112),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1421 90),Z5258,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2316 u61 61),Z6100,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3422,(R Z7056 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4849 u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1740,Z5473,Z1740,Z1740⟩,⟨Z2585,(R Z6424 u99 99),Z2585,Z2585⟩,⟨Z3677,(R Z7243 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u84 84),(R Z7510 u116 116),(R u1 Z39 1)⟩,⟨Z976,Z5010,Z976,Z976⟩,⟨Z1937,Z5639,Z1937,Z1937⟩,⟨(R u120 Z2857 120),Z6790,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4393 u48 48) u93 93) u112 112),(R (R Z7801 u99 99) u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5142 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R (R Z5817 u48 48) u112 112),Z2196,Z2196⟩,⟨(R u62 Z3193 62),Z6913,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4740 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1516 62),(R (R Z5278 u48 48) u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2354 62),Z6188,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,(R Z7079 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4885 u48 48) u76 76) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,(R Z5512 u93 93),Z1760,Z1760⟩,⟨Z2634,Z6512,Z2634,Z2634⟩,⟨Z3752,(R Z7292 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4130 u84 84),(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z5058 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5683,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6819 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4456,(R Z7838 u116 116),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z5178 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2239 u99 99),(R Z5934 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3317,Z6940,Z3317,Z3317⟩⟩,⟨⟨Z603,(R Z4772 u76 76),Z603,Z603⟩,⟨(R u31 Z1614 31),(R Z5419 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2438,(R Z6268 u99 99),Z2438,Z2438⟩,⟨Z3524,(R (R (R Z7156 u74 74) u99 99) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4917 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1823,(R (R (R Z5535 u48 48) u93 93) u112 112),Z1823,Z1823⟩,⟨Z2680,(R Z6656 u104 104),Z2680,Z2680⟩,⟨Z3818,Z7329,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R Z7439 u104 104),(R u1 Z7 1)⟩,⟨(R Z885 u26 26),Z4960,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5577 u93 93),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2767,(R Z6729 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4200 u93 93),(R Z7667 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,(R Z5097 u84 84),Z1101,Z1101⟩,⟨(R u57 Z2086 57),(R (R Z5725 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6867 u99 99) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4568,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6032 u74 74),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3380,(R Z7032 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z654,(R Z4826 u76 76),Z654,Z654⟩,⟨(R u65 Z1704 65),Z5444,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6360,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7198,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3997 u76 76),Z7475,(R u65 Z27 65)⟩,⟨Z942,Z4987,Z942,Z942⟩,⟨Z1905,Z5615,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z6761,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R (R Z4344 u48 48) u112 112),(R (R Z7750 u28 28) u99 99),Z290⟩,⟨(R u7 Z1132 7),(R Z5123 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,(R (R Z5768 u48 48) u112 112),Z2159,Z2159⟩,⟨Z3107,(R (R Z6891 u28 28) u74 74),Z3107,Z3107⟩⟩,⟨⟨Z500,(R (R Z4666 u48 48) u112 112),Z500,Z500⟩,⟨(R (R Z1445 u76 76) u84 84),Z5262,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2325,(R Z6120 u74 74),Z2325,Z2325⟩,⟨Z3428,(R (R Z7063 u74 74) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R Z4853 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5482,Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6444 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3692,(R Z7254 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R (R Z7529 u28 28) u116 116),(R u1 Z44 1)⟩,⟨Z983,Z5016,Z983,Z983⟩,⟨Z1956,Z5648,Z1956,Z1956⟩,⟨(R Z2877 u127 127),Z6795,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4400 u93 93),(R Z7820 u99 99),(R u71 Z320 71)⟩,⟨Z1182,(R (R (R Z5150 u48 48) u84 84) u112 112),Z1182,Z1182⟩,⟨Z2210,Z5823,Z2210,Z2210⟩,⟨(R u126 Z3198 126),Z6920,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z545,(R Z4745 u76 76),Z545,Z545⟩,⟨(R u31 Z1558 31),Z5286,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u62 Z2367 62),Z6212,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3498,(R Z7103 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z758,(R Z4904 u84 84),Z758,Z758⟩,⟨Z1764,(R Z5516 u93 93),Z1764,Z1764⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6548 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3775,Z7299,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4136 u84 84) u93 93),(R Z7594 u28 28),Z156⟩,⟨(R Z1070 u93 93),(R Z5062 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),(R (R Z5689 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z6835,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4476,(R Z7849 u116 116),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5209,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2244,Z5964,Z2244,Z2244⟩,⟨Z3322,Z6955,Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z4778 u76 76),Z618,Z618⟩,⟨Z1651,(R (R (R Z5424 u48 48) u93 93) u112 112),Z1651,Z1651⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6288 u116 116),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3545,(R (R (R Z7165 u74 74) u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),Z4925,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1827,Z1827⟩,⟨(R Z2687 u56 56),(R Z6680 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3833,(R Z7358 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7447 u28 28),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R Z4968 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1877,Z5589,Z1877,Z1877⟩,⟨(R u62 Z2780 62),(R Z6737 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4228 u48 48) u112 112),Z7682,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5105 u84 84) u93 93),Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R Z5732 u48 48) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z6875 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4595 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1377,Z5242,Z1377,Z1377⟩,⟨Z2295,Z6044,Z2295,Z2295⟩,⟨Z3386,(R (R Z7043 u28 28) u74 74),Z3386,Z3386⟩⟩,⟨⟨Z676,(R Z4830 u76 76),Z676,Z676⟩,⟨Z1724,Z5452,Z1724,Z1724⟩,⟨Z2560,Z6380,Z2560,Z2560⟩,⟨Z3644,(R Z7217 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u76 76),Z7483,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z4993,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,Z5626,Z1920,Z1920⟩,⟨(R u63 Z2836 63),(R Z6777 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z294,Z4352,(R Z7755 u28 28),Z294⟩,⟨(R u7 Z1141 7),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z5774,Z2173,Z2173⟩,⟨(R Z3120 u122 122),(R (R Z6896 u74 74) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z515,Z4680,Z515,Z515⟩,⟨(R u31 Z1458 31),Z5268,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2336,(R Z6148 u74 74),Z2336,Z2336⟩,⟨Z3445,(R Z7070 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4864 u76 76),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1752,(R (R Z5490 u48 48) u112 112),Z1752,Z1752⟩,⟨(R (R Z2612 u116 116) u122 122),Z6464,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3708,(R (R Z7276 u99 99) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,Z7572,(R u65 Z65 65)⟩,⟨(R Z994 u28 28),(R (R Z5029 u48 48) u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1969,Z5659,Z1969,Z1969⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6807,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4422,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R Z5161 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2221,(R (R Z5845 u48 48) u112 112),Z2221,Z2221⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6927 u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z551,(R (R Z4755 u76 76) u84 84),Z551,Z551⟩,⟨(R u31 Z1564 31),(R (R Z5293 u48 48) u112 112),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u126 Z2384 126),Z6232,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,(R (R Z7126 u74 74) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z782 u48 48),(R Z4909 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1789,(R Z5522 u93 93),Z1789,Z1789⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6612 u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3784,Z7303,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z163,(R Z4152 u84 84),(R (R Z7613 u99 99) u104 104),Z163⟩,⟨(R Z1075 u93 93),(R (R (R Z5066 u48 48) u84 84) u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1996 7),Z5696,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z6844 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4488 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,Z5980,Z2251,Z2251⟩,⟨Z3337,Z6971,Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z4801 u76 76),Z625,Z625⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5429 u93 93),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2507,Z6304,Z2507,Z2507⟩,⟨Z3551,Z7174,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4930 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1831,Z1831⟩,⟨Z2723,(R Z6696 u116 116),Z2723,Z2723⟩,⟨Z3858,Z7392,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R Z7461 u99 99),(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R Z4973 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1893,Z5596,Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z6744 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z267,(R Z4316 u93 93),(R Z7712 u99 99),Z267⟩,⟨Z1115,(R (R Z5109 u84 84) u93 93),Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z5738,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z6881 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4628,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1390 u95 95),Z5249,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2306,Z6060,Z2306,Z2306⟩,⟨Z3413,(R (R Z7051 u74 74) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z693,(R Z4834 u76 76),Z693,Z693⟩,⟨Z1735,(R (R Z5457 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2579,Z6400,Z2579,Z2579⟩,⟨Z3651,(R Z7225 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z4028 u76 76),(R Z7491 u28 28),Z35⟩,⟨Z969,(R (R Z5005 u48 48) u112 112),Z969,Z969⟩,⟨Z1924,(R (R Z5632 u48 48) u112 112),Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z6785,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z298,(R Z4376 u93 93),(R (R Z7764 u28 28) u116 116),Z298⟩,⟨(R u7 Z1148 7),(R Z5138 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5797 u48 48) u112 112),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6900 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z531,(R (R Z4733 u76 76) u84 84),Z531,Z531⟩,⟨(R u62 Z1504 62),Z5272,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨Z3452,(R (R Z7075 u74 74) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4872 u76 76),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1756,Z5499,Z1756,Z1756⟩,⟨Z2623,Z6484,Z2623,Z2623⟩,⟨Z3735,(R (R Z7285 u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4102,Z7584,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,(R (R Z5036 u48 48) u112 112),Z1030,Z1030⟩,⟨(R Z1974 u104 104),Z5668,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),Z6814,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4445,(R (R Z7832 u99 99) u116 116),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2234,Z5890,Z2234,Z2234⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6934,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4762 u76 76) u84 84),Z559,Z559⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5299,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2396 u112 112),Z6248,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3517,(R (R Z7147 u74 74) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z805 u76 76),(R Z4913 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,(R Z5526 u93 93),Z1819,Z1819⟩,⟨Z2670,(R (R Z6636 u99 99) u104 104),Z2670,Z2670⟩,⟨Z3799,Z7320,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4163 u48 48) u84 84) u112 112),(R (R Z7625 u104 104) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5709,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6857,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4524,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5218,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2258,Z6000,Z2258,Z2258⟩,⟨Z3355,Z6988,Z3355,Z3355⟩⟩,⟨⟨Z638,(R (R Z4813 u76 76) u93 93),Z638,Z638⟩,⟨(R u1 Z1663 1),Z5434,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),(R Z6324 u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3610,Z7184,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z4952 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z5561 u93 93),Z1836,Z1836⟩,⟨Z2738,(R Z6713 u74 74),Z2738,Z2738⟩,⟨Z3862,(R Z7413 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,Z7423,(R u1 Z4 1)⟩,⟨Z859,Z4957,Z859,Z859⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R (R Z5568 u48 48) u93 93) u112 112),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2761,Z6725,Z2761,Z2761⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4184 u84 84),(R Z7641 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1092,(R Z5094 u84 84),Z1092,Z1092⟩,⟨(R (R Z2054 u48 48) u56 56),Z5717,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z3020 57),(R (R Z6864 u99 99) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4540,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 Z1358 31),(R Z5229 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2282,Z6020,Z2282,Z2282⟩,⟨Z3375,(R (R Z7020 u99 99) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4820 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z5439,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6348,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7195 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3990 u76 76),(R Z7471 u99 99),(R u65 Z24 65)⟩,⟨Z938,(R (R Z4984 u48 48) u112 112),Z938,Z938⟩,⟨Z1900,Z5608,Z1900,Z1900⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6757 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z287,Z4340,Z7727,Z287⟩,⟨(R Z1127 u94 94),(R Z5118 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,Z5756,Z2136,Z2136⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6888 u74 74),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z462,(R (R Z4656 u48 48) u112 112),Z462,Z462⟩,⟨(R u90 Z1424 90),Z5259,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2318 u61 61),(R Z6104 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3424,(R Z7060 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4850 u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1741,(R (R Z5474 u48 48) u112 112),Z1741,Z1741⟩,⟨Z2586,Z6428,Z2586,Z2586⟩,⟨Z3689,Z7245,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4056,(R Z7512 u28 28),(R u1 Z40 1)⟩,⟨Z977,Z5012,Z977,Z977⟩,⟨Z1942,Z5641,Z1942,Z1942⟩,⟨(R u120 Z2858 120),(R Z6791 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4394 u48 48) u93 93) u112 112),(R Z7808 u104 104),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5143 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R (R Z5818 u48 48) u112 112),Z2198,Z2198⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6915 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4742 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1520 62),Z5279,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2356 62),Z6192,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3475,(R (R Z7080 u74 74) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R Z5513 u93 93),Z1761,Z1761⟩,⟨Z2635,(R Z6516 u104 104),Z2635,Z2635⟩,⟨Z3754,Z7293,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4131 u84 84),(R Z7591 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5059 u84 84) u93 93),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5685,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),(R Z6827 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z4464,(R (R Z7844 u104 104) u116 116),Z334⟩,⟨(R Z1229 u84 84),(R Z5181 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2240 u99 99),Z5942,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3318,(R Z6941 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z606,(R Z4774 u76 76),Z606,Z606⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5420 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2440,Z6272,Z2440,Z2440⟩,⟨Z3525,(R (R Z7158 u74 74) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4922,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1824,(R Z5536 u93 93),Z1824,Z1824⟩,⟨Z2681,Z6664,Z2681,Z2681⟩,⟨Z3823,Z7332,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,Z7440,(R u1 Z12 1)⟩,⟨Z887,Z4961,Z887,Z887⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5579 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2769,(R Z6732 u74 74),Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4204,(R Z7669 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,(R Z5098 u84 84),Z1102,Z1102⟩,⟨(R u57 Z2089 57),Z5726,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6869 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z5239,Z1370,Z1370⟩,⟨(R Z2292 u76 76),Z6036,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3382,(R Z7037 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4827 u76 76),Z657,Z657⟩,⟨(R Z1706 u99 99),Z5445,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2550 121),(R Z6364 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3635,Z7199,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4000 u76 76),(R Z7477 u116 116),(R u65 Z28 65)⟩,⟨Z943,Z4989,Z943,Z943⟩,⟨Z1911,(R (R Z5618 u48 48) u112 112),Z1911,Z1911⟩,⟨(R u126 Z2816 126),(R Z6762 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,Z4347,(R (R Z7751 u28 28) u99 99),Z291⟩,⟨(R u7 Z1135 7),(R Z5125 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,(R (R Z5769 u48 48) u112 112),Z2160,Z2160⟩,⟨Z3116,(R Z6893 u74 74),Z3116,Z3116⟩⟩,⟨⟨Z503,(R (R Z4667 u48 48) u112 112),Z503,Z503⟩,⟨(R u31 Z1448 31),Z5263,(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2326,(R Z6124 u74 74),Z2326,Z2326⟩,⟨Z3430,(R Z7064 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1749,Z5483,Z1749,Z1749⟩,⟨(R (R Z2608 u116 116) u122 122),Z6448,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3694,Z7268,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,(R (R Z7559 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z986,Z5021,Z986,Z986⟩,⟨Z1957,(R (R Z5656 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u120 Z2908 120),(R Z6796 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4402 u93 93),(R (R Z7821 u99 99) u116 116),(R u71 Z321 71)⟩,⟨Z1187,(R Z5151 u84 84),Z1187,Z1187⟩,⟨Z2212,Z5828,Z2212,Z2212⟩,⟨(R u126 Z3201 126),Z6924,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z547,(R Z4747 u76 76),Z547,Z547⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5287,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u62 Z2368 62),(R Z6216 u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3500,(R (R Z7105 u74 74) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z770,(R Z4906 u84 84),Z770,Z770⟩,⟨Z1773,(R Z5517 u93 93),Z1773,Z1773⟩,⟨(R Z2661 u116 116),(R (R Z6552 u28 28) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3776,(R Z7300 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z158,(R Z4140 u84 84),(R (R Z7595 u28 28) u116 116),Z158⟩,⟨Z1072,(R Z5063 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R (R Z5691 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6837 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4480,(R Z7851 u116 116),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5210,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2245,Z5968,Z2245,Z2245⟩,⟨Z3323,(R Z6957 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z620,(R Z4782 u76 76),Z620,Z620⟩,⟨Z1652,(R Z5425 u93 93),Z1652,Z1652⟩,⟨(R (R Z2451 u112 112) u127 127),Z6292,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3547,(R Z7167 u74 74),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z4926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,(R Z5546 u93 93),Z1828,Z1828⟩,⟨(R Z2689 u56 56),(R (R Z6684 u104 104) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3835,(R Z7377 u99 99),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R (R Z7448 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u90 Z907 90),(R Z4969 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1879,(R (R Z5591 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R (R Z6738 u28 28) u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4232,(R Z7683 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R Z5106 u84 84) u93 93),Z1109,Z1109⟩,⟨(R u121 Z2117 121),(R (R Z5733 u48 48) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),(R (R Z6876 u104 104) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4602,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z5243,Z1381,Z1381⟩,⟨Z2297,Z6052,Z2297,Z2297⟩,⟨Z3388,(R (R Z7048 u74 74) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z680,(R (R (R Z4831 u48 48) u76 76) u112 112),Z680,Z680⟩,⟨Z1726,Z5454,Z1726,Z1726⟩,⟨Z2566,(R Z6384 u104 104),Z2566,Z2566⟩,⟨Z3645,(R Z7220 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4016 u76 76),(R Z7484 u116 116),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4995 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1921,Z5627,Z1921,Z1921⟩,⟨Z2837,Z6779,Z2837,Z2837⟩⟩,⟨⟨Z295,(R Z4371 u93 93),(R (R Z7760 u28 28) u104 104),Z295⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5132 u84 84),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2183 u122 122),Z5781,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6897 u74 74),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z517,Z4688,Z517,Z517⟩,⟨(R u31 Z1459 31),Z5269,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2339,(R (R Z6152 u74 74) u104 104),Z2339,Z2339⟩,⟨Z3446,(R Z7071 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4869 u48 48) u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5492 u48 48) u112 112),Z1753,Z1753⟩,⟨Z2613,(R Z6468 u99 99),Z2613,Z2613⟩,⟨Z3713,Z7279,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4094 u48 48) u112 112),Z7575,(R u65 Z67 65)⟩,⟨(R Z995 u28 28),Z5030,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1971 u104 104),Z5661,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z6808 u28 28),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4440,(R Z7827 u99 99),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5165 u48 48) u84 84) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2222,Z5855,Z2222,Z2222⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6928,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z553,(R (R Z4756 u76 76) u84 84),Z553,Z553⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5294 u48 48) u112 112),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2391 126),Z6236,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,(R (R (R Z7132 u28 28) u74 74) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z783 u48 48),(R Z4910 u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1790,(R Z5523 u93 93),Z1790,Z1790⟩,⟨(R Z2665 u99 99),Z6620,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3786,(R Z7305 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z164,(R Z4154 u84 84),(R Z7615 u99 99),Z164⟩,⟨Z1076,(R Z5067 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4490,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1316 90),(R (R Z5215 u48 48) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2252,Z5984,Z2252,Z2252⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩,⟨⟨Z626,(R Z4802 u76 76),Z626,Z626⟩,⟨(R (R Z1656 u94 94) u95 95),Z5431,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u57 Z2509 57),Z6308,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7175,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5553 u93 93),Z1833,Z1833⟩,⟨Z2729,(R Z6704 u116 116),Z2729,Z2729⟩,⟨Z3859,(R Z7393 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),(R Z7463 u104 104),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z4974 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z5600,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6745 u74 74),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z268,Z4319,(R (R Z7713 u99 99) u104 104),Z268⟩,⟨Z1118,(R (R Z5110 u84 84) u93 93),Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z5739,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z6884 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4630,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5251 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2308,(R Z6076 u99 99),Z2308,Z2308⟩,⟨Z3415,(R Z7053 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4836 u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨Z2581,Z6404,Z2581,Z2581⟩,⟨Z3663,Z7232,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4030 u76 76),Z7497,(R u1 Z36 1)⟩,⟨Z971,Z5006,Z971,Z971⟩,⟨Z1925,(R (R Z5633 u48 48) u112 112),Z1925,Z1925⟩,⟨(R u120 Z2852 120),(R Z6786 u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4380 u93 93),(R (R Z7766 u28 28) u116 116),(R u7 Z304 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5139 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z5798 u48 48) u112 112),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u62 Z3189 62),Z6901,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z532,(R Z4734 u76 76),Z532,Z532⟩,⟨(R u62 Z1509 62),Z5273,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,Z6176,Z2346,Z2346⟩,⟨Z3469,(R Z7076 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R Z5509 u93 93),Z1757,Z1757⟩,⟨Z2626,(R Z6488 u116 116),Z2626,Z2626⟩,⟨Z3737,Z7287,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4104,(R Z7586 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z5037 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1975,(R (R Z5673 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6815,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4448,(R Z7834 u104 104),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2236 u99 99),Z5898,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6936 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z561,(R (R Z4763 u76 76) u84 84),Z561,Z561⟩,⟨(R u31 Z1574 31),Z5303,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3519,(R Z7148 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z4914 u48 48) u84 84) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1820,(R Z5528 u93 93),Z1820,Z1820⟩,⟨Z2674,(R Z6644 u99 99),Z2674,Z2674⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4164 u48 48) u84 84) u112 112),Z7627,(R Z189 u76 76)⟩,⟨Z1080,(R (R Z5088 u84 84) u93 93),Z1080,Z1080⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5710 u48 48) u112 112),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6858 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4526 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5224 u93 93),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2262,(R Z6004 u99 99),Z2262,Z2262⟩,⟨Z3357,(R Z6990 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4814 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6328,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7185,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),Z4953,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z5562 u93 93),Z1837,Z1837⟩,⟨(R Z2740 u61 61),Z6715,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3863,(R Z7418 u104 104),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7429 u104 104),(R u1 Z5 1)⟩,⟨Z864,Z4958,Z864,Z864⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z5570 u48 48) u93 93) u112 112),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2764,(R Z6726 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z194,Z4195,(R Z7648 u28 28),Z194⟩,⟨Z1097,(R (R (R Z5095 u48 48) u84 84) u112 112),Z1097,Z1097⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5718 u48 48) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3021 57),(R Z6865 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4562 u48 48) u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u31 Z1359 31),(R Z5230 u93 93),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨(R Z2289 u112 112),(R Z6024 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3376,(R (R Z7029 u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z652,(R (R Z4821 u76 76) u93 93),Z652,Z652⟩,⟨(R u65 Z1695 65),Z5441,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z6352,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z7196,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3992 u76 76),(R (R Z7472 u99 99) u116 116),(R u65 Z25 65)⟩,⟨Z940,Z4985,Z940,Z940⟩,⟨Z1902,(R (R Z5610 u48 48) u112 112),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6759 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z288,(R (R Z4342 u48 48) u112 112),(R Z7728 u116 116),Z288⟩,⟨(R Z1128 u94 94),(R (R (R Z5120 u48 48) u84 84) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z5757,Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6889 u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4658 u48 48) u112 112),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1427,Z5260,Z1427,Z1427⟩,⟨(R Z2320 u61 61),(R Z6108 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,(R (R Z7061 u74 74) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4851 u76 76),Z705,Z705⟩,⟨Z1743,Z5475,Z1743,Z1743⟩,⟨Z2596,(R Z6432 u104 104),Z2596,Z2596⟩,⟨Z3690,(R Z7246 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,Z7518,(R u1 Z41 1)⟩,⟨Z980,(R (R Z5014 u48 48) u112 112),Z980,Z980⟩,⟨Z1949,Z5643,Z1949,Z1949⟩,⟨Z2863,Z6793,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z7810 u104 104) u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5144 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R (R Z5819 u48 48) u112 112),Z2200,Z2200⟩,⟨(R u126 Z3195 126),Z6918,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4743 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u31 Z1554 31),Z5283,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u62 Z2358 62),(R Z6196 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3488,(R Z7096 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z749 71),(R Z4889 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,(R (R (R Z5514 u48 48) u93 93) u112 112),Z1762,Z1762⟩,⟨Z2652,Z6524,Z2652,Z2652⟩,⟨Z3756,Z7294,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4132 u84 84),(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5060 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R (R Z5687 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z6829 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4470,(R (R Z7846 u104 104) u116 116),(R u7 Z335 7)⟩,⟨Z1235,(R Z5185 u84 84),Z1235,Z1235⟩,⟨(R Z2241 u99 99),Z5956,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3319,Z6942,Z3319,Z3319⟩⟩,⟨⟨Z609,(R Z4775 u76 76),Z609,Z609⟩,⟨Z1649,(R Z5422 u93 93),Z1649,Z1649⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6276 u104 104),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3528,(R Z7159 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z811,(R Z4923 u93 93),Z811,Z811⟩,⟨Z1825,(R Z5537 u93 93),Z1825,Z1825⟩,⟨Z2682,(R Z6668 u116 116),Z2682,Z2682⟩,⟨Z3824,(R Z7346 u99 99),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R Z7445 u28 28),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R Z4966 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,(R Z5582 u93 93),Z1871,Z1871⟩,⟨Z2770,(R Z6733 u74 74),Z2770,Z2770⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4206,(R (R Z7671 u99 99) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5102 u84 84) u93 93),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z5727,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z6872 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4572,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5240 u48 48) u112 112),Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u112 112),Z6040,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3384,(R Z7038 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z663,(R Z4828 u76 76),Z663,Z663⟩,⟨Z1712,(R (R Z5447 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6372,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3641,(R Z7200 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u76 76),(R Z7479 u104 104),(R u65 Z29 65)⟩,⟨Z958,Z4991,Z958,Z958⟩,⟨Z1914,Z5619,Z1914,Z1914⟩,⟨(R u126 Z2818 126),Z6764,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4348,(R (R (R Z7752 u28 28) u99 99) u116 116),Z292⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5127 u84 84),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2162,(R (R Z5770 u48 48) u112 112),Z2162,Z2162⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6894 u74 74) u99 99),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z509,(R (R Z4668 u48 48) u112 112),Z509,Z509⟩,⟨(R u31 Z1449 31),Z5264,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2330,(R Z6140 u74 74),Z2330,Z2330⟩,⟨Z3441,(R Z7068 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R Z4862 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,(R (R Z5488 u48 48) u112 112),Z1750,Z1750⟩,⟨(R (R Z2610 u116 116) u122 122),Z6452,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3696,(R (R Z7273 u99 99) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R Z7566 u116 116),(R u65 Z62 65)⟩,⟨Z989,(R (R Z5022 u48 48) u112 112),Z989,Z989⟩,⟨Z1959,Z5657,Z1959,Z1959⟩,⟨(R u120 Z2913 120),Z6802,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4408 u93 93),(R (R Z7823 u99 99) u104 104),(R u71 Z322 71)⟩,⟨Z1193,(R Z5152 u84 84),Z1193,Z1193⟩,⟨Z2216,(R (R Z5838 u48 48) u112 112),Z2216,Z2216⟩,⟨(R u126 Z3202 126),(R Z6925 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,(R Z4749 u76 76),Z548,Z548⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5288,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u126 Z2380 126),Z6224,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,(R Z7107 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z779,(R (R Z4907 u84 84) u93 93),Z779,Z779⟩,⟨Z1787,(R Z5519 u93 93),Z1787,Z1787⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6560 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3778,Z7301,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z161,(R Z4142 u84 84),(R Z7596 u28 28),Z161⟩,⟨(R Z1073 u93 93),(R Z5064 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1993 7),Z5693,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R (R Z6841 u28 28) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4482,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5211,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2246,Z5972,Z2246,Z2246⟩,⟨Z3326,(R Z6961 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z621,(R (R Z4799 u76 76) u93 93),Z621,Z621⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5426 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6296,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3548,(R (R Z7168 u74 74) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z828 1),Z4927,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1829,(R Z5547 u93 93),Z1829,Z1829⟩,⟨Z2719,(R Z6688 u104 104),Z2719,Z2719⟩,⟨Z3837,(R (R Z7378 u99 99) u104 104),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R Z7449 u28 28),(R u1 Z17 1)⟩,⟨(R u90 Z908 90),(R Z4971 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1885,Z5592,Z1885,Z1885⟩,⟨(R u62 Z2789 62),(R (R Z6741 u74 74) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4240,(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R (R Z5107 u84 84) u93 93),Z1112,Z1112⟩,⟨(R u121 Z2119 121),(R (R Z5734 u48 48) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z6878,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4622 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1388 u95 95),Z5247,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2299,Z6056,Z2299,Z2299⟩,⟨Z3390,(R Z7049 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z682,(R Z4832 u76 76),Z682,Z682⟩,⟨Z1729,Z5455,Z1729,Z1729⟩,⟨Z2572,Z6392,Z2572,Z2572⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z7486 u116 116),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z5000,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,Z5628,Z1922,Z1922⟩,⟨(R u63 Z2839 63),Z6780,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z296,(R Z4372 u93 93),(R (R (R Z7761 u28 28) u104 104) u116 116),Z296⟩,⟨(R u7 Z1145 7),(R Z5133 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z5789 u48 48) u112 112),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6898 u74 74),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z518,Z4704,Z518,Z518⟩,⟨(R u31 Z1461 31),(R (R Z5270 u48 48) u112 112),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2342,(R Z6160 u74 74),Z2342,Z2342⟩,⟨Z3447,(R (R Z7072 u28 28) u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4870 u76 76),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨Z2619,Z6472,Z2619,Z2619⟩,⟨Z3716,(R Z7281 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4096 u48 48) u112 112),(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R Z996 u28 28),Z5031,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1972 u104 104),(R (R Z5665 u48 48) u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6811 u99 99),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4442 u48 48) u112 112),(R (R Z7828 u99 99) u116 116),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5166 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2225,Z5874,Z2225,Z2225⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6932,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z555,(R (R Z4759 u76 76) u84 84),Z555,Z555⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5296 u48 48) u112 112),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3509,(R (R Z7133 u28 28) u74 74),Z3509,Z3509⟩⟩,⟨⟨Z787,(R Z4911 u84 84),Z787,Z787⟩,⟨Z1791,(R Z5524 u93 93),Z1791,Z1791⟩,⟨Z2668,Z6628,Z2668,Z2668⟩,⟨Z3789,Z7307,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z166,(R Z4160 u84 84),(R (R Z7616 u99 99) u116 116),Z166⟩,⟨Z1077,(R Z5068 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5703,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4494,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5216,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2256,Z5988,Z2256,Z2256⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩,⟨⟨Z629,(R (R (R Z4806 u48 48) u76 76) u112 112),Z629,Z629⟩,⟨(R Z1658 u94 94),Z5432,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6312 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7177,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R (R (R Z5559 u48 48) u93 93) u112 112),Z1834,Z1834⟩,⟨Z2731,Z6708,Z2731,Z2731⟩,⟨Z3860,Z7398,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u76 76) u84 84),(R Z7466 u116 116),(R u65 Z21 65)⟩,⟨Z917,(R Z4975 u93 93),Z917,Z917⟩,⟨Z1895,(R (R Z5601 u48 48) u112 112),Z1895,Z1895⟩,⟨(R u126 Z2803 126),(R (R Z6746 u74 74) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z269,Z4324,(R (R Z7716 u99 99) u116 116),Z269⟩,⟨Z1121,(R (R Z5111 u84 84) u93 93),Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z5743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3069 u127 127),(R Z6885 u74 74),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4650 u48 48) u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1392 u95 95),Z5252,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2310,(R Z6084 u104 104),Z2310,Z2310⟩,⟨Z3417,(R Z7054 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4838 u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1738,(R (R Z5466 u48 48) u112 112),Z1738,Z1738⟩,⟨Z2582,Z6408,Z2582,Z2582⟩,⟨Z3665,(R Z7236 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4032 u76 76),(R Z7499 u116 116),(R u1 Z37 1)⟩,⟨Z973,Z5007,Z973,Z973⟩,⟨Z1928,(R (R Z5634 u48 48) u112 112),Z1928,Z1928⟩,⟨(R u120 Z2854 120),(R Z6788 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4384 u93 93),(R (R Z7798 u99 99) u104 104),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5140 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,(R (R Z5800 u48 48) u112 112),Z2189,Z2189⟩,⟨(R u62 Z3191 62),Z6906,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z535,(R Z4738 u76 76),Z535,Z535⟩,⟨(R u62 Z1510 62),Z5275,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2347,Z6180,Z2347,Z2347⟩,⟨Z3470,(R (R Z7077 u74 74) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z5510 u93 93),Z1758,Z1758⟩,⟨Z2631,Z6492,Z2631,Z2631⟩,⟨Z3739,(R Z7288 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,Z7587,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z5038 u48 48) u112 112),Z1044,Z1044⟩,⟨(R Z1976 u104 104),Z5676,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6816 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4452,(R (R Z7835 u104 104) u116 116),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2237 u99 99),Z5906,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3303 126),Z6938,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z564,(R (R Z4770 u76 76) u93 93),Z564,Z564⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R u63 Z2413 63),(R Z6256 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3521,(R (R (R Z7153 u74 74) u99 99) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4915 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1821,(R Z5530 u93 93),Z1821,Z1821⟩,⟨Z2675,(R (R Z6648 u99 99) u116 116),Z2675,Z2675⟩,⟨Z3805,(R Z7325 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4168 u84 84),(R Z7628 u116 116),(R Z190 u84 84)⟩,⟨Z1082,(R Z5089 u84 84),Z1082,Z1082⟩,⟨(R (R Z2051 u48 48) u56 56),Z5711,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6859,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4528 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5225 u93 93),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2270,Z6008,Z2270,Z2270⟩,⟨Z3359,(R (R Z6996 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z647,(R (R Z4816 u76 76) u93 93),Z647,Z647⟩,⟨(R u1 Z1672 1),(R (R Z5436 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6332 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7186 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),Z4954,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R Z5564 u93 93),Z1838,Z1838⟩,⟨(R Z2744 u61 61),Z6716,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3864,Z7419,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z7430,(R u1 Z6 1)⟩,⟨Z877,(R (R Z4959 u48 48) u112 112),Z877,Z877⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5572 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2766,Z6727,Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4197 u93 93),(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,(R Z5096 u84 84),Z1098,Z1098⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z6866 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R (R Z4564 u48 48) u112 112),Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5231 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6028,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3378,Z7031,Z3378,Z3378⟩⟩,⟨⟨Z653,(R (R Z4822 u76 76) u93 93),Z653,Z653⟩,⟨(R u65 Z1703 65),Z5443,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6356,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7197 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3996 u76 76) u93 93),(R Z7474 u104 104),(R u65 Z26 65)⟩,⟨Z941,Z4986,Z941,Z941⟩,⟨Z1903,Z5613,Z1903,Z1903⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6760,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z289,(R (R Z4343 u48 48) u112 112),(R (R (R Z7749 u28 28) u99 99) u104 104),Z289⟩,⟨Z1129,(R Z5121 u84 84),Z1129,Z1129⟩,⟨Z2157,(R (R Z5761 u48 48) u112 112),Z2157,Z2157⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6890 u74 74),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4660 u48 48) u112 112),Z493,Z493⟩,⟨(R u90 Z1433 90),(R (R Z5261 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2323,(R Z6112 u74 74),Z2323,Z2323⟩,⟨Z3427,(R Z7062 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z5481 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2605,Z6440,Z2605,Z2605⟩,⟨Z3691,(R Z7253 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4068 u93 93),(R Z7520 u116 116),(R u1 Z42 1)⟩,⟨Z982,Z5015,Z982,Z982⟩,⟨Z1955,Z5645,Z1955,Z1955⟩,⟨Z2864,Z6794,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z319 71),(R Z4397 u93 93),(R (R Z7818 u99 99) u104 104),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5148 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R (R Z5821 u48 48) u112 112),Z2207,Z2207⟩,⟨(R u126 Z3197 126),Z6919,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4744 u48 48) u76 76) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5285 u48 48) u112 112),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u62 Z2365 62),(R Z6208 u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3491,(R (R Z7097 u28 28) u74 74),Z3491,Z3491⟩⟩,⟨⟨(R Z754 u95 95),(R Z4896 u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1763,(R Z5515 u93 93),Z1763,Z1763⟩,⟨Z2657,Z6532,Z2657,Z2657⟩,⟨Z3763,Z7295,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4133 u84 84) u93 93),(R Z7593 u28 28),Z141⟩,⟨Z1056,(R Z5061 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R (R Z5688 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z6832 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4474,(R (R Z7848 u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z5208 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z5960 u74 74),Z2242,Z2242⟩,⟨Z3321,(R Z6944 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z615,(R (R (R Z4777 u48 48) u76 76) u112 112),Z615,Z615⟩,⟨Z1650,(R Z5423 u93 93),Z1650,Z1650⟩,⟨(R Z2449 u112 112),Z6284,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3531,(R (R Z7163 u74 74) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),Z4924,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,(R Z5538 u93 93),Z1826,Z1826⟩,⟨Z2686,Z6672,Z2686,Z2686⟩,⟨Z3830,Z7350,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R (R Z7446 u28 28) u99 99),(R u1 Z14 1)⟩,⟨Z897,(R Z4967 u93 93),Z897,Z897⟩,⟨Z1876,Z5588,Z1876,Z1876⟩,⟨(R u62 Z2777 62),(R Z6735 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4226 u48 48) u112 112),(R (R Z7680 u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z5104 u84 84) u93 93),Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z5728,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R Z6874 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4594 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨(R (R Z2294 u76 76) u112 112),Z6041,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3385,(R Z7042 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z667,(R Z4829 u76 76),Z667,Z667⟩,⟨Z1723,Z5450,Z1723,Z1723⟩,⟨Z2556,(R Z6376 u99 99),Z2556,Z2556⟩,⟨Z3642,(R Z7213 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4004 u76 76),(R (R Z7481 u104 104) u116 116),(R u65 Z30 65)⟩,⟨Z961,Z4992,Z961,Z961⟩,⟨Z1919,(R (R Z5625 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2825,(R Z6772 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z293,Z4350,(R (R Z7753 u28 28) u99 99),Z293⟩,⟨(R u7 Z1139 7),(R Z5128 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R (R Z5772 u48 48) u112 112),Z2164,Z2164⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6895 u74 74),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z514,Z4676,Z514,Z514⟩,⟨(R u31 Z1450 31),Z5266,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2332,(R (R Z6144 u74 74) u99 99),Z2332,Z2332⟩,⟨Z3443,(R Z7069 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z4863 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,(R (R Z5489 u48 48) u112 112),Z1751,Z1751⟩,⟨(R Z2611 u122 122),(R Z6456 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3707,(R Z7275 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R Z7568 u28 28),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),Z5023,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z6804 u116 116),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4416 u93 93),(R (R Z7824 u99 99) u104 104),(R u71 Z324 71)⟩,⟨Z1203,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1203,Z1203⟩,⟨Z2219,(R (R Z5841 u48 48) u112 112),Z2219,Z2219⟩,⟨(R u126 Z3207 126),Z6926,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z550,(R (R (R Z4754 u76 76) u84 84) u93 93),Z550,Z550⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z5292 u48 48) u112 112),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u126 Z2382 126),(R Z6228 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R Z7124 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R Z780 u48 48),(R Z4908 u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1788,(R Z5521 u93 93),Z1788,Z1788⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6604 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3780,(R Z7302 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z162,(R Z4148 u84 84),Z7608,Z162⟩,⟨(R Z1074 u93 93),(R Z5065 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1995 7),Z5694,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4486 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z5976,Z2250,Z2250⟩,⟨Z3328,(R Z6969 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z623,(R Z4800 u76 76),Z623,Z623⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5427 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2453 u127 127),Z6300,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3550,Z7173,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z830 1),Z4929,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1830,(R Z5551 u93 93),Z1830,Z1830⟩,⟨Z2722,Z6692,Z2722,Z2722⟩,⟨Z3854,(R (R Z7381 u99 99) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3918 u93 93),(R (R Z7451 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z909,(R (R (R Z4972 u48 48) u93 93) u112 112),Z909,Z909⟩,⟨Z1888,Z5594,Z1888,Z1888⟩,⟨(R u62 Z2790 62),(R (R Z6743 u74 74) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z247,Z4248,Z7708,Z247⟩,⟨Z1114,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R (R Z5736 u48 48) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z6879 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4624 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1389 u95 95),Z5248,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2304,Z6057,Z2304,Z2304⟩,⟨Z3412,(R Z7050 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z687,(R Z4833 u76 76),Z687,Z687⟩,⟨Z1734,Z5456,Z1734,Z1734⟩,⟨Z2576,(R Z6396 u116 116),Z2576,Z2576⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4024 u48 48) u76 76) u112 112),Z7490,(R u65 Z34 65)⟩,⟨(R Z968 u84 84),Z5004,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨(R u63 Z2842 63),(R Z6783 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z297,(R Z4374 u93 93),(R Z7763 u28 28),Z297⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5136 u84 84),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z5796 u48 48) u112 112),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6899 u74 74) u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z519,Z4716,Z519,Z519⟩,⟨(R Z1472 u61 61),Z5271,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2344,(R Z6168 u74 74),Z2344,Z2344⟩,⟨Z3449,(R Z7074 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R Z4871 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5495,Z1755,Z1755⟩,⟨Z2620,(R Z6476 u104 104),Z2620,Z2620⟩,⟨Z3733,(R Z7283 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R Z7581 u99 99),(R u65 Z71 65)⟩,⟨Z1023,Z5034,Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z5667,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z6813 u104 104),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4443 u48 48) u112 112),(R (R Z7830 u99 99) u116 116),(R u71 Z328 71)⟩,⟨(R Z1208 u56 56),(R Z5167 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2228,Z5878,Z2228,Z2228⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6933,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z557,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z557,Z557⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5298,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3512,(R Z7146 u74 74),Z3512,Z3512⟩⟩,⟨⟨Z798,(R Z4912 u84 84),Z798,Z798⟩,⟨Z1818,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1818,Z1818⟩,⟨Z2669,(R Z6632 u99 99),Z2669,Z2669⟩,⟨Z3795,(R Z7318 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z4162 u48 48) u84 84) u112 112),(R Z7623 u104 104),Z180⟩,⟨Z1078,(R Z5069 u84 84),Z1078,Z1078⟩,⟨(R u71 Z2019 71),Z5708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6856 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4506,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5217,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2257,(R Z5992 u28 28),Z2257,Z2257⟩,⟨Z3353,(R Z6980 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4807 u76 76),Z632,Z632⟩,⟨Z1659,Z5433,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6320,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3609,(R Z7183 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),Z4933,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R Z5560 u93 93),Z1835,Z1835⟩,⟨Z2735,(R Z6712 u116 116),Z2735,Z2735⟩,⟨Z3861,(R Z7409 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3980 u76 76) u84 84),(R Z7468 u99 99),(R u65 Z22 65)⟩,⟨Z919,Z4979,Z919,Z919⟩,⟨Z1897,Z5603,Z1897,Z1897⟩,⟨(R u126 Z2806 126),Z6749,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z270,Z4327,(R Z7723 u104 104),Z270⟩,⟨(R Z1124 u94 94),(R (R Z5113 u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z5748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z6886 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z453,(R (R Z4654 u48 48) u112 112),Z453,Z453⟩,⟨(R Z1393 u95 95),Z5256,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2313,Z6092,Z2313,Z2313⟩,⟨Z3420,(R Z7055 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1739,Z5467,Z1739,Z1739⟩,⟨Z2584,(R Z6412 u28 28),Z2584,Z2584⟩,⟨Z3670,Z7242,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4036 u76 76),Z7508,(R u1 Z38 1)⟩,⟨Z974,Z5008,Z974,Z974⟩,⟨Z1931,(R (R Z5636 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u120 Z2855 120),Z6789,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4392 u93 93),(R Z7799 u99 99),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z5809,Z2194,Z2194⟩,⟨(R u62 Z3192 62),(R Z6912 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z538,(R Z4739 u76 76),Z538,Z538⟩,⟨(R u62 Z1515 62),Z5277,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3471,(R Z7078 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1759,(R Z5511 u93 93),Z1759,Z1759⟩,⟨Z2632,(R Z6508 u99 99),Z2632,Z2632⟩,⟨Z3750,(R Z7290 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4124 u84 84),(R Z7589 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5042,Z1046,Z1046⟩,⟨Z1977,(R (R Z5680 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6818,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4453,Z7837,(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2238,Z5930,Z2238,Z2238⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6939 u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z599,(R Z4771 u76 76),Z599,Z599⟩,⟨(R u31 Z1608 31),(R Z5418 u93 93),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2423 u48 48),Z6264,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3522,(R (R Z7154 u74 74) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R Z808 u112 112),(R Z4916 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1822,(R Z5534 u93 93),Z1822,Z1822⟩,⟨Z2676,(R Z6652 u99 99),Z2676,Z2676⟩,⟨Z3806,Z7326,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4172 u84 84),Z7637,(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,(R Z5091 u84 84),Z1088,Z1088⟩,⟨(R Z2052 u48 48),Z5712,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3018,(R Z6861 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),Z4530,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5227 u93 93),Z1341,Z1341⟩,⟨Z2271,(R Z6012 u104 104),Z2271,Z2271⟩,⟨Z3372,(R (R Z6999 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4818 u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1674 1),Z5437,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),Z6340,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3615,Z7191,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),Z4955,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R (R (R Z5566 u48 48) u93 93) u112 112),Z1859,Z1859⟩,⟨Z2757,Z6723,Z2757,Z2757⟩,⟨Z3866,Z7420,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37852 ok37852)
