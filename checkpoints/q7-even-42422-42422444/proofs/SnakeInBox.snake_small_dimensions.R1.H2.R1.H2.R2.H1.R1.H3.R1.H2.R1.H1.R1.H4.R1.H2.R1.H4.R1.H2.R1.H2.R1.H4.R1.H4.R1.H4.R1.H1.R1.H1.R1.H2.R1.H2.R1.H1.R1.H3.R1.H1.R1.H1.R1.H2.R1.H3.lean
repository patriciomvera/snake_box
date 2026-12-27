import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562176487448) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 8855301932278463594524) (lf 11611185285) (lf 11611185285)) (node (lf 8634058123378647646346) (lf 9150611998930776129622) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 1044943975268007958) (lf 15906726093) (lf 15906726093))) (node (node (lf 79791760605869320014209030) (lf 1116992772206690358) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433767) (lf 1117004865827602472) (lf 1433767) (lf 1433767)) (node (lf 1080978823360118984) (lf 6125012661583527231496) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7986798647) (lf 7231916400593078714404) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 819740897712504856) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 8412580088802280210486) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1810637) (lf 6051198665889813790732) (lf 1810637) (lf 1810637)) (node (lf 3375389) (lf 936859785516154954) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397525) (lf 1116998268757737496) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 7527172407557188288576) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 6051252713483388846100) (lf 56631493189671) (lf 56631493189671)) (lf 3440987))) (node (node (node (lf 1204359) (lf 900805696709787676) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 8412697168098940895260) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 9150666050922397696102) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 7453232287984164061210) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9887797105876965343236) (lf 1080969473014235200) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131953275027628) (lf 837769597792239670) (lf 131953275027628) (lf 131953275027628)) (node (lf 5839151127) (lf 7453223270889304653832) (lf 5839151127) (lf 5839151127)) (node (lf 1933532) (lf 1044931881713664038) (lf 1933532) (lf 1933532))) (node (node (lf 84023517546404981246148614) (lf 109955994943512) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1532063) (lf 8486466144289054965814) (lf 1532063) (lf 1532063)) (node (lf 1826975) (lf 7674521151578461880332) (lf 1826975) (lf 1826975)) (node (lf 3522857) (lf 1044946177512521798) (lf 3522857) (lf 3522857))) (node (node (lf 6375612447) (lf 1026938369496236056) (lf 6375612447) (lf 6375612447)) (node (lf 127008023044291) (lf 8855464081656258527296) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999238) (lf 1044931880505704468) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 126452897726504) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 126455380754472) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 6493884492663606050824) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662171696) (lf 1044925284241145888) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 647215) (lf 1026932874555457612) (lf 647215) (lf 647215)) (node (lf 12416606357) (lf 918844286689706056) (lf 12416606357) (lf 12416606357)) (node (lf 712729) (lf 828759097586614280) (lf 712729) (lf 712729)) (node (lf 3178761) (lf 7453277332776530870314) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 126455380754456) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033730115) (lf 7896071256936496496698) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1044926382410612748) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 35736342700049) (lf 1117024657037197336) (lf 35736342700049) (lf 35736342700049)) (node (lf 5436416009) (lf 8634040106774604464200) (lf 5436416009) (lf 5436416009)) (node (lf 1117024664621465828) (lf 6125039690877872898070) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359091))) (node (node (node (lf 73735) (lf 119858311290970) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 1116994970222805032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 8191020976244990836744) (lf 1712209) (lf 1712209)) (node (lf 1085497268139327664) (lf 1044942876427452448) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214731785) (lf 1035953267949748324) (lf 2214731785) (lf 2214731785)) (node (lf 12416639127) (lf 1053967668673855588) (lf 12416639127) (lf 12416639127)) (node (lf 122610245001371) (lf 1044942874816839688) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7674728336952530599984) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 918836583665713176) (lf 120409073868947) (lf 120409073868947)) (node (lf 5167980613) (lf 9150503897146556252218) (lf 5167980613) (lf 5167980613)) (node (lf 1603340847750348836) (lf 5903633724897170210836) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3342663)) (node (node (lf 12013838499) (lf 8633895967397272535068) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9150639012831959007304) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 7231916392896497319958) (lf 131407411765419) (lf 131407411765419)) (lf 3416479)))) (node (node (node (node (lf 548869) (lf 119855827861528) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 9150666042126304673878) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175177901) (lf 8781559988681230073878) (lf 16175177901) (lf 16175177901))) (node (node (lf 13422895238) (lf 1053944576715079738) (lf 13422895238) (lf 13422895238)) (node (lf 35737416622121) (lf 1080981565829988392) (lf 35737416622121) (lf 35737416622121)) (node (lf 680003) (lf 6125039683181291503624) (lf 680003) (lf 680003)) (node (lf 2040040) (lf 909828290805055524) (lf 2040040) (lf 2040040))) (node (node (lf 1220629) (lf 918820090991050776) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 9150449851752004452406) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909938767) (lf 828743704692031500) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 127557308973136) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 1026930672914726936) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 8486403099391829803072) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219142) (lf 7305631310497920057364) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277151))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 1333091880732508196) (lf 9150611967044938924060) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130305886822541) (lf 666609718919331852) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 7305793443383040573466) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552966797) (lf 918844280247222283) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 1035927981396901942) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 8781388844198808289288) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 127555698212902) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 125351036780568) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 8634058111277509328950) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 7305604284502109274124) (lf 14967038111) (lf 14967038111)) (lf 3260715)) (node (node (lf 10805829787) (lf 1117010363385823256) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489772093574) (lf 9150639008433912496192) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071983720075411622) (lf 7674728321559367811092) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3441003))) (node (node (node (lf 4630814725) (lf 131950455947304) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 918834384642424872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 1044912088490803208) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 1044926383752790048) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 1117004867103031372) (lf 1695883) (lf 1695883)) (node (lf 12349489300) (lf 1035937877001551944) (lf 12349489300) (lf 12349489300)) (node (lf 598041) (lf 7674638242969750470664) (lf 598041) (lf 598041)) (node (lf 3293449) (lf 1044942877098541098) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 837769590141796376) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8855301948771138011194) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 882806691430170636) (lf 15369789635) (lf 15369789635)) (lf 3375425)) (node (node (lf 10805829789) (lf 981870486713860124) (lf 10805829789) (lf 10805829789)) (node (lf 128107132035271) (lf 8486484168583169130568) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449416) (lf 7453205264187376533526) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539315))) (node (node (node (lf 1122439) (lf 131952939196528) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1035933474257109032) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 6051207670890045292552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007715) (lf 7674755349754201849888) (lf 1007715) (lf 1007715))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 5436088337) (lf 5436088337)) (node (lf 12282290327) (lf 1117019162968784998) (lf 12282290327) (lf 12282290327)) (node (lf 990912328639266970) (lf 8191246156226359771144) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 1044943977012838448) (lf 3227925) (lf 3227925))) (node (node (lf 8043618171440365453450) (lf 1035930175722176536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571876035) (lf 8412697184591615311930) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497681061) (lf 6493929535256949604372) (lf 130307497681061) (lf 130307497681061)) (lf 3490125)) (node (node (lf 15235080355) (lf 7527109337371195686940) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8412697194487219961932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 8191147084731138834454) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 128651921014808) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 8855337961075482624028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 9150639022727563657306) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 6493974574551758274586) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 614411) (lf 900825487650652224) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 1080983764853276712) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134419) (lf 7453205256490795139080) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 1044946175230820388) (lf 1007707) (lf 1007707))) (node (node (lf 10537312389) (lf 1035913683047514136) (lf 10537312389) (lf 10537312389)) (node (lf 12953542831) (lf 8412616117599299239990) (lf 12953542831) (lf 12953542831)) (node (lf 1576312102153994270) (lf 7674512144379207122956) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162407) (lf 8191246189211708604484) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 1117002666804314136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848774) (lf 8412634137495366893632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 6125057704176870785044) (lf 131407277777123) (lf 131407277777123)) (lf 3375461))) (node (node (node (lf 1597603) (lf 102263641554984) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 100067101294632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854107422429315212) (lf 127553416159254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 7674755346455666966554) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828892453707914) (lf 1026930675532202056) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1532083) (lf 900822191598796858) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 7305658325498614562824) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 7453376409769309945894) (lf 3260675) (lf 3260675))) (node (node (lf 963870386419851398) (lf 136347495235608) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187618913386528) (lf 9150611981338590085174) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832771233) (lf 6125039685380314759180) (lf 14832771233) (lf 14832771233)) (lf 3211569)) (node (node (lf 10671579287) (lf 1080983764853276696) (lf 10671579287) (lf 10671579287)) (node (lf 4899528773) (lf 8412634141893413404744) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 8191246162823429537812) (lf 136905372803303) (lf 136905372803303)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 100067101990966) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 1035927976698888232) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 6051198663690790535176) (lf 14966989007) (lf 14966989007)) (node (lf 132507057856721) (lf 7305703374689027883040) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1433759) (lf 1080981567373705302) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 963882481986748492) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 891813890416492552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 8191264189316566958122) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 963870381587218456) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 8043681238323460374586) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7453367388276404027404) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 2617548835) (lf 837764099160358940) (lf 2617548835) (lf 2617548835)) (node (lf 114912455598217) (lf 8486529204579442917448) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609034) (lf 7305649325995941199894) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633))) (node (node (node (lf 1122313) (lf 918834388870463542) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 963880277192015912) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 7231799291609604079624) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1117019160754192486) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 7084387493895012302902) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 1044946173351772168) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 8781560002974881234992) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 900825483422728216) (lf 18143888236557) (lf 18143888236557)) (node (lf 918844288368394372) (lf 9150566947541339553850) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 7674521155976508391444) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 1351717) (lf 8855274910680699322396) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 9150611993433217990732) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194667) (lf 127555698081814) (lf 7584194667) (lf 7584194667)) (lf 85771235328024)))) (node (node (node (node (lf 1138821) (lf 136348770959384) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 8633995046589074866204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082829) (lf 9150639028225121796196) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 7674566195271317061658) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 1026926277217255488) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 1080990361923141672) (lf 132503030849709) (lf 132503030849709)) (node (lf 761877) (lf 6493992579054663139336) (lf 761877) (lf 761877)) (node (lf 892989) (lf 7231916401692590342182) (lf 892989) (lf 892989))) (node (node (lf 47832447000599) (lf 11543052312) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581231) (lf 8633995060882726027318) (lf 1581231) (lf 1581231)) (node (lf 14967038159) (lf 6493929530858903093260) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 1044949475913236548) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489035404) (lf 1053954470104891416) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 8634040102376557953088) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 7453232284685629177876) (lf 131407277777063) (lf 131407277777063)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 112159246352424) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 112161729380392) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 5460866824533992112136) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946225) (lf 6125057710773940551712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 385041) (lf 1080973871060746312) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 1116994973712973882) (lf 12282388627) (lf 12282388627)) (node (lf 122060220711062) (lf 1044926382142177288) (lf 122060220711062) (lf 122060220711062)) (node (lf 3350935) (lf 8191264187117543702566) (lf 3350935) (lf 3350935))) (node (node (lf 1677910037) (lf 109962706092056) (lf 1677910037) (lf 1677910037)) (node (lf 106115288670369) (lf 9150639002936354357302) (lf 106115288670369) (lf 106115288670369)) (node (lf 14899871904) (lf 7453205258689818394636) (lf 14899871904) (lf 14899871904)) (lf 3408183)) (node (node (lf 14966579351) (lf 1080990361923141656) (lf 14966579351) (lf 14966579351)) (node (lf 4899528713) (lf 9150503904843137646664) (lf 4899528713) (lf 4899528713)) (node (lf 132506789388489) (lf 1044946174157078548) (lf 132506789388489) (lf 132506789388489)) (lf 3441009))) (node (node (node (lf 11074183301) (lf 109962706640968) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 864793387331960872) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 7231790284410349322248) (lf 16040714443) (lf 16040714443)) (node (lf 1085498367919587536) (lf 891813892027105312) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140957193) (lf 1080983766396960858) (lf 1140957193) (lf 1140957193)) (node (lf 12416639155) (lf 981902378054402134) (lf 12416639155) (lf 12416639155)) (node (lf 122610379350219) (lf 7305793433487435923464) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 909828291610361904) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 1080963973643681816) (lf 102815008792731) (lf 102815008792731)) (node (lf 42336097181763) (lf 8855337977568157040698) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 7674755338759085572108) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 6644097059) (lf 1116987276057837596) (lf 6644097059) (lf 6644097059)) (node (lf 936859236700815496) (lf 8634112164368642523208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900334283) (lf 7305658333195195957270) (lf 130307900334283) (lf 130307900334283)) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 1053942377423388726) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040468655) (lf 1117002666804314152) (lf 16040468655) (lf 16040468655)) (node (lf 14027432137) (lf 1044917586049024008) (lf 14027432137) (lf 14027432137)) (node (lf 8121147495) (lf 7674593222366639472676) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1117024658043895920) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487963) (lf 8855274924974350483510) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755165) (lf 1044957168468213768) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 909835988728627270) (lf 3195163) (lf 3195163))) (node (node (lf 51129237069837) (lf 1026926274868150296) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026932878649892996) (lf 9150620990736868098106) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1044961022799544484) (lf 7231817312605183361044) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490133)) (node (node (lf 10773348921001831055364) (lf 7896071240443822080028) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314768067) (lf 9150639015030982262860) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194637) (lf 1044942875756363798) (lf 7584194637) (lf 7584194637)) (lf 100064618266648))))) (node (node (node (node (node (lf 90117) (lf 109960223064088) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 9150449837458353291292) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 8855473100950141190230) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 7674755344256643710998) (lf 15906726061) (lf 15906726061))) (node (node (lf 9195012228) (lf 1116992772475125814) (lf 9195012228) (lf 9195012228)) (node (lf 16040452263) (lf 981902372551442472) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 6493947543058389352456) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7305703376888051138596) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 837755296490422296) (lf 12013756563) (lf 12013756563)) (node (lf 12550824107) (lf 8486367065097252634678) (lf 12550824107) (lf 12550824107)) (node (lf 1810589) (lf 6124985642184786214924) (lf 1810589) (lf 1810589)) (node (lf 3391773) (lf 999910180299456586) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 918844280247222296) (lf 88521223397517) (lf 88521223397517)) (node (lf 47834057990211) (lf 7896107289032050409536) (lf 47834057990211) (lf 47834057990211)) (node (lf 65428391780423) (lf 6125039689778361270292) (lf 65428391780423) (lf 65428391780423)) (lf 3473755))) (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 9150666053121420951658) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194347) (lf 7453250302382673575962) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474035109892) (lf 1116998269764829248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1080969475564880044) (lf 864791195556511798) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376054855) (lf 7674584199774221926408) (lf 6376054855) (lf 6376054855)) (node (lf 1958111) (lf 8781442903887011250214) (lf 1958111) (lf 1958111))) (node (node (lf 84023517546408279848181766) (lf 112155286634520) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499311) (lf 8634040096878999814198) (lf 1499311) (lf 1499311)) (node (lf 14967070935) (lf 6051225687487578062860) (lf 14967070935) (lf 14967070935)) (node (lf 3162411) (lf 8191291226307494019142) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 1035945568885194776) (lf 2080595991) (lf 2080595991)) (node (lf 7896134315035445444742) (lf 9150611986836148224064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071984270166999206) (lf 909828289731313684) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 126453166161960) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 131952938975272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 7231754255613330292744) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792527724592) (lf 6494001599448057430048) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 81605370723245044590002182) (lf 1053954472319729740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12013838485) (lf 963880282963492936) (lf 12013838485) (lf 12013838485)) (node (lf 5839069209) (lf 7231916385199915925512) (lf 5839069209) (lf 5839069209)) (node (lf 3211529) (lf 1044931881982099498) (lf 3211529) (lf 3211529))) (node (node (lf 2214797333) (lf 128654404042776) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 8043645209526441345082) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 7453250294686092181516) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 87045020344130017658339344) (lf 94568469299228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614661) (lf 8855401035659521736776) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 6493974572352735019030) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391859))) (node (node (node (lf 188423) (lf 125355869429860) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 900825483422728232) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523156041) (lf 1044916486537379848) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007735) (lf 7453376406470775062560) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 1053967666190827620) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 1080989266438127716) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 8781532959386884407304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 7453376415266868084784) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 963872580610506776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6778593349) (lf 8043744288718243676218) (lf 6778593349) (lf 6778593349)) (node (lf 130307766132963) (lf 6051207677487115059220) (lf 130307766132963) (lf 130307766132963)) (lf 3195211)) (node (node (lf 15235063971) (lf 8855256896282189807644) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 9150666034429723279432) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207851638955) (lf 7305703369191469744150) (lf 129207851638955) (lf 129207851638955)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 125353386082328) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 8412616103305648078876) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 9150612001129799385178) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1044957169407737878) (lf 15906676941) (lf 15906676941))) (node (node (lf 106507) (lf 1080966174479351866) (lf 106507) (lf 106507)) (node (lf 35737416572945) (lf 1117010363385823272) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107619411) (lf 6493974564656153624584) (lf 6107619411) (lf 6107619411)) (node (lf 16712007864) (lf 127555698196516) (lf 16712007864) (lf 16712007864))) (node (node (lf 1946361877) (lf 963856087935844376) (lf 1946361877) (lf 1946361877)) (node (lf 4362575931) (lf 7527172402059630149686) (lf 4362575931) (lf 4362575931)) (node (lf 1576312102422495310) (lf 7231790286609372577804) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3277089) (lf 130857454469230) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682645) (lf 1035937872303685656) (lf 121506840682645) (lf 121506840682645)) (node (lf 98530627489893313900199942) (lf 8633977051981774651456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 7453205263087864905748) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163))) (node (node (node (lf 1597579) (lf 11543830568) (lf 1597579) (lf 1597579)) (node (lf 1333091880732491784) (lf 9150620974244193681436) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854109071898132676) (lf 675621316220600340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943847) (lf 1044942876024799258) (lf 16040943847) (lf 16040943847))) (node (node (lf 774704907278172292) (lf 918844284475113544) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3959840803) (lf 1080963977670688822) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 126450682626072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187618913386528) (lf 8855419040162426601526) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967087313) (lf 7453178237092054122508) (lf 14967087313) (lf 14967087313)) (lf 3309867)) (node (node (lf 10805829783) (lf 1026940568519524376) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489704943750) (lf 9150666030031676768320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 1044942875622146068) (lf 132506789404901) (lf 132506789404901)) (lf 3457387))) (node (node (node (lf 9463472261) (lf 131950724382760) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 963870381587218472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465414) (lf 5534689829625983565832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 7305676353091263610912) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302663) (lf 1026938371845161046) (lf 1302663) (lf 1302663)) (node (lf 11946721428) (lf 1053952275511066696) (lf 11946721428) (lf 11946721428)) (node (lf 991257) (lf 1044931879700398088) (lf 991257) (lf 991257)) (node (lf 3326217) (lf 7453376411968333201450) (lf 3326217) (lf 3326217))) (node (node (lf 50029725442067) (lf 864791188308672536) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 909828289194442764) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 12953329823) (lf 1053928081825529884) (lf 12953329823) (lf 12953329823)) (node (lf 114912455614601) (lf 8634058121173113978952) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1044923084546768918) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 1237127) (lf 136350985707640) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 1080969471201902632) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 6124994647185017716744) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007667) (lf 8191264183819008819232) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 1053968765970890854) (lf 5436219409) (lf 5436219409)) (node (lf 828762948696850582) (lf 1080992564973011050) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999919527894007962) (lf 1044943974328483848) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 7674755358550294872112) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539877081226) (lf 1053944574500093976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 8486484160886587736122) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909316706469) (lf 828744804740546580) (lf 125909316706469) (lf 125909316706469)) (lf 3457359)) (node (node (lf 12013887651) (lf 7896044218846057807900) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 9150566957436944203852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062978719843958954) (lf 1044931880639922198) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 128652189450264) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 9150485866255372320796) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 9150666044325327929434) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 7231844337501482516506) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 900825487919087680) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795094032) (lf 1117012562409111592) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 1044923083607244808) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 8781559996377811468324) (lf 1007675) (lf 1007675))) (node (node (lf 85771907383428) (lf 1053928081825431576) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953542815) (lf 8633977046484216512566) (lf 12953542815) (lf 12953542815)) (node (lf 14967070935) (lf 8191020978444014092300) (lf 14967070935) (lf 14967070935)) (node (lf 3211559) (lf 1044943978355015748) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084564) (lf 963882476215304216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 8855355995265201438784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643271) (lf 6493992585651732906004) (lf 128108608643271) (lf 128108608643271)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 105562176487464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380318601226) (lf 102266124582952) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8707854109071898083468) (lf 909815093914058784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 8191264180520473935898) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 1035937874518523976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466531) (lf 918836590108311610) (lf 1466531) (lf 1466531)) (node (lf 122060220809414) (lf 7453232278088559411208) (lf 122060220809414) (lf 122060220809414)) (node (lf 3293443) (lf 7674737338654227218470) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 100067101294616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526449) (lf 8855473083357955145782) (lf 12953526449) (lf 12953526449)) (node (lf 14899970256) (lf 6493974566855176880140) (lf 14899970256) (lf 14899970256)) (lf 3244337)) (node (node (lf 1302683) (lf 1035953265466703896) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 8486421118188385828936) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1044943975133790228) (lf 132506789404873) (lf 132506789404873)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 102266125246522) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1053942375476805672) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 6124985639985762959368) (lf 16040730831) (lf 16040730831)) (node (lf 132507057856689) (lf 7453277327278972731424) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695903) (lf 1080981567642140758) (lf 1695903) (lf 1695903)) (node (lf 1396180759362289702) (lf 1026932876770050124) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 104576584825608357357961290) (lf 909828288926007304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260685) (lf 1044946175633473578) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 981884780365135896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 8412616119798322495546) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7453376395475658784780) (lf 15772442819) (lf 15772442819)) (lf 3547567)) (node (node (lf 2885984291) (lf 864785696924631068) (lf 2885984291) (lf 2885984291)) (node (lf 128106595131529) (lf 8634103157169387765832) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261609002) (lf 7453223278585886048278) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 963870384875814966) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879702699) (lf 1026930672914726952) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 7305586267904576503816) (lf 14027448521) (lf 14027448521)) (node (lf 1859763) (lf 7231871364596804927524) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1080992562489983082) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 8043618185729653817398) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 8781559980984648679432) (lf 6241869853) (lf 6241869853)) (node (lf 3293463) (lf 909834889216999492) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 918839882200645656) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 8855464078357723643962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 8781325800401094754324) (lf 130307497435301) (lf 130307497435301)) (lf 3342673)) (node (node (lf 55528088969221) (lf 9150422815860589019164) (lf 55528088969221) (lf 55528088969221)) (node (lf 129206375243971) (lf 8855473095452583051340) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742821) (lf 7305793441184017317910) (lf 7315742821) (lf 7315742821)) (lf 9060024344)))) (node (node (node (node (lf 1204357) (lf 94568470110236) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 9150503880653881835548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 9150666049822886068324) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521126143666798638) (lf 6125057707475405668378) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1155085) (lf 1035933476472012864) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 1117019159478976552) (lf 132504104607919) (lf 132504104607919)) (node (lf 565269) (lf 828752500516749320) (lf 565269) (lf 565269)) (node (lf 761917) (lf 7305703377987562766374) (lf 761917) (lf 761917))) (node (node (lf 47832447049751) (lf 100059182333976) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581215) (lf 8855355989767643299894) (lf 1581215) (lf 1581215)) (node (lf 1827031) (lf 7231799293808627335180) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 1044957172494745668) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 1080976068271767576) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 9150548936441364922432) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 1044926382947483668) (lf 128108608413863) (lf 128108608413863)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 117656804573224) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 117659287601192) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 5682227753418909384712) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 6493992592248802672672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647185) (lf 1117002667811340360) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 900825490133680192) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 6494019600652427411464) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 1044946175365038118) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 112161729380376) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115221553312) (lf 9150666024534118629430) (lf 106115221553312) (lf 106115221553312)) (node (lf 14765654176) (lf 7674566187574735667212) (lf 14765654176) (lf 14765654176)) (lf 3424567)) (node (node (lf 1826975) (lf 1117019159478976536) (lf 1826975) (lf 1826975)) (node (lf 5436416069) (lf 8043744296414825070664) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 8781559987581718446100) (lf 136904835899593) (lf 136904835899593)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 112161729896524) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 963872580610506792) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919587504) (lf 909828290536620064) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731789) (lf 1080983766665396314) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1080981569856733270) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 7453367386077380771848) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 127555698294832) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 1116992771199516696) (lf 120407194837147) (lf 120407194837147)) (node (lf 5167947843) (lf 9150485882748046737466) (lf 5167947843) (lf 5167947843)) (node (lf 1603340847750594628) (lf 8191264172823892541452) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3227975)) (node (node (lf 6644129827) (lf 6863008536317934354460) (lf 6644129827) (lf 6644129827)) (node (lf 1044945627757707400) (lf 8855473093253559795784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900137643) (lf 7453232285785140805654) (lf 130307900137643) (lf 130307900137643)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 1053942377691824182) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452199) (lf 963882476215304232) (lf 11745452199) (lf 11745452199)) (node (lf 132505178579145) (lf 8781325793804024987656) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147479) (lf 1044926384021225508) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1117024658312331376) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 9150422830154240180278) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810651) (lf 5534689831825006821388) (lf 1810651) (lf 1810651)) (node (lf 3244315) (lf 936857586492899398) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 1035933474257109016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 8855491099955487916090) (lf 1630279) (lf 1630279)) (node (lf 1062975421309026468) (lf 7305604288900155785236) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277145)) (node (node (lf 11611185315) (lf 8412580074508629049372) (lf 11611185315) (lf 11611185315)) (node (lf 8043708269824413548682) (lf 9150666036628746534988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 7453376400973216923670) (lf 7315693645) (lf 7315693645)) (lf 100064886702104))))) (node (node (node (node (node (lf 155653) (lf 112159246352408) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 7527172387765978988572) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 9150621006130030886998) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 8191264178321450680342) (lf 16175177957) (lf 16175177957))) (node (node (lf 109960357789828) (lf 900822189384204346) (lf 109960357789828) (lf 109960357789828)) (node (lf 1958063) (lf 1026938369496236072) (lf 1958063) (lf 1958063)) (node (lf 712787) (lf 7453178234893030866952) (lf 712787) (lf 712787)) (node (lf 2039929) (lf 7453277329477995986980) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 864776894657298456) (lf 14161240211) (lf 14161240211)) (node (lf 12550824091) (lf 8633941017687197483062) (lf 12550824091) (lf 12550824091)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 127556906319946) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 963880277192015896) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151012419) (lf 8043681241621995257920) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029808136231) (lf 6493974571253223391252) (lf 61029808136231) (lf 61029808136231)) (lf 3490139))) (node (node (node (lf 1597575) (lf 1053928084040663068) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 9150566931048665137180) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 675614719150833672) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 7453277323980437848090) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 1116998270033264704) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685166) (lf 900819992575541302) (lf 131954281685166) (lf 131954281685166)) (node (lf 6376054807) (lf 8191093033839028895752) (lf 6376054807) (lf 6376054807)) (node (lf 1949918) (lf 891813892429758502) (lf 1949918) (lf 1949918))) (node (node (lf 84023517546408279781031942) (lf 117653515862040) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499295) (lf 8855401025763917086774) (lf 1499295) (lf 1499295)) (node (lf 14967070927) (lf 6125012663782550487052) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 1044949476047454278) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 1053959967663112216) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 8855473088855513284672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1044962122311188646) (lf 7305793440084505690132) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3359083))) (node (node (node (lf 2483200005) (lf 128651921014824) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 136350985551912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107241) (lf 7305658338692754096160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302667) (lf 1080976069815566412) (lf 1302667) (lf 1302667)) (node (lf 12416491669) (lf 981894681473007688) (lf 12416491669) (lf 12416491669)) (node (lf 8120885273) (lf 7305703361494888349704) (lf 8120885273) (lf 8120885273)) (node (lf 3227913) (lf 909828291207708714) (lf 3227913) (lf 3227913))) (node (node (lf 1677893641) (lf 131952938975256) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 8412580091001303466042) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7453277316283856453644) (lf 15504023779) (lf 15504023779)) (lf 3522875)) (node (node (lf 10625473221738958618640) (lf 837755296490520604) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 128106595147973) (lf 9150548940839411433544) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 828750302432985110) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424627))) (node (node (node (lf 319495) (lf 128654404313194) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 918839882200645672) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 8781316786604770230280) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 7674737335355692335136) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1080989263955099748) (lf 5435957257) (lf 5435957257)) (node (lf 12282388647) (lf 1117018063457157220) (lf 12282388647) (lf 12282388647)) (node (lf 999920078253867162) (lf 7453376393276635529224) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 7674737344151785357360) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 981886979388424216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778626117) (lf 8412679170193105797178) (lf 6778626117) (lf 6778626117)) (node (lf 128108474425541) (lf 6124994653782087483412) (lf 128108474425541) (lf 128108474425541)) (lf 3244363)) (node (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 8412679180088710447180) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 7453277321781414592534) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 125353654517784) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 8486403079600620503068) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688581) (lf 8855473103149164445786) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676909) (lf 6051252716781923729434) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 1116994970222804999) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 1035947767908483112) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 828750301493461000) (lf 14698602707) (lf 14698602707)) (node (lf 2039992) (lf 7674737337554715590692) (lf 2039992) (lf 2039992))) (node (node (lf 10182728842672787832836) (lf 981870486713761816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094124061) (lf 7896107283534492270646) (lf 4094124061) (lf 4094124061)) (node (lf 12913148743045081579550) (lf 7305577262904345001996) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195173) (lf 7453376426261984362564) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 1053952271081603096) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 8855337980866691924032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 7674566191972782178324) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342687))) (node (node (node (lf 1335443) (lf 11543863336) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9150638988642703196188) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 738672810515529750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943823) (lf 7453376403172240179226) (lf 16040943823) (lf 16040943823))) (node (node (lf 918820095354028164) (lf 963880280480464968) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959840787) (lf 1116992774689718326) (lf 3959840787) (lf 3959840787)) (node (lf 65426780905495) (lf 828753600028393480) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 7453367402570055188518) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 128649974317080) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223011888) (lf 9150566945342316298294) (lf 175926223011888) (lf 175926223011888)) (node (lf 14967087265) (lf 7674539165976971395084) (lf 14967087265) (lf 14967087265)) (lf 3326251)) (node (node (lf 1319071) (lf 1035947767908483096) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 7896125307828606435400) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 7453376399873705295892) (lf 136904835916005) (lf 136904835916005)) (lf 3162479))) (node (node (node (lf 10000343173) (lf 136348502523944) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 981884780365135912) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 5682263782215928414216) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074417) (lf 7453250305681208459296) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433735) (lf 1035945571099918422) (lf 1433735) (lf 1433735)) (node (lf 12349374612) (lf 1080973873275338824) (lf 12349374612) (lf 12349374612)) (node (lf 1549304248285069336) (lf 8781442887394336833544) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3178765) (lf 7674737340853250474026) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 900819985864507416) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 7527172404258653405242) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 936849886958714892) (lf 15772475619) (lf 15772475619)) (lf 3440961)) (node (node (lf 12953329821) (lf 1080949679992406044) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147913) (lf 8855419050058031251528) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564976683) (lf 6125057705276382412822) (lf 59930564976683) (lf 59930564976683)) (lf 3375481))) (node (node (node (lf 1368199) (lf 837769595577647158) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1116998268757737512) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540220432) (lf 6493929528659879837704) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 811059) (lf 1044946174962384928) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1080990363466727526) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1117021361992040554) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 7674755336560062316552) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 8191264192615101841456) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 1080966172666970136) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 8634058113476532584506) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132933) (lf 7305586274501646270484) (lf 130307766132933) (lf 130307766132933)) (lf 3178833)) (node (node (lf 15235113123) (lf 8043618171436002656284) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8634103159368411021388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 891813891356016662) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060024331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8043699236229295472668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 9150621013826612281444) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 7305631313796454940698) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 918839886160166976) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 1080989262411497512) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569875) (lf 6125057697579801018376) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 7453250308979743342630) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 1080949679992307736) (lf 1237015) (lf 1237015)) (node (lf 1581243) (lf 8855337975369133785142) (lf 1581243) (lf 1581243)) (node (lf 14967070927) (lf 1044916486805815308) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 8781541999571487998020) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084556) (lf 1026932871938015256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113812943986883) (lf 9150503900445091135552) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608643239) (lf 7453223277486374420500) (lf 128108608643239) (lf 128108608643239)) (lf 3424613))) (node (node (node (lf 1089541) (lf 109960223064104) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 105564659515432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 909818392448942118) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1044946174559731738) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 139275) (lf 1053952273296474184) (lf 139275) (lf 139275)) (node (lf 1466515) (lf 963872586382098490) (lf 1466515) (lf 1466515)) (node (lf 122060220809366) (lf 7674593206973476683784) (lf 122060220809366) (lf 122060220809366)) (node (lf 3318163) (lf 1044943976341749798) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 102266124582936) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526433) (lf 9150620988537844842550) (lf 12953526433) (lf 12953526433)) (node (lf 14899970208) (lf 7231844329804901122060) (lf 14899970208) (lf 14899970208)) (lf 3309873)) (node (node (lf 14966579355) (lf 1080989262411497496) (lf 14966579355) (lf 14966579355)) (node (lf 5436416071) (lf 8633995070778330677320) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 7674755343157132083220) (lf 136904835915977) (lf 136904835915977)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 105564660097088) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 1080963973643681832) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 6493920521460625080328) (lf 13893198023) (lf 13893198023)) (node (lf 132507057660081) (lf 7674638256163890004000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695919) (lf 1117010364392734806) (lf 1695919) (lf 1695919)) (node (lf 1396180759362289686) (lf 1035940076024807500) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 104576584825608357357961242) (lf 936849886690279432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 8781559999676346351658) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 8486403096093294919738) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7674737324360576057356) (lf 15772442787) (lf 15772442787)) (lf 3227973)) (node (node (lf 2886000675) (lf 900814493943660572) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 8855464086054305038408) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288167125515646877738) (lf 6494001593950499291158) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 1026920779927552054) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702695) (lf 1053952271081603112) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595529) (lf 7453160220494521352200) (lf 132505178595529) (lf 132505178595529)) (node (lf 1728691) (lf 7305658340891777351716) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1080992562758418538) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8486340043499488362550) (lf 136352328261814) (lf 136352328261814)) (node (lf 761933) (lf 8191291192222633558024) (lf 761933) (lf 761933)) (node (lf 3326231) (lf 936856486981271620) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069845) (lf 963875879145439256) (lf 51129237069845) (lf 51129237069845)) (node (lf 1026930679425286276) (lf 9150611983537613340730) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1062977070778040516) (lf 6051225691885624573972) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375445)) (node (node (lf 1315073083908046852) (lf 7379562406379015110684) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129207314784459) (lf 9150621000632472748108) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742797) (lf 7453367393773962166294) (lf 7315742797) (lf 7315742797)) (lf 11543830552)))) (node (node (node (node (lf 1335429) (lf 819740903416971292) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 8043744272225569259548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 8855491124144743727206) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503521126143398363182) (lf 6493992588950267789338) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9887580933094851559428) (lf 1053947874981527616) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132504104607917) (lf 1117021358502264872) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531274456344330260) (lf 7231862342004387381256) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 1711434935858593852) (lf 7453277330577507614758) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 84022336846697872777953286) (lf 102258474024984) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532087) (lf 9150503894947532996662) (lf 1532087) (lf 1532087)) (node (lf 14967038111) (lf 7305586270103599759372) (lf 14967038111) (lf 14967038111)) (node (lf 3375401) (lf 1071984267817238596) (lf 3375401) (lf 3375401))) (node (node (lf 2214846491) (lf 1117004865827602456) (lf 2214846491) (lf 2214846491)) (node (lf 127008023060679) (lf 9150566950839874437184) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 7453250299084138692628) (lf 131407143526599) (lf 131407143526599)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 125353386082344) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 119858310889512) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 5903588682303826657288) (lf 7449747535) (lf 7449747535)) (node (lf 62129722499121) (lf 7305649331493499338784) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 385055) (lf 1117002668079775816) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 963875884916981824) (lf 12550824083) (lf 12550824083)) (node (lf 712777) (lf 7231889363602151653384) (lf 712777) (lf 712777)) (node (lf 3547567) (lf 8781559997477323096102) (lf 3547567) (lf 3547567))) (node (node (lf 2214797335) (lf 117659287601176) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 7379562422871689527354) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7453223273088327909388) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 1318945) (lf 1080992560946429976) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 8412679177889687191624) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 6493947550754970746902) (lf 136905372803273) (lf 136905372803273)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 117659288002646) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 981886979388424232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 7453151213295266594824) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919390896) (lf 7305793446681575456800) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 1117012563415990362) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1117010366875762774) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 7674728314962298044424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7305793455477668479024) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 864793387331960856) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505150531) (lf 8043699252721969889338) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603340847750594596) (lf 1044946173620207628) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3260743)) (node (node (lf 11208532131) (lf 7084369465202851627036) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747592) (lf 9150620998433449492552) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411962059) (lf 8191102048734865047574) (lf 131407411962059) (lf 131407411962059)) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 1080963975187660854) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433771) (lf 1026932871938015272) (lf 1433771) (lf 1433771)) (node (lf 16174948557) (lf 5903651732698609958920) (lf 16174948557) (lf 16174948557)) (node (lf 8121147447) (lf 7453250307880231714852) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 85764591550488) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 7379562420672666271798) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 5682263784414951669772) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 999907981276201030) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663781805736280084) (lf 1053947873035026456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 43435608825923) (lf 9150639005135377612858) (lf 43435608825923) (lf 43435608825923)) (node (lf 1062977070777794724) (lf 7453178241490100633620) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359067)) (node (node (lf 125905692565667) (lf 8486367050803601473564) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634004080183119200394) (lf 9150566962934502342742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 7674737329858134196246) (lf 16175177963) (lf 16175177963)) (lf 102263641554968))))) (node (node (node (node (node (lf 286725) (lf 117656804573208) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 7896107269240841109532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9150639020528540401750) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 1044946174291296278) (lf 16175177933) (lf 16175177933))) (node (node (lf 109960357789828) (lf 1026922978950807610) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 1053959967663112232) (lf 1450033) (lf 1450033)) (node (lf 745555) (lf 6051252706886319079432) (lf 745555) (lf 745555)) (node (lf 25233924214) (lf 1044931881579446308) (lf 25233924214) (lf 25233924214))) (node (node (lf 7748434236364146507923) (lf 900805692213133336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 8855301946572114755638) (lf 12550758555) (lf 12550758555)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1071967774337515594) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230805) (lf 981894675969933336) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687883331) (lf 8412616123096857378880) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427854647335) (lf 7231844334202947633172) (lf 65427854647335) (lf 65427854647335)) (lf 3162463))) (node (node (node (lf 1204363) (lf 1080949681804935196) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 8634103132980131954716) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 909801899774525448) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 909828290133966874) (lf 16175194319) (lf 16175194319))) (node (node (lf 112711552835717) (lf 918844280247222279) (lf 112711552835717) (lf 112711552835717)) (node (lf 131954281685164) (lf 918834391085056054) (lf 131954281685164) (lf 131954281685164)) (node (lf 5839052823) (lf 1044925282630533128) (lf 5839052823) (lf 5839052823)) (node (lf 3162371) (lf 909828290939273254) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 119852807553048) (lf 118209782145171) (lf 118209782145171)) (node (lf 864793395251757214) (lf 9150548930943806783542) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 14967038159) (lf 7231817308207136849932) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 1044957172628963398) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 1080981565829988376) (lf 6375596055) (lf 6375596055)) (node (lf 8486466154191170060422) (lf 9150620994035402981440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071984270166769830) (lf 7453367392674450538516) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3391851))) (node (node (node (lf 4630683653) (lf 128652189450280) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 900819985864507432) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 7674476113383164837896) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107217) (lf 7453232291282698944544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1433739) (lf 1080976070084001868) (lf 1433739) (lf 1433739)) (node (lf 12349489316) (lf 1026930677746794568) (lf 12349489316) (lf 12349489316)) (node (lf 991305) (lf 7453277314084833198088) (lf 991305) (lf 991305)) (node (lf 3260681) (lf 127555698245674) (lf 3260681) (lf 3260681))) (node (node (lf 2214797321) (lf 136350985551896) (lf 2214797321) (lf 2214797321)) (node (lf 13624713411) (lf 8486367067296275890234) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 1044931879968833548) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 10625612834976808763408) (lf 864776894657396764) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 110514274869385) (lf 8412697192288196706376) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465800) (lf 7305631311597431685142) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473779))) (node (node (node (lf 581639) (lf 131952939163760) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1026926274868150312) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 5903633718300100444168) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 1044943975939096608) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 12282388631) (lf 1080990365949755494) (lf 12282388631) (lf 12282388631)) (node (lf 999920078253801626) (lf 7674737322161552801800) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 8191246178216592326704) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539944263818) (lf 1026922976333217816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681079912863791333380) (lf 9150548933142830039098) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 6272568606372032331796) (lf 128108474425509) (lf 128108474425509)) (lf 3342667)) (node (node (lf 12013854883) (lf 7379535384781250838556) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 9150548943038434689100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690218) (lf 7674638250666331865110) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 126452897726488) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 8633977032190565351452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 9150621008329054142554) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 6125039693076896153626) (lf 15906480301) (lf 15906480301))) (node (node (lf 352267) (lf 1116994971498381370) (lf 352267) (lf 352267)) (node (lf 62126769446929) (lf 1053962166686400552) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134467) (lf 7231844327605877866504) (lf 14430134467) (lf 14430134467)) (node (lf 1007723) (lf 7674755351953225105444) (lf 1007723) (lf 1007723))) (node (node (lf 10537312403) (lf 1026906483658555416) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 8043681236124437119030) (lf 4362575901) (lf 4362575901)) (node (lf 1576312102422429726) (lf 7453151215494289850380) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227941) (lf 7674737355146901635140) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 1080973869248479256) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 9150485886046581620800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012120989734) (lf 1044923084412551188) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3514795))) (node (node (node (lf 1597587) (lf 100064618266664) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 9150666010240467468316) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707800064226900869260) (lf 792716006044074006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 7674737332057157451802) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891447050372) (lf 981894679258415176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499315) (lf 864793394579767354) (lf 1499315) (lf 1499315)) (node (lf 122609976631495) (lf 7231871349203642138632) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 7674728331454972461094) (lf 3252619) (lf 3252619))) (node (node (lf 963870385950048390) (lf 131948911853592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223011872) (lf 8855464076158700388406) (lf 175926223011872) (lf 175926223011872)) (node (lf 14966988961) (lf 6051252709085342334988) (lf 14966988961) (lf 14966988961)) (lf 3178801)) (node (node (lf 14966595743) (lf 1053962166686400536) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 8043699260418551283784) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608659657) (lf 7674737328758622568468) (lf 128108608659657) (lf 128108608659657)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 136348770959400) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1026920777309929512) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 5903624711100845686792) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 7231916398394055458848) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695879) (lf 1053959969609433174) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1117002670294368328) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 882806691161735176) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7674755355251759988778) (lf 3195149) (lf 3195149))) (node (node (lf 32437673615379) (lf 918834384642424856) (lf 32437673615379) (lf 32437673615379)) (node (lf 14161600707) (lf 7896107285733515526202) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7305793435686459179020) (lf 15504007363) (lf 15504007363)) (lf 3473729)) (node (node (lf 105563922088092) (lf 1116978477548240924) (lf 105563922088092) (lf 105563922088092)) (node (lf 128107132035269) (lf 9150566955237920948296) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 6493992586751244533782) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 1630343) (lf 864791193073483830) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 918844280247222312) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540187664) (lf 828744803935240200) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13651140118577370775602) (lf 8781559994178788212768) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1543675923) (lf 1080990363735162982) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1117024660526923888) (lf 16711622839) (lf 16711622839)) (node (lf 761947) (lf 8191264170624869285896) (lf 761947) (lf 761947)) (node (lf 3227927) (lf 1044946176036126768) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 1116994970222805016) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878649893058) (lf 8855419042361449857082) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307766132901) (lf 7453160227091591118868) (lf 130307766132901) (lf 130307766132901)) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 8412553052910864777244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 8855464088253328293964) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 909828289865531414) (lf 1941613) (lf 1941613)) (lf 85770966892568)))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 8412634117704157593628) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 8855491123045232099428) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666995246) (lf 7453205266386399789082) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1400971) (lf 963875882433953856) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 1117018059967332392) (lf 106114751783085) (lf 106114751783085)) (node (lf 981902380672499858) (lf 6272631650169745866760) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007677) (lf 828759099599880230) (lf 1007677) (lf 1007677))) (node (node (lf 30238650343447) (lf 1116978477548142616) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581239) (lf 9150485880549023481910) (lf 1581239) (lf 1581239)) (node (lf 1827035) (lf 8781316788803793485836) (lf 1827035) (lf 1827035)) (node (lf 3260711) (lf 1044946177378304068) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 1035940071326973976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007083520195) (lf 8043744292016778559552) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 6494001592850987663380) (lf 131407277777095) (lf 131407277777095)) (lf 3457381))) (node (node (node (lf 872488965) (lf 109960491499560) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 109962706092072) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 111063023444042) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 8781559990880253329434) (lf 1974385) (lf 1974385))) (node (node (lf 253969) (lf 1080973870792310856) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 1080966176693944378) (lf 12282388643) (lf 12282388643)) (node (lf 118211594469526) (lf 8191102041038283653128) (lf 118211594469526) (lf 118211594469526)) (node (lf 3326211) (lf 7674755353052736733222) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 105564659515416) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460897) (lf 8855491097756464660534) (lf 12953460897) (lf 12953460897)) (node (lf 122060556337312) (lf 7305631306099873546252) (lf 122060556337312) (lf 122060556337312)) (lf 3359031)) (node (node (lf 1302679) (lf 1117018059967332376) (lf 1302679) (lf 1302679)) (node (lf 44535120453641) (lf 8855355999663247949896) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803301) (lf 8191264177221939052564) (lf 136905372803301) (lf 136905372803301)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 109962706608200) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1116992771199516712) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 132506789224625) (lf 1044931881311010848) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927837191354269830) (lf 1117010364661170262) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 11437512780695877238806) (lf 1080976072298594380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 127555697967112) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 891813893100847152) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 1053942375476805656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 8633977048683239768122) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 8191246158425383026700) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439)) (node (node (lf 3422871587) (lf 981879287236476956) (lf 3422871587) (lf 3422871587)) (node (lf 1044949476249747652) (lf 9150611991234194735176) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407546245291) (lf 7231871356900223533078) (lf 131407546245291) (lf 131407546245291)) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 1035927979182309430) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450159) (lf 1080973869248479272) (lf 1450159) (lf 1450159)) (node (lf 16174948559) (lf 7674521149379438624776) (lf 16174948559) (lf 16174948559)) (node (lf 15168323762) (lf 7453232293481722200100) (lf 15168323762) (lf 15168323762))) (node (node (lf 10403094675) (lf 1117021359777448042) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8633913996089433210934) (lf 1531963) (lf 1531963)) (node (lf 761885) (lf 1044949471886704648) (lf 761885) (lf 761885)) (node (lf 3162395) (lf 127556503666756) (lf 3162395) (lf 3162395))) (node (node (lf 33537051025421) (lf 981890277923356696) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026932878448541828) (lf 8855473085556978401338) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1062977070778040484) (lf 6125012668180596998164) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473749)) (node (node (lf 10773348921001831055364) (lf 7527136358968959959068) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416439491) (lf 8855491109851092566092) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584194661) (lf 7674728322658879438870) (lf 7584194661) (lf 7584194661)) (lf 11543863320)))) (node (node (node (node (lf 1597573) (lf 900805696441352220) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 8855401011470265925660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 9150639029324633423974) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503516619794991923246) (lf 7453223280784909303834) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000833945388945089052676) (lf 1080969472745799744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995961004) (lf 1117024657037197352) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 7674638259462424887334) (lf 1941725) (lf 1941725))) (node (node (lf 84023517438318590189256710) (lf 105557411561496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532079) (lf 8412679167994082541622) (lf 1532079) (lf 1532079)) (node (lf 1827023) (lf 7453160222693544607756) (lf 1827023) (lf 1827023)) (node (lf 3408169) (lf 7674755370644922777670) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 981902372551442456) (lf 2214846487) (lf 2214846487)) (node (lf 118211393151171) (lf 8486529200181396406336) (lf 118211393151171) (lf 118211393151171)) (node (lf 127008828350631) (lf 7453277320681902964756) (lf 127008828350631) (lf 127008828350631)) (lf 3408231))) (node (node (node (lf 1409392645) (lf 125353654517800) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715875) (lf 125355869110312) (lf 129204361715875) (lf 129204361715875)) (node (lf 5302214727) (lf 6124949611188743929864) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662171728) (lf 7453223284083444187168) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 647199) (lf 981896878281670732) (lf 647199) (lf 647199)) (node (lf 12416606373) (lf 1116998272247857216) (lf 12416606373) (lf 12416606373)) (node (lf 991319) (lf 7453250292487068925960) (lf 991319) (lf 991319)) (node (lf 3383707) (lf 7305703380186586021930) (lf 3383707) (lf 3383707))) (node (node (lf 1677910025) (lf 125355869110296) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 7527136375461634375738) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 35736342732825) (lf 1117021358502264856) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899512329) (lf 8486466154184659615816) (lf 4899512329) (lf 4899512329)) (node (lf 9150666052579048063176) (lf 7453178242589612261398) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539313))) (node (node (node (lf 1105927) (lf 117659288035414) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 1080966172666970152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367650955440) (lf 7453367399271520305184) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 1117012563684425818) (lf 5435957261) (lf 5435957261)) (node (lf 12416639143) (lf 1117012565899018330) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066907) (lf 8191237149027105013768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7453367408067613327408) (lf 3260687) (lf 3260687))) (node (node (lf 120409073885339) (lf 900822184887795736) (lf 120409073885339) (lf 120409073885339)) (node (lf 6778560579) (lf 8855355991966666555450) (lf 6778560579) (lf 6778560579)) (node (lf 13134568224772871192612) (lf 8781559983183671934988) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3293511)) (node (node (lf 11476967587) (lf 7379517370382741323804) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249731208) (lf 8855491107652069310536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962027) (lf 7453250300183650320406) (lf 131407411962027) (lf 131407411962027)) (lf 3391869))) (node (node (node (lf 79791760605869319544422404) (lf 1080963975456096310) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452267) (lf 1080976068271767592) (lf 16040452267) (lf 16040452267)) (node (lf 16174948553) (lf 6051225685288554807304) (lf 16174948553) (lf 16174948553)) (node (lf 7986798679) (lf 828759099465662500) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 94568469200920) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 7527136373262611120182) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853149) (lf 5903624713299868942348) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 127556637884486) (lf 3326235) (lf 3326235))) (node (node (lf 85837127663781805736230924) (lf 1080969471201902616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630151028807) (lf 9150666026733141884986) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 15369281699) (lf 8633941003393546321948) (lf 15369281699) (lf 15369281699)) (node (lf 8634058124478226456714) (lf 8855464093750886432854) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726117) (lf 8191246163922941165590) (lf 15906726117) (lf 15906726117)) (lf 102263909990424))))))
set_option maxRecDepth 524288 in
private def p29642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41bc73e507d8ae20dca377c08d20f91b6e1628e768467023c11940c38e4e1c943e587db0dde1b6c061811ea1030b146cc507f858a367a1c2c33d070a127c2bf84350a133b8c1d5c06f0755030e28480c2a0fb055c37e8234a053180c12f46fda0521bf2803ced9044a334a3b3c7470ecd1bde3ec86f69f9b022c06e804101391b660738091200e3f3436c507b81de04d408e5079805e0dda83bc095036a41a283ac1ab01ad41ce0ee8206810f01a40278086a0e3012c7b546df8dbe030a803c437200d41be0278f6aa0db0f34043506b889e035a834c45101ad419e38880a0a0c7418c095506580d604b4831c01b010541863ab86c08f7f1efc3a987510661417e37c8758a0bb05b40e74fe59fca030a7dcc26d1f71416e27c8f3ea0b31d643b1c7db0ec5415e04b827301ad0ffe04c83fea0ab018406186d90fb21b0403e80071f793f9e0618fe7023d100e04c84029ebb3d74237505380da09d406b5051877a11a2827c037014141363628726a09310dc03083432091412e0309049876e0e3236ec0c30dba1b1403e502180c200ec0e9902104691b8e37180c2a08f018409d811ea08b173c1f650438d8a1dc2357c0610d5d410636c80c29f7b3ef410847c38fc21f0c337503f8cae0a9281ec061044600ec03c4fe59fca084a81dc65705411bee7f486faa0730cfc21c8fcf802a030c7e786aaa06f1e2c39547558f961d5281ac64d1ebd40ce07a90128ec31d1c3b050318666193415247118e22030a817c6db01853d6e06184691eb61b62816c03900c203840b7807b0dcf1b9c0864fdb83ba3f6a815c06101b2027403d86c50da13ec60368fb0845f023c11747418fc21d02814c7af0e511b5e3b987470dad409e395878b0da94096129829e9ffb024c1298ffca0471f443a646b58d6a1dca810c72b002a1e2c359501f84ea086280ec6870d3a1f3c3f087de9f6309d47d8477f8fc21dfa7c4c3c909011f463e987d08dc31b84061473f8e463e2414846bf865a1afc39f501b9f6a0cea80cc20705951b9e37387db0d85405e22980d6a02701ac0db9012a02b0b140c9501385c204aa808c335039d403e11880c31f9e1c92806c7d90e45402e0ea858504291c563e587148d8b1f2c362500180ca0894800500980c6030c7f38124a00f03ac06150058fd61cfa7f7c7251fde0a4a801c04d1ec5400601c80788d9f1f6c367472f8e5e0a4a79fc66f0d3a3cfc3e04fff8aba3f0e3378fc30f213ff602a80aa9fe7023c03281d51fe608c43898ffb8fb61c927f2cfe50e293fe60e6833a9fc301947f94719833a05c4061809f0e231b643ec86cc8d73024c02580aa8d6b030c35c86e28d531c4438c86a90d6a1b043af8fe08eb71b7406146af81861b6436e86a90d5e1b043ad8fe19fc201f27fbc7cb0eb53fd638c878b0ebd3fce0ea82109fe30d0c25583929ecf013c7b34fef8fb61cc27f6c04d01053fae04c844d01ad3f8e7f180c29fd31f2c3774fe78dde3f963e586dc9fc71b7c7c2811c8e6b1ad439a4fe180120e327dac09303123ed2375c7d90dd53f7e031803b01c204ec7eec0791f6f030c7db86c09fb70a0403682df04313f663d786fc9faf0b7c1634fd58eae1c127e3cfc70e213f4e0d1811c9fa31f6438846f98fb61be23abc7d90ead3f3e3ed86da9f9b1aa438281c482cf02540b34fcb81ea04aa378c6f10f5e1c5a7e4c6eb1f8f1f643604fc58fb61b9a7e1c7eb0f813eee04b8fba9f831ad438c4fbf8096020a3d3c7e10f4d3ef638c80c30d6a1b827ddc27d048d05ae04a816a9f730754107416b81fa05aa397c0c30e5e3ede3ec86d89f6b014c0554fb380da0a047d8c1dd04313ebe036828103ba086a3ddc6410d771aec3dd408580a2021239ec09502d51af635e873c9f5b079c0f486769f5716d4344417d829a05f27d4c2af05913e9e177868c9f4b0bc4346474983c600ca35fc6bf0e913e8e3a487378fd61cda7d0c11905a91f163e2866e8efb1fac3be4f9f8b621a227cec5bd0d113e6e33787810fa61f127cccf970ced0a6e14d80d69f2f00b401785569f2b07b413f82449f2709f41214f91803600bc1b841e183c2077c1844f8f8612025c0ef827d04893d661a68f589f1b026422a834d08053e2e3888f898fb21cba000c009000a000421c83b5094e0e2c08f8f878eba3e163d786f09f070e947c0c5930ced3dfe15882c69efb032406780329ef717dc7bcc5611eef1a743ca87d30fc5078e0f081e30ced3dd6037845507453dce0d581ce9ee3117c06b4f6f81f6125a7b6c67109693dae03480828f0f1f643c34f6981ea044a219c50108653d9e03483d5010d3d9630786a09ec701a40434f6180d20f4c0434f5f86720a927aec7571eb71f643b64f59813211541fd4f578a621a827aac52b0d413d4e29686a09ea302641a38f5087a3113c03783c3068a0e92042c06907a202127a8c415089a0fea7a7c44f07960e8a7a6c48f092219d47a482c69e971a7419687df0fc21d2a7a4c20503fe00ca7a3c60f1e8b14143504f4389e21a441f285f51e83134c34e877d1e7f1fac3ee45d78bae09fc1234f3d83ca090a79dc6870aba3ce63e787938fc21e4a79bc60f1e6b14043504f338d2213c41f284d69e6311cc06b4f2f820a0592796c6710b4a1684141821893e33cb4185830f13e13cb6500830d16913cae34982a906160bfa794c20d0451) (ReplayFast.packedGroup 6 0x1c9c38782328c7303fc16444a18c163d12225cfb90de23f4a16cc28501ad08ce02281f482eb0c3c133808f065e30dc6d18def0e961d3c07881750346047c3d6902f094a129c31c863d0895076e16c8e4709423ac46598ea703b6050436d41db9d6232cc75380e7186a099c1198d3f0dd205c401b9033013a376c0ed86cc84673ac46598ebb044e08ca822c57106e908ce7538e77210208cc73b502b8dca0432756c77d09a508ce02a87e1075a0efc1dc83c104663ab20edc6eb03b640aa758c26701ce41c469f8171214e41aa374c0e71a7e05c46cc80f1007e027436886e90219128616c8e47208a128465946db9b3204ec8198dda89433a9c85b8d9920661b6c6ed42339d6e3ac42b88421068a0dca0edc0f30dd640343e5823304621a0c25082fd03b60b4c35e866e8db7099c073813b0db642e60e9803b0462413403c50b781ce06740b78141007242d603c86c721671c2c0e2504585b2391c8388d3f02e23a9c72390452066376c09e90af925a40a448c50a78082074c813c09d204e08c2822c191139640a44e142d984ce0b6469f80dd208a429c65982271cee42bc75350b1897a047a857c2c5215b0cd40d681cf2157140c0cb50a7a09636640b9803f013a1b34806823103a641ae8378e76a08b34fc06e906b1cee429c6cc8173007e027436886c520de411465950a79d4e34fc36d906b84ce010483546e78d3a1d4419742d98dce429c8058d991d4e42ac73b8055059e0b8416c90711bb632cc09b80e300723f4c75d8f850d8e01ec1d683bf07823ab475b834b0ae210841b950ab844e41c465950a78dce429c753434b86960d2433b50a980aa096405786011285429e16782e12016376c6cc90711966038c09b8039214b01e47e48fd28dcf41c465986e7044e39dc80590a5031a1a846cc805504b202bc214849b1d59429602a90a48dcf3a9c8388cb301c61b9c8058d98a14b02ac05682591e691b9e19a81ad039e05b43738ddb213f404c09880ff061241ee193828520db146c35246e7807203c409b86e700f141ae0e9823120cf1c9c828c70f03e9413e111909ea09701347b55047858a38fa7dbcfb7211541160a28078a0830b146ce502d893e0ea2815c13b1fa540868448480a017014c0c490849feb3fec1184ff39fea0e32061c1a701851cfe133873e9fe3022c8334fbd80ca3ef27f2c0651fc91c6606d87189f0701bc7c14fed811e4082354c0670d513f7e0cf8fde8fd7039482847e9887611ba3f3c09120891f96033900a8fc711047f847e181e240b23eec08b20551f6e0cf907a8fb301bc83647d380de41aa3e5c19f208d1f1621c904a8f7b022c82747b384da3fca03ec06100f901e6030807880ff018403f407b80c201ea040c0610101175634785d48ba71a3c2e945d18d1e1742269c69109a5054e0468152841f019410740a181160282051c08b014508c6047823082ab02340aa4157811a055a1c7c067071d0e36033838c813b022c04e43e981220fa21c5c06707150e4e03383928723019c1c8421580ca0852108c0650421084e0328212824b018c092411f80c6047a090c0630241048e0318122823b018c08e43e781220f9a1f5c09107d5027e045809e846b023c11a43ed81220fb217fc69305fd135e34884d689ab1a4426a43018d260c023d8c06b1fd91ebe3e987c48f431f4c3d0473b8fa61cea3cac7d30f291eb63f087dc8e071f8438146ad8f961ab2387c7cb0e1d1ba63e586e88f1f1f6482046a78fb21a9a3a9c7d90f591d463a987508e8b1d4c3a247218ea61c823c2c78f0f091de63c787788ed31e3c3b4444b8f7a112a3d5c7bd0f551e8e3de87a28f2f1ef43cb46b78fd61ada3d2c7eb0f491e763f5879c8e8f1d1c3d9478d8e8e1e323b9c7470ee51e2e3c587b08f131ebc3c4477b8f5e1dea385c7af0e151aae3ed86aa8e1b1f6c386469d8fd21a723efc7e70d391f763ef869c8f931f7434e47c78fca1a723e0c7e30d3919be3e4866e8ed71f1c33746b78f8219ba225c76b0895005635b80148d671acc00a46b18d620052356c6ad00291aae35580148d4f1a9c00a4fb980ca3ee27e9c0f300c63f4a80fc06d203d40460d690109f2b025c7ca4f93812e3e4a7a7c06f1e9d0fee04c83fa8167024c05940af812602ba10cc06d04310ff604c83fc88030264200421d80da087210dc06d0435087e036821e8497025c1254243812e090a122c0970489091e04b82469e7b025c79e4249812e09222ebc0970bad0e9603783a4825701ac095413180d604c2099c06b026502260348088815b024c05640ab812602aa058c093016104be035812e825b01ac0964f2f812a3cba0b2c09502c9058e04a816282d302540b443a780de0e9a1d4c06f07510e8e03783a29eeb0d347ba50a3850a405a39fc73f04611c8e07381d5011a09a439150a189de3cfa84fc2c51d0942761628d3ca003038c01c80f12001426e62e8173188942660d58fcb80d63f2a84bc553006542561628e7ca1271084240509181c640063739000a11f0b1470f508d858a1caa391c14120021b043ec87230461422e0719000a11310947ab50878c161a82842c093015a3cdc055473180d606ac095472b8c1e0972392c72502e205bc68747259a7205cc6c5429184621c9439587db0f161cc436a8291013a0ca482e404b8096020e0358082a0c701ac0d59062a107)) (q (ReplayFast.packedGroup 6 0x68c09b908b0d821e3c8038ed5089214bc7685007886a0a1406b806f0d463b2c2228ed0851f038c711808d04d201941478e4d033a050484586c10f1e3ede21e843b1daa1a8c768428f81c6388c046826900ca024c1478eb11bbe068c09b8fb69d630cd40d68232851f401c21c806f1d95013683890d503aa01341108225194232140ba82c5051d309e12c86a088cb063c21180ac851f31740a18267190a31740b780e71fdd013686a9071009a423c232804d21aa0a3c61381472066067407381d500ca099c04782310f663ac43938ffb0afe18dc3628fe9205e01e40408435000a00f41d6837f090210846fa8f0d205a1f2a613c147184d43663c786e30d821d8486c4465a1aa07540328267011e41c40498465044a32146768175033a03ac86bcce5201d42fe0f1820688cb4354838804d08ca423e64290bf1afa40cc6df813b02f2423a85fc1d504ce050485f4465809a4354147819d01ce075403290d72066437c09d8e0308ca43861628dd288cb099c047803b04623ac43938ffb0d8a40bc232807ca1bf075403282c502f2067407390db1d1d43761e08080a1b7099c04782311d621c9c7fd86c5205e119404050d7828e435a86cc07d00120e2a86bc19d01ce0754133808f01261fcc11880650e4e3fec362902f211636da026d0d520e201346428e17035a0cd40e7900b02da35f411980391b7e04dc07790908dcb1bac37250d583b63882823c43b208e06ec776508d89560492823c435087a035c1428ef0a00f10ec80381bb1da1401e21a843d01ae0a1476a4cf38e8a19ba147c1db02ea0a3c819900718ea04f40ed817501ce07541338cf302da3fbe7f7823099e7076c0ba908d051d339621a843b087210f46778ce519e606ec03782d8a00f014c7b54fef833a36ee85987289b6f10d46da843b087a36dc6dd81bb05b10a3e147907102863172147c1d504ce08c4073819d0e521c2c8388c5d02de07120bac1db03aa099c026822102ea0a3c69c8e3f1cb6037411890370daa0b141c4428f844a08840ea828f20963284162900698670d141d5428f84ce0a3c6a58da301ba05cc387c03f204d0a3e1338231206e1b5438780eb01ba0a3c6228d3d1ece3572387c70f1ed641bc8088035208e34f2147cced20de3a3a0bac2251fde08940d68c33066a05d483881cf03120a3c62e50ad827231d2619d071200d1cfe0c481ce82eb089411081748db706b4193817785620c220bac335035a41c40e78ca1031a1b6a026c1db03aa099c047804d01c605d48568c331a7200dc118873f1d6240dc36a87bd013a17e427c81770dcd432621d843d2192356a869c079006e352a868c1d51fa24034867c20f046a0b3c865c2f7064d42b60ba804d03b642b40d681d50522432c6a590cda06604fc68f50cb83aa06b414881791a7a0b146a550c98d46357a863c4b10755309e0ea82670f6608c42bf87270d8a309a856c1db03aa01340d6829102ea42b46a5429181c6099c04780370521411e0b6809c82eb05d472d8175009a411c0a28d8b206604fc6e450c585fa3cfa846c05301564234056504782ea01348628e5b02f2411a37ec1530dfa08d2862c175009a076c0ea82671b1642fe84590bb8d8242168068230a10339a421e843b1cde1a8c7354175809a038c0ed81d5011e06b40ba90852102368c09b8def035a18e417382c8a10b06b419a81cf031208cc800c1452001419e362807ca00304fc6b74c2781c6422c040906707820ee46da83d11b5905d60ba9001184d419e071908b00f200f46d346398c7204aa800c055201642146d1816d2001309e0ba8e8902f3038c13390b882eb06b419a81cf0a06062436d80e303aa099c85c82311b2a1c9c362908a809b076c0ea8267011e05d40268c331a72037485f404d809a03ac06e8c451ab202146a881d504ce41bc69e82310092419a026c1d504ce023c0268c45184e08c439f8eb1206e1b543878179186f334c31ec2c519410136026906f03aa099c85d8eb1186e352c0bc8e88809b0754133906f202205b411890370daa3dac01a804d013a343c31e8d3c82eb05d47f750a9864e427e14286a482eb05d4838900b18ba334c0d68335051f04e463a823385c2427a0bac17501ba08cc69c8c4520de03740758d5904b6352c19a9011126e42ac147900308fe2512119c1751fde076c838823301d642a46765089a11202b2854d0a91ead08ce0ea823320163172119c267194208cc11850c3889e0eaa860c2f701aa0c9a374c425015d05d60ed81d504ce023c3748175186634e485fc2310e7e3ac481b86d502f238fc1c482c51cb542de0db8fca871334e439290b71b1505d60ea806504ce023c0ba8c450f6608c42bf8727206e3fa438a86d5041e0b3c387909918ea068c079811f0dc2127c1c4843519ca0eac19e83450d66010c66d470f988a426c85b8c5c82f308c4393870f214e01040bb817903ee17dc3734175a09605d285ec47f0cc105d685581d51d6242ec19490111ee6075485d806504ce08c43938ffb206e3fa436a8174a177023c39f41759b46352c0ba90b7807e0272374c1db0dd23fbc0ea808f035a42060c4873f0652073a374c6e91fdf41c46484eb184ce3fbc118463d83aa099c31e82308dd3076c8388cd30dd2317261ac6010d411ba619a81d504ce08c40d681cf031a18f465086dba1521a8231ec1d50467) (ReplayFast.packedGroup 6 0x9bc21e900e852336ec65980011ffa39dc75d8ea71d2a074c0498e21011a0ce47608eb701ca09dc7588f5f053e376c304864d034603cc75e86a104de1404148801701593b0632b82a70a623ae612b86a09d3b0f0475b4e5383760c9a712c33704ee3ff402a8253031a02bc1518de58c0e1a826ddc00120e23a9c1998277053e0a94835860903e209826dcd06f04ee367e14f82a51aa718241304d518626035a6a2c2550bd619cc1644d3d84ee06ec83447e184a60a8405787238c0e3d12387c1bb02e90a4603182310e4e3fec7f4902f023e10d4252829101ad0e1608980f9058d0a460dd8eb8809b180c13040018002013476c428f836e01ac851409f838a027c3678706809b00040268ec483b70d2c1ba417988b6431a0bac2851ee103762a385ea809b000471381db03aa09a40268231206e03740478065000205d40ce817105221b841c380350086334c77980851e0210e477c83c71ec501360008e270002352c0ba81db000241c46698147033a013411281791d12014c07381d500ca0a3c7808465184e02ac057816d08423bcc01e90b4851f039c86d404d8e46368a000c04d00023a74760828f07091b960b88386870b351474e826d1c4a394c0b880db214e3a141628d451c4a394c0b88d9f007e050c74e826d03aa03c4842902a851f3b047128d45051e331c06c80370dca367c8198de50346413c09f83848dcb09b40ea8173070d0436372810c8de31b147f490b100f50e1e01b80d9204d0a3e80885032096065a000c04d03b609a414780e70002388c69581d504621c9c36283871afa40cc6df86f1190a089401b813b00f11bc61348e231a5607541c3904b1af90e1e073817b0e1d000600083871a861bc40a0813b1b3a1bde8198dde8de300dc0b8822501ce01e4358c6c30d9e02721c3c26903aa0e1c01b8290870f08943918d0f2066347c09d81792139011e31b85c280030004023813d1bbe40cc1c1c1431b39020e809801b0105011e0008cbf215e0884841400180020e0c01a813d070e011c01f80431ec61ac48198e0707a637d2358cdb907a6369a284d0331a1d0e0e0ea8269052204f4023cd1f2066050c687400183aa0674073826900ca42bc110850900020e1c35880351aba347c8198f631a1e0f4c0238d508003019413481d5044214240ce80e707060004358c1711b7608c2000c035033a357469e8f671ab23d8c1e680011aa514260ce808d01ce0a446228d5d1a7a013c7b38d590d62347c8098f6301da1422358cf671ab2013c0ce808d01e63d8c284c3d3079a354481c8d52870f311463a803f206631721c1c0e7188a0df60b88fee8523039c0b89026851f076c134804d051e388c6958e1703aa03740d6837d190a0894148437da0de404470f816d214d0a3e0ed804d02ea350c726828f197e0df409f8ddf20660dfe0a28d9c86fb0a3c65f8037044a037413480790d863f141bf8ddf05c240cc3988d9d01da0df21bfc03700f21b04375808d00ca068c079811f0f1e3edc767852f094a3b421bec17302190a3e06e906f202239f40b681d10442010404e90510da1076e71081db1d2901360499071009a3a747128ec1198e01940ea826d011a0a3c729819d01c214241c38eeb06fe088c7428eef0de20df46f2806b036e40cc6cf80f102de40ac3c786a7086a0cf406b82851de211242238eed1dc60f2425883a286fb03cc28480e1033a0234358837d00f61b04375878f0d4e047c21a833d093e0e0c1d18ee286fb02340ce80f30a121ac474280e1058a367c0b7902b0dd61e3c353811f067a127c244837d1dc5122622783a286ff1424070819d011a09b40ea806501260dfc03c86c10dee3f44806878f1f723f8411a843505521a041c28de505aa01ac0db90330e72035c6cf877f050a03c40b78ef10d4e0554244844909de134a1c2c08d01e60e121bfc26d03aa019401e8edf04621ecc3938ffb0afe1b1481783d101020dfc771438584da075403280790d821bac7e8878f0d4e047c1c28fe08a13050409d8d9f206637921c3c0e1033a0e1c6f290331b3e0f043f04387811a09b40ea806501e60e1c1118e851dde0f0428486f1807241fa284c07b0d821bac3c786a7023e10d421c843d067a127c7718ef10b2e0eaa1c3c0f3011a0e1c01d803920fe3a121c3c26d03aa019403c86c10dd63f443c786a7023e3f8421a8439067a127c284428f9c4a0234760826d03aa01940d683351d62402c6f28d9f034603cc09b8039051e0e1c1118e851dde0154844816d031a1bf417b86b1200e14bc06a844f08a63bb41938ee31de212ac1678585023e1bc410a46b187920f3c7718edf094e0cfc08f8f850d610e1e04681a3051e03cc19a81ad04da0754032844b059e3bbc76a807f0d821bac7e890d10d4e047c7f080d5067a127c1c385098afe142276ac335035a0eb476a816d031a1bf486090069dab3f7c02b8ed4a00f3b2c8104fdf815a108476ac3bf1dbd3b2e32886a0851f09b403280931dd60394147807b0d821e3c823843900de3b8a147c3c11dd50136838804d1d2a388c65f8269011a0894071828f1b3a40cc6ef81a301e6402c7269095027601940e8903d00763f7c36086c30d5610d43758fd1067a047c108849f070e15fc1d58eca851f388c0788039051e39340b7814121210a3e1478ecf1c46038c046826900ca024c0d68eb11bbe))) (q (q (ReplayFast.packedGroup 6 0xfc0518e690d660d6c0428e5e8a13356c4e54045816e02e48388c5d0d4e027c66980b9016e1a9c64880f103aa1bf417b827706660df48128c75194201141678327037633bc3698fe90a111b4e05c872704611a9e669833701e209dc0ea8eb118ea0a7c12b82310d421c9c2968fe919de1426252811e84171ebc3c084d282f3412c66941759b16036c687409f98ba05bc648404b852200040258175013e3b12086c6270d49027e0bc82231cfa4104199827702f2088c73e90251a86388c0b9809f1bbe0b8428486a70df23934383819d0389027e0bc82231cfa3b4c1998277204a350c81f8ecf1c4605cc078810d011a01940d18fd3059e082c353809f1c991a9e13b86da82f3388c0bc8d43006e01e436186cf013a0ccc0b681711d8239320bcc33304ee40940bc450981e206dc1708edf05ee054c0d28ed10a3604c2231c06f01ad027e01b87dd013a027c388410d806e04320bcce7d03a200ec81e86c30e1a07d20bac04b1c46000465f8ec50106412c8388ddf1b3a350c06181a3007e05cc3698e4c829f0abc163404b852200040ea826d009609dc0a781751a5600dc71a8e27066640fc71b4175829e09dc0ba82231c3e389c199902482eb053c7138277066640946728e1e829f09dc231819d034a053c11181751d12396c7818337053e09547a941758666118c0ce81a3029e088c0ba819b046607541368d1f1bca0e1c0b98d6e82eb1c2c7448e251cb5053e23181a5033a09b40ea808f00ca05d42848dc91a7239ac01b80790d823f448068fe1046a15fc0a786a70d460cf4737858502f2398a6e9c45b075514260ba850908c6066c13b826d066e3bb20bac50908c6374c74981749d1f38947474175812606940ce80bf033609dc1368dc91cd601ac3f081751a7a116c7378e691cc616141db86a91fc1374e0ce819b04ee09b481e86c121a20cdc72d450988c6068c0ce819b04ee09b419990d10d8240f403c803700721c2c2848d1e8e170ccc13b90251ba63ac471f446384da0754032870b1de2352c2318f048dcb0f141d24463811e403c13b8463054a195c3268f01087a3c1a231c3370dca396a04fc463013d3e8e8648d589de30ccc13b808f054a08c43938ffb206e1b1481786d51de200dc3de838700f6118c0b68fa302e239a432b8e6c9f470ccc7604ef19aba195c3268d59087a357a776d0d10d82434a385c26d0e161b040ea90848fc301ac0db80d68e1709dc81e870b06661f847444eeb84461c2a749ce251d111c2e13681d5011e019481282a51d22195c32682311d1e1c2c7494e379c6e0f047184e37a17601ea719c6cb0ee611ba6f2c2231ba60b146f742539ffa094c02a80af0a0a40547fe805504a602bc28283391bca0a9a6dcc1b90255351630085ea99cb09b485c47db9f460cb2052c6011e89012e1488001009632140528dbf0106389a3d8c62d0d49029613b80a500d209dc13681d5011e01943d8829f054a182411887271ff63fa4817843519ca36e471981bb2096385c6be8d45059e1f6a6dcc449087638dc3278e309a8b35f470b80d7064e024c1848d2b032219cc0bd85eb104933960348277035a3392052c19f1c2e0cdc71390111ed6030c052829e99cb035c00c8f6a8f630ccc71341c398ea334c8198edf18ba0bdc07886fc8097012c0e1872998ea0df4669470b9ff610f4817437d836e0ccc11941c399a609b40ea81c3188a1ae41be8c908d730ccc0d6905d1c8d070e13681d5038632447f781c31922024c0d1826d03aa023c03286b902de095c62e823100a63fec8178ce519da1c1623286a08387068c13681d5011e0194723816d201e06b40498277086a339406b8ced002e4222025c2770096026c6dc870b036e020c39487b10322070c0ce8e5a838709b4853806903aa023c0328e891cb6421438281c306520a7c6a28231104a3fec06b8435205d1ca604187288e1736e40ea826d1b921c2a771c5470ae91ca60b88e5a8e17026c825872504621ca481b870b0daa07141c44db98136030e19b8db8809709b40ea804b018641c469c819d0f621c9468780f10dfa0bdc6a58edf836e09dc19982e1064d3a562fe8d5b8c4617a2061c26d03aa01946e490711a3e352c0798277011e0ccc11887271fd23f4c167904b0e4a1bf406182f71ca6356a061c7291fb203cc06181549b9306740d18dc880973a5402580831a953b6613681d5011e01943ad86e10e2a40dc8674ebd834a3c0a74ace9502da391c75dd0711a3d391e0d6833704ee09b40ea81a301e61bf417b8327059e391c7e94e95835a09dc8088def04da075403281a31a9601a4047809301ae10d4807404580ca1f6c02280ef021939de19c8e269c8f3fd43764e2184f219341504d3f80d641d235cc16d0d7202ac648805302de3172358c0d1039d0a460008e211b7632cc1488d3f0d62391c0ce8ed901b200dc369c09d21661b4a358c0011d2a09dc19b8e7700023a546dd82911a7e38843588cb29d3b19543504e7784de3af4152864d1d751ac619b8ed904ee036401b90a71cee1ac403d829f04aa3d5c74e4ed982da05c47238ed5866e3b060d681ce9d6f120432a8f56852336ec6598e21011a3a5400082911c8e067407082771d6e39dc3f0cffd00aa1f8275bc27700c2074c7538eb71d750a460008291031a09dc19b8eb99d720a7a75bc333054a193432b8ebd1d6e) (ReplayFast.packedGroup 6 0x179a2aac29d0cb9112e048808f070f15042ea438388b218d21bfc48709ad0df6032875f1fee3f043ad800d04210d6e27e84e885cf162c3d1876a84a7015c05641c3871a418403e41c1835e41a20c5c06309561f8c7c3812482f315342f241758a060662078c03d07660e3406ed06100f5030e1dc83bf1db902e613b8333207d02d607e8730814706c407e8162813f183c218409b80a23d82042c1b10255012e24684fb0a26138a022c5ff01b900fe0b18167020a138a000c001007e011476280850dee012c09f8cbe810b012c1bf8cbe8097012c726904b0705011601f80010316021407080e501b2026c7348d39008a05146c5409b8136027c05182531a95028e04f81451b45027e04f82532199027e758900081373c04758813f1c0502160c5809b010a321470b806901b63efc69540858136062c05c803f0002028c0428179209618f2042c26d03aa019404f8729010a41bc034808f1f7e1c940ba81911ed60224078803507aa09dc19982a50c9e195423d82310bd215f43938a27143227fc356835d0382397a051c09b03160d6c0e1907101d233b204dc0a3013605e2051c6fd013700041be80b5007e000419c809b209609dc051409b8136012c63a409b8136030c09c8c5c8137026c09c82e6816b062c05a81bd01d20d6c8388cec816b062c01f8001070e070c0bc904b067233b406f80b518890e1e0e186b301be0b9c09c8ebb18e90b9e62e90711a1d070e648907106b5062e01f81c303160b9c0a38e1685cf062c0e180b9007e000417383870e1609dc225813b1bde0ccc81f8e068713155484b438785ce1b6c385826d03aa01940478dc9070e04ec1c4900e870f09b40ea8065011e0e1c80746db85ce1b6c385d033028e396a36dc26d03aa01940478dc9201e420409d86a30e1519262ce867685cf051417343879cd210ec73542e7828e362a0c5c1c3017209b401f8001031605146be8e7705ce06ac09f8dbe85cf389c0e7816d03120b1469590a71c3d062e000818b066e09dc29786a50c9e0a920c5c001007e02e40e186db04ee0cdc0d681cf03160e1c09f8def01ea426409682e70a36192435247118aae19da324c2c70d42095432482a2870f1b6c19b81ad039e06240b6826d03aa019404790330e22068c80781ad066e073c36d818902da09b40ea83871f451c4668f90a721c11c2e701843d1c111c1e04981968db71b6c19b81ad039e140c0cb870704ee024c3f084350a3e3af413b8eeb1db11c1e6f781371b451b6e19c81ad039e140c0cb8339035a09dc0e785031d710e26701843b1c09070e05c826d03aa00fc00086db07123214648809f19a632140e1863d84ee0ccc05141c399a633b4136819d038631140b890a70c79070e13681d500ca023c04990d6813f32440ce8c5d013e04d40e14389817209b400083890e0e412c3854707a09641bc13687110e0d1ca66d181431cb51c460448277066611fc1524389807e02e4825826d07121c2e8378e171afa387c8388d2b02f6429a1c4d06f04da075403283890e0f41c43928706871301a40478fbf1ed61c9400c8035010637241188ffb206e40bc36a8db70712027409a8d1e8db7000405c826d0db6412c0d68337039e05b40c48c45214e30da383cd4b214e3a22382c51b0a651b6e000803f0db61bf666980011daa41c485546db809631741be90ac8d67012c67646a785ba0a461a8834f0ced094e7da805304ae1c1205ccea7007e36ec65981451b3240cc09f8dda809741c4061403f8002012c01f80b9197e03840728e4d1d9e09dc19b903f1da506367e382108173012c01f90711a86037c767808907aa3b4a03fc423031a02b201fc04b01720a44000803f01c2039406c807f1c2e38c469582531afa011602980450e09094e1298093007209dc19b81ad0fa6434471686c10d4d094e1118e1f04a6389a03fc04b007e036407280e1000201fc69c86b31ab11ae63c485108d670cdc13b903f1ab901fe025803f01ca0384000807f0d660cdc05a407f809600fc07280e10522000403f82230d7238fc1298e5a8d7309dc19b8e8f204a40fc748407f81ca038403f86b39cd2112e72d8277066640fc736407f81ca02dc05c844b1b463c0413b81ad01261f4c05c833721a21b0401c807f075a03c40ea80b71daa05b472386fd1bde0bdc77c832707660b9c36d8ef288970cdc13b81ad21a21b0404990250d6603c401c807f0d72112a36dc05708421b4e1a583708d7309dc0d68337054a193c32a84770bd2211406b444b875a3ac40d6833704ee07547478e0308960b3c19382f7046a3fb4393833d07723fa438a8f1f023e3f8424f857f074d1ace0d682771b6a36543e9803b1b5a1a9e1dc807e8a13113c1d2403f809600fc64290711a56037c718808907aa38d201fc04b0522000401f85092096311406d8c9119a640cc35c8c748a1300fc8388cd304ee0ccc05a8c9101d2028c67640b5835a1cfa022c2570dd100fe022803f2136311406d8c911c8e1ca2051d03f19e100fe01f80a301690d6e1ad80db01d235621adcd3901be39a205acd4b01b6396a051c03f066e028c8558f72814706b419b905d1c8e37ba01fc27703aa02ec05c80650666020c06182a5053e1c940ba81910c6e182407882310e4e1cb481b8fe90e8e142401f80db01d2347c6ac8fd30c9e083430c8d5e807f1b5405a8d3901be)) (q (ReplayFast.packedGroup 6 0x3b1c5f9486991a641b428d86f711a6237c274906d0c26236443488db1d8e3d9446348d991a6146c8368285064a300a462c8c51d8e2362601ce2501ad13a617b88d320da146c27d84e9091a300c69c4b25966618ac59b48df85ee234c83686790cfa13b459288d311be123428d8d3920da300e0258459180538d622c85dd06aa0ff2601d06d050a146c75c84b51c4a1c040514b2589de0a145958c0d11b2236c1928f1e91a719e433d8c030cfa2c9419183251c6a234c46886a51e3f18c406b4f058e022382763c6630cca0f942fa8ec58f8e1eac2e847838f561e0a71ac51f11a6234406b4df780da086c01480d69ab71f3c3c9855a9a4318943524d1b87b6430c1ef48eb8a82156a470c5030a6d23060d68e0688630fd421848838c2a150c2e8487786d20db40194875803641e2429c057016520fe40c868d0db6222441f88230b8120fe063802904321b6c4448819107e21fc425885b11dd20fe36d88891032026404980971106214c43a80450c0617ac41f825f04c217a429e85f7050e07c43098641110e157243ac8430192031c42386350c2a3c2a429c8770db6222440c80c9018e026404b88531d8e3c1434387cf0f2621d431a88eb0b9e3c2a43ac0990126025c02286030bd62384130853d0bee07c42ae4853818e00a410c86db111220640648099012e216c4298635008a23042fb887490a7031c014821910b6214c78548c190a602640498097008a180c43a825f04c20a1c0f886411c6a221e3ca87b890a7026404b86130c2a214c43d4883818e00a410c881911e2220c427885b841a3aa2429c6030bd106360c6807c8db7214c36d885b10d521c634085431e7d21b62bb8673058d2196233863e90c714fc79f48618c6a1a9242fc85f1a42101c68d485f8816103c6fb485b90321a32428c4790a7520962fe8d5a903b1814350481b8a9a18ac2f646db90a23c1c40d86db10b6209427b830d10391b6e27b830d0a021b6c40ec865029a218425f885e90330bcc40c886d103a218a432c2a90d261a743a28300904b026404b882490c7132c3fb48258bf617d4431804510c92076199881c9047024c04b860d1d892076049809704be096c2f7869f0c1e180c30681f10d263c7c41186650cfa21c443a881d0aba0c3427c8f7690471a4c34387cf0f26209475e88c1110e208a412c693104a230c443c30d1ee521b6179881910da19f476088530126025c3c98fc503e2221c79c48898126025c14e8ed2910f17bc301860d11123af44434fc58126025c199825a9f7f1a7c12f4fb78cfa1a1a7d1c4fb11bd3e866c081711a0121de33e867910ed3dce27c901c9df319f480e48df8132025428b84e691af0f9426948298d063e8240cc88f1df23c1c414814d11be13ec4478ef91e0e20a40a688df09d2235c26088189ec3009c00c81129e0f140c0498095039a065277ccef91052024c04b886b1e0e3c7c34f8f398666097a78fc093012a0b140cb4f078126025c04a825b04c20ce4781c69f03293be61868883055221ac049809706021d0c3ca833304be096c2f7860d0c0607c44748ebd11ed3bc6062802702553bb62db86888b23164433b4eeb88c23b663e386bb0c7d3b5630186a09da7182412f47bb8f761f1a768c7c70f2e156a767c7ab0ba53b1610182609d831f3c3434eb18132025475848618132012c4304d5b8132025c6ad4ebd8a82157275dc7410e711af635e87d69d73146c29a44e98132025424684e89a5b05ec0b78d2c9d63123429184ea9d4f09ec0f2821a9d2709d474741eb83d607b433b4e91811e099c3704e8f83ba086a744c43f06860e4c82c83ec8dcb0d143724e7d88860d0c2c283929cef16141c84e6f81e636da736c09108821e3a735c13f024539a60d9830702c5398e0d680d69cbf195c19c82a69cb706bc06b4e4d88ba0ea2723c657089e120271fc1df048538de01781129c6b17dc6ae4e319e721a1a712c06b1c49157e2a0855e9c4701740ed4e099c0e035c04a83089ae7102c2038d0a88c738241588e231c1206b40e78503061202540ae873108c5037606e838a9acf40040a2813f1ace173c6b94e2d827e33ea713c5ed0c020fea231c31f0a361a9429984b908a6118a711c1ad039e140c04b851b0d4a14cc1478e231c4b01bc25c4e23835a381c28d84b91c3f11743524e17866a0b3c1588e088e5b1d1c3964e09835a41ea0a9c1a301e6054a703c09704fa035a702cf8d1eb218042f34def850208626f2c103060a148c39e4ddf81de03cc67e4ddb8cea372628d84b49b77040c39e4db780c63f9a6d6d04d045d368e0ea822e9b3b153c33b4d9984ce074c1184d9581aa086c00e8f629b17116c1d44cef88aa33ba6bec1b3060e09f41934d6f84ae02ba6afc505015206626aec53f0ab935663ce87909a871a6434b853f1ffd34e624684e49a5703dc0b14cf18bfa1a82677c34d07490de63ca87a886df0dbc00f837899cb1f1c35d864299a719cc2bd444b8be6112a65fc2030595324615882ca990b11fc29d4c758f8e1eac2ea4c378ce215dc2ba805d06920dc2513c23d061128662a385e493ff13fc4e5c15f09c91f762a5854900651e0627d86a08e7f140461a47298532035a1bfc4ef06fd1c9631486278c4e035a385d023065d1c060e480d68dfb0a1431a46f788a614ca36dc5ef0d411ace23085328cab4014380463d847a) (ReplayFast.packedGroup 6 0x3b2c2838e25075a033c037806b00d2120466a8c73094a334266ac3ad019e120428384a31c4a3346350860f10b9333e252880683b3036c2838e25075a01bc035806903b233547378cd118de0ec46678c651eae41d46464e6f8a0e3894037806b077237b42528fec99ab01bc66a8db387720f0477d41d983b2036a6d8c3bf1e25076628383ad0a6a1a8406780cd067214cc75b8e9d0c1e0a8a06dc0db0772076220bc1d51f7907660ec80db00de01ac20b8c4d07823bec6fe82c5027e40bc746441d84da3f8220bc0db077e107429583ad00de105c7898cf58d423196067841f1cde120220bc0db083a14ac76580db077e1074297852b075a033c066806f0902319472e841701863d94150441780de01ac6f9819f01c201bc0368eab04d2033c240840500be1a8c78a86a1082e10947868d4f088600dc7f84c65875a033c24080db083a14ac20f86a098bf0a1c1129010883b0eb4067806f077e0f047888f271e46107463240db83b20eb4037806901b633d467383bb18be336267ac069075a0ed41d88cdd18bf009400b8c5e99bf009400b850106e13356037806919a20ed466a40db99be01bc03580690a5e036c6688c6f191a146c83a40db99be036c1d680cf090233d41d680cf090239bc7aa4cf599ea36be037806919f333ac1d88ce099eb14ac7654ced802e02bc674c6090d41036e0ec8cdf19d2036a647c7150421036e162847d0a5e14ac06d8f5500d201bc64f806d1962033430782a1198a088441540db875a0334036806b00d20ec46578c71191e327467081d1033e1a8420b860b0c1e109466d85c30542310c048843f0afe330c06d8c0d844230320e3c13d033e071a674c41f1eaa337e1d6806f00d233a41da83b119ea337c676841d804a005c20e837099db01a40378ce90762337c67c83b519ea0eb40678c659d961a8420f848098c303341524c4799da103c6234417819e194420b848098bf0dd41b8860b209d3176012801706ea421c1b84c4d80de01b474f8eb2987b0f04746471987823c920ecc1d900de01a462d8719078236ba38cc06900de076462d8db100d635b41d68db3027e0efc6d28719097a201a38cc06900de316c0358d6d027e14bc6c4852b004a005c2898371187a10846bd81910e3234320ecc3b903b130f606780cb004205940ba8ecb21251c660b887ee83b301a46308c6500d2315c1da83b118be318c62c81d900d20eb402f8025002e144c8358f511c2a40b41b88c4f18ba31442028421187a024421f8c390e323132632c06918c201a40358c4b20d641d462741d980d201b462980cd04e209a4632903118a9075e0ec81d70d6d41d609e84a7100d41ae29783b518bd419e3ae8ff71f0a1d6c005811ea0b315042f9855ca0a315142bb471980821c627efc671096d32e67ef8cb8a09f008400b8f45022541362e485c70a8a15ea823c08d0e31411629f855a9b6701bc6d9504199fe067c67d4e15804a005c8224d299a5238540b98d369a5305ec0b78d28a07301bc0358dc7026e3622817c2230fe539be01280170c0e18141b94c7d834639ba61ec0cb00423d140b24c3b9876313c61c8171189930ee61d8c3d02e631f261dc17b02de30ea0e1c013000e070a816c025002e15b41ba502b85e61a2a813c60d0d413706036806b027e051c6e05025851a0cc243ec87d041a23b280ac4a71b9903c619f80f0a02301bc0368069196239d673a82271d353a7e037806d00d20ed41e08cb09cf301b40348cb51cf2089c74f500f98a204e46345001844a05146c94fff98da04e462a4ff585e61a327f7c06d00d601a47f78c6b028a35927f7c06d00d204fc09c8c52992b01b40358069192a04fc6e64fc78fe63f1c3fc4fed827e201a7f3c13d18dd3f7e1108cca9fa701bc03686250b4d3f1e106880e91b323646494fc5849a0a7a7b9c4ff0d413ce60368069195a3a5c1138e709cff08941118e7e99a718341018cd3058d3c7e036806b055e0baa76bc06f00da3b1e2a285a49caf01bc0348cd1044a3b5a60ecf6b003a0862004c6c70eba0edc1c5800900f530361348fbc8d531aa41084c038ce219d40f74b7b867e0ec41c54b3383a22cae1388210964b11a457cd0670ee11d563aa876493c73df41d248ef88ba0e9246fc54d0bd9236e2cd8e8e91b3395c1128e4891a70d1c1fd48c589be1cf2450cfad0431055e26881569117068c079812490ff018c0d386e090d30d5433b482789c23d62274c6790cfa234c836851b050a13a4413886910fe222c57c83251142131c5ac487f91a619f433c906d09d2146c4138869063a0a1443f83211142131c58a48698c2613b4280850309f621a418e8b2513c62c1c58d8b2b061e3b1a434c61316ee2d7c5b789f10c563b1c5bd4827862e0c5457c44e98cfa0bdc274830d104e140c4f1831713e1209e33e88d309d20c2c186882720da0a1428d8535035a22842638868914314cc7128f30904f2284783882690d32c5418b8b8c89d3234c83682850cf221a4477867d09d22c9419288ed183a18b406b486991a619f433c906d09d22c9419286310c5641b414288f311ea035a274c4e911be234c83682850c26146c33c867d10d22ccc43f887d165618c47638b1b0a02035c0d6853490d313a446f88d320da0a143098679064a21a428088c511b218c460188db01ad300e28088c51d8e231c06b48d9981a)))) (q (q (q (ReplayFast.packedGroup 6 0x9e481a455f8be6157a441c5f11105021607e8084943317fc50c48c5836a2312368c5950da1119602984649a3b177c7ca4cf584f63cf24e5c3ff07fa00c41a989cb0491070e2c281c299db057c2734cdf8d3e057c27286750611331e6638ca1044a3a12663c2210446331a66ac1cd11c1334613a821e999f0b6c10e4c7783ba0872639c2910a1131c62a385ff0aed319671385e698bf19d41754c179f9201ea231c33508c52fde19c8708871f0cfc1c746a988b209fc2f086348387070c3544bef8a4634e24fcc30b061a27e250ac4ef14292fb65f78bf70bf217dc5f64bf797de305c2fd8bf697df17c42fa85f317dd285627b84f51429245e48384c7122d07161db81c498bb0c241268f8e98b70d941b18a6e910f221c32048c5820a231262cc24d0ae231360ef8206987b06d4695417d89e605f2606c55100652cae1a2848890bb165c47744199cea089420c47bd81fa404a38cc29f0c120a92384c1cf053e0a94378c50319d11b5611e825c8da319c47d6827504351b3e1dd841101be10e42608b7b1fee1dc423446c3811a03cc0d18fce8d7317ec2ad46b58cf214fc6ad8686818717ec79d408b8b0a2caa01cc03901860ee40358069075a0ed41d88c7718e231940454359844e373212bc60b1e69093e0e88c0c83f313840b241f78e8e187206dc4970ced030e06d80390272129c055c06b00de201c04ec51b0971022e66f86a080ff069c255811e8073317406d806b00de00e46f68137011636cc2978e25199e3bf201cc08b18ba0eb403780ab013a00e41e083591dc900e61d6809d0116036c62e803900de009400b824f026e07dc061807f189a089484586c30e1a385461e81d106ea15640fc40c380de1c640618f5683ef093c09b80e3075a01bc036805f03ee1c6435a8eb51e4209a484586c10a5e095c79346b5804a005c20a837083ef093c09b80e300720eb40378359189a089484586c30d9e1c3470a8c3d03ee0f046aa41f783a2009400b80a1080a07dc2ac837286b331947ab4257834e39b2127c0e3007201bc1d6806d00d6376411283c1028a37f403c8e010d861b24367873500fe347412784050141093e035806f00da376413480cf090218dc149407f819e005c03f9006813b31740378db101163174037809d075a033c2978e251eae1944240860f097a2172055c0ab019a316c06141c59e260ef479240c3875a01bc38c8c651b6102ae03783ad019e3cd40558eb70e3102ae19c80cd207e0eb40378025002e0dc404ec3c1077e3c3a045cc5d01b601bc0618e59038a3944045809d04ae02ac00b80ad01b3140c35040ab813a095c03786a10846109c127409d80de033400b80ab015e141473386a10ca60a82045c06f007234dc06c808b06b21b4404e435980de34dc06c806d1c8a042481c83ad0d8a40f471e8e671c2a02e4127ce5d077a3992045c06f1a6e01ac6e380ef021240e401c816d1a520084065816305ee01bc7348e4b00da01bc72281d504da036404583ad00be009400b822f0e4e40dc36286ad0daa40f43de8e3d080a0d64733907d1cb9071606d8c5d018601bc084806d1c8a089481c87f281873174037806b0186093c37881c5033e0f046fe41c598ba036c070803900de01b403581c51d6637f477282250d69071662e80db0282038401c83ad00de01b41de81c50e121b1403c86b918b2422c7558e151d6931660378edd1c2a3ba2378cc590de2030c62e80db00de3bec199810900de0eb40668025002e0efc14f8f0f1abe0dc2378c24f18ba036c0a087ee849f030c62e80db02820384065806f00da008400b816d02f605bc62c8eb31aaa38bc055816305ee1bc47fe824f1d1a3b3481e81d104da36b2378c0210196058c17b806f00da3acc77286f121161b048068e691b463b3262cc3c118b91bc6037802104d209b47348ebe8187030c0cf806b00de06846ff8c5d01b6050408483ad1eaa14ac6398c5903321fba35ccc5f00de404420cc2231d05030e62e80db19a21c2466a86c50282038401c806f00da01ac0618dd901de1bc2061c419028204241d680cf21161fbc06185030d71030e066806f1abe11f421082a10185335662e80db028204240ba8c730fdd334662e80db028203840e28c7380de036c62e841902f605041d68c7318ca0efc6a74c7380d601bc68e8f551aae3894667441982de05b40a0806f019601ac0108017015a108420c842518e605940258cd11be63d546678f1099a3005c05684250832140405581091eaa138c33a82cb06c6080c4054c7380de0efc7144c5d98ba036a355c08f03aa1aaa62ec06900de0eb40128017093633641b8850118b9316e3298f5e98b3033c21286b999da120235ac13b216911b635c875c83b31ad423640db81b60eb401280170a02140c1b88021002e044c037806903b2316c1df8da483b30ee41d88c5881b7036c0ec85070a65076663983b918e60eb4037806d03b20efc67a8eaa83b3036c0ec8c7319aa0eb4067806f00d6017c6688d6d1bc60efc071822504d237cc7008c651d960b147ab84811ba2371c20a803b028e06846fd80791cda1b02668c1d918e60eb40378cd119ea030a668cc73044a036c2838e2519a136be071822504d21e3c6db86c1000a01e266acc7303b201bc06d85071c4a01b403583b91bda3a9472b8cd1894a20ea639c0db075a31cc67a8dae98e7) (ReplayFast.packedGroup 6 0x41d6338857a9cff39fc6e69074a2070a0410d510188b60e9287fc4ab18f939fe15786769ce30adc33b4cad868a43da64dccad193639fc73850fd85d643ee08086769cbb0aa472e50f9821e00ca87bc2b3056a00ca15bc2b721ed330606983a4995b32b466050f7857200ca74dce9b0956375287ac039106936be0328daea1d70b3416582af05e932b61138221195914968758524a1e7335c76d82251d5143c6101826299833a5c73f8cc081f303e407d8676a1df141404f50ed81fe12da6a8c27905490c461888d50a1cf439c26484bd12e943ae25f84cb12e943a625f84cb133d439e4b884c11705439600b802500d201bc1bb83d8a1b7124c1fe50af802e0094034806f06ee0f6a0acc315063a05625e2c4bf099626924c8c991099213045e24981938213046044525973613044c041598a4a0562840c4c7099624e280cc4c7099626327f6c4bf099624f2292c50305623fb419090190d0a149426384bf1585406628d8705063e38944e54f33898e12fc5e0452585620c8428184790a6614ec28f90af0a4933b61b187be9353121c27790388a4b3bf47998308857b0af44d284bd13190af626484c1178105661588fed0642056428d831f1c4a436a0acc5030d420ac467685250a7610940ca82bd21c20562292c2b1057a149484081590302008c00b90189323264425e89a899db11e41588fed0a061c1415e8ced15b9301e60384c1137d2b7656e84c1128d33b61588321063e3eac33b90db004600942ab42bd8a4a0af47f68ced210136e625b8db90965438e5c18afd023225c2870c03910ad437e11690de9e67008c703455f8abe3cca86fc3e10ba9436e28189cb21af14cc29d851f0e0143562a085d0a1a711fc1ee50cf873a0f6a5cbc487090a2e5a85dc3652175433628d8d20a18f146c86349ff8a2e27fa864c64520d9431e281868d08c614d281cd0390f91430e17a82c6a18313bc27a8beaa15f060485750bb86c62ee285cc36506c62eba0c1c7250d4905660ac85251fda0c7c85c82cb03c6081c00f805d03063b3420150b99396140c0c0853a99db056424b802506960d4c18f81838a06272c216818311c2147c06b49cb88e2035a292cfed0a06057c28b8efd064233b4350831f0046272c29280d68f071e0c7994f218d1e13c479050b58cee30362a78c0ca167123c6ce50b18c4a348432d8d3d0cb140468088790a15f0bd4164508585ea3dfa2afd0850abd42b61b28363176d3af63cd87211e513ab67568790845701dc11547898dbe1e2428648878be60a344438ebca1571e6c3a8832c857b00b415e50a788b61a92762c2ef1d89428e02c9072a13b0a343204ae195c217c42f98ae28ba715042e947bf8d1e3ddc47546438f7e190a83fd07f0659426e42e84b89d9f1f1c2a08ecea12b150c3408615212708342c545258a4a0fbc27343998a4e0e6425c486988b221a4201509186fe423e3c185d0a11700c424b5089873218d2843c49d0eee1e5c47550819dfa0c240169080a10b1df43c8508385220eaa840c031092e07aa6ffcdff0ac1228614188a0a0ff1aec3a7507d8c2641e628386a4a0eb123c7a4506b8b5a1a22827c48f0ced40e63be84d4a0231df48085035822208141654eab8a0e3aaa3dac79d0f693e6e7cd8f328e4f16841418218845f074c3568727045d40c62a285789cdf1814737502f8c0a15f2816c0af032d40462438f32a00f007401883709fe3151433b48038072200a7f6c09500523bf27f0c3ff1d9b115c76642bd82ba3bf215dc2bb057a00ca383c0950e0d3f3e2a581ee9f2b1a443478c109e7b1a443478b289e470a345844f218f921df47994f15868e0ff2788c5bb0d112bb657685f115dd2bae309864095c32bac2fb8ae09e1b154433b4efd861209f41224efb86ae3b92774c6050a8a16ac2ba45558c121552772c5f31c6223aa5fec487090a2ff276ec78b0ebd3afe10c85a886eb01741ba4cdf8a023afa32fc47f0cbd272e34f8cdf13963b3622c86a49d8b16c43454ebf88fa14ca75bc39d09653ad63098ec49d671a0480e4eab8d4a184c2e84ea58cf21a1a74fc055016521a61a988689d1b1a2c2d885bd17a13a1602a80ac9cef0a1c12e4e758bea17cc5f84e6f8a8a16ac2bb4e6d892a05842724e6986ca1ad2733c3650bf61ad263ac5f518e939961a6845507f939762438e149cb31a3c2a085f31caf3ddc2ae4e4b8d1e15042f98ec49c8b17dc35a48bb807222ea448c039112138f6139824a9c5300947144e2f891e00ca1c3c5f3070d38a606784028e531ca432e4e2788c218fa70ac68f0a8619e43e18ec09c0312746ffc7790f3137f622c827f049600c42014dfb8ce212ca6f9c1b101fa05926f6c53f0bee3b4263ac54318e937667b786769ba300cc15e8dcd892219da6e3c5a90b4616d41d14db388f214ca63ac68f18e936c63a08f2a9b5b17c460d4da584e60a926d1c039103d35b60f2827b049523ce1e485a90b81239661185f71831238e47185f10be62392471c8e30bee23ca592c0e51649002607280089abf10ec288418b834e062a0e2c461038905f6186817c8dab180c36a46ab80ca1aaa6adc2751839355e1dc8db082af06940ab443189fa10c26aac4471ced353e13b8e628fd303a43f447e788861f9a3f2c26f0fc91f8e03387e299db13fc6764ccf83ce333a62cc05d18b107e60da81f89a6f)) (q (ReplayFast.packedGroup 6 0x15d2406c4cb1019354e04980971aa5134e1f285f5211e134a7d0c0c7018a0c9a769c0c900561894836865908fe0e8a46fc099012e237a708c6730b41383604980971da536066c28d3302e638426bacfa11ae934be6978e0d02e636026bdc5030e0d34c60b98d309a5334a46bd505f818e031436d832682ef025c04a81768fc71f8c82f8156a33315348cc49ed8d1e17d427c87ac8a2b13bc27b89ec87df0fbc28a84e2a36708f48d8c0ad04c146be29186a484833dfc88a8059048146b61b288eaa35717dc320488991121b6a811c1cd0a693f0e8118ea48ab73f0c2ad5017a0da1c1418c831b202d108621082529da314fc76851a98be61efa385c67d0e15469e293810ca34b132c4d051a38b4616a41ce85c8a343180c2a685e6848308f41208206a1271a04849519f8c56179a8cec30b1e560cb41168e76a3370a34876c69306163d2a61ed0ed1b710d6e1ad8c3d09c53eb633b82e58b523eb417251998c561682172c28105ca08628cbc0530165417615982c6a0a318341019050856f0adc0194ea18c4a16ac302905d0cb13a1e31586a49cf7117c22b8178997318ac2d14ca79cf632e46534e7b9cf608941118e869cf739ec1138ea09a7b34f4352475589f6140c0b2436786820fa43aa83669d5b13bc243854106ca1ae41f28eac91af122c46b4e478a9a391a8cac60b0af9139607b80fb09c918863108178a003025c13f90169a4b05ec0b78d249377301426089ba8387111c0e14e1384fe092a6c4c6811b0f08348004d83889e0ea235fc6bf1e5534d627b87ac9a4f349c0b9816f1a69349e693817b1c2535ee6bd8d0c9aef35dc6814d799af205c46c34d7b9b1205c46bd4d779aee05c46c151939a16340c686844703a20cfc1d88716a3230ec419f81d5088e1c5a8c7c5cf116935061128d409fcf051c7f3518d828e04f4636518b828e04f46345189844a00228c3cfad043546160f58242a307115c469518183ca166410d517f8a1a03b42678164a2fb07ac7c9517b8b2a19da8bcc343087e0e328bbc0d309013c562268f1486030aa41805141837204c2896d141225a31528bac1351a1145ce30180d8a2e315142d6857684f7079413d8218a2df09d4152516d88aa0d341d5516b855e0bb402c82c8a2d3003c0098fbca2cf0ed4234513d8bfe44f28b2c60904b9458e27d851709c9458607a812ea2bf0a0c10f515d836e04c28adc43708d54566352852322af115c1fd51558cea12d256ecfed15b90fe61fc84e2a2a70bb47d45151861a1eb28a7c2ed029d3f8e2a087970f563f8c2ae4eff8b0a3bfa0d4c1a902c54536303860f054d452e25781ea8dbb018436e482d812e024c12d882ca293166c37240ef834e12940775147888a2dea8a2c439094e2dea8a1c09704f6035a123c43f06860e2a0f6c247048607b42f2508d834e42328a0c141027635a289ec5470bcd196e311865aa277188c2f3513981c601f289bc6c700f518f62a6863ca24b0a9464d50ef80de01ac25c8872a1ab033c06686030c1218d2061c53f0185434623083d887670ecc78c4f779eee1ae2833c137026a324a800c2a905a53fce2f987930f4e35747f1c5d303e208b412e4f918b663f4a79ec66d05a518f6301863c9b6714046d94e478bfa44926fec0a921dd2146280885097df17cc86a45d38be6174a59bc5e11bf923ae2f988ea886318042184b298792391a591c4fb17dd07f630681fc90e31a3c4384b1980c63f8a119c1b704652c1613690d095ef018c833442f84464002216c42f0d3e10b238bc5851fe6022a06ec3bd007a01ea004c7170d8e01e40038210800b04ec00483b71f0a1f2c008800501b9294e0468c7c852f0a5c06b487b89e21f0243cc05b1f22044a37bc87912ae1bdc29c851b227121e64ab8879163211e4589914310f22c6428086f71d7121e643d914110f241b45298b130992255a43ccb2312ae2bdc43c913695ef44f45914a5388fe146c89d487988fe45047d586fd22822cdc2fc86a50a2e14845948f3d09e221e48a2895690f321ec43c8f312266294c582828d15ee3d2a8a2d06d1626450e2618b22a283147c89fc4530d4944ee142828f0c6a0e7425c5135851a3d2a82ecd210c4a16ac69e865a86e3016c1b849e1835a0a1480b85328def1bdc82e89e08def44fc3528285227621ec43c86f70e0141760d6913520b944fe28d913f16452bde185831f15ed44fe2608956a27b2c4c26189568e171c2c343513ba27644d619a9134a277140458c850313c213ec79e852d09da06f4582830f2276043459b85f90dcd44ee296909f12ae44ec26584c916722c4c34485b51f3a18d289dd06d227313045915137898a2ce289ac9570d1a132c59c513386360c6406b4bf9a266308c2fc8bf8a26717c42fa8bfa80a301447b1513199ea16a2897c1271fbd0ade15b8dcc917f13bc27a88bea25b050409a8c6c83fb152c0fe8576a25706a439e5129835a0642891c26104c60a641254195833206540879122a24f12fc2638b82a24b18842f35123812a00ca890c095012e0c22888c0992221447e0ae810f032d4476063829ea237035414f511984e609e42f3511783be092288ac2b10591444e0d9873ca2230d1c019400b823e002c3c740ef81de047a887c29d04c5443613e824aa217173c118435386a60fea884c06b036e04047178132a20f0bac882c1b70259) (ReplayFast.packedGroup 6 0x34461c906303ba03840918e6b1f0a1b1c0408079077200ec68a8d0d11b63402026cfc9003a3dac0ee8c3919f604ec02641dd835a33fa091cc390022034483184a5094e344c68681b5035e33f467f8d1501c2236c71090a500763402008c0d103ba004460e812323e507760918cfb01a2418c61c8f6b003a477410c412383ba048c61c9063002107760688219003a07747b59063187107760688219006200440ee92011a290776068821f242234340688219003a00447b1827b1a0a023c0f4821f0336345c223826f0b420eb40fa8cff07aa344425380e91b41048e091857f1a2a16642cd8d171a1a071e04d8d0b059e479c223833f075e0e343ae81b303763e146ef908d1a25048e06891e880eb07d467f809b24020f546858d0d1a22470c7c391448023034400891d5043d004600881b719f5004668a85991a2e166c6868447187201d400881bb1a2501d661c80d1043209ec0ee8d01044e341c6cf8c391a12089c1998d06802334342558d170afe066c16781230dea1d847ea839300ea003c0088b1904de071a7e4c0d12422086a1c7c38f1a15013661c819b03ba340401d804d035a06dc0d981bb19fe33ec6ef8d1301c2129403c8fc9023d013668082271a2a0134683446d894611b48a350639c5a051c0d58cfe9fab12ac1c84e21859e356e06881e70431013606980d10c9a166471086351d4e013269bc24d05411ab6167821887a7166c68a4339894e33ea0e9c45d0755071e8eb8d04837309d4749821f23ee3402099c1f519fe03a41bd83ad07a6342c8c98133238218dc31d8d0722de0ca40dc8cfb228a3f540e341b9a3ba356a099c049067e03a421c80670ee21dcc7fb914516f60e3467d849f094615fc6898ea70372341404781d304de1ab437180ed242e04ca0facd152406343419c8d1703ea341c69b8d0883eb07d422284391a2614bc68841f58136342c8f68d030672345c8c0906516f607d43af8cfb1f82418c167906f1a02074410782211a12341c69b8d149f1718ec0758265050209f46818d05239a473c680841d1f16477a90dcd1701aa111c22484431a1a344c68783a1243615342898c64a437148c7c652199f06345290bc19f23e548563518d12a42704ac67d46c3893e12ac36140b5834e06940d08cfb19fa02d467f47578eae30e2908c5991a29483e8fc8d10a41b10f4688520b80de06ec22d8e06a413167c33b5207879a3452902c5cb04953fa604483d51a29002e3b8876d1fd2002a901c3cd011148061e6859b1b2a0e928ffc0190132343c68a8f6307aa34441e691ef1a1947f603480d6a3f712248fcc3c91a2947de11191f59a120b8c68151f39a120b8c67d51ef876a47ba8f8c63b0d5547be8f78d13013635cc68580e9086e3dac00d91670ee23fdc1239145093e33ec0dc812ca3df026c6b980e9086e11a43b88ff723dd4606132826704d209ac6828d032302345a8f1c22103a209a421c806701d6117c22c8d131a1e02448f18cff03421d6c7fb83b523dd478e048843900ce0ed48f1875f1fee3f043ad820f034e06941678cfb016a33f23abc3b51a0e03ac113803b00fa1b2439a86c10eae0a4c68b845f08b2344c68791ef8946091a149cd07044e03ac135863b05251c361998d088d8704cc67d41e783ba079c16541f5a3da340c13480670136342c19f8d0920de3dac0448d01006a0f540e882211a2210e407591450d861d643af8cfd0e1a3f0410782cf03ea0cd46be8d04a3db0ce468b82830b3247a610d801d1ed50ce619c91e91a0d0ce6684833904ee47ae0d68708a3d3026c6859065088e02241d683d516f634447fb863b01d61dc423751e79a2247961ea8088a3c7091c832c49f094e33ec0d59064a3c3039403e51df84420a4a3a9c0eb0ea61db422383b708dd47761718d088e5b09bc118872d0c31476e139829f0cea476612682caa3af09ec8eac2df1a11185e1a183411a1a342c1e3805085470c0c13e824d18ba0a8c2e5862d0c6e185c68b4417811e105a8e9cd7d19f9474604780911a0a343c2268e069ecf3d9c68a51cf8442089468a8d01187247347b38d10a39b472c8378c38a39703ac138822523930edc0e14f15882a3c523f2c4e11f191cbe13480650e5d1c5e3de8d08831b000c006818c83f33d140fc46ab8d46345a039c4470b0a0754047827100ca1c5c1c687590ebe3fdc7e087e5059e01cc445875a80e703840398cff0d5603b4398488b810a33f40cd819d0262118c67f40838106342237dc585067e111c1c941f583a607d20a9c88b0df6054a826c5af0c1a41328e3c3c510b92db63478b6ca38b0b1c7d48dc580b2044a646cc8d027e37126b0c13f028a051c6b04129825212d25b6c6910d262db26d4cd731b5136d68e28db5081e34428e2c411080e343a57cc0e515f2410a8e1c19f094e048a8e0c439076a11ba086c51f021901ee21e807aa37f01741bb51bd880e410c2e791bb8ede1d8c1f4515b859e1f92821c40722b501ee07283c108de410c03d4e8b9d4e3a4c1304da19b6e2bdc6cdc0110715351e7458ea90446335a6a0c1b3061131266a38d411891318e6d08c63044a366a8dcc10302c546de8da8a078982132450351b5920e460e25e890a93cf0c3c18589e6a11f0bcc5c04f21861e275226cc3b7075e338220dc41b09b2460a769c5f51e4115d630285450c4a3b4c2d043c38786))) (q (q (ReplayFast.packedGroup 6 0x3f647fb87670b02161c0ab8155048e0fb41f382fb05fa12a625485cd20b52a360ea843501fa33f405e808b0b0a1c6c20b8761034a2dec689834305d3115c68740e381c21bfc68284350a1e340c07e8cfd017a009c227828f08a2343468b8d130b0a069420b40e18a1e340c07e8cfd020201343f58d111a2e113c228844d1a1a344c2758d0f0b0a134460e8a8d1872038c0708d0719fe0ee4174847317912a3667e804d1a22113468784511a2613442278d17151a47942d34a8d9a060134688844f1a1a16145464c1da39e305e6838b2b9a1202e468a46ff8dfe1e1c68446ff886a143c681806501fa33f404680ff017a1b7c370875b0dc63f647e0878b1fee1d9c37f8d17165611542268d0d1a2216145bd80130116473c6838c170b96186431b870d0549305e01691d904892dee21a83b507192cae07e8cfd011a02f421a850f1a06019436f8fd90dc61d9c37f8d170eb63fdc076801b005a343c233824b05ee055c689845b08a234346888585068641241c68c39075a3d8a233cd0f1a2e10d404680bd00ca1b8c3b3875b1fee1b843c585cb14322cac2688d1308b611446868d110b0a0d0c30c838d08ce0fa2595c435005e006c1f683eb06860d042028d0d1a160dcc1e28d148dff10d4076802d08ba117c22c8d0d1a26343c268815706861bfa445c0270042004406b45dd8bba19da3f5c021004e004402680d708a63442287d1dd0a1d1bfe1f682f72409143e0168218817b02f4132802d0432475405e40c1824a3e1c12340bd8022009c13280bd0042035a05ecd0304e2345c22c8d0f08be344c1368d05018202f413280ed005a18b412582f7060e33f426881570dfe1e3428747898bbe19da3c3c2e1111514361d6843b009a1dcc3c68469080a3d6426787170a19142e22a807f0a1630e238bc1a7034a33ec38b8cfc8a1710ec02680dd0d821b2c3c387730fd610147ac84cf0a151db6008812c869b0184037843b009a00443ad878f0d8a1db406e87eb0f8a38b42028099069a11547ac84cf0f12127c1d58b2b0262164c00d84951ce12cae030804d00221e242528b25825a33ea3b7d06d0edd2bde21e84611a1e36d43e285cf068246ea529cf6318711dbe01883ab22da074c1d384351a1e345c3b78d0303ca34142e78d15079a0f1461c8d0b1ae60d048dd87ea8edf10d468a83ad079a0f1461c8d0b1ae60d0401e87eb164a1dbc11187631a020fa40ef88db8b9e3412244c3c909111fa62e08d148e4b09e4392831705491f66112913888db0684686843908d91f2e04c801108ae434413b91fc80f71e343b08d0b009a004403d8d0d087247048a28b7b22ce18ec67d849f0946101468b8d131c6a04b48a082b921f501ee1d6804d00f6344c21d81a10fd211a431d8d15080a345c7ac8597099e45b424f850c80f7342c68a83cd0f9630e468b803d028e18ec03d47cb875a013422e806f079a165c3728c391a16051c06e86cb0ee61f1404c870e8f8b01342308d0f1b6a10dc23447b38fb2345236cc4a5027a019404881a10876013400882690db21b8c63e8db702da1e348bf8cfc8d7f127c267850c8c4f0a140fa8cff00d2004419991ff0c4e0a921c8c2211ece3402174c37b0c2607d461c8d030b4e0ba41118d091a02397c12a8f5685d3184c1bd85a70cae340c2bf8d091ebe397c13991a11a0a1ecc8c885cf1a163c5468741b9876e111c0dc81a719f609dc38682e90afe0e42174c277076e111c1748391809a0a9431b84a31eba0e42174c5851a060ba466841b9876e0134223806704de023c36f878f0dc63e1436087610d7e1f142c28d031d26334468082cf007601f40dc8cfb0956366c84647c5811e09bc22386bf00ce01343708fc10dc61d841db80110d5e3f541c88cfb093e06e4681915b02611afe033804d0dc23f043718761076e00442bf87c51faa0e440098cfb093e04c4167821523e91aae2e7861e8b4309bc88542f18afe1684681827519a20a941508e8b0c1a17041788d088b431614355444195ee0e2a0eec1dd1a2a0ebe00f87d883bb44040ee81e787a6340a0eec45b074612c467d84af093e44040088fe91a2207740268d150b2e3e0c68b827114a6379467e41dd9fd2344421e8d1710ba34520cdc1f501cb04f467f4011802234440cd81ad19fe06dc0d981bb19f6377c689813d094a047c37a878d1abd013607280e9009901fe68586e51a29004668a801123ca30e2008c0111a0601940cd8d15035a06dc0d981bb20c633fc67d8cfd1bbe344c070808d0b4201fc68681e703ba3e143e58d09093e02e45958d071a1609a4112803d1fb9077668a81bb1a26418c0db8cfb0366377c0d68cff01c2168403f8d0d03ce33f404680111a0601940cd86c7207a34040ee86de83cf11242208d17075e343a0eec0111a060344136826903cd01fe0d98cfd011a06b467f80e10376344c0db8cfb1bbe418c68a80111a06066c0688445095601fc6d790ff1f0a341c13686c71a0a40f40ee8d008b430eb41e783c91a16343401e8c1700fd0ebe1a6885c83d3129468941e79a0a341c0eec24d2075071e18586be81cf07ac125407581ce038c026ccff03ea30e2008c01123ba356a008c04d1c420042026ccfb03ea33fc68a813d1ab60b3c0268d1719f603440ee8d0d038e15fc10d801d006201d47b141dd81a2079c091c59b0435004667d80110336) (ReplayFast.packedGroup 6 0x2dc6818d090006343422381a3017a023403186e10f161614199861d0c6e0a92006c003001a3432071c0031a1a111c05b8d030b0a03840a48cfb0346023403180bd01da30a416782b9020e120c05d86e10dc62c648048fe51f821d8425691cf042a004c0e881d7071a1c7411540bb800634340708cfb01da00840138011009a035c6888451089a344c0c58d0e816f00b414091d50431003622380e119f602340d180ed017a129c8044009889e3442001c11d1872000c2bf80e3059e038467d80bd005e0084013819b1a06342400480b7034e067c0d181171a2633fc67e845b066a040c0828d7d1a9e341468381d5044a08447e886c109520202004c0e119f6038c0cd8d031a12047461c80bb000615fc1678063017a00bc00d8021004e00440f380091a0e1f4c1998d11064e013415d800d0446345468085930b2e19dc68b810519fa0234370878b0c3e172c62e400d805e009c010801b01c233ec07180bd000615fc05d811d1872079c16780111a1200246838333064e0aec3e98d11009a018c20b8d051afa33f4083808d09223ef482a86e103a20eb43c58d0105460e8a004c0e119f6342408e8c390176000c2bf80bd01da00bc03a8225001a11740f4833519fe04ec0048f85023e127c1d183ad031a41520f4c003001a167422e80bd00ea02ec2bf811d1872089420b8d0501c6079c167802f00360084013802d00220c9c6be8dd119fa0e8c0468466801b02f403a80bb000615fc08e8c39044a105c68280e3059e34540f4872f001a023419491d283d3345c017863b1a2241b4244400d80ea1cbc14a800d191e1cca0f3c27704fa341c6828075044a105a0cdc3d300050476903801b1ec502ee05d8c39086a000c0178021004e004406b8e07050a486c68b8f4f241902ee070811d1c5a02ea08ec0031a2a166c2cb8d031a2e089421e8d071656344205dc11d017602fc21a80030afe038467d80bd01da00bc04083ad0746127c08f8f850012079a08ec11d1a22048621e843b242a345a08ec02f086a03b405f80e119f61b04375811f093e47e41d140dd9c0e3412001c02f023a0e94907802f023a0e941d680e119f600840138461009a0484689819b187238b400180bf033e068c67f8cfd1a9e341c68a83c51a160374365877323e211ac20288271b69077601e804d15f211ac6878405104d000e017811d075603840cd8c391c5a013424f8cfb01da047c0018f85087a1b1c68b80dd1a16471c68a419b805e04742c04121809a00bc08e83a501c233ec0d3843b0006481c61c4003805e04741d283ad0756127c0708cfb017a03b4090811f1b6e3e14001913682430384716411d81c233ec05e80ed086a116c22a844f1a26343c68881a70122013408e8db7033633ea08ec0e119f6116c0f440e381c233ec05e80ed01c610d422d8455089e344c6878d11034e024402684a52011038e00d811d14a6038c6838075005e04741d2857f0746038405e8e2d02423e148c481e681cb07d407281dc823b038408e8f850d8e0b8c61c824f1a06038c68391f91a2238b403a80dd1a16452468a424f85c630e408e8f850d8e1bcc7e083ad017a084c12742e3823a1bd43b983ad03ea0f2c1e38cff1a22342c3e2807b049f038c68341f783ee01f2109c2250fb207de003820e823b038467d811d017e067c0d180e319fe33f468381f50206041461c824f1a06089409081f7241d04860708cfb01da127c716812083ef038c68380bd005e0eac2bf86490426345c38d863b03ed093e140888a823b038467d80ed023a066e0cd8e2d1871038e13b888a81c3038407180ff850a345a07ecf6b1871038e07080e304ee341a071c0e31a0600b407f81011a2a3424171917b0439038e00d80e3044a473c61c87b31a19038e03a83ed01c2035407e8cfd011a00bc0718d13089213ac61c850f1a1a093c2bf8581a40e0e92127c50f1a1a01d41278d01240e021a287c0750b0a093c68091cd1ece3442275c3ed00ca03f467e808d017a1d6c7fb86e11f8200442758d0d0b0a022c7f28013059e0e4c24f813089d70fb407e8cfd011a02f407080d5020203fc017807f09530eb490c407fa0aa1b742bf803d00fd038e01780e3087a111c6888d0d096247ea071c06500ea0fb407080fd19fa023408080ff017a00bc3708fc101c5119e1d6905481c7035413e8d0503aa022c0718d0c87db038406a80fd19fa040407f80bd005e008401380b7034a06746898cff0e1e07d46a782811a2e30e46838d03044a038c68683e78772070a071c4b101c5055e1da81c31871038e1d586770b263452070c0270042004406b850f1a06019407e8cfd011a03fc05e80ed004e30a421a80e10dfe341407184671a1a13ac68b828f08be11646888d131a1e069426883b506861b7c3ad86e31fb23fdc3b3815702aa2dec12383ed07ce0bec17e85810b0e12a2275d1cf1a0e34241848ede88cf038c2878d0301c21bfc68281d5086a019407e8cfd011a02f4076845b08aa11746898d0f1a2e069426885cf0dc61bbc3b382f70fce185c61c82251a123b7c68340e38a1e340c07086ff1a0a03f467e810101c6343422d845508ba344c2758d0f1a2e069426885cf08ce2a3a071c0e31a22143c68180e10dfe34140ea843500ca03f467e808d017a03b46148a8d1a2e117c22c8d131a1e069426883b506861b7c3ad86e31f7a)) (q (ReplayFast.packedGroup 6 0x2e68a800b1a2e020c68683cd075e2172041c1571a0e46048f28d11009a07d467f808319f6003e21c819f027a0ed42538133001e3682005c1571a0e46048f28d11009a07d467f808319f6067c031843d0c760394686813d2382129c0054133827a0ed409940e58c2603940478d0524161a92072c3cd010633ec0ae80e51a2505768f28d11009a10f40418cfb00c6055c683918103ea33fc0cf86e30f1a34240ae8d03079a18ec0ec84050316343c7ba86bf1eb1062e0ab8d0723ca34440418cfb03ea1b6467f415d879a166c9008d95199e0d4482783a882af022404d8d0b23ca34440fa8cff079a343423691ef1a261f2c687413b80061db2099c19f094e110207ecd0d1a0603f4680813b1a2e472c61c8d150266022207ec26900ce013421a91cd1a2e116422f8d0f1a2602441a183b501fa1d6c7fb84a3071503f600180110342069c67f8cfb03ea128c61c82470ebe1d847e086cb01fa07da09dc28723c61d5a091cd1708b2343c22f8d13076a0d0c0488067009a10d4001801103ca341413380b50eb63fdc1c586c3095647ca05ac0b5034e47ca08fc11f08ba34543b78122823f00446fb411d800638b48098d0881ff089413480750006004436287150102084c71680fd859e04aa03dc34500ea11bc68a863b238e345a038cd0b007a0f04230822500e247c457c8d0f00f60f7c677407b8d961dcc36086eb07820894001845519de45b4372849f1a1601ec2868cff1a2612c42578cfb1c5a47c407e8e6b023e342470b8ddf0cee209c3f285d903f103f605f81a303ba33f2076c3b9077e3434685844f0dc9038e2a3857a80fb00ec1358075038601f468186c100da4034008826b1b32070c68291431a0502f62298d150022038c68a8d091656341c07e91e5187209a403280bd19fe01d42298011028e03b407f83cf1a1600f414287f301ae047404a819d19f90476229801101ae47440068fdc81ff114c008883721ea0b6207ec453002203846818225072230e205ec453002207d461c80bd044a038e68180e1850616646fb40bd80ea192c22980e101fa3414360900d01c6340c14180bc81fb07d461c8453000603b4040807d1c5a00d401e803b0e62342c68082dd079e15c40ed40ed877e0ee46858d0d0b2e1b92071c0111fa210742bf8285066a18d42e58b0481c307d461c864b08a6004404b827f200234fc037803919f6343471684a7010241841238d0f0d5217842bf8f15071d02f6008806d0b32450c74786351a0a34042e58d9881770d148e340b78a021202045c60304c5004e39e8cfc801b000c0148019005602646878d15087e34342cb83c913c5001616d8d08800700bc0018d0d001a33f40818105000a10d42238445087e345c6898d0f09c2177420140058042009c008808b1a2603b40028f711a2d00160458d1301da02ec071800d19fa000c68680e119f6006c01090771a22004c67f800501f9004e00980ed0116344c010800d19fa03fc68390771a22038c05b8d03017a000c6868585004e07d472d8337076a30e422b911b054a35541118d0f0c6e1d7c680878b049a236c30c401381da022c6898021001a33f483b8d110006343405b8d030b0a02ec07180e119f602f4009819f19fe07d40ab40ff8006343405b8d030b0a022c68980ed0176038c0708cfb017a008401391cf0026067c67f81f5038230e48e58d1081db038c05b8d030006343407682851a2e161413b827d1a0e34148e78f8b083a344438d87611cfa1bec6878f511a1503b607f800d19fa022c68984e11a1e133c07180b71a06000c68685851d12173c13e8d0481c7000c68680e1067102ee01080270022013406b84511a21022e016808b1a060a04356808b1a060a040708cfb034e000c68684ab001a33f40828103017a03b405d9009011e02446828d0f060e35b42f18676817700b405d857f0435022e83c808b1a0e038467d81a700063434255800d19fa02f4076801104f21fac0719009023a0b3c67f8337064e05740e740e3801a33f4017802d011e024468280e31a1d04760458d0704f21fac0708cfb034e000c68684ab017a03b46db813b22ea189c61c408b81c233ec0d380031a1a12ac05e80ed00ea022c61c81f519fe062c68b811d027a36da08ec02d011e02446828d0f023a1784709418b80ea038467d81a70006343425580bd0b0a473c009411d801a0c1c67e408b80ea038467d81a700063434255800d19fa02f4017802d044a004c2c28d170116023c0488d051a1e09fc071c4590bc2092c0b084028117038467d80bd034e000c68684ab01da38b46db401386fa45a41c9400d8026003468b8021004e004413c87eb01ae003468b80e119f6068c04680031a1a018c05e843508b2117c22986e31a1e344c6888761068612ac1da838a8027341c03a80e119f6068c05e808d00c6004c371878d001a345c3518d13000634340708cfb0956068c2884013801a345c0018d0d088a4852006c0b71a06038467d81a3011a000c68680bd0b0a111c00680131a0e143c0f38c38802709dc006c0031a1a02dc681858501c233ec0768021004e0044071800d009a01d406b8d111a0e11442268d091a26343c19990cb0fc500360018d0d088e02dc681858501c233ec0d1808d00c602f437086e31f821d84006811d1a0e473c287808b1872004c003839302323f7208ec0e119f6) (ReplayFast.packedGroup 6 0xc2bf83a5067a360c01d8d0f1a2e004403780731c0e34142e78d15001a0fa420284810ca2004c68981a11eae33fa009c4b10a5e4102001c03b1a1e345c0038d0d089e0044037804700e6381c68285cf0012340c0ea800d000a09a40058c39044a000c20e87130e363fec3b18747046a186417b8637090210141f584cf02a2004a039c0071a1a113c006806f000a00246818269001630e41128075002201cc20b80dc80e700140048d0304d201d401d8d0f0122002c61c800d000e3434227822500fe34542bf80ec808f001c023403b800e3434227806f001630e400280091a0608940088e071a0a34541e48cef0afe00ec20e8d0b1fa200f436083bf0fb100360038d0d0242344400680731a2e110c68791f919dd01ce00880071a1a01bc0068d170886343c7f584351c0e486c8fc8f74801b01cc68980071a1a01bc006870e80e710ec22480731a21013616780030022045c9094007800e34440268073817a345a026c00b187200140048d0304d2089403a83e6800f0dec00280091a0609a40058c39044a01d400891cb01fa0edc21c8d17009a341404b827f01ae01ac67d80730fda01843c7875b0dba43643608715000e020408c820e809b0024681800b1872001411291cb1a2e0dec07e8285009a01cc67d87e1012a33f40d2921480e7069c90a404d8012340c0ea808f0872002c61c83b7000a09a4112807500c2000c008878f0eb643643608715093e02041078119164900261408008808f47e4686403b80e6391c78a400980da00140058c39002200246888feb1a1e011c686803b044e34047ed8d08808f0024688806d0022113c06b802b1a2a166c1e4850880770024688806d000a002c61c80110076344c228914301ae341405e8d170b9e011c1d6807d1a023a3c46f8846808f002c61c83b9106d00ee0058c39077210fc04880091a22001403a800b187202f468b826b016a1abc36e857f00763a3c68040099a2a00140058c39009a343421c80090afe166468b826b0c761d4c30e4009809a34340028287001630e40088e8f1a0200ec11380470d921cd4149821b024637da002cd071a2a001460b8d110012340c13a804d8b36047a004cc171a22341c002806f0022027c004843d086e345c68782790132035a004cd091a0e34540048d1706660572004cd07013e001403780110012055c68740099a0e00240418d0504da305c688804d001630e403080b7011e1b8c3a386aa816f027c0418d0503aa3424683800500de002468a8011017e09dc19980d702ba0a9404c8d170c6e343c2e7872c813f020c68281d504da002c61c8d09182e34440268d07000a018421a845b08aa11746898d0f1a2e027c3c381a719f5027e04786e1206e1682041c00b1872027c68482231a02341c1998082813f305c688804d1a0e001403780090022342405b9057013e10d422d845508ba34046898d0f1a2e07440488b3304e23f040708fbc816f342460b8d11009a341c002806f001234540058c3900c20044682808f04da10747e08277016e035c21a845b0dc2344c070c78710fe33ea05bcd050132210c68785930b2e17b468b85cf108d027e60b8d111a0e00140378d15001630e40089057013e316422a86371a16343c01e83bd15f10016595800480e70f3c20a8480800b001468680091a2a002c61c80111a2201341db843900e6343c8248ff70ee20384682809720a6340c38680b70c6e19342358d171ae609c40c58c5904463402070c70d045a01cc6878d0d001630e468883b7000a345400881331a061b4413a8df701c2414c2f682a50b66463c68b41338012002c61c90490eb23fec68a81d502ba168468b407380e61c34078c277054902de0088c6120ad027e1398d3680e70014008809920a6340c6868d09066634543268d171a22194c350800b187209c40c582231a02020c68281b91a26342421c83b7009a002420d8d0b067e03c40398e2c810709cc7e240059a1a002468a800b1872035421a809f0d3e02dc386815d207e0a9468b8d110c6e020c68186d11d1604cc2d985ab031a343c22b8d13037234148ed80050ced06360058c39076e01348248ff70ee2410c2358d0b080a0dba041c435001630e4138818b044634041268d0503720754041418b801630e402691c8826709ec7d88260816f1c3488d409f81aa1a84386871881071cb468985cf05d1011e1db91e080130024681857f1a2a1c340ae8d170b0a34340418cef008e344432b8b2907a2113c15380b7013d011e68a870d02ba345c0048d030b0a34342bf808319de343c221800b187201340238273053e0a9412686371a02088c01d83c11c664782023c04d1a2a1c340ae8d170012340c2c28d0d0afe020c6778d0f001630e468280471a160d1483683a6808f173c2308443007a0ef46da834106ce46f42ac804681070eb40048d031a2a1c340ae8d1704e20f241e28d111a16020c099415d8c9a3542099c01100de415c682813302af026413b80d682672bdc688408388b611546898d0f0122020a072c2770541020e1e28d0b075a002c61c8717069900262bf8d1504ea3a4c7538cd10012344432b903f054209843068fa50fd100262bf8d151d4e341400880831a2e09d46fb80091a1a002c61c81b91a260bc432980e51d16446a072ce93229e3342041c2751bee0324668806d0e49002613a811f0011))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a423f838f0b72226429f845d114619e403783d906ae38c435c83b286b30d64419446b80de01ac79384a71c150d66234889706b212fc451435986b2225c234c51b1c490d664488fab1136033431b82a500da01ac03482ef10de200408c820d1baa3fbc162835918d5119e037806d08bf153431585a888bb224423f80690b7a0e3a1d9c07d112907160e28cf707663c9222bc6730cea16944508e1084ff17942f5827f23090ce613e8338838b071426c8cea88ab3dd450c444d820a40b2224d095088f1ed432044418bf221921bccd870d7a3a920b9c8eb06f22fba0b8c4411ae905be0b7817302e236320b7c00302de34ea221ce611c5605bc6d544419a5e05ec0b78d22887b137422b835288771e742c64435948a10c61468aee814310dc20584690dae0282215c28d13850ade82782b6884f129c2528ee6883b19dc20dc495092600ca021c85f0086347c2088e0280cf018c0338de2872713ec2468513072612d20d7c53b035e14ca20bc4f10a861854269441593c214d2206c69109e237b21c0c68f0f261e9c3d688eb081a220a136c42704a5002e005823d0c06289c6a086a109b63cbc33b4231870234a20eac1d504da08c2209c23d20510c160d983052371101651f8363146d0eae1d58f6c87eb010477b43ef9e163bfc75443ed89ee13d450d43eb87d6256c25f895087d713042658b2687d319d403784b6834b122c0a681a487cf17e43e443df8a0e3d0a1e9c5070d66104a1e7c7db1b110f2e1808ebb1b1105a60b481671be6041401780d3074a12ea1e3d119054905e63158178878706f437343b98a363ae41dbc1ad215104a628e8128876b35840a183af827a312a093c6730ce2049c08343aba2023f7a1c9c53503560df21c8c3c907850e3e03783dd11210e361408c5e86fb073c29a4367854a096a1add0671b950d4653e85f714fd0d362898cde868306cc854433f932a17dc4cd433d9c6a138a19cc67501cd0cbe2938e1e83ef18ac6324103820605a2074c54d03ed003e074800e860f16ac2ba42f189e2235a0acc55902b10ba627d83ee85c7153465c42dd853a4592077c13901dd0b6e2fe913a85b3182488742b98312027a151c5ff1dc506c62fe862082d706c40b542a191e6172214ac2b921f90a4e304912284671ef411942839fa642c20f3c1e7132109e602c874884eb140429d427384e60ee41da83b119b909ce13983bf0776339a139cf0f07823362138c5010c1611e41b5842a84d73adc2598319211109a6802830084cf0f7c61983dc849f3d542aa4217842e07ba11ac4f3029a40e2115c5032045085629f909284270c3c89a4211861e1f02107c5170d4907e6240853283ef18ac0bc85ed0c0633d20fac20321d507a61fa835b092a044c02d80530861079e26384cb097e26120f2c4b701ea36e20eec2eb0502461a0ecc6050aed075e0e8868d0d1240cc8368dc90a36123c84d41d19586130449c41c385de053a0e0c56d0b8505f60a6830d037e05f432a830083730a3476d41a587ca1e0c2e841a1829a0c020cfc53f00e506761578e7e81c717fc071419b8d260aa43e1418d8a7e19fc337418b8be633b20abc59922bd054628f813b8c621a92099c36b2329048e4e9830b13a104860378cac823733742058cda8087217c6fa404198b6046c53e4037806e01040218c9c823f0a441d1401d803a00b4089411d8502394a08dcc5b06c229ca08bc111021e303207fc05b03b503f6349915081db016402a819681c30d9484340dd81f638ba05fc5190a7202f622784b8816f1f74101800c816b03dc0b2409f80a602b204cc291074d023e24a84931e91020e041808f1916088c721408f844e088464440839c76321c1128e38803700b400d82068103180c11e826080ff1d54350407d8c0e3cd203dc5f31d9d00f6088803c80f3182414e866080eb43dc165407386ca1ae2038d16b229d01860df832f0ea213e434e404d873a3b1a023d07f0c8100f61008c90807700ec6b5814518dd00ee09f813918ad004e304860f090100467f38c8c801b18342bd400b8c0608f42f54009850a398a003c1b32251001602b91108007001c686803b0006116c38b8d128007002c61c80131c5a001c686800b187200140048d03044a00ec0098cfb002201bc7038d05001a000c3608fd11f72046c4924013801a04ea001c00d000634440038d0d001630e400280091a06089403a80130102342c1d68345074500360018d11000e3434037800b187200140048d03044a01d40088e071a0a00342bf841d1fa21b0408e90dc801b00ec0018d11000e34340058c39000a0024681822500ea003467d81a71a2638b41e080811a2a1b94038400d893e000c688800d000e34340048d03000a01d40058c390962344c08e83c10a1603fc687877108d201ec6b9403b807634140038d0d00de004470380031a2200340038d0d001630e400280091a06089403a845d08aa345c687863b01221cba01dc0031a2200340038d0d000a00246818269001630e4112807500c2023c20b8e910eb615fc3c586c50026342c1a2803b19de23bc6878d170b9e18ec30d403b801630e400280091a060eb407f4013807a0ef48f04003817a001c686844f00de002c61c80050012340c1128075002201cc7038d05000615fc1e88d0b007a004c3b286c50e2a01e40268fb88027011c0038d0d089e) (ReplayFast.packedGroup 6 0x1a47f7835b0e1207d4110900e86b7051409f82231ac5008e14f80cf01560334065806b058a1c2401181f5028a04fc6b441f580d601a47ff4023819e008c05582a1026a00941628fef002e032c14f81cf01860a340fa82070de20d6c47c85b505de21f21adc4cb019d07d615080c3051a04d42dd85b903ea219a14fc0cf015601ac034829f058a0ed4204429f853e033c150806d00d601a40a3c083231a051c09e918b06b30884635429f804a04d40668c61207e16e426c8c84804b033c01c80c3019a032c010801721c2009463086f10e12207c0df81130811009687080cf054200e406180cb00de01ac0348025002e0a7c1ac81cf0a061bc445b828d18da33142538139115a315471281890a5e310466486a11e8e1b3c306837319850d661508069053e43840678039018601ac1ac86f1116e0a348c68c8a86b3033c15080ab0072030c0368069103e06fc04182c508110a7e87080cf054200e406180cb053e0a3411288b71b8218241ac429f819e04fc0a280ab00d605741628d6882bb033c150813f00da01ac6e781418446375209ac0cf054202ac066806d00d204d414f8ca7058a318c0ae82a1026a00e4061828d10ae12c44334135819e03340a082a101961c2409a8427093e363c035806906b5127e16280aa884f01b40348e411926088c72441358186033c0df81350c1203642588da2828304d430480cf054200e4061806d00d242f43308f5711b206fc06c881e826b033c15080ab00720334037806d00d20a946538427093e22dc1628c63026a23647ab83dc826b01ac0348135028231e20bdc8d902f6312224fc0c305420a340368069019a0a9465380cf01560b140ae8c62884f183430782a1015601b403480cd054a329c16280390186109c14690af116d109e03480cd05420a940368c63019e05760358069199604dc6f540cf8542030c06780cd00da01a401280170046127c40584270e32057465381f1040e094430486030c1e205440883fd051a221c77785cf1d8505763fa80c30542200c0ae85bd102a0a342da880f019a109c38c849f101601b403490d50c06204430a88871d46088c66644278fea02ac401849f02ba134c40382a1018601bc036806b1f563e742138c61102a0a3474d82ef1f8d109e401815d093e134c40382a1018601bc0358f9d18c2205414684db084e37a226dc803093e1a847aa84d98a024392269ce251eaa3cdc872415d81560a8417a849f1016205c0618803063a1ff4349830b08d2201c33d86870fae1d4419687f5050e0a3440a8ce90c1213b480e85f30bf62044402862302b9127e401849f1e2207d43fa449f81860a840558803093e205414680cd054a01b40348f11102e0bd4162831d194e1ff42d7830b101e3f0c19642d180de01b40348cb7088a32c2150c03905a2134c26c84dd00de01b4035884109c213ac26d850b107638947ef86a30541142e26c803905a2210427584c50fe513ae42684e18b6a20d226dc03905a2136426e806f00da01ac26d84e1107638947ef86a30b51138623488cc89bb21042d7883489b7136c26e84671089137616884c5101d136e33d90f500de01a41ec83571dca20f226cc03900de01b4035806909b216947ef84db09ba0f7440184c51159137626d806f00d601b426c84d30b4a3f7c2338ed711c6169c309803900d2118426e84e1115a233c46583db0c7e0d5c3db879311d5138603780690cf61314401881110163bec1ed44dd902a131446844db80de01ac03684d90b4a3f7c34488170982235226cc2d11081134e168803909a63f4c25888b289a721042d990f485a3134c25682d11099102603580691ac20e066338139189d0b4687a80cb10560b447a381cf10a10b4687a883909b220f42de88490bee030c3f980ab0afe033c066802500460bbc4178409108a155c31a83fd0c2a0e0434d830b10620ac433b848305a2324408480e085a31a0429f806b00d207c4162855d1a861e443ce87a50b16174c168822d1ace31ea204c0cd054a032c00b9173015a104c19343818bee01bc034868f0c2a0e043db863f08c20f641ab8ded081205ca26cc4ad0072134c41a85bb1099134e2568689109912c6037806921a512b626587f289531704653449f80de01a42dc90d288df17c479f446d8d2221ea22ec60d01b10fbe037806907ba16e487243b3876621ca1f4c5fb0a7e3dda1c7c30b060102ae1c7868d102e0e3c25f80aa8767146c877438f87660e3c34680cb00de01ac03481cf0a060fbc08481810996130446a83e91646389416388dd0a5e07c4277848707b21a841ab85730bde12746ff88e687df01ac034803a876701ac0348010871f1a3445d84cb10050d6606c81ce818722441c783ef01860ecc2e08833019a0a941ac806d00d2326c101885487df0d64346438f871e0ece0618359019a01b40348833054a43ca1c7c38f0186227c1ac85b50b5e228c44c85f71e3e21bc33e8f3b0a82119c44e438f81860d64066806d00d207c489288328187030c44d8f911121030e0618359019a032c7bf814f064d057623d865c818707c41d9889102ba16e444c838f0cf2030a0aec35902ba01bc03683ee82bb057443783591e3d0576311889d0a86184c448835900da005c011883310b6083484985b902ba191479c879f11323fcc103438f91223e74451435991220d6444f8f911136)) (q (ReplayFast.packedGroup 6 0x41b20fac1f50d3e0d54150437386e617dc03f913486e70c2c847435b80fe3b42150c0c303ea1a7c15083558a9a18ac0bc832d9eb23eb2150c1f509da01fc1508bb9169a2edc5d88bb30cf217dc17bd01d05cb0c342818a04854307d404285bf09da0dbc03f82e507c23d641b983651c560a845a8835517990a861ad848706ca0a840a6832d09da0bec17b4373810a13b45e38b5317ae121c1b984bf01822ef428384b286e70c342818a0a85cb02142df836f05ca0d947158337179a0d6e5ac814d0a06284219bc36509da01fc19b8b5106ab2f246f6830d0a06282219bc3651c5613b424381d50516053419b832d05f701fc29f90451bda0bec3c8433786ca0bdc196c50314190bde276807f046a0bda17dc07f05f21adc33c8681062e2c5a17bc50313e90b9604284ed00fe2d4c16acbd717a219e42818a0b04130c3480e41f583ea3d641048ecd07f60d5406186770c560b92104c20905a73b5456042d1897e41b45d6420983ea3d6410485c9233108260fa8f5906de01fc2df820916a22f1c5e68bcf179242e427a84bf1c5637b45dd82fb1d9217848364209890e082427885bf010a0f841b7807f05120d947158ec905420bec3ef80c10ed20f4a150cb5b051612fc2598b4e8413176c35041f583ea206c0618208853f0c2c55d420983ea3b545608ed510360dbc56280850b7e0a242e5807f090e0d9476481d51c563c5c1f1828b05fa1a8c2f68f1d0a7a154c137855b22023c4c2c1820922f10a2e5ad84bf0a362d3a144c01111622f5c25f8bbd04f7146c20a906c846b0c2c6f642099dba187a0fac27d0d42180c8c241d59e363c5c2688e2a839b40141f3412d86ca37b2042c5f90bf62f5203fc0110d1e01fc45a812d0a2e13ec042407f825a01fc0c0c623041d055627d80ce826342ec5eb41158022106c1fc803281fb00441c440cf8022145c7d18085882a083a03fc0cf06420c7409680fd0562055403f81151922021c098848d02da46bc0428789061104c64b890e3026230940a28c2a822b03f403f8115025a033c531831d063e40cc162900302da438c6128c2d044e30bc618903f1ebe145c29c411580fe03f408a868d171d045634280fd00fe033c18e8afd02aa0ac4096866b0cc6298c34387cd0e6e0b4c104820d171218ac2a682e30cee16a42e4848d08a901fe08a80cf02aa0ac4190807f159904560968155019e0c7433586630d2e04544a68921051a0cb43a6873b05a6083428b8e871315045609686950d2e0454146832d0e9e1aec575820e80ff04b40678603144e058403f4115802204b40678177056204541438a370daa289c10081fb02c2425c20e4115819e0c74523812d0cd6198c34b832d0e9a1cec16a8829022a29c40b6c48d1b910576315863c82ab033c18e812d01fa1a3c335869717162c4c5ef8155235e2f0453a828d065a1d3439d8829131905563478bdf01fa2e2c309868f0d2a1a5c53a828d008d054e34f853a825b1a443478bcb019e0c7c096851f0f6104d634a8669051a111c849412d80221a4445780cf024b0c8406b411b8aa6455a07ec315019d03ce2fe865a80bf13ec02f40cf8d261a3c5ab869116a213ec76a8ab0819b44ac0cc40cb8c0e10ca061c5c30d1103063488f4081570b7c13d408d866e47aa037c011022243e2036c5ad008101ae07a812c80d3153430191310bd9008e08d8c428023008c00882f30d1a004202fc5170a6900ee101860d10d9004600884ad1099004600888bb099600444014025861a08d2008c01108fe009428083ee804b004423f807d103a4392008c02300220bb478f801180221fe444084c5076500866cb8c550446364a008c011004200ec2348817100e3edc33e87cf0faa1f343d186bb0e6e017c28b8809091601a4309806b101e008c18a802480d7008c037806d0b5214f418a819b0ff901a67db87cd0e6e1f543d187cf0efe19f4234880700d2119c40882f1100a14047b287f480d30b3c4078fc71e7a424a02fc469100e2054167806d00d611ac352861300be203c7e38ddd094e163a02fc02308ce16bc19a88e31c4e14e201dc4690046141c1158815102e1fbc4038fb70cfa1f3c3ea87cd0f461cdc35286130076119c19a8315102214d43fe85f109da03f201dc2cf101e3f1c849858f0cda12ac16b40259b0e1ff2010c4c108d2132c46a401782163592008c01108d20092008c02300d601a40108017102e00ec00881cd0225009626584bf100d008e06782a1019a032c14f80230e1200940ae8225044e3252012c0cd053e0a8406580230e1201b40358069004a31b401ccc6b044231a2012c0cd053e0a84065802303ea1c240e78189030205b406780c300de01b4034805f004a32ac6588c81187e32541458289011a068c7e686cd0f1e10e4168852f1cf10096066829f0542032c01181f50e12073c0c0816d004a04d4055806f00d20d6c1108cc51906129c01c82cf041a0bd42da8463119900e607981a300d201bc66282a1007204940a980c10dda1bd417b8cc71ff61be43b081551aaa133c6668e29166e172c0ea8cba86b7033414f82a10196008c0fa87090156073c0c08025026a030c0378069193e326463f84a7051a0a2c144808d034603cc1ad82f5059e40242228439194a14bc651435b80d201bc64f85bd0b6a036443388ed21aa161465441f5819e0a8406680cb00d6) (ReplayFast.packedGroup 6 0x7c416e8ac0848f17141d94015975e2d345dc80150c4a0b42024c625076900565dc830b090e13bc5d888a9114e01fc5d9853f0cf20a2c5da85f31cb246a43ef87c910c60b4417c804906be1e143ce82ad0556184c25f801509ae16243b08246851722ac31185fd0b8a03cc17b865883631ebc105874307c20bfc1168e94818701a4061828b05f60bf43128d21062e0c640d883d317962f3c85c8b0f0a820aa433e85fb00fe156c24290cd17750e26154867d0f5d06c62fe854d036239ec7ac838907f50bf600882fd115e2f3c25f83e39776469c89942fd85f60bf41f1822b17c10f8e243822b06ca17ec03f8bd90a7e19e42ad82a9062e2c4a17ec3170bf601fc1b2848705fa2f7458b837f8a7e0aa4340855a85fb0c5c311848706fe0d942fd807f0a7e19e425f855b055241b458642fb978e0bf45e983e317a2189417d43e3890e2f5c2a1867907c60fbe30982fa87c70f942fa807f0ba21ea418b87af05522c421c4c0311d7d0a2e061806905162f1c5e790b9170a13d418584bf17760dcc8d48bca86e7188c836428b818601a41b9838905160f4e69085071d5a2f848668f3285170d941458b8f1716449c077817285170c2c1b285fb09e20a2c03f8ed117b105ce1f28172871301a43118389076b15340d88f5906a63eb21c4c37300d2188c1c48b8f097e41b45c1438980d20e2406143b3802217f4311865901e6209469e43898616188c1b285fb09e201fc3e08795208a2f741bfc4bf20da2efa1b9c4f1018601a403f8bd7170e121c18582fd17a617d41f28ed31e86141c6908bd10cf2150c8628c7485fb188c17dc2e517ad0bde0088d3c85cb12fc16ad06d1779030e0348b5316a22d6c061816984562d5a061c62305ed01b61a9867680d301a45f680c302d22ebc5a68bb500da3fd45c041a7802244ca036cbb1176e069c18584ef23521a34344837300d9069e03f830b09de2edc3e386bb1766185417d864082d301a406182d502d2069c85c8bcb09ea46a41858ff51709069e0b4822b09e201a45f680c305aa2f7c17281a700fe44d453a42e58616069e7fa8b8a82d301a45f682d517a605a45e383e5090e13c45ea807f07ce3b4c7a187a5029a141c4418a0b034e2f420b4c011178e0f945ea88b100fe0c2c5c3831716220c6c18c816917a2054406b41698a861a040b442d596ae2d4c1158b50818701a45f6807f01862ebc5dc8b4d176e2ed45d8848709de0b543e4900505ca2e0417e82f90cfa0d5618b8b0a85fb0c5c1808b0a85cb0b9424382d500fe13bc3e386bb23560bee1468a6e85f3150403f82d11e7e184c17e807a85cb184c16842d58a820c2c5c08317161619f40eac19b1d8105ae1548e1482d31854243888321221ea417c87ae818701a41b780c302d207540b58bcd05a72f7c115c3e506ca08aa0b5c06906de030c0b481d506ca13d45f682d3115e2f3c5e587bf11d60c343c98a090f6e12fc5dd851b02d50b4e034836f018605a40ea8bed05aa0b4c1b2828b116a07d216ac4f500fe0c2c3e387c10f2e1f441b288eb00e62f84332868685a70d945c5828b87ca08ae0b9907d1d5907565e981d5170e22c40fac01102a244ca0eacbc7090e0c2c7698f43029a141c50581a7802222c43528151050a1204782416b80221a940a88613050a389c782416996ae2d4c5a88b5b07ca0d940b980e98c260bda061cbed0b7e03a40b4836501862f345ef8be307ca12fc0b98bc301df184c83640c386ca030c5e786b51791030e27a8365018603bc5ec8ead0f7e141c186822b141903be243836509ea411417d8e2b01de05ac6fc40c380fe069c11a80c31709069e5ec8b8906161efa061c07f046a2e2c1f280c282d32f5c265898881d32d5c5a98b5116b22d541f28365018718540b9406980d203a40618e870a9a23140da8dbb0ced03a61458069029201fc0748baf17722d345db8bb10bee0b4c17289a90a0e12fc5d6850302d103a603480e9010a16fc0b5814906de01fc27a81f506ca37e416a81d5034e2f245ee80ef00e61994281820914190b561b28bcd17b603bc82241d582d60d946fc84f502920b540ea810522250b560088095034e2f7425f9017177d069e1b28149208a1e5c3ea80ef1d4a2f3a077c7990ef21e443be84f5090e0dfc26a849d07c612940d380ef0dea1e3428841d580fe07545e48bdd17120c2c4d484bf0a0e12d45df41d580fe411411a8791171e2e143be84bf090e13540ea8b8283eb03a416a828883ab141c25a40e9810a2d4c5ad8e6916a901a60fa86710cea07541a983551d0e18ac0bc80e9103601a43018f930522452c22d8dc686ab030c0ea4337805a422a0eac1d50517172414542f7897e41b45a7428ba3320b8c7ac80e883ab01fc0ea8baf17722d345db8bb1176619e427785f705ee004445582d1097e105428d8bac83ab07d42df8085051619c41b783550d3e0b541b28353066e17945e686a303a90d4e1a9843d0f610b5627a808500fe0b521aac4f503ea16fc042828b09060dbc144836506aa01fc1da838917c62f6c33c853f0ab60c5c1548b1487130e241d943b580fe0ed47688bda876b01fc1da8ded17110ed603f823507672f74265898a86ab13d404285bf06aa1a843018289159a2b241b2838985f638aa1aac30b170e2e3c7348b8885170dbc5a98b5116b60d9425f828b169e07541a982a18c5a))) (q (q (ReplayFast.packedGroup 6 0x13dc260849d1706121c1c98b848157005414490e680c3033c034801500c222e44c780ab0a0202140e8c4c1178502ae4c782b117aa2edc2608bc307262f3405582d280c300540bb80610a023d940e88085802209ea03fc1bd0a75018606780850bee01fc1278061140a260c18781bf0dcd0186067824f00d2005415880850bee01fc1b281f905a2074449c8393015646a40308a0e83f3033c0428365049e00542fb807f03f20c3c1088795001646a4030898c80170ac400541f980d2005415891b707262824055822b141d002e005853d00e50216505898903f217bc0428f35176107e6187807f1a6a1d2c539828d061e06fc19840ab81d21a3434485c31d0e18ac2a691570cee17b425780ab0b5103a62a9904e819f01a400a828903a20054144850301d202948b982bd0d12033c2e182ab02a213040fc8983130e141c75642ab975a2f041158bba81d300540748289863a431a074cbbd09822622034c01103ce146c83680690a0203a4449841481d300440348501002a079c190831f0a3641b4144807f055603a445e8be317ae284c4e585f709ee0f0c29b40e98022140400a831d01d20b5445c841485ab004428082d509ee208417b89de85ab17dc03f8ef91eca2a92155cf6505a103a6008850105b501a603480e9171d01a6144824f03ce41b403f806917c62f5c0988a1305560c3c3158ded17b901a60aa824f20da184c00a851b063a0be416a8069176e42b45088bcd0d6a0c3c5ed8e8717be0f947254069849e41b418e807f099601a41878ef9129901a64ef8a050cfa0d947728e4500d2283a17cc24f00fe282c5d88b11061e021477c42898a060a2217bc9cb0a6e06f43854289802a0bdc052828885ef079c172d06d0a361c1422981f885b722c420a42d58bf617dc5db42d19e422aea155cb8f02622f84509830f2351056600890d6814b3d94052815885170d948d442698a2e458c86d84e6849f13dc27a8a0483db0044192818281870b848ae403f807e139a012c01101a645dc782401582aa009403e8014818318048cf40698c562832012c0251fea01a203dd073220d01a6012801500d23cdc5628ac7159a01ec2fb84ef018601fc3e490050342275403d80c31e8a180427785f70552121c167807f1596150479f8683218e2b0a03dcfa7154901a679b8ab0809305341344025804a005402480c100d22f3c5f185f7062e2c5c567807b09de01fc7a38a13029a1a743a2830080f70c345678f47142501a600a8025009201ec06080691e6a183c566406983da01a2105c51f19a907b618b80111e6e01fc2fb84ef0f82121c36d81ed0712150479a869f0c02405c79941ed9e6e2a9203dc015004a0124060830d00f6005418b8487061a1cfc0f6867d1e6e2b2c2a081d483db2a947a389de81832d6c0088885097e140480b8b4e809300545e38b5317ae2f5402485ef1e69012606084ef0092184c17240c1861a2b1c7a38a0a804b0054012806880f728247a38ac480d33cdc5624025802a07b4034807b018200943078ace804b2f8c2fb80c3004902a630780a904c1030606080e9899625c2061c29f0c1e030a060c1ed00d201ec277807f061603045ef85f309d24072060c069061600540f6807b09de121c03f85f71e6a183c07486130d4a141c060861309de17dc34e87450416173c17f86672039082e8368f3281d301fc2fb87c70d761904565828d080a46a203dc4ef17aa2e1c5e983ef00fe0c2c2f887c70d7619041468a7280d307b400a8b5316a22d645ad8b5709de01a43078ab080d301a407485f100fe1f1c35d8e5903e201ec320822d1cee2ac20f6c73f002905a61168db0804b2e3c0b4848700fe1a947a28507004a284a0b4c07f09de1f1c35d86130c820a3453c40c386160c347a289f480d32cf47a289e6809301fc76c84bf08c214043828bbc802b01a400a804903da030c5da8baf169a2ec41aa848702d2082c5d9416985561504340828b0c26093c35240c3802a01a402481ed01860c5c008816905a222bc1b285fb00fe2c3c1058bc906fe12141f142d186ca17ec11582d11f4a2c4a168c48700fe0dfc5ec820b8b6240aa061c4f500fe2f1c5a98bd3090e17d41f2820b01860c5c588420b85e63a32061c543018507b631185fd104a1a9408d81b10aaa11440d34049802a01a40248baf169a2ec45c0848709de07b45da85f305a2082c7628bb2841717cc277820a85a32e045a68b0b05a23e7c5d942d186160ab6154887083db22ac31185fd0d4a06ec08d827d03da06c2105c30b00fe1f043ca8d5d03e2070a0f6c011021a41a439441b184fa07b41a9917c81870aa434087af04161ea47554049802a01a402480c302d206c45c2830b17960d9427a91a883630d942fd84f504562e2c0d88f9f17b106c6185835a82d305a45a840c38c461a940dd811b04fa3e9c1934049978e2d4c5c384870616030c69080490a0e3d0c5e940c396a62e1c1858bc7090e13d45e880c317a6150c0d883df0d4906c61f285f5061601fc75a40c397a22f1c31180c30cfe0b52061c6230d4a141c0dd84871f4e030a08dce9502360b6a061cb53170e0c2c03f8b11064e0aa413e81b10a7a0b6a00ac06901862ebc5a6801517020ab43128d21049f2b04304824e855b121c5dc8bb3048e2ed418b816b16150aae1548354851701fc3d786b70f521e442e99059045a) (ReplayFast.packedGroup 6 0x24042ba830f08ba131c4a6868507d617c42fa85ab04e2253a22ec7fb0d1e40743e386650f5641b404281550c2614044a985d107ca253a1a6c4cb01521a141f5894b0ff60d344808575061e46a41b2894f081f1404042434d899602a4149c68507d61fec31e42718b720d3413840a98152132c149840f0cfa1a1c3e781fd0d1e23fc4f68d350be2124c4a2440f899602a449b4293899602a414987f70c790a4e0548fec83fb0c3c47f40a98cfa1a1405484cb08ba183410181fd0d0e1f3c3eb87410ea246742c7830f081e27b42f8861b0526131c4c7461b840619344b0896d026716e4099458f8c9a240a0fec0a90996117433e8685120a186c292864d03fa13dc30b895d0b1e0aa4329429385ea0a4a329c68f1c2a407424385f10bea25dc4bf834d12e505ce1b2817288bb132c05486530cae103c2f78f3508b9103e33e86870f9e1a3c20746578cfa1a1c3e78793121e15040398f371211195625f890a8ca7132c33e89791dca0d9479b897288bb17cc2fa89948153117428184cb0cfa02a40428177077102a634387cf0f4e11ac2f985411dca3cec1ab81f1015212fc1b289928c9b080c842464589f633a22dfc649097511f60ff90c283fb16bc0fe438584c238f4131429384063dfc875837f05260e121ebc50108fa146c1db83d688eb11d4089428f8b7e0a3a31ec503010918ee04285bf81921682294c52907bd169e27b85a689fb0c3c18589da892701f449d43cb9f4616fa1bcc54509250d2618583ca814b141405243398cf20de2026c5af0099032e23e80ca860f0d247b742fb860e0bea181c303067107a627e81e881c317ec0704637855e4712313cee92099188630191b288d311a44dd40b7904602da054c0a921be37f230fc05b0709187618589348c37132c26389708c2f185c187830b12051866578830d13b9185e482830d12b9183e25f84cb12c5181e303860f061a27e426289048c1f25742628b408c0f0c3c1858903098a27aa2f1c5e3167e0c344fb45e3861e0c2c4f445d98ce6176417b43058cea0c148b145e186960dde02d83768bbb0a6c0c945db8c62069a1b8c34b06e117661d085a885a30c8418f82d08ba70b1416a9030889b1a7c33b80f9089917362e689ef061e2d122e6c30b061a27ea2dfc517024b05443528633060100c6018834f02490a3e28d85a1051e13722d8c02f07f916ae26589588a17146c19a853889d7142c27c84ea8b4f13d448445a5897e132c4d3428f88e60a3c2d0c6fd20d9167625f8b1e851f0e7428d906d051e12e224fc4bf17fd07f61ce81fd0a8a1c9c02642dd8c12127c16e45999aee34946988e0e8b27077c1bf45598cf215622c7c4cb12f5028e2468d3909c6028c73284b88b170c140d98d2b0591161e33a8c3c8b0b0b1c166811105ed160e03782ca8b0301bc17b82c88aff06ec0db84b88aeb13dc480456d858e0b2400d8dc486ff0acc1bf45598cf619f4590452789f2265a19ec4fb0679144624f825c8a1f4144005446d933611b44d8450d972613e4500450b944213c450b44eb89e62fa20add11302b6145c854427b892209ea273c05b0225138628b820f09f60d541c184e289bb0f8c29c433d8ce2145c19e820e89b702bc78144d983a6374c35244d7813e098226ad13d008a134e31683fa89a303e408944cf87b6079a258c05500b20662256c51f062107be16f81ee87af146c29b436b8bf22b52138c36b08f209c41518f8d07ad12ae07b8f8e894b183487840f58ce619c40ee80f522090f4e1e98a6e893f3a1412f449584f615240ce44938a920eaa23acf9701f111ae25f91a488d3132c25f89a2882b17d41f2814d2121048e0918415061a2aba233c031003e081a22ac2df0591114623a80d6888f006c24b429380a60a4a222c493092a0ff40d484e6884f007c71b441d8d3e14ac32c441b897e2ef220ac30f024510462fc846c852b0a54883440f861e34d217fc48f05fd0fe607b811287df0fe41f78a08881717cc7f1440989de43b208dc6230bfa046a202c6b1064d06c622d811e823706c408d43f989e613e45d743ef89e228121f1c0d3039d0f7e29380d687a70f4c1ef840b080e35221efcef30822352a011c023188e101c2088c4487a73534780840f1de904ee293813a819b03340cb43b58c5a035a1d9c70701ad0e4e16d8158800f001c854438999823f2a14fc29f1561009606280d101a606cc0d6802506021094781431186221a921bfc01d05950d7e0b280b50036324200ad1a7034d002e00a831500150d6e19080d682b3140c0ac4011802210721aac01108350c460088414856f004415b4279802209e203ac01100e9023e008808e816f004405b40dd80220372180c0111e090bfe00890b4822f004408b400580220012004c01100110bf600887dc85f70044750429780220a5a0cac01103290676008819c85f3004418841838022060a17bc01121ed0b6e00889ca8577004415d42d5802221da169c01111810b460088e08855700446a7429b80221c02144c01120d10a0e008829a84f700447a4424f80223d3206bc01101ad07e60088f3080670044019412580223cb2067c6090505002e00880150016043418f8177024902ae3cf909280d31e9c3cf4061a22a0c7417a400b80c201a400a80ab1576002c79b8b80801725c45c38365019e1ddc3cb800b11d62e2a067c9f50216)) (q (ReplayFast.packedGroup 6 0x8c09b804283fb07f44e04335890206bc0e7853a86270a447be9082860702bc06642ff95720c2c55f42f98a7e16246ac855c8573082c15c8c1a831f09840c786a08587112c2fc849e857317dc2fd8bfa85470d841b18bf0852f13ec736426388f21804219420b8bf217dc5f841fd9676046460441cb867e17e42fd89b4838b06ac17c41a783fa24da0b8c1a703f2082a090c6910d262dc207bc6910d262da2073c6910d262dba072c4f709de243205ec3f31a89012e02585f90bee2b4a025cae30bf62b5a004c0890011009612d82630c06039a004c00909fa012c7fc868d0a063c1c06c8171004a02f479b8071204e0a5c2e4839f0606071205ecf071ff205c407240718b0a07ec10085808013012c27e800922a601c415786370ba2124425b833303b9002627e8009017a0cd400a40bd85fe002602584fd0d1a0ae400482030b923cdc1b7831280130ae402584fd0d1a1984072833b03960be405e91150592162c33a8673164612dc8be81211f660cbc0048e0501ee095c1028e9f090217641c440f7865e3ecc23383a50d1a176c00491a2817b012c072833b03960be433082b909fa1a3416180590cb63ecc2b682570aee171c0898879005e03dc1518b23080202f434683898b8e43cc33583d28627002c1de83038902114c83642b980960b3416383891e6e0c4c19d82b904c6180c18143138712012c22c804b058e0b341c48f370ce61a342e483130cae0fd21c4c04b058e19cc33a82cd09fa1a3433080e50676426425b8121071215e433385c6866b05dc70686da86670abc26885d10ae907161b781c486270b1c6a382b3203d048630f812085ff13f414e866100290be684c863885bb0b741df83c11dc10b7666483bb19850a0e39e8f0282e3140c74e817119a9012e27e804b0c3218f2025c333009509ee335800a83cb186c00541718a3a1464141416582e230ea025c3350096095c13d804b03ca0b1417984fd1e6a3cdc005801b0a0214ec29a841f084a1474289816505f109ee27e861903ca0afc3318567017f19dc827827a80970cd427e850b03ca012c27e82bf040a18640ff83d1017e0b7400a82eda0da114c2d042dd8a8e17fc61b8676817f13f430c81e5057e012c10281ff07a20bcc00a85c680f3132448b404b86de198c005866b03ca0bb427e86630c320bfc02581fb00f2002c10082bf017e404c884802f06de186c284864920d902fe05f848080f30b7403c404b83ca006c74f82ff0cc60bb416284fd057e0bcc02584431f1e0c4c1af444386de002c88982f885ff198c0f284fd06de0bb415f8619088607ec100800b0cd60bfc3018f5508ee404c884802f0a1237ec33b44779eda12e4827850885ff153417f44438cc6079427e82ed1f66006c2339013088505ee0bd8c62888702fc17183a501390be6264891708860efc61d42dd88ee0b7417c910c8cc713f417986630b9115de0ff83d18a8a0bfe6e682ff00650b666da8da91b4d079616c825705b213f40f2866d059619cc0ec83d10aed19b627e82d903ca40cc1bc88790af1199e2cb906c8ccb31441108c528927124c25d41e585b20bcc17684fd03ca171c33282cb0b0e165c83684fc8ccb13f417682d903ca0bcc2e3854510f215ec1e8c69f05c90796737860503ca15ec43c82cb0b0e02ec1e8865c85b30bcc16c8f3707110b6627e866505e60b64176837f0ccd19ae33583bf077633da335cce107823c6205ec52f017a1202333c36f0b9237bc8198ca70082002c6708df9027e131c49842d989fa0b64332c2cb056a404c6ed42d98cca0bcc16c8389801642041c4466589fa0bcc331d0cd0b890e26264894683cb19c4339854906f20b2c1c481e4804b06ec01240f58a8a03d22ccc50506dd041e061810688bb24c422e8a5682e305c411185988cc305dc36d465b9ffa406a181c33b05720c0c12d46598cb232d41df8eae8cb30f041dd8cae88cb3dd42cb8a1885b301e416c846519d1195e02d84d084f301640f1867704f215241034129865204a20e2c1c50015194e1d182728b9f328465485cf192d176e06485db0d4a116c7d6464d997a338c2e78cda8c3f016c02e82cc8c37355c67c461985da05dc40c45f5823e116c29943bd9e12335c1de8ef68b57362c72686a489fb3fd40f3445d82322a2a1efc11916610a3e54083e5152509ae27b84ef144904a6147845d1fea04a4176826a825313f47fa88f70b56454c03882af003a03742e882eb025212d414083de8ba30b1c16480591ed116ae7fa826b91ee13f4836851b04d60c6c248812b0b1f0e640d345758b3e0baa27ecff5180d124e3518fac88bb0a3c7fa89bf09922f8222cccd30406187c166428f975211647d5897d09820a3c5cc4459971613244be41ed8a3607b2225c4bf17c90ff619284fb063a145c107803f08b20ff4134802f02c5106e27789c8814713f430c404b89f6144c05184fb1646012c28981611cca14d439884b888230bf433b4387829a0e3a137c2b502b508be2258bef070e09bc117434d898e106a17bc2031046334c163836906da0bda149c68f0a82156a138c3091a8202d2054c0a904e2132c4ab4271815219f4265897d0d0e1f4413890190526244c18788130a3602140aa8501135e1c2c4cc81bd082214e423f89bc852702a42658271102618f2138cbc501531a1405484cb12960fac1a689550526) (ReplayFast.packedGroup 6 0x2410185b9094a09b42be403f834201d40b5811915ba3cdc18d83ed17f204a4123819b06c20d3428b84fb007e0f841f5898108d201a644180692129066e123863909fa18343c08bfd07d611a4154820d0a860b9c0cd86150e7207f416b41a195ba3cdc0d0846b099611a425f8e671325068656e80750c1e18343c08bc507d611a472e90e882d701d40b58a61139e13dc18681cc82d705ac25f8a4a82d701d45e2823b034205ac24284cb12490686265892a823301d456e81a1015218e427e8f370c8a2ff41568619083e39d41f9811915f6279458e8b2d029a40448d641198a8218e4269811907d20aa41c487af0e860f9a1f4c3650a822de45b38b71041a41147568791094610ea1c4c54303361ce46c4411996c2286c5fa8b9502322faa156c0a909fa2a7454d8a5714c2273c5368a930a860aa40a6866f0e8a0e3a0e6c63909fa2a7454d8a5714c22a2c54f85430552121423741a180ea2b7479b81a1060a145c27d82f5058e0b241008388834b02a45458485055906860548bf907da18e427e84d317fa0ab430c81cd0a8606845938afb13ca2cec58e81a51659068626983e9055206820e6c4d317ea073461041a189a608342a182e70f5e18543a181a0883f0bd422c43e987d22de2156c0a9153a2a6c52b82ad14c102ae5bc8afb01562df21f9c65b16e90fa65bf841f21290f4610e8c7720b90db61068a2b04262e9a055c5411fe602aa15cc555001101d656e80750c061e020c6c487090a287207bc20318e2171c17a82f680eb2b74301873f0d4213b403a80f7031a002441f86470572091c1b0834d87d618e45fe8121055211a429f86b70ab61dd41b2849b093a2672123cb67098225ba0c6c0f700ea2b7430186a109da1cfc1a682470cb6134c31c8bfd024216140c6836d166a2c2428e8b1c86db134c09082a906d20d942ad853f039b07341f34369972a2a041098a1a869b03dc269812100ea2b7430186a109da1cfc5bc8b7516c20ce61b283e881ef01d456e86030d4213b439f855901ee002441f86470c1e11ac2d285f700e60c342658654847712fc52d40f784761a4c2ac807515ba180c35084ed0e7e091c07b80a30b3a4074161c5fb0bee2c6a07bc247047601d439f80f70585091e03a8add06d2091a07bc2d50c0e03da16ac5fb0bee192419c8bf2858701d456e873f05860da41a642c38b9a0b0c07b423b80ea2b7430186a109da1cfc11d82d506d2131c00543698c46180c23f865d053211da16ac3d10d22181c1f985fb0bee2d7a11dc4bf16c901d656e873f1046080c2a380e3093e08dc11d82d500120db41b4865700e90b561018c7101c6208c33082b508ee0b542e346618406430a32dcc0b152e28a460a8b3102322e8a324c5fb06a1191e311855586320c6c22885548c7318e4593867f166918e634086831809179e2f38a428c3302a459c8ba90c3228b2314c0a90be5188655b8ae71b122aaa24ec4c1093a0d945f3429385520a4a20dc4f70835087e140821e86d70dac2fc8aa706722aca30fc0a9148918665be8c110232307a07bc559142a01ce343901d0f9e1a44334869301ee1e4c0398b5c8be72afc5228aad15d22ae44ec811915bd0e1e1c38b7c823305341a44017841a046400b45e78bf228e22dfd06d0a3616fa2edc2db08591766062863c8b6313f459d8c091846068415484850d06150467943878dee28b41c38c1089a7134c501830d169501262e680488b1718ac8d08e87046e394a134c15104d10d062778ade84d3145c27d834104d11626348869312c9161e47285f31b59110e213801d0885161634c85f7031b04846108c0916fe306c59d81a1090a06320d0ca2f16fe2cec0d08c12893b2ff424e4581864a035a2bcc73f09c115d61f186b110c10ee628083b8854741b428d91a70c52191c82f830084df140c164826f205904c6151813088ef188c23b43e796f228ac60781a1166901260908bf116ea306c5148b31181601241f3455f91e2223c45288c911d2147447d455d8d221a4c5a144d586a617aa1a3c4d5068e0112291c33d1f46004228ec36504691466338906d0a36177c11984b48a2712447cc444585fe1b9a096c12d1755000e6938d7900050636154874503190a0e2818535015e148414141a99b06186a0c0c3650abd017e0c0805f0a2e13ec1f1844504d2138c2d881a887bf0f7c60041a58c2a069227ec6930d1e2df2272c4c1133913862d0851b01a642a2269c30f061627ca262c487073d04b60968ba2836706cc0b34185856232445138185010112de31080530101127e30191b10bd6179c00f84d288ef394c3524137a25a361464581371b85036e1a580da88a7432406c444ba20e3e5c14a41e587b60792221c5571bb110ce8ab86a4883f1e743e444019f4613821e9c4f709de288a1dfc4f7077d0e0e1928517041e13ec1918383007d09161e9824487eb047474341b78a4605b40db90a887e7407477c867915e90f4e348869307a325942628b628237188c08d86a4848b09140548685203a19e433e83eb0a363a1c554424589da09121dfc4ef13ad0eee0918503048b0ee47f641158a2e13ec14b8114816b3bf405a80d181a209146a04209973e2d1c4fe85f704110e7e1b28e0100e504b65d3812d17290e26272811286c7073c29c4361936e1304600433f9e9643b418789f286770e742c3402385b2)))) (q (q (q (ReplayFast.packedGroup 6 0xfc01d815100ea005406c86110a0602a417a80710a9e02ac2e483970622148406b8633050216a2055c54f006219dc22b8397068a04c477b40a3951613044984075802a00fc0548bf916da140c06c8049204e01d4087811105fe430429283c3050500ee05182f50076005401f80a90b82161c06c85791e6e45748a68abf05fe37c476d8341034a0a340fe40a38076170417a801507a200fc0548b6d01b213848ae86111be211740fe90c10a4a157c14680711db6007c12a8f6b1a8d00ee12b801505ea00fc01d80d900ea043c08880a915da2afc1a08b6d088a06f4141407585ea0054875820504dd00fe00a803f0093176483d403f802a00fc2818cf0807f005417a803f0a9a18ac1fa82e311be16a403a8397073601c4055403b85ee171c01d403f85ea005406c85ef0bfe180c2e082a7007e2afc21a8eda807f0eec1224015809200fc0518eb1002a00fc0db80a3807e01248668049014622240518049002a00fa051c049007e0f5c051803f009241b428d83b70c52182409085110c9e14e2090c5932219028e02485fd08ee188c051827704fa44f4079865d08f6171207bc1eb2219028e08d84770c46052c6744049807e012400480f7073a028c00c80271de2206408982c90cea19cc24940a3807e012400480f7073a0c6419d8529014503de024803f107e01ca073c377237e0b2a051cdfb09720c6c6e6812a80e70024836851b050a0c6c0fc850b0a7207142c7404982520124039803f014604840548c2316fe28bc5fd8c1b0a8241b40db8613082a304a051c049007e01cc05180a903362bba051c5450c560fd450c80a30b510126094803f00e6039c09080f709a601245018ba917462e5427c828a8093039c07b803f009201ca090c54d0c560fd48d140498416134c83681b70c2618ac1f68b6d00921eb434e87c90f6e1d143d2838717de427414740e7807e0ee407b812101ce01cc0cd8abe824303dc0738121051a04d4269803f036e09ac79b8aed025904d6090828d01ee039c5fc84d307da04b627e8f4a82430484094c3b9007d048607380730336187a073c07301ce00fa07bc073007e02a4073c62b20d9028e1d0862b22b101ce01f80730146308459d8b7f145e2a7c5d58349029a06dc60940a3807e15e401f80a300e6039c5ca8a0309f22d2c34984d30259039e039803f01ce028c146820b036e0fb4090833e81cf01cc01f8a8101ce028e05184e081cf273c27c8a610d262a6c2698339152d01ce01f857901ee01cc4f880a9025200fc05180e7174a2c1c5a48ba10a1a19e434982d52039039e4f880a90c0641b40db84e90c2618bc1e980e70d0e40743e787d5054a14443a087a3045a04d41618b2e826b3cac5bb821516e503de01f857900e6297c34989cd14aa2a644f880a9014629fc54a84f90c923aca051c0f7025101ce09480a90c0600fc83681b71e6e1a8431780f709da17041528073026a15740b980a316022bfc19c8b0282e705cc33e901d0412178c73385cc82e717e42fb8b90826b0a3417a8eda80e704d40398a6914b2271c532855d14ce0c3419c407382e601cc5288a4d149e2924348833882e70c2c18789c4826b17e41a84129807e1384094803f036e17ca094c03f036e048c094869302e60684230813507a613a42bc804b203904d6094869320da184c0db8123026a0efc76c41a18a360edc29c4173807e04a40b984e903421a1c3e687370c4106860db83d30d26048c5358a9114aa27340a6838f07721d142f3869c82e700fc094869320da184c0db8123026a05cc1df87bb0f820a343e88fb7154505ce01f813502521a4c28d83b720da184c0db8123083605cc2808eeb0a6d05ce01f85ff0a8e146c85483b720da18b429c8481072215fa09ac13507720daa09ac3b90bcd04a655b81b70a2a41b43098123025205cc348855d16d6297409a8af282e71f043e88fb7154104a62fc83b9156500fe01f8add025234843128ce90376052c19388890571052e304829904fa144412f84230cb904a656e803f1e6e05e40948fa303ea09a2094cadd02e6052c26981f7007e05e40948f370336068418681d5045628920d0cb7104562dd20a5c17317fa00fc56e8f3702f2066c0a581d5034204a40f981f79e6e13945f341f39e6e0fb414541a187da13f45fc85b103421f0434e87950e8a0e1c8d6836882970fb427e8bf914c227cc5be888d16e22d840a58b7483ab00fc0d98add02f2054479b83ff033605cc60c8a2918162fc40a683e522ba26dc1ef8dbe8337414430682030336409c3139007221a09b413041a1839a068458441cd839a28942788a1a839b13e42798bea83430aa41b48a0317362ea45ce86830a8205342458f9a82970f943e48e5923523b4c3d281f306ba052c117417395ba00fc0b981a11f4607d20d0cadd1e6e285401f8add02f205cc004819b1e6e2fb45e283eb0c1e11ac2a0867d00e60c340c681d480e719f4039419b8b5e41420bccf370a9a180c3158e8702f21e0421e832c82e7162c054416b848638fc1bf41198b66197a055c54d03ee3e4c11f9185005a125a03ac4650b9100fe0d0863900ea13f456e8119007e33a40b5883f053a0ae430986091e6e19145fe817301560d840cd840b0a821dac1548b270982256a0cdc6f7183e0aa4106853f05cd02ae0558b7482e72a045498a9702e62a720b5c29d0c12) (ReplayFast.packedGroup 6 0x41c089802701ad041e302805b0afa16e40f3403b809e0054157811b00760164162811309a20ccc2e880fb0a8a0bac85f906f0b2a3cdc21391bf099d00ee01d81070236013c2138015055e05547b786772412079c2ca847920960f7201dc107002a453c08d804f003a0abc01d910d15ba04a4395403b884e07a47b7803a82630b7c0a740b58a9a02d433b4107802a013c00e8131221a2b748a7811502360c9419183fd03362db450a8bed0a4a079c08381f91e961b9c14381bd02a60972098cadd02f2046e0278015055e046c02c82c50226174407d81dc82530c8c152411b802a046c0278129055e0e0c79a860b088504a639f811b802a2b7402782af023604a2096c25d04b618340298474825300741fe910d0886183426b411b802a453c301811b01163694130411b813e013a08ac0970126031c1b340f3994e20b2030c0290056155a027c015063a013c79b806080e7009c0158496809f0554030804f04ae046a030c04f0ce2005415780731f52018416f80a280c300541578add059607c465f8061009e01cc05a915302aa04540798541178a301a051c6251a42168c2d485b3036101be037811880e700541578add059607c465f804f0ce201848a98155014601cc094810d210641bc0f3847f07b104a608a84690a7e03ca092c6050b7242f208dc03108ce111a06dc32502aa19c48a983530bd617b434f86a306f9032e2ba8538808b0d4c02240b59d0e10f440d40a38ce2180c3c084d4811f19c41578295071a086a039c87501b5013e00a8073011e013c15786770a9a3c346ce803102aa0c9419181511e6e100c103801900aa01742ed404f811e01cc00a82af0cee00c40f18f3708ce081c2ab804f00aa017406582630145023e00a82af011e36740398031237e07c433b854d0a7a454c0aa8151016a04546748d210c4a1074837852b0b6602a208aca1516da2fb40798e57020f181c26940f388d60d8205ac08f02a200541918325055e01cc0188f0d040e02ae00c80d68153194c005408f80e60054157867700c20554192803103c602a4100808f1f2e01c4189802b069602ac191810d01ad02ae2e08f6b099d023e10085530c0646fc05a808f0b823dac1ed80a28153119c10391bf0aae013c08d85c11a36028a052c34b01cd023e2a9862308663a52039c015055e19dc7f885490062159c2b582051ed6346c0f3406fa23a2fdc144853a80c3005418e8015055e0b2c0ef910d00de05e40378237002a0abc1658251049a32fc04b8073064a0182039c015055e01bc65f85c10596077c11b8097040201cc1aa867104a20c9479b83530bca18b40f381f920de099a039c06f002a0abc16582011f52025c33b80fd02aa06cc083406f802a0c7401881df1f2501a63518310806300548a990ea802b005403781770062023c03482b10612061c042406f80e601a400a81770062023c088823901ba0ac40378291021e36e2047c015011e4452051c5c70016186c284827a80e700c400a8073011f0c5417a4073856205dc7bf911500b2077c06e8c4d0cee09e42a384aa80d301a4018801502ee01cc15882f50ba2107c7bf911503f6080406e83f9022616fc513851280d3055400a80310642146c158806906123cbc6f984b480d3005401882b102ee01cc8368d1d0cee0bd412780688063005418a8030807b10646588221198900c600a82b102ee00c401e90c302be13fc0f080ed06aa27fa01ec01502ee00f40948201006207ec1aa82b10a2e13ec14b84e300660fdc168406d854e12a201ec03d002a0ac4034c2f50ad9018631180f30cba11442e2403d802a0ac40bb80310252023c1028203007a3e3c0b08410807b04a400a820503fe00c40bb81148077153431582e31f0216a2018c031002a0ac403690c302ee00f4378803a807b00540368031007a3d1c052873f01522b9201ec01500da036428180310562430c7d981f1064205dc034803d04a207ec613860304aa0c2488f80a902920c7c0198061058a2ff4051812d022e02ac14885c90b5207e43518124825b170429281b91301028e54e8a81152e06045494069802a01b401882b1218605dc01dc467025a01bc7b781e2806301b40188503103900c603684a1002a0ac403690c3206a00ec0bb812d021e01bc17e80690cee00c403ac56f01b101a600a82b100da430c09682c504060a9c7d980d90bfe02a45228069086201d474b406d80da3cdc0988015056204b413881350146077c8424135802a0bd4120413184ae01b205ad16d016901b6036801505620544168412d802a0bd488a4129a10a0052051c2b101463bf2068cefd01a23cba05ac1d30bd1028e068835e80eb2ba41068aac80d302a45d38bab17522c240348b9517520f945ce406d802a0ac417a911504e201d4036823d1efe080c221406d802a0ac417a8f7f222a09c40ef80b500b231342a3862300da286203ac01505ea44548b082b104e20f447bf8075040608f412685c117da02a40e68f951db637c4754845d03fa0db47914075802a0bd47bf82b1222a09c40ef8059189a02d42a384d080e3078c388404981da40b201fc62f076900ee159847c802b055401d80151e0e002418d831902e100ee00a803b0de20364151801500761bc456e403b802a00ec79b804915b900ee00a80490a4a00fc00a80a90092028c8608bf9007623ec8cd888e8077)) (q (ReplayFast.packedGroup 6 0xee191854d0c5600ec33b906d041e0cdc1214049806600c406c8503002a0abc81a85450c1a0bec12b844d009a15cc2b780491ed6433c17240498c1a3fc40a883230091013601880d90bfe00543068fbb04ae0abc81a80330a8a11347f882c70596085c02985af0ba640c47d1830705be0132029c031002a0abc06c860d0066151412b9035089a3fc417d81510646140c172804982aa444c039829b09b500ce00a831d00a6017c16280310222043c02480330a0a1c8c0308015055e3cdc31d807a80bf00540198031064a141438383230725012601984a1006100ce018801500a6018401983231d1e0abc28183250de22074233801b00e2012408882c5040e112c01481ec8093140c383804900be137c0c1403380660184029801500620abc28180d90c2208040fd8c2700d2043c162863b2206441a034c5030e0e065c0349113005e04140384069867a0042019c05303fe080c0188015055e40d4030850301b20c942b48677089a00cc162863b00d6023a019c05f0e0e00ca030c015063a0054018805900a5017e066805506050166157850301b21cfc30185ff0036016408882c5040e41cc0148085220d016619285030e0e0124889803f041d014e00a831d0062005415782cb00a6016402f83231aa633a4304818f09fe443407b8337234e160202fc031002a453c02981150a060c9419184ad01ad0166018917300a700c400a82af059604448a78503064a014c02c8cf100d23e8c88e806100be19dc229807280d300c400a805906460c940c1828902b101660298015064a00c406c82af05960444163914f054e170402f80591f76184419182df05b601a428b84010602300c1744069806203640298015055e0b2c0888325229e0a9c2e0805f00b2184419182db058e0b7c2f78f6b01ae01b428f86a511c221a40c4842d06ae290452286b5147d017e06380c91bee3dac07940598a06036415782cb0222043c16380fd00be021402c405f841e00442eb81ee80b30abc165810f022203f433b8503186a0cdc7c9835300d217b2029c03101b2140c30285ff0c76005401880d90bfe3eec8a78605054e140c15782cb02220b1c19182df1f9e100402c84ad00a501660398f6b0cee158c0794053802a00c406c86050bfe0abc165810f064604447dd82c705be3f3c20084a105360a0a027c61b0c9609ca01dc54d018202d2019c2fd002100c600a831d002a00ec027803100b2080401982c509a2044c199912e8063005402780310066014c8518059802a04c401840538a8a13441028130806700c400a82af08a900c601d804f219a00c400a82af00de005401d804f00a600c40fd82010406025c8a982af21660c9428d83231e6e04841fe803301260a947df837c80a700ec02790cd0062014c00d8dc500a600ec02780970062445c00d8015062e0a9c15790b3064a41b428d81630c6e08cc06d837d09723a7c073839d0b2e021c005866b00f214c4001817b0081014e00a82af0062013c01d82050aee15142688ff1091a013402f84c710b100c6027803b219a0054018914f21d60164027803b012e453c08a814f06fe0abc1918121206616fc06e805306cd00c60278031219a00ea018c0ab0ce200ec0278059012e00c400e8249002a453c027803b055e16fc119814e815700c400a84d10032013c01d8059234618c43198580812f153431591a280b300ec00a82af009e3fc424885450062044c32b80190af61a7c042404f809e3ebc0278031003a440a027c015055e0164037803b002a013c1928323234e016404b80cf015611d2067c059084e005401d804f234e033c09983a5029e03a40ec902f225e139a074c4270c0a03a42bd9033075503a62b28656819f016404b804f002a0c8c00e824b229e00ec836851b029e08cc0678f6d03b1033e30284270b72217443c90750975025e00a803b009e469c19183250235013e02c8015055e01bc02c8097009e00548a78129003a443409640cba21a135a04bc015229e013c08a803b002a0c9401f906c809f016400a82af009e01be16285d105d5013e027803b002a0c5c28d82ed0195013e00a803b00b2007415780e9062e0c9428d80db02aa0a847c9837d029e0fec34f85190bd500ce019804f056d016602c8015055e3ea48a9803b064a146c170806f234e12e414880f480df00547d4803b05c23cdc28d8325055e0b2c0fd820122a60df425c8f6d0d3e0cbc15b85a1012e17ac0678f5880b301bc018805908ce005401d83231c7e469c19291530a363ea411984b901eb0e9423f836280b300ec00a806f064a033c0189153040a016488e81cf1ed600ac8d382af20da146c03e81250a721b4c1d288590c96186a037c01522a600ec03780db864a146c280837c80df0054037803a819f05b41708fa880df146c1918fa902d60b8425a84b901b60cbc2d0405f802a21ac02cc495033a013e093832502cd00ee00a831d009e0054157803b00be0164162811309a2174401380fb01ea0bac85f81dd0b2a033a02fc015055e3f5c02784270076043403e805f1cde0ddc0838609009e00ec2138015021a0abc192806b05d6017c737807d06ee041c34f86251a42453c191806f03cd041e3128d210d423d5420e85b3209602a202fc015229e00ec02782af064a01f402f810d0646041c221811b904a035a083c015009e00ec192810d0646) (ReplayFast.packedGroup 6 0xbd400885ad19223e7c7d0800b02aa040c027917d00b601b405580b5019d01b6648800900da140413a81af080901b600482a702a2002c1b7861104e602a416e86a10b2e007c35280b30a5a02d4064816521ce10ac48a405b90363dd422f404f82a2002417a86751f3e3cdc03680f7009e1a7c19a404f81e20972014c0150595009e08e86a4802b002417a868900120bd400880150582009c2d680ff021e400c00480d90a06005c0148471084a0b44022c15b1e06072429790a88053400c07f8503002e3e7c0a88480802f17d41394015a0064584162801100120bd400a80c5039e00a406382191f3e04541528859002e1fda00ac00905ea1a2400482f500220b0400a831f0642054406b40338b4e0634484839f121d009e2d6800a802b16b407f8f9f2006002400580270a0230d47b28ae102460054230815516da132448c80e50146439a00ac273002a3dd4216402781fe109c8018151090202a2008c011001205dc7d04025892e01c200bc017098628ea008c011008a013c00482f50e460dbc044805b0de2140c06c8723004a0ad415882c10d123b2c0138272804b00943288032809f022402d800905ea0114008800900ee01f41b78689009e1944139404f80ee09cc027807480ef362c1d48d8309b901d67aa86a480d7177c2ab405b8022002a028c4f711f9011600885c3006f002434482f4806706a40124027874e01e400f8302804b026413940159f6a09d48cb401180120bd434485b7004a004416280150942043c0888027016e15ec34f83110a3e120480185ab04e6075a00ac02500220b1407182c100120bd434485b702aa00542138f6f0cee158c7aa80a0802f020c03b813d23160d648c6401580120bd42d580112006009413981550d1216dc16084271ede19dc29e856303ae007412b8155058a038c1608009019609c4116801520160f8c15584a4802b400c13980e30a72141c00a83ef01c6400c084800921ce281c15e830f037e027c252828706561d2c38187a702fe00dc0e885f10c8600cc2ea4011804a002417a8689002201d425086890b6e014407180270af61a7c16582b5192200242d581550182444c18880cd01aa064c2839071204206f4139829f146e005487382bd03a240943a5874d0efe1e84552909517662f241788bbe802b26344c58985130e263c03589828023009400482f50186005415f8015040a07fc34485670cee15bc3508011010e014410f85ab00123cd474f8045064203447978353002e3d5c05a88ff000624e200bc273002d011600a820503fe021c02886890b6e087c2d58009008a025c854852b04e601ea022cf930089005602886890b6e00240718c910246087c2d58155018206cc5b686b1011202d4072805b08c2032400a90e71272028e05184bd134d028e1468ce480b7022413982751242241c058816480a332fc10186730019009600482f50d12159401282c100b60dc407c84a10225009600482f5043e1a242b885b70382030c2d58c9102aa03640d980a7197e3cdc33a80510d62094c7af802480a3014400480b504a6028a069c03d1d05032649084bd1249028e6488009014612941308165050e08b44808905038e240a05ad0e71ac2281c0df8380814f1a242db81c1016a03642b88c9102aa06cc10f85ab0012029c35880c104ae0322067c4bd127903268038243068d030604b8326814f014413a8853014d02f61468ada816b1a242b88c910aca01442db81c1043e16ac004815501b206cc21080ab014e12941bf83c70709029e05380a302ca46d2055c52f0a620c42053c009054e04dc8738d61187610ac50884bd143d028e4908925125608c447e40a1a27e023203dc07b1d3e3f8400bc93900462c2c5378a051766005c5d6409781a61484046408f8a0645cc61a80ae811b1bf4352408182de38640b78d2d1afd000e00183b11a5101ee19e8305002101e66c5916d074e0d3c2714073890a00ea037c3651245017e27a8338807f180411e8081014e017c04982bb1a820b4401f83f10bd101b60ae858a80d7122c20b40698a4e2442030cfa70025017e2a980bc80b3140c1d940538a061772026c277011901263498234807713d4070403381be0282018c419007a327a015c6850025009e33985490a96160a00ac9450be2250a009c015063a0054157803b1e6e013410081fb0a4600ec01880d9009a140c79b80490066054400a8323064a0abc06b802700561c1c82580e7058a014c02c90cf0016004c1de4059809200c406c803b0c061bc402681f10066054400a83250646035c78382af0a06009c015870720963cdc07382c500a641b4309805f021222fc2f7859109061c14230805880bf23ec47b88e9109e221c4524059901a016431f87b70f26158482c83651185016647a80e1118d014e24b91070cee16542cf81e4809b00c401d86f10066054400a8323064a453c08a80d6807701240198151002a0c8c19280310076013400d8053012a1cf416d83ca80a7140c07682070052035a026c01500620364019804900760c5c8a6872302a20c8c1928503055e0b1c1658add2096035c16f80f30b9211e4382403b81b2140c01d805908ce006c3088d21219a145c24b911301da42fa01dc31702a2036428182af058e0b2c08885e1007618446908625219a0b7c0518551022e153c049911d032a412c08c852f0151))) (q (q (ReplayFast.packedGroup 6 0x4c346803705960ad48094009801a004c3ff800b0012258c31e80970c2d002600584bd0011002e0098f9d0d1a3eac4b6896900060bbc179894912ba185c005861d22e625aa006c00d12da004c7ce8009010e259c0aa896509de062c4b58373007d003601585f9001900ae015800902aa25942c484ef0f8e1aec0228961097a11040778962808b1ffc207803f897a258a015c0131f5625a4788896702aa162402f800d92c23cdc49a400b8be201f2004c0130012011400640098026002449c802b129a0184005402b80562634037895f0016080c01f406f92e2000c146802b131a0c2c1e78179131500ae49c8009001600ac03a800d000625c414685f1002616b44c586150c821ee43d09095129a018610181c2805701d4006800312e20a342f880130a1e262c30a868b0c821ee43d0909505de2532001c08900a2000c4918013005624b427a808300ee24a4347806f1bda023c7d5892a805724644918051000600ac0418077125205e4301892b1ee6249c037840c80a3004c7ce808e8057004c0478f9d00260184001805111fa01dc49485f702aa249c34882110f2a0ca401589310106023c7d5892b033e248c79b8501003a01fa041c013123201dc4948f3702aa1a34491892705e608ac48f892d061e45cc47e4077810601da044cf371231020e788808e80c33fd448f40038026212c0308a55125e000c2608a88800741b43468689081e146c04180890005025e04b868c813f113c7c4409982aa444a041cf9d14fe3c4454a82cf1f562a6429f892f02aa2a4427890c701062732047c0130d1a004c04c86890a3641b40478002813301cc00940978d1241b4047850a812b059401e890a80ff1a74672875108c201fc19840918a5e0eda047c68d0a3602260449013020200bc42e84b2811312e48aa859718e5021e77680128107042c262405b80b61a9203ec615051a112201fcc91007e061425b407b98fe386c1128e1c80f3024421b84071eb501de015893080970d9475e9044800714cc28185391f4e1a243468003009612cc25c84910e6101d60098045808a1a22025c04b10ba1a34017848f096a06ac353812a801b004c34682ef002201dc352807516b20ac40058689159a080c65f90b706f212e405d800c80ef0bbc28d801080eb002c03a9027159901d60048b8d00160c2c53b869f159a080c0e19171162a2f6c1e78d89050e1ce40b4825c80e70bbc00840718d1a004a036c0130d12004c16682cb056a404c33a85b51b92004200ec01d1231016e2578f8280ab015461382068097165c72640458b6e002a020c33703c5007600e8936807b016c0208045044200f42538c6a808b327c2538c68808310641138225202900ee0a2842f027e359201bcd61006e04e40a18c66806f35841d78c4e802b412c00a401d851a251200bc4c1004e005c6f18de71a321b3c6f04017827a005a00ac2c1002a448400885bb0b6a0c7c190803303f205641ec85e10a02007421385e10cae30d42ab4015a0960052019c29109b1005600a9161058a0b0400885bd0b7616d417980d90a0605542f780330082162401b892b1252247c48e891b124a249c33f853f0616121415490a0806f043c0ad81550a06036410f81110212011442885351e0635bc057850722e6012c01b805b051a25e44be8973172e00ea02dc0d3094e373c0a08c6c806f00dc4de404b9342267c4d28ead1325011606c85ef021e062402283d906ae17847a3873f127a250449f8933126a250c33f84850525010600885b505820054281803302aa04442de85bb05e60104025818910a2013e047804d898229ec5428a8704562a0a025c15501b2043c02283d906ae17847a38a41147e290c51a8a33147a13bc0244041802216d416080150a0600cc08782f302b6036410f811122c20b142de85bb008221447818d6f028d010606c85ef02aa043c0c4804507b217847a384c1157a2ad456c8027081100de4cd8073136900ce1e28291091200a61ec853308b6420a00ad04b0029005e72a8d331c9e1b3c7284015802216d421384d91ec2007410e9161058a0b0408485bd0b760bcc0aa8f6f0cee14f42ab873f0bc20f64055809f0172022c0258015123200cc0728589002e24fc49d8485073d005e4d3821312e900560a389c3147a28d4519817d1461004600482f5002241ac00482f5002e0afc71186890022005c15f8015000635ec043800b005209cc06c8503015605d425882590dd1005e01b801500060b2c15a8c91002e16641b786a10852055406640178022013c2cb859b1eea002400a800305960ad40978089192235ec281800b02aa05440ad80cd0746064c026801f01560b4c047865905ba016c00b8f470992246200bc04101920af400b864c80b7088411285cf0579013e004801500060b2c15a8089192235ec281800b04e6056c05581928007002417a80030d1100a62cb90a7023d009e05e8abc802f05141e0813f1ae1000e00482f50022009c15f8015018605540a88003012a06cc18f835a8007054408f81550b5a002c0438009002e006c2338375092e09cc2c890bf0d4a01542978003016a23fa00bc151023e002c0438f9f0012080479b81db002e02d474280032305005e1f180290902005a014c3e30a62047c139402780120bd43448089002a0024648802902ae009a014c029002a0ad409786750012) (ReplayFast.packedGroup 5 0x5416082b1056a0264003867520263724179803f00c201cc1e6809b07aa014400b8004800f004c03882f305de06b41db81cf0a5a065a002c01300e20bbc3448015056a404c33a8dc900e600041e682f3007e41c40308051003a019c15880091ed600d400f8019058201b404c83d50046026c0aa8539000e148428f91570c2e035c015826501023604694800f0872010c68c90471b79000600980710d12005433a82ef056a404c6e480731e220ac4160805b05e60144000809108f20f2400580030012072c0028021007a269c4ba849923350016009807101721a22000c01300e20bcc02880f100e2004c34480150cea0bbc15a90131b9201cc1d682b101320b0403682b300b60bcc0288001000a00e479b8f350e7e10a40608265004e00c201cc01300e21a2400a867505de0ad48098dc900e63c44160806d0562016c1798051009a0d5c1e2804f007a008401c8009134e268c4ba89a10932012201cc0210076017c09c8038809f004c0388689002a19d415a90131b9201cc788804d0002015c0aa8003009e094a026c07100261a2400a82b3056a0bbc160806d0cea404c6e48073000200140498f11075a0ac404c805b02aa0f6426c801f072a02b42818053205a09948b98027008b0134001402780420114037802700c6019466382211946327463480eb00e9018e65a8cb318d632bc075806300eb068c03c406f844e089424d8e72804300843328227044a3642015c905120224540158910804f01ec6418221190100168b6800507b1000603880130d12005433a82ef056a404c6e4807305620264160806d02aa008c000916d1d9a234c1ec402380e2004c17982ef00a2140413a873f032e1ac40604001802601c4344801505660ac433a82b5202637240308f9300e60eb404c82c100b60bcc028868500460f1403785cb0002009c018406f802601c43448015056219d417782b52026372403080731e220264160806d00b60bcc02880c10c22427c06c8f5300160254018406185620acc12d808b2219008e03880130d12005433a82b520263724160805b05e60144030806f00460b6400e804589360112037cad1098224ea030c003004628e200ac01300e20bbc0aa8051002a431c28d906d213e0b2c81984271ec23db425c8085081e165c197885d1eb21a7c31a83c90bd60b4c29c401580e2004c1778015059500c600184c11475009e018803d087e0d0c1c580270eba1dec266805f80763ffa02dc01300e20bbc10f81571f5641b4008404599863a641118e80800f3244009868d05e63e9c0cc8191000e0b2c27f81b51b7500fe02880f080570a341e7400da16604ec2cb805a8017)) (q (ReplayFast.packedGroup 4 0x252c18790aa8023072c4d9897b135a01a44cb830f0d220d947bc400f80a20034002801300e21a240478f110396002c00081f105e60bbc28d906d0732427c25c808d0c260dec1e48539035a1c2474283b70826069c00e800f12661a0417c893e801f26e4023897a801b002c0388001057e004c34482ef1f560044006809c8013000c038800103e2004c17982ef02aa014400280e5120a240448a890d0fe224241468691001e17e4876890f001208ac1b2804b12263dec488815d034d003e0388001057e004c34482ef1e22159c05f801080070014001400b80e2000415f80130d120bcc177915d20260404836802d005e19dc2c882330ace01aa002c07100020afc16280130d120bbc0aa800b0d3e003c039915d00823c442da8005006641bc01b8f5707b1003e005850100e2000416280130d120bbc028851b08c614e48f2809f006e12cc0809012801701c400982ef0016118c75c400b8002004c03886890d4215bc15f82c505e60bbc0aa807322ba01042da8005000e47942398037035a02440e7831f00b1001e8378028800b01741a580e71e6e081a000c07100261a2400a82c105620bbc03682b5013219d48098dc900e600041ea907100460bcc01f80611e2219cc0aa8f6b003e001c29d85390d3e455c13f804500e2004c344800120e2) (ReplayFast.packedGroup 3 0x1302aa01c400082bf001a023c78880031e6e36cc39f801b08ce146c0124003802601c40478f11001a000415f82c505de055400190c70a0635ec0528041000e015405581748007004c0388689011e3c4400680030016000415f81f100b60bcc177815500a2002400281cb001e005400880170a7e35743c8879d0032252c4ba8973041a1a04052858d06ca129c6eb40199aba1e54187828d08d9005e4bc828d13690056028800d000a004c038808f1e22072c0048003000207c417982ef02aa004400a8d5d12f226ac4aa84eb061e1a4479487ad0e3d0056001800103e2004c03882f305de1e6c3908229041a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29642 : (runProg 6 (evenMask 217) (s29642,get4 s29642 0) p29642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h22 h28 h42 h44 h52 h64 h72 h76 h84 h90 h94 h95 h106 h108 h112 h123 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3998 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z907 90),Z4988,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1922,Z5805,Z1922,Z1922⟩,⟨(R u126 Z2806 126),(R Z7276 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z166,Z4362,Z166,Z166⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5146 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2079 u72 72),Z6766,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u57 Z3033 57),Z7514,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4736 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u31 31),Z5437,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6887,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3451,(R Z7754 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z679,(R Z4836 u76 76),Z679,Z679⟩,⟨Z1773,Z5587,Z1773,Z1773⟩,⟨Z2629,Z7068,Z2629,Z2629⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z5030,Z971,Z971⟩,⟨Z1963,Z5866,Z1963,Z1963⟩,⟨Z2852,Z7326,Z2852,Z2852⟩⟩,⟨⟨(R Z270 u22 22),Z4460,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5208 u22 22),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u44 Z2193 44),Z6800,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7586 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z517,(R (R Z4756 u76 76) u84 84),Z517,Z517⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5476,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6912,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3515,(R Z7821 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z714 7),(R Z4870 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1805,Z5640,Z1805,Z1805⟩,⟨(R Z2660 u123 123),(R Z7126 u52 52),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4170 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R (R Z5068 u22 22) u84 84),Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z6720,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7409 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4532,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1317 90),(R Z5247 u22 22),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6829 u28 28),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩,⟨⟨Z557,(R (R Z4779 u22 22) u76 76),Z557,Z557⟩,⟨(R u1 Z1666 1),Z5512,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6969 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨Z775,(R Z4901 u76 76),Z775,Z775⟩,⟨(R u44 Z1836 44),Z5676,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2714 u84 84),Z7189,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4224 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5113 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6745,Z2030,Z2030⟩,⟨(R Z2930 u128 128),(R Z7466 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4676,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 Z1373 95),(R Z5299 u22 22),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2336,(R Z6861 u52 52),Z2336,Z2336⟩,⟨Z3388,Z7707,Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z4815 u76 76),Z644,Z644⟩,⟨(R u42 Z1723 42),Z5540,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7038,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3651⟩,⟨⟨(R u65 Z845 65),Z4962,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5703,Z1871,Z1871⟩,⟨Z2761,Z7240,Z2761,Z2761⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4018 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z4994,Z917,Z917⟩,⟨Z1926,Z5814,Z1926,Z1926⟩,⟨(R u126 Z2813 126),Z7282,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4408,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1187,(R Z5162 u84 84),Z1187,Z1187⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6780,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R Z7525 u28 28),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z440,(R Z4740 u76 76),Z440,Z440⟩,⟨(R (R Z1498 u94 94) u125 125),Z5441,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2412,(R Z6891 u28 28),Z2412,Z2412⟩,⟨Z3471,(R (R Z7761 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨Z689,(R Z4843 u76 76),Z689,Z689⟩,⟨Z1782,Z5593,Z1782,Z1782⟩,⟨(R Z2634 u52 52),Z7075,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5045,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1969,Z6031,Z1969,Z1969⟩,⟨(R u127 Z2860 127),Z7370,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z293,Z4471,Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5217 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z6805,Z2200,Z2200⟩,⟨Z3318,(R (R Z7595 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨Z538,(R (R Z4762 u76 76) u84 84),Z538,Z538⟩,⟨Z1606,Z5484,Z1606,Z1606⟩,⟨(R u127 Z2446 127),Z6925,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3522⟩,⟨⟨(R u71 Z733 71),(R Z4874 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1816,Z5648,Z1816,Z1816⟩,⟨(R Z2665 u123 123),Z7147,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4178 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,(R Z5091 u84 84),Z1074,Z1074⟩,⟨(R u7 Z1997 7),(R Z6729 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,(R Z7421 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),Z4548,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5253 u22 22),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6834,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3357,(R Z7665 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4799 u76 76),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5518,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z6993 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩,⟨⟨(R u112 Z788 112),(R Z4913 u84 84),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1850,Z5682,Z1850,Z1850⟩,⟨(R Z2718 u84 84),Z7196,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4244 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5122 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u48 48),Z6750,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2942 57),Z7474,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1384 95),(R Z5305 u22 22),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2346 u125 125),Z6866,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,(R Z7716 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z650,(R Z4821 u76 76),Z650,Z650⟩,⟨Z1741,Z5560,Z1741,Z1741⟩,⟨Z2593,Z7042,Z2593,Z2593⟩,Z3677⟩,⟨⟨(R u65 Z853 65),Z4968,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5726,Z1894,Z1894⟩,⟨(R Z2769 u125 125),Z7245,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4034 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,Z4999,Z940,Z940⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨Z2821,Z7296,Z2821,Z2821⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4422,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u22 22),(R Z5169 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 Z2125 121),Z6787,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7555 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4746 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u95 Z1581 95),Z5448,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6896,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3498,Z7800,Z3498,Z3498⟩⟩,⟨⟨(R Z699 u94 94),(R Z4847 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1790,Z5602,Z1790,Z1790⟩,⟨Z2640,Z7082,Z2640,Z2640⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4134 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u22 22),(R (R Z5058 u22 22) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1975,(R Z6227 u52 52),Z1975,Z1975⟩,⟨(R u127 Z2868 127),Z7383,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4492,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5223 u22 22),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2233,Z6811,Z2233,Z2233⟩,⟨Z3323,Z7612,Z3323,Z3323⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4766 u76 76) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5497,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u112 Z2495 112),Z6933,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R Z4880 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1820 44),Z5657,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2697,Z7155,Z2697,Z2697⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4196 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,(R Z5097 u84 84),Z1109,Z1109⟩,⟨(R u71 Z2012 71),Z6734,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2916,Z7437,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z330 71),Z4610,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,(R Z5259 u22 22),Z1355,Z1355⟩,⟨Z2310,(R Z6841 u28 28),Z2310,Z2310⟩,⟨Z3375,Z7675,Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4804 u76 76),Z615,Z615⟩,⟨(R u65 Z1701 65),Z5524,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7010,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R u1 Z814 1),(R Z4923 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1857,Z5693,Z1857,Z1857⟩,⟨Z2740,Z7208,Z2740,Z2740⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4328,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5129 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 Z2058 112),Z6756,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4704,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,Z5418,Z1427,Z1427⟩,⟨(R u62 Z2356 62),(R Z6872 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z7722,Z3427,Z3427⟩⟩,⟨⟨Z654,(R Z4826 u76 76),Z654,Z654⟩,⟨(R Z1760 u106 106),Z5564,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,Z7048,Z2602,Z2602⟩,Z3691⟩,⟨⟨Z864,Z4976,Z864,Z864⟩,⟨Z1900,Z5741,Z1900,Z1900⟩,⟨(R u62 Z2774 62),(R (R Z7255 u28 28) u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z5008,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1954,Z5858,Z1954,Z1954⟩,⟨Z2848,Z7302,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4446,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R Z5184 u84 84),Z1212,Z1212⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6795,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u62 Z3192 62),Z7580,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z503,(R (R (R Z4751 u22 22) u76 76) u84 84),Z503,Z503⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5460,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u112 Z2432 112),Z6906,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,(R Z7810 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z704 u94 94),(R Z4855 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1796,Z5621,Z1796,Z1796⟩,⟨Z2646,Z7101,Z2646,Z2646⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4146 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R (R Z5062 u22 22) u84 84),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2882,Z7398,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z305 7),Z4504,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R Z5233 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z6816 u52 52),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3328,Z7620,Z3328,Z3328⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4772 u22 22) u76 76),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1649,Z5504,Z1649,Z1649⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z6940,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,Z3574⟩,⟨⟨(R u71 Z749 71),(R Z4895 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1827 44),Z5661,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2704,(R Z7161 u52 52),Z2704,Z2704⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4208 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z5102 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6740,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2925 u128 128),(R Z7446 u28 28),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4638,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 Z1368 95),(R Z5277 u22 22),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2323,Z6856,Z2323,Z2323⟩,⟨Z3382,(R Z7691 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z628,(R Z4810 u76 76),Z628,Z628⟩,⟨Z1713,Z5529,Z1713,Z1713⟩,⟨Z2560,Z7022,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u1 Z827 1),(R Z4935 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1866 u108 108),Z5698,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2751,Z7220,Z2751,Z2751⟩,Z3866⟩⟩,⟨⟨⟨Z162,Z4354,Z162,Z162⟩,⟨(R u71 Z1165 71),(R Z5136 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2067 112),(R Z6762 u52 52),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3020 57),Z7496,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4722,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1453,Z5428,Z1453,Z1453⟩,⟨(R u62 Z2368 62),(R Z6881 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,(R Z7748 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z661,(R Z4832 u76 76),Z661,Z661⟩,⟨(R Z1764 u106 106),Z5579,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2610 u122 122),Z7060,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3713⟩,⟨⟨(R Z888 u26 26),Z4982,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1914,Z5748,Z1914,Z1914⟩,⟨(R u62 Z2786 62),(R Z7270 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4002 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),Z4989,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1923,Z5808,Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z7278,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4364,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5157 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z7515,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4737 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1484 95),Z5438,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6888,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3452,(R Z7756 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z680,(R Z4838 u76 76),Z680,Z680⟩,⟨Z1776,Z5589,Z1776,Z1776⟩,⟨Z2630,Z7069,Z2630,Z2630⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z5033,Z973,Z973⟩,⟨Z1965,Z5869,Z1965,Z1965⟩,⟨(R u127 Z2853 127),Z7337,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4462,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1232 u72 72),(R Z5209 u22 22),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u44 Z2194 44),Z6801,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7587,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z518,(R (R Z4757 u76 76) u84 84),Z518,Z518⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5477,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2439 127),Z6918,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3517,Z7824,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R Z4871 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1813,Z5641,Z1813,Z1813⟩,⟨(R Z2661 u123 123),(R Z7131 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R (R Z5070 u22 22) u84 84),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7412,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4540,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1322 90),(R Z5249 u22 22),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2251 44),Z6831,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3352,(R Z7641 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4780 u22 22) u76 76),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u1 Z1672 1),Z5513,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨Z779,(R (R Z4904 u22 22) u84 84),Z779,Z779⟩,⟨Z1845,Z5677,Z1845,Z1845⟩,⟨(R Z2715 u84 84),Z7191,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4232 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5115 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2031,(R Z6746 u52 52),Z2031,Z2031⟩,⟨(R u57 Z2938 57),Z7468,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4678,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5300 u22 22),Z1375,Z1375⟩,⟨(R Z2342 u125 125),Z6862,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,Z7712,Z3390,Z3390⟩⟩,⟨⟨Z646,(R Z4817 u76 76),Z646,Z646⟩,⟨(R u42 Z1726 42),Z5551,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2587,Z7039,Z2587,Z2587⟩,Z3663⟩,⟨⟨(R u65 Z847 65),Z4963,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,Z5705,Z1873,Z1873⟩,⟨Z2764,Z7241,Z2764,Z2764⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z4996,Z922,Z922⟩,⟨Z1928,Z5826,Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R Z7290 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4412,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z5163 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2095 57),Z6782,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R Z7529 u28 28) u52 52),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4742 u76 76),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u62 Z1504 62),Z5443,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2422 u48 48) u63 63),Z6893,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,⟨Z3472,(R (R Z7768 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨Z691,(R Z4844 u76 76),Z691,Z691⟩,⟨Z1787,Z5594,Z1787,Z1787⟩,⟨(R Z2635 u52 52),Z7076,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4122 u22 22) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5049,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1971,Z6103,Z1971,Z1971⟩,⟨(R u127 Z2862 127),(R Z7375 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4472,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1253 57),(R Z5219 u22 22),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4763 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1627 u28 28) u31 31),Z5485,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u112 Z2482 112),Z6926,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3524⟩,⟨⟨(R u71 Z736 71),(R Z4877 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1817,Z5650,Z1817,Z1817⟩,⟨Z2693,(R Z7150 u52 52),Z2693,Z2693⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4180 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5093 u84 84),Z1075,Z1075⟩,⟨Z1998,Z6731,Z1998,Z1998⟩,⟨Z2910,Z7427,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z327 71),Z4598,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5254 u22 22),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z6837 u52 52),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3359,Z7667,Z3359,Z3359⟩⟩,⟨⟨Z606,(R Z4800 u76 76),Z606,Z606⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6995 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨(R u112 Z794 112),(R Z4917 u84 84),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1851,Z5683,Z1851,Z1851⟩,⟨Z2719,(R Z7200 u52 52),Z2719,Z2719⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4248 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5124 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z6751,Z2053,Z2053⟩,⟨(R u57 Z2944 57),Z7476,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4696,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u123 123),(R Z5307 u22 22),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2347 u125 125),(R Z6867 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7718,Z3422,Z3422⟩⟩,⟨⟨Z651,(R Z4822 u76 76),Z651,Z651⟩,⟨Z1750,Z5561,Z1750,Z1750⟩,⟨Z2596,(R Z7043 u28 28),Z2596,Z2596⟩,Z3684⟩,⟨⟨(R u65 Z854 65),Z4970,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z5730,Z1895,Z1895⟩,⟨(R Z2770 u125 125),(R Z7246 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4036 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z5000,Z942,Z942⟩,⟨Z1945,Z5835,Z1945,Z1945⟩,⟨Z2825,Z7299,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4424,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u22 22),(R Z5170 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2126 121),(R Z6791 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7556,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4747 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u95 Z1582 95),Z5450,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u112 Z2428 112),Z6898,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3500,(R Z7801 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R Z701 u94 94),(R Z4850 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1791,Z5605,Z1791,Z1791⟩,⟨Z2642,Z7084,Z2642,Z2642⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4138 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1047 u22 22),(R (R Z5059 u22 22) u84 84),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1976,Z6327,Z1976,Z1976⟩,⟨(R u127 Z2869 127),Z7385,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z298,Z4494,Z298,Z298⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5224 u22 22),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2236 u108 108) u123 123),Z6812,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3325,Z7613,Z3325,Z3325⟩⟩,⟨⟨Z545,(R (R Z4769 u22 22) u76 76),Z545,Z545⟩,⟨(R u95 Z1637 95),Z5500,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z6935,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,Z3547⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4889 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨Z2698,(R Z7156 u52 52),Z2698,Z2698⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4200 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5098 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6735,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2917,Z7438,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z331 71),Z4612,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5262 u22 22),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2316,(R Z6842 u28 28),Z2316,Z2316⟩,⟨Z3376,(R Z7676 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z620,(R Z4805 u76 76),Z620,Z620⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7016,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩,⟨⟨(R u1 Z817 1),(R Z4924 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1860,Z5694,Z1860,Z1860⟩,⟨Z2741,Z7209,Z2741,Z2741⟩,Z3861⟩⟩,⟨⟨⟨Z153,Z4334,Z153,Z153⟩,⟨(R u71 Z1158 71),(R Z5132 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2061 112),Z6757,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2962 121),Z7493,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4710,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),Z5423,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2358 62),Z6873,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3428,(R Z7742 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4827 u76 76),Z657,Z657⟩,⟨Z1761,Z5574,Z1761,Z1761⟩,⟨Z2605,Z7052,Z2605,Z2605⟩,Z3696⟩,⟨⟨Z880,Z4977,Z880,Z880⟩,⟨Z1903,Z5744,Z1903,Z1903⟩,⟨(R u62 Z2777 62),Z7265,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z5010,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1955,Z5860,Z1955,Z1955⟩,⟨(R Z2849 u63 63),Z7307,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z247,Z4450,Z247,Z247⟩,⟨Z1217,(R Z5185 u84 84),Z1217,Z1217⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6796 u28 28),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u62 Z3193 62),Z7581,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z512,(R (R Z4753 u76 76) u84 84),Z512,Z512⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5461,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6909,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3506,(R Z7815 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z4856 u76 76),Z705,Z705⟩,⟨Z1797,Z5623,Z1797,Z1797⟩,⟨Z2649,(R Z7105 u52 52),Z2649,Z2649⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4154 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R (R Z5064 u22 22) u84 84),Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z6715,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7400,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z306 7),Z4506,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),(R Z5235 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u123 123),Z6818,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3335,(R Z7621 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z551,(R (R Z4773 u22 22) u76 76),Z551,Z551⟩,⟨(R (R Z1658 u94 94) u128 128),Z5506,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6941,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,Z3575⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4896 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u44 Z1829 44),Z5672,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2706,Z7162,Z2706,Z2706⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4212 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R Z5106 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z6741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2926 u128 128),(R Z7447 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4640,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5282 u22 22),Z1369,Z1369⟩,⟨Z2330,Z6857,Z2330,Z2330⟩,⟨Z3384,(R (R Z7695 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z629,(R Z4811 u76 76),Z629,Z629⟩,⟨(R u42 Z1717 42),Z5530,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7024,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3645⟩,⟨⟨(R u1 Z830 1),Z4952,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1868 u108 108),Z5699,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,Z7221,Z2755,Z2755⟩,Z3868⟩⟩,⟨⟨⟨Z163,Z4356,Z163,Z163⟩,⟨(R u71 Z1167 71),(R Z5139 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2068,Z6763,Z2068,Z2068⟩,⟨(R u57 Z3021 57),(R Z7499 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4724,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,Z5429,Z1455,Z1455⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6884,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3445,(R Z7749 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z4833 u76 76),Z663,Z663⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨(R Z2611 u122 122),Z7061,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3729⟩,⟨⟨(R u90 Z895 90),Z4985,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1919,Z5750,Z1919,Z1919⟩,⟨(R u62 Z2789 62),Z7272,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4006 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),Z4991,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z7280,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4376,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5159 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6773,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3071,Z7516,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4738 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1485 95),Z5439,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2394 126),Z6889,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R (R Z7757 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z683,(R Z4840 u76 76),Z683,Z683⟩,⟨Z1777,Z5590,Z1777,Z1777⟩,⟨Z2632,Z7071,Z2632,Z2632⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z5034,Z976,Z976⟩,⟨Z1966,Z5963,Z1966,Z1966⟩,⟨(R u127 Z2856 127),Z7347,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z290,Z4464,Z290,Z290⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5210 u22 22),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u44 Z2196 44),Z6803,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7590 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z519,(R (R Z4759 u76 76) u84 84),Z519,Z519⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5478,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2441 127),Z6919,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3519,(R Z7825 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4872 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,Z5644,Z1814,Z1814⟩,⟨(R Z2663 u123 123),Z7145,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4174 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,(R (R Z5071 u22 22) u84 84),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2905,Z7416,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z324 71),Z4542,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1328 90),(R Z5250 u22 22),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2252 44),Z6832,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3353,(R Z7646 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4781 u22 22) u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1689 65),Z5515,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6986,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3596⟩,⟨⟨(R Z780 u48 48),(R Z4907 u84 84),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1847,Z5678,Z1847,Z1847⟩,⟨(R Z2716 u84 84),(R Z7192 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4240 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5116 u84 84),Z1129,Z1129⟩,⟨Z2036,Z6747,Z2036,Z2036⟩,⟨(R u57 Z2939 57),Z7469,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4682,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1378 95),(R Z5301 u22 22),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2344 u125 125),Z6863,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,Z7713,Z3412,Z3412⟩⟩,⟨⟨Z647,(R Z4818 u76 76),Z647,Z647⟩,⟨(R u42 Z1729 42),Z5553,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2589,Z7040,Z2589,Z2589⟩,Z3665⟩,⟨⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z5719,Z1879,Z1879⟩,⟨(R Z2766 u125 125),Z7242,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4028 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,Z4997,Z926,Z926⟩,⟨Z1929,Z5829,Z1929,Z1929⟩,⟨(R u126 Z2816 126),Z7293,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4413,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z5167 u84 84),Z1200,Z1200⟩,⟨(R u121 Z2121 121),(R Z6783 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7547,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4743 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1510 62),Z5445,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2423 u48 48),Z6894,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3489,Z7797,Z3489,Z3489⟩⟩,⟨⟨Z693,(R Z4845 u76 76),Z693,Z693⟩,⟨Z1788,Z5595,Z1788,Z1788⟩,⟨(R Z2637 u52 52),Z7077,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4124 u22 22) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5052,Z1023,Z1023⟩,⟨Z1972,Z6179,Z1972,Z1972⟩,⟨(R u127 Z2865 127),Z7377,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4478,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 Z1254 57),(R Z5220 u22 22),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2209,(R Z6808 u28 28),Z2209,Z2209⟩,⟨Z3321,Z7606,Z3321,Z3321⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4764 u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5486,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u112 Z2484 112),Z6927,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3525⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4878 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨Z2694,Z7152,Z2694,Z2694⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4182 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R Z5094 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6732,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2911,Z7428,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z328 71),Z4602,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5255 u22 22),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R u44 Z2267 44) u48 48),Z6838,(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,⟨Z3372,Z7668,Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4801 u76 76),Z609,Z609⟩,⟨(R u65 Z1698 65),Z5521,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),(R Z6996 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3616⟩,⟨⟨(R u112 Z800 112),(R Z4918 u84 84),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1854,Z5684,Z1854,Z1854⟩,⟨Z2729,Z7202,Z2729,Z2729⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4316,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5125 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u48 48),Z6753,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2946 57),(R Z7477 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4698,Z387,Z387⟩,⟨(R u90 Z1421 90),(R Z5308 u22 22),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2348,Z6869,Z2348,Z2348⟩,⟨Z3424,Z7720,Z3424,Z3424⟩⟩,⟨⟨Z652,(R Z4823 u76 76),Z652,Z652⟩,⟨Z1754,Z5562,Z1754,Z1754⟩,⟨Z2598,Z7046,Z2598,Z2598⟩,Z3689⟩,⟨⟨(R u65 Z856 65),Z4971,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5739,Z1897,Z1897⟩,⟨(R Z2771 u125 125),(R Z7250 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4038 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5004,Z943,Z943⟩,⟨Z1951,Z5855,Z1951,Z1951⟩,⟨Z2826,Z7300,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4426,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,(R Z5180 u84 84),Z1207,Z1207⟩,⟨(R u121 Z2128 121),Z6793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),Z7572,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,(R Z4748 u76 76),Z493,Z493⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5451,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u112 Z2429 112),(R Z6899 u52 52),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3501,Z7802,Z3501,Z3501⟩⟩,⟨⟨(R Z702 u94 94),(R Z4853 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1792,Z5606,Z1792,Z1792⟩,⟨Z2643,Z7089,Z2643,Z2643⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R Z4142 u84 84),Z35,Z35⟩,⟨Z1049,(R (R Z5060 u22 22) u84 84),Z1049,Z1049⟩,⟨Z1977,Z6427,Z1977,Z1977⟩,⟨Z2874,(R Z7386 u52 52),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z302 7),Z4500,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5226 u22 22),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6813,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3326,(R Z7616 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z547,(R (R Z4770 u22 22) u76 76),Z547,Z547⟩,⟨(R u95 Z1638 95),Z5501,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6938,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,Z3550⟩,⟨⟨(R u71 Z746 71),(R Z4891 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1823 44),Z5659,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2700,Z7158,Z2700,Z2700⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4202 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R Z5099 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2920,Z7439,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z332 71),Z4614,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5263 u22 22),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2318,(R Z6843 u28 28),Z2318,Z2318⟩,⟨Z3378,Z7677,Z3378,Z3378⟩⟩,⟨⟨Z621,(R Z4807 u76 76),Z621,Z621⟩,⟨(R u65 Z1704 65),Z5527,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7017,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩,⟨⟨(R u1 Z823 1),(R Z4925 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,Z5695,Z1863,Z1863⟩,⟨Z2744,Z7216,Z2744,Z2744⟩,Z3862⟩⟩,⟨⟨⟨Z160,Z4348,Z160,Z160⟩,⟨(R u71 Z1161 71),(R Z5134 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2062,Z6758,Z2062,Z2062⟩,⟨(R u121 Z2963 121),Z7494,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4712,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5426,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6875,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3430,(R Z7743 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z659,(R Z4829 u76 76),Z659,Z659⟩,⟨(R Z1762 u106 106),Z5575,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2607 u122 122),Z7054,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3707⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4979,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1905,Z5745,Z1905,Z1905⟩,⟨(R u62 Z2780 62),Z7266,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5021,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,Z5863,Z1961,Z1961⟩,⟨(R Z2850 u63 63),Z7309,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4454,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1223,(R Z5188 u84 84),Z1223,Z1223⟩,⟨(R (R u42 Z2161 42) u58 58),Z6798,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R (R u62 (R Z3194 u58 58) 62) u64 64),Z7582,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4754 u76 76) u84 84),Z514,Z514⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5462,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u112 Z2434 112),Z6910,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3508,(R Z7817 u52 52),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z707 7),(R Z4857 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1799,Z5630,Z1799,Z1799⟩,⟨Z2651,Z7112,Z2651,Z2651⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4166 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R (R Z5065 u22 22) u84 84),Z1058,Z1058⟩,⟨(R u7 Z1987 7),Z6716,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2894,Z7404,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z314 7),Z4508,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R Z5238 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6821,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3339,Z7622,Z3339,Z3339⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4775 u22 22) u76 76),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1659,Z5509,Z1659,Z1659⟩,⟨Z2507,Z6953,Z2507,Z2507⟩,Z3579⟩,⟨⟨Z758,(R Z4898 u76 76),Z758,Z758⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨Z2709,Z7177,Z2709,Z2709⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4218 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R Z5107 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6742,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2928 u128 128),Z7461,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4642,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5283 u22 22),Z1370,Z1370⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,⟨Z3385,Z7705,Z3385,Z3385⟩⟩,⟨⟨Z631,(R Z4813 u76 76),Z631,Z631⟩,⟨Z1718,Z5534,Z1718,Z1718⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7025 u52 52),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3647⟩,⟨⟨(R u65 Z840 65),Z4953,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1869 u108 108),Z5700,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2757,Z7224,Z2757,Z2757⟩,Z3873⟩⟩,⟨⟨⟨Z164,Z4358,Z164,Z164⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5142 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u112 Z2070 112),Z6764,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3022 57),Z7506,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4733 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5431,Z1464,Z1464⟩,⟨(R u126 Z2382 126),Z6885,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z7751 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z675,(R Z4834 u76 76),Z675,Z675⟩,⟨Z1766,Z5582,Z1766,Z1766⟩,⟨(R Z2612 u122 122),Z7062,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3733⟩,⟨⟨Z897,Z4986,Z897,Z897⟩,⟨Z1920,Z5794,Z1920,Z1920⟩,⟨(R u126 Z2800 126),Z7273,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z3994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z4993,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,Z5812,Z1925,Z1925⟩,⟨(R u126 Z2812 126),(R Z7281 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4400,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1182,(R Z5161 u84 84),Z1182,Z1182⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6779,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7520 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4739 u76 76),Z436,Z436⟩,⟨(R u95 Z1487 95),Z5440,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,⟨Z3470,(R Z7758 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z685,(R Z4841 u76 76),Z685,Z685⟩,⟨Z1779,Z5592,Z1779,Z1779⟩,⟨Z2633,Z7074,Z2633,Z2633⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,Z5043,Z982,Z982⟩,⟨Z1968,Z6007,Z1968,Z1968⟩,⟨(R u127 Z2859 127),(R Z7356 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z292,Z4469,Z292,Z292⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5211 u22 22),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u44 Z2198 44),(R Z6804 u52 52),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3317,(R Z7591 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z535,(R (R Z4760 u76 76) u84 84),Z535,Z535⟩,⟨(R u95 Z1600 95),Z5479,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u127 Z2444 127),Z6924,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3521,(R Z7830 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4873 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1815,Z5645,Z1815,Z1815⟩,⟨(R Z2664 u123 123),Z7146,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4176 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,(R Z5090 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z6726,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2907,Z7417,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z325 71),Z4544,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5252 u22 22),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6833,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3355,(R (R Z7650 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4782 u22 22) u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1692 65),Z5516,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),(R Z6990 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨(R Z783 u48 48),(R Z4908 u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1848,Z5681,Z1848,Z1848⟩,⟨(R Z2717 u84 84),Z7195,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4242 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5121 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z6749,Z2042,Z2042⟩,⟨(R u57 Z2941 57),(R Z7472 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4686,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 Z1379 95),(R Z5304 u22 22),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2345 u125 125),Z6864,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,Z7715,Z3413,Z3413⟩⟩,⟨⟨Z649,(R Z4820 u76 76),Z649,Z649⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨Z2590,Z7041,Z2590,Z2590⟩,Z3670⟩,⟨⟨(R u65 Z851 65),Z4967,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5723,Z1893,Z1893⟩,⟨(R Z2767 u125 125),Z7243,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4030 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,Z4998,Z938,Z938⟩,⟨Z1931,Z5830,Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z7294,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4416,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1202,(R Z5168 u84 84),Z1202,Z1202⟩,⟨(R u121 Z2123 121),Z6785,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7552,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4745 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1516 62),Z5446,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6895,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩,⟨⟨Z696,(R Z4846 u76 76),Z696,Z696⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨(R Z2638 u52 52),(R Z7080 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),Z5054,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1973,Z6191,Z1973,Z1973⟩,⟨(R u127 Z2866 127),Z7378,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z296 u72 72),Z4484,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5222 u22 22),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2226,Z6810,Z2226,Z2226⟩,⟨Z3322,Z7607,Z3322,Z3322⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4765 u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5496,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u112 Z2489 112),Z6932,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R Z4879 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,Z5655,Z1819,Z1819⟩,⟨Z2695,Z7153,Z2695,Z2695⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4184 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5096 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6733,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2914,Z7436,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z329 71),Z4606,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5256 u22 22),Z1341,Z1341⟩,⟨Z2295,(R Z6840 u28 28),Z2295,Z2295⟩,⟨Z3373,Z7673,Z3373,Z3373⟩⟩,⟨⟨Z611,(R Z4802 u76 76),Z611,Z611⟩,⟨(R u65 Z1700 65),Z5523,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7009,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z4919 u84 84),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1856,Z5685,Z1856,Z1856⟩,⟨Z2735,Z7204,Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5127 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u48 48),(R Z6754 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7478,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z4700,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1424 90),(R Z5310 u22 22),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6871,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3425,(R Z7721 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z653,(R Z4824 u76 76),Z653,Z653⟩,⟨(R Z1759 u106 106),Z5563,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2599,Z7047,Z2599,Z2599⟩,Z3690⟩,⟨⟨Z859,Z4973,Z859,Z859⟩,⟨Z1899,Z5740,Z1899,Z1899⟩,⟨Z2772,(R Z7251 u28 28),Z2772,Z2772⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z5006,Z958,Z958⟩,⟨Z1953,Z5857,Z1953,Z1953⟩,⟨(R Z2847 u63 63),Z7301,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4434,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z5181 u84 84),Z1210,Z1210⟩,⟨(R Z2131 u106 106),Z6794,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u62 Z3183 62),(R Z7578 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z499,(R Z4749 u76 76),Z499,Z499⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5452,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6900,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3503,(R Z7806 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),(R Z4854 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1794,Z5617,Z1794,Z1794⟩,⟨Z2645,Z7096,Z2645,Z2645⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4144 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,(R (R Z5061 u22 22) u84 84),Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R Z6547 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z7387,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z304 7),Z4502,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R Z5232 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6815,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩,⟨⟨Z548,(R (R Z4771 u22 22) u76 76),Z548,Z548⟩,⟨(R u95 Z1640 95),Z5503,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6939,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3572⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4892 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1825,Z5660,Z1825,Z1825⟩,⟨Z2703,Z7160,Z2703,Z2703⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4206 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R Z5100 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2923,(R Z7442 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4616,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1365 u28 28),(R Z5265 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2320,(R (R Z6846 u28 28) u52 52),Z2320,Z2320⟩,⟨Z3380,(R Z7690 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z625,(R Z4809 u76 76),Z625,Z625⟩,⟨Z1712,Z5528,Z1712,Z1712⟩,⟨Z2556,Z7019,Z2556,Z2556⟩,Z3642⟩,⟨⟨(R u1 Z825 1),(R Z4929 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1865 u108 108),Z5696,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2749,Z7219,Z2749,Z2749⟩,Z3864⟩⟩,⟨⟨⟨Z161,Z4352,Z161,Z161⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5135 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u112 Z2064 112),Z6759,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7495,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4716,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z5427,Z1447,Z1447⟩,⟨(R u62 (R u42 Z2367 42) 62),(R Z6876 u52 52),(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3441,(R (R Z7746 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z660,(R Z4830 u76 76),Z660,Z660⟩,⟨(R Z1763 u106 106),Z5578,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2608 u122 122),Z7055,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3712⟩,⟨⟨(R Z887 u22 22),Z4980,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1908,Z5747,Z1908,Z1908⟩,⟨(R u62 Z2783 62),Z7267,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R Z3984 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z5026,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,Z5864,Z1962,Z1962⟩,⟨(R Z2851 u63 63),Z7314,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z269,Z4458,Z269,Z269⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5190 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,⟨(R u126 Z3207 126),Z7583,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z515,(R (R Z4755 u76 76) u84 84),Z515,Z515⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5475,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6911,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3509,Z7818,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),(R Z4868 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1802,Z5638,Z1802,Z1802⟩,⟨Z2655,Z7122,Z2655,Z2655⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4168 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1062,(R (R Z5067 u22 22) u84 84),Z1062,Z1062⟩,⟨(R u7 Z1990 7),Z6718,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7405,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4524,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1316 90),(R Z5245 u22 22),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6823,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3341,Z7636,Z3341,Z3341⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4778 u22 22) u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1663 1),Z5510,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨Z770,(R Z4899 u76 76),Z770,Z770⟩,⟨(R u44 Z1833 44),Z5675,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2713,Z7182,Z2713,Z2713⟩,Z3832⟩⟩,⟨⟨⟨Z88,(R Z4220 u22 22),Z88,Z88⟩,⟨(R Z1126 u94 94),(R Z5112 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2929 u128 128),Z7462,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4644,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 Z1372 95),(R Z5290 u22 22),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,⟨Z3386,Z7706,Z3386,Z3386⟩⟩,⟨⟨Z635,(R Z4814 u76 76),Z635,Z635⟩,⟨(R u42 Z1720 42),Z5539,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2585 u58 58),Z7026,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3649⟩,⟨⟨(R u65 Z843 65),Z4954,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1870 u108 108),Z5702,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2758,Z7232,Z2758,Z2758⟩,Z3874⟩⟩,⟨⟨⟨Z165,Z4360,Z165,Z165⟩,⟨(R u71 Z1171 71),(R Z5145 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 Z2073 112),Z6765,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3032 57),(R Z7512 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4734 u22 22) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u31 31),Z5432,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u126 Z2384 126),Z6886,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,(R (R Z7752 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨Z678,(R Z4835 u76 76),Z678,Z678⟩,⟨Z1771,Z5584,Z1771,Z1771⟩,⟨Z2613,Z7063,Z2613,Z2613⟩,Z3735⟩,⟨⟨(R u90 Z899 90),Z4987,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1921,Z5804,Z1921,Z1921⟩,⟨(R u126 Z2803 126),Z7275,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3996 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29642 ok29642)
