import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819749699509993516) (lf 130856782774366) (lf 155653)) (node (lf 53330676293649) (lf 116553870213148) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 136352864206912) (lf 14161584323) (lf 14161584323)) (node (lf 6577225764) (lf 7010456383720266088468) (lf 6577225764) (lf 6577225764))) (node (node (lf 221195) (lf 123154631229504) (lf 221195) (lf 221195)) (node (lf 1351817) (lf 1116994973712465964) (lf 1351817) (lf 1351817)) (node (lf 58829979623499) (lf 8634031101774372962380) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 6494019608349008805910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 1035911484024258584) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 8633977045384704884788) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388905489) (lf 5682263782215928414216) (lf 44535388905489) (lf 44535388905489)) (node (lf 140204243140798) (lf 855785095008075808) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 101715631349897) (lf 8043699234030272217112) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107974297) (lf 9371846809433940754486) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178821) (lf 108863060230186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 900818886352863239) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 1035940071326973980) (lf 2886000675) (lf 2886000675)) (node (lf 4899512325) (lf 1035951066443415616) (lf 4899512325) (lf 4899512325)) (node (lf 16711999689) (lf 6272640663966070390804) (lf 16711999689) (lf 16711999689))) (node (node (lf 112711552835717) (lf 1008916276754251848) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 1117004869317263404) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 8486511196778003169364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129789599792) (lf 114359276273686) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 46731190542357) (lf 9371720692151699734552) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 9371900851529957670964) (lf 3959857203) (lf 3959857203)) (node (lf 114912724066449) (lf 828750301493461000) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326217) (lf 8191246169420499304480) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 1117015863091527704) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325107) (lf 1117015865104793654) (lf 12819325107) (lf 12819325107)) (node (lf 6510338127) (lf 84671790792716) (lf 6510338127) (lf 6510338127)) (node (lf 3252619) (lf 122057602613296) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 1008906381149601846) (lf 10000343173) (lf 10000343173)) (node (lf 3557138469) (lf 1035951066443415580) (lf 3557138469) (lf 3557138469)) (node (lf 954875284611965060) (lf 8633995070778330677320) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407411765419) (lf 891813891221798932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 136353669611531) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 8634112148975479734316) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968260804) (lf 8855473103149164445786) (lf 114362968260804) (lf 114362968260804)) (node (lf 1859795) (lf 7305676349792728727578) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813074) (lf 8633895965198249279512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 8855491096656953032756) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (node (lf 3293463) (lf 7231979450987862016036) (lf 3293463) (lf 3293463))) (node (node (lf 17594132365324) (lf 1035922479140667420) (lf 17594132365324) (lf 17594132365324)) (node (lf 69823350956091) (lf 136351924617274) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621479582) (lf 7453250294686092181516) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 900803497418096664) (lf 13557497930) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1237127) (lf 1008908580441292858) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 8264952087519248678956) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 8486511190180933402696) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 7010456384819777716246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 136355146186763) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 8264979113515059462196) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1117021365884239974) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 7231862355198526914592) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003801809030) (lf 981868287690801176) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015777091751) (lf 954863182198341686) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734747664404) (lf 111059801817096) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260711) (lf 7453376409769309945894) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 837769590141796380) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 8486511182484352008250) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101198496) (lf 111060070252556) (lf 15101198496) (lf 15101198496)) (node (lf 9328656412) (lf 130854635290686) (lf 9328656412) (lf 9328656412))))) (node (node (node (node (lf 286739) (lf 900814492802809900) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 131948912050204) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 136353132675136) (lf 15235342531) (lf 15235342531)) (node (lf 531485236082262086) (lf 6051252713483388846100) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1269899) (lf 128652189450304) (lf 1269899) (lf 1269899)) (node (lf 828759099600830600) (lf 1008900880973955116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 8486511192379956658252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773452463) (lf 855785094336987158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 1143997876691763224) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8043699249423435006004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 81372987424776) (lf 53331750363153) (lf 53331750363153)) (node (lf 3187075) (lf 12349341728) (lf 3187075) (lf 3187075))) (node (node (lf 828746454143238280) (lf 8486457120597125791768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297241) (lf 8486457137089800208438) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033282596890) (lf 6272568601973985820684) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162439) (lf 891813893100847152) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 1008905281906409524) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 981901273039798300) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 1053968763756265536) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040049) (lf 7453232284685629177876) (lf 2040049) (lf 2040049))) (node (node (lf 918828891648401546) (lf 1080973870792310856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8633913991695816810634) (lf 8486457131592242069548) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 6125039693076896153626) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122309) (lf 8043591147639215128600) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405347) (lf 8855419039062914973748) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353737) (lf 8191075019440519381000) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293453) (lf 130852622024736) (lf 3293453) (lf 3293453))) (node (node (lf 981871590588432522) (lf 9371981900930087698456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12550758555) (lf 1117019163639726134) (lf 12550758555) (lf 12550758555)) (node (lf 8523604059) (lf 828750301761896460) (lf 8523604059) (lf 8523604059)) (node (lf 94567060045835) (lf 936853188446388286) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 11074117765) (lf 136351656099847) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 1053968763756265500) (lf 11611185315) (lf 11611185315)) (node (lf 56630151028807) (lf 8043735289215570313288) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857655943338) (lf 8191210134026410508308) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695903) (lf 136354072715354) (lf 1695903) (lf 1695903)) (node (lf 11611234445) (lf 9371999926323713490988) (lf 11611234445) (lf 11611234445)) (node (lf 114362968211596) (lf 1117024663613866074) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023543) (lf 12349292570) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 7379535382582227583000) (lf 1237015) (lf 1237015)) (node (lf 3557064724) (lf 9372026952319524274228) (lf 3557064724) (lf 3557064724)) (node (lf 6107586627) (lf 891813890416492552) (lf 6107586627) (lf 6107586627)) (node (lf 3277083) (lf 108862657576996) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 819754091852234780) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 8486403096093294919738) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (node (lf 1008889888475185176) (lf 15973417070) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 40133852209157) (lf 136351924568071) (lf 40133852209157) (lf 40133852209157)) (node (lf 15503646887) (lf 9371756731943835041836) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 8634112164368642523208) (lf 114912455614661) (lf 114912455614661)) (node (lf 110620845065368920025317422) (lf 828750302432985110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456909) (lf 136355549110384) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 981883680853590068) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1144050660498456682) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 8191093047033168429088) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 136349642915864) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 1053942375476887606) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295908500) (lf 5534689831825006821388) (lf 14295908500) (lf 14295908500)) (node (lf 3195179) (lf 114360350015526) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 981884780365135900) (lf 14966579351) (lf 14966579351)) (node (lf 1144019320927797406) (lf 1117019163908161594) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 811075) (lf 6124994653782087483412) (lf 811075) (lf 811075)) (node (lf 119852807454731) (lf 130855037943876) (lf 119852807454731) (lf 119852807454731))))) (node (node (node (node (lf 1138821) (lf 1080958476085461003) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 954873077803057180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734143692867) (lf 1080980466318344256) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007367) (lf 828750302298767380) (lf 15504007367) (lf 15504007367))) (node (node (lf 42334217707533) (lf 16644137024) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831861283) (lf 8043681230626878980140) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509478091) (lf 1117019165116121164) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372026984762365821102) (lf 999900282413105174) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 1117004869854134324) (lf 16174686383) (lf 16174686383)) (node (lf 114912858317001) (lf 7305586267904576503816) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260675) (lf 8191210140623480274976) (lf 3260675) (lf 3260675))) (node (node (lf 50029859676187) (lf 9371900836136794882072) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 9371900852629469298742) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 6051225687487578062860) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244363) (lf 7305766433879904206896) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 136351521865735) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 1080980466318344220) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342661) (lf 136355146186816) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925227) (lf 7231889370199221420052) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 136353132675079) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 8265123224305089069100) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633099844) (lf 1117021364676280404) (lf 43985633099844) (lf 43985633099844)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 8855247886883911794712) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 8634085131775761973300) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966728) (lf 7231862342004387381256) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260687) (lf 7305676355290286866468) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 810742494416699420) (lf 18143888236565) (lf 18143888236565)) (node (lf 1532085) (lf 9371999931821271629878) (lf 1532085) (lf 1532085)) (node (lf 140202833862875) (lf 7453205258689818394636) (lf 140202833862875) (lf 140202833862875)) (node (lf 83572212072472) (lf 891820490707484740) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 13221798021) (lf 102258876825611) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 136355548889116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 8855392028460266979400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 108861583835156) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 136354475335776) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 7822239241346715402292) (lf 11611185293) (lf 11611185293)) (node (lf 7449747535) (lf 8855473106447699329120) (lf 7449747535) (lf 7449747535)) (node (lf 974951) (lf 107762474844186) (lf 974951) (lf 974951))) (node (node (lf 3691241495) (lf 8486340027006813945880) (lf 3691241495) (lf 3691241495)) (node (lf 12416622741) (lf 8043618185729653817398) (lf 12416622741) (lf 12416622741)) (node (lf 14295916691) (lf 1071957875511640072) (lf 14295916691) (lf 14295916691)) (node (lf 3244321) (lf 96768163708966) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 954862082686615580) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705567) (lf 7822338323837052616762) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332622835744) (lf 936849886958714892) (lf 53332622835744) (lf 53332622835744)) (node (lf 136349643497496) (lf 8191237178713918963774) (lf 136349643497496) (lf 136349643497496)))) (node (node (node (lf 9731907717) (lf 1144016569262653498) (lf 9731907717) (lf 9731907717)) (node (lf 11208532105) (lf 8043600165833586163756) (lf 11208532105) (lf 11208532105)) (node (lf 14027399365) (lf 8855491107652069310536) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090831) (lf 87970996813846) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 774702701744455704) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 1080962874132135988) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 5903588682303826657288) (lf 16040845519) (lf 16040845519)) (node (lf 69826907979838) (lf 6494019613846566944800) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 88520954929301) (lf 8043681219631762702360) (lf 88520954929301) (lf 88520954929301)) (node (lf 135801968320663) (lf 7527172402059630149686) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376022039) (lf 6272559594774731063308) (lf 6376022039) (lf 6376022039)) (node (lf 3178801) (lf 96768432144426) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749213) (lf 1144014369366392860) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584096) (lf 1144050657277231162) (lf 4362584096) (lf 4362584096)) (node (lf 15504007363) (lf 7453160227091591118868) (lf 15504007363) (lf 15504007363)) (node (lf 16643227655) (lf 114362497499206) (lf 16643227655) (lf 16643227655))))) (node (node (node (node (lf 1204359) (lf 1144008871808172043) (lf 1204359) (lf 1204359)) (node (lf 123156108083344) (lf 1053952271081603100) (lf 123156108083344) (lf 123156108083344)) (node (lf 5704818755) (lf 1035947767908483136) (lf 5704818755) (lf 5704818755)) (node (lf 9076870067985174806694) (lf 7453205263087864905748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 918844284475113544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1117002670293975084) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439491) (lf 8265123246295321624660) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 107762206408726) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 8264916047727113371672) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 8486457135990288580660) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 7305604282303086018568) (lf 132505178595529) (lf 132505178595529)) (node (lf 3211529) (lf 8191237162221244547104) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1117012564556595224) (lf 50031738707987) (lf 50031738707987)) (node (lf 34088820293674) (lf 8855419040162426601526) (lf 34088820293674) (lf 34088820293674)) (node (lf 120410617757850) (lf 7010456379322219577356) (lf 120410617757850) (lf 120410617757850)) (node (lf 3318163) (lf 7453376415266868084784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1144013269854748683) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 1035947767908483100) (lf 29140078338083) (lf 29140078338083)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320782378) (lf 7453277320681902964756) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695889) (lf 1008922871206674439) (lf 1695889) (lf 1695889)) (node (lf 26391299309604) (lf 8486511174787770613804) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912724082885) (lf 1144050659022061652) (lf 114912724082885) (lf 114912724082885)) (node (lf 64877763379250) (lf 90170288537626) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 117110136316053) (lf 819738699360550936) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 8634112153373526245428) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906933904) (lf 7010510420318724866056) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195157) (lf 96768029491236) (lf 3195157) (lf 3195157))) (node (node (lf 144131132739452940) (lf 918828887084204060) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1564735) (lf 954865381221597242) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 90169349013516) (lf 140202699612367) (lf 140202699612367)) (node (lf 819738704393715736) (lf 936857586492899398) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 188423) (lf 900822189384204346) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 7379508371979579588652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177416278150) (lf 8634058121173113978952) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826572574823) (lf 122055723565076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 1080990361923141643) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8855256909476329340980) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1117021365481586784) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7674755346455666966554) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985488019) (lf 9371783742546483036184) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 8855274924974350483510) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 104462731952136) (lf 1744981) (lf 1744981)) (node (lf 3309861) (lf 999900283486847014) (lf 3309861) (lf 3309861))) (node (node (lf 10805829787) (lf 1053941275965161500) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866543) (lf 1117009268303364154) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101313232) (lf 104463000387596) (lf 15101313232) (lf 15101313232)) (node (lf 98965106622492) (lf 8781541996272953114686) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 13490069641) (lf 116553870213131) (lf 13490069641) (lf 13490069641)) (node (lf 1515687) (lf 8855256905078282829868) (lf 1515687) (lf 1515687)) (node (lf 936859236700815496) (lf 9372026963314640552008) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203907735759) (lf 7231862349700968775702) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 900803493189877784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 7822320306140008218676) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 828739306377019400) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204310257855) (lf 7305703374689027883040) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715631349911) (lf 8855337958876459368472) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 8486403093894271664182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64877494943766) (lf 7231790286609372577804) (lf 64877494943766) (lf 64877494943766)) (node (lf 3309873) (lf 104465013653546) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777241) (lf 1035930175722176540) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 1008916274136809536) (lf 5033730115) (lf 5033730115)) (node (lf 1053968771877191842) (lf 6125012668180596998164) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 810742499986800684) (lf 114362765934666) (lf 810742499986800684) (lf 810742499986800684)))))) (node (node (node (node (node (lf 286725) (lf 94562295316491) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 119852807749660) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 1144024264971190336) (lf 15235326147) (lf 15235326147)) (node (lf 557092) (lf 7231817312605183361044) (lf 557092) (lf 557092))) (node (node (lf 352267) (lf 126450682822663) (lf 352267) (lf 352267)) (node (lf 1515697) (lf 900814488306450476) (lf 1515697) (lf 1515697)) (node (lf 58829174300739) (lf 1117009269511323724) (lf 58829174300739) (lf 58829174300739)) (node (lf 140203773485263) (lf 93468555034646) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570224147) (lf 1053925882802176024) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 8855337974269622157364) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192781) (lf 5903624711100845686792) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203706269886) (lf 882806692772347936) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6789122479188201341064) (lf 1117004867975086104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297269) (lf 7822338321638029361206) (lf 136901614297269) (lf 136901614297269)) (node (lf 51683154083914) (lf 5682272791614206427148) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195205) (lf 122057199960106) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 954862086109429812) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 1053954470104891420) (lf 3422871587) (lf 3422871587)) (node (lf 5704884293) (lf 1080987063388209216) (lf 5704884293) (lf 5704884293)) (node (lf 2040039) (lf 6494001592850987663380) (lf 2040039) (lf 2040039))) (node (node (lf 774698310208405636) (lf 1035937874518523976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167022243) (lf 9371864818334892130348) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478226456714) (lf 8855446078252865290324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7583957040) (lf 122055857782806) (lf 7583957040) (lf 7583957040))) (node (node (lf 46732801155093) (lf 6715425574329711493144) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 8265123228703135580212) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353741) (lf 7305631303900850290696) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178765) (lf 111061412429856) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 9371954879332323426328) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325099) (lf 9371954895824997842998) (lf 12819325099) (lf 12819325099)) (node (lf 8523620447) (lf 6051252709085342334988) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 130853695766576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 1035927978913873974) (lf 11074084997) (lf 11074084997)) (node (lf 3020201989) (lf 1080987063388209180) (lf 3020201989) (lf 3020201989)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 129207851638955) (lf 12349243412) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 136353670062164) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 8855473077860397006892) (lf 11879686315) (lf 11879686315)) (node (lf 936861435992506508) (lf 1117019166055645274) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859763) (lf 96767358402586) (lf 1859763) (lf 1859763))) (node (node (lf 7822230218758660702340) (lf 1116992773347000344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 1117021362528796724) (lf 29140480991253) (lf 29140480991253)) (node (lf 745555) (lf 96766150443016) (lf 745555) (lf 745555)) (node (lf 3162395) (lf 7305766427282834440228) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 1053936877918584860) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 7527172404258653405242) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161129118) (lf 93467883945996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 954846692946640920) (lf 13960151120) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1368199) (lf 1035930177937129530) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 8486313016404165951532) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 8634085142770878251080) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324271) (lf 7305604289999667413014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436219409) (lf 136355146457194) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1116994974249336884) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 1117024664419172454) (lf 14966989007) (lf 14966989007)) (node (lf 1144050661371723958) (lf 7305649331493499338784) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003734659206) (lf 1008889885857677336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 981884780365217846) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704810516) (lf 114358336749576) (lf 5704810516) (lf 5704810516)) (node (lf 3309863) (lf 7674737338654227218470) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 100059853537308) (lf 12819095707) (lf 12819095707)) (node (lf 1144019321196298414) (lf 8855446063959214129210) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859683) (lf 114358605185036) (lf 1859683) (lf 1859683)) (node (lf 109960491499548) (lf 108864805060676) (lf 109960491499548) (lf 109960491499548))))) (node (node (node (node (lf 548899) (lf 1035922479140667403) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 16643522588) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 981901273039798336) (lf 14161633475) (lf 14161633475)) (node (lf 531485236082262054) (lf 6125039689778361270292) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1400971) (lf 16643522567) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 136350985093164) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1117015866581188684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762366017742) (lf 891813891356016662) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161191059) (lf 6641602569237720039448) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 8486421107193269551156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192721) (lf 5903633718300100444168) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195139) (lf 999900283084193824) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 8634031073187070640152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 8634031089679745056822) (lf 12416622745) (lf 12416622745)) (node (lf 423388398255423514) (lf 6493929530858903093260) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3293511) (lf 936849889374634032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 1035926877187244043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1008922871206674460) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 136354877718592) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974473) (lf 91269397528596) (lf 1974473) (lf 1974473))) (node (node (lf 918828891447050372) (lf 136352864723016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8633913990596238000266) (lf 8634031084182186917932) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 1117019165652992084) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 6272613645666841002010) (lf 16174948529) (lf 16174948529))) (node (node (lf 83417800140907063963435012) (lf 8264952076524132401176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 1117012566435643444) (lf 3691405331) (lf 3691405331)) (node (lf 123709085524113) (lf 6125057697579801018376) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 981886983952621706) (lf 1117021360649748504) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276699) (lf 9371981917422762115126) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 7010483400919983849484) (lf 8523604047) (lf 8523604047)) (node (lf 112159246352395) (lf 12752191550) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 13221601413) (lf 136351656763446) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 1080990361923141660) (lf 12148056227) (lf 12148056227)) (node (lf 6912811079) (lf 8265096218100487585864) (lf 6912811079) (lf 6912811079)) (node (lf 129207784521898) (lf 7453367392674450538516) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695919) (lf 1144034160575987723) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 1117024660526858284) (lf 11879686309) (lf 11879686309)) (node (lf 5436465227) (lf 9372026973210245202010) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 104463939911706) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910035) (lf 7527109335172172431384) (lf 1677910035) (lf 1677910035)) (node (lf 12416622771) (lf 1144050656874577972) (lf 12416622771) (lf 12416622771)) (node (lf 6107586579) (lf 936849886690279432) (lf 6107586579) (lf 6107586579)) (node (lf 3293467) (lf 114360215797796) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 98960341893148) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 8855337977568157040698) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332689952801) (lf 855785093665898508) (lf 53332689952801) (lf 53332689952801)) (node (lf 1008889888743620632) (lf 7305793463174249873470) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 40133852274697) (lf 136351925198906) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875298467) (lf 819749694476828716) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 8855473093253559795784) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332299202606) (lf 7010483406417541988374) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 139654620758023) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1008905279020466228) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1144050660901109872) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 7305658338692754096160) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 1143997876692058136) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 1080963973643763766) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112082825364) (lf 5903624713299868942348) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244331) (lf 8191291208715307974694) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 1008906378532012060) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 9371981919621785370682) (lf 35738356162593) (lf 35738356162593)) (node (lf 811043) (lf 6272568606372032331796) (lf 811043) (lf 811043)) (node (lf 123154362794012) (lf 111063962566726) (lf 123154362794012) (lf 123154362794012))))) (node (node (node (node (lf 1204357) (lf 136350984929287) (lf 1204357) (lf 1204357)) (node (lf 123156108132504) (lf 981894675969933340) (lf 123156108132504) (lf 123156108132504)) (node (lf 4899512387) (lf 136353669611584) (lf 4899512387) (lf 4899512387)) (node (lf 16577847527) (lf 7010483405318030360596) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 139647305891904) (lf 42333143932933) (lf 42333143932933)) (node (lf 90067113590792198824411146) (lf 8265042159511796252716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 1117021364139409484) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372026984762097385646) (lf 7305766419586253045782) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013756563) (lf 7527046284777389129752) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9371864822732938641460) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573325) (lf 82472499068936) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293443) (lf 7305793446681575456800) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442067) (lf 8265123213309972791320) (lf 50029725442067) (lf 50029725442067)) (node (lf 1116994424628740248) (lf 8265123229802647207990) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 122060489244874) (lf 6125012663782550487052) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293515) (lf 104465416306736) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 136351522545716) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 136353669611548) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 1144042956669141056) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 93468420816916) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 136353132675083) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633099788) (lf 9371999948313946046548) (lf 43985633099788) (lf 43985633099788)) (node (lf 811091) (lf 7305631313796454940698) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 1116991673835356184) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 8855446060660679245876) (lf 12148170899) (lf 12148170899)) (node (lf 8265082710607389065360) (lf 7305649318299359805448) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293455) (lf 93469494558756) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 819749693805658140) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532077) (lf 1117024661197946934) (lf 1532077) (lf 1532077)) (node (lf 123710025195679) (lf 87970325725196) (lf 123710025195679) (lf 123710025195679)) (node (lf 774702701744422923) (lf 936856486981271620) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 7231862348606289805445) (lf 102263910039610) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 139654620758044) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 1117009269242888264) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826572574827) (lf 111060607123476) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731789) (lf 136354475016203) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 8043600170231632674868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1117019166458298464) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7453376403172240179226) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 8633913979596758794264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148056213) (lf 8264979114614571089974) (lf 12148056213) (lf 12148056213)) (node (lf 14698569923) (lf 7231979435594699227144) (lf 14698569923) (lf 14698569923)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 981883680853491740) (lf 4228112407) (lf 4228112407)) (node (lf 96114251522628260181950494) (lf 1117004870256787514) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332622835744) (lf 12349177868) (lf 53332622835744) (lf 53332622835744)) (node (lf 136349643530264) (lf 7674737351848366751806) (lf 136349643530264) (lf 136349643530264)))) (node (node (node (lf 10268778629) (lf 109955995140103) (lf 10268778629) (lf 10268778629)) (node (lf 1368229) (lf 8264961094718503436332) (lf 1368229) (lf 1368229)) (node (lf 114912455598217) (lf 1117021363870974024) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090799) (lf 6272631657866327261206) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 810731499300290584) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 136351521964084) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 6051162634893771505672) (lf 1712209) (lf 1712209)) (node (lf 69826371108926) (lf 7010528447911373914144) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 84122774184073) (lf 8265042148516679974936) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 7822320307239519846454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6375923735) (lf 6493920523659648335884) (lf 6375923735) (lf 6375923735)) (node (lf 3211569) (lf 891813892698193962) (lf 3211569) (lf 3211569))) (node (node (lf 35736342749209) (lf 102258876825628) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738289045536) (lf 918844280247222336) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007331) (lf 82473304375316) (lf 15504007331) (lf 15504007331)) (node (lf 16644104220) (lf 122059079008326) (lf 16644104220) (lf 16644104220))))) (node (node (node (node (lf 1335431) (lf 819754091852234763) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1080973869248479260) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 1053962166686400576) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081639) (lf 87970862596116) (lf 16712081639) (lf 16712081639))) (node (node (lf 81000834017446539126980612) (lf 954873077803057159) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 9371846803936382615596) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 8855419056655101018196) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584202832) (lf 7674737329858134196246) (lf 7584202832) (lf 7584202832))) (node (node (lf 29139004465171) (lf 8486276976612030644248) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080961229026328720) (lf 8634031088580233429044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353743) (lf 7453178234893030866952) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227913) (lf 7453376406470775062560) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 9371927857734559154200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34088820293658) (lf 1117012566569861174) (lf 34088820293658) (lf 34088820293658)) (node (lf 1826911) (lf 7231817308207136849932) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 108863462883376) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 100064618348598) (lf 2483200005) (lf 2483200005)) (node (lf 3020202019) (lf 1080983764853276700) (lf 3020202019) (lf 3020202019)) (node (lf 918844288368394372) (lf 8043699260418551283784) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 58830449360938) (lf 96766955749396) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1302667) (lf 1008922871206674443) (lf 1302667) (lf 1302667)) (node (lf 26391299309580) (lf 8634085127377715462188) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912724082829) (lf 8486511200076538052698) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 7305658335394219212826) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 7379517368183718068248) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 91268592222216) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3277077) (lf 855785095276511268) (lf 3277077) (lf 3277077))) (node (node (lf 17594132414484) (lf 954857684640038940) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244535) (lf 981886979388473402) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612319) (lf 7305658327697637818380) (lf 140202699612319) (lf 140202699612319)) (node (lf 837753102634795032) (lf 13289062470) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 319495) (lf 954865381221548043) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 7527082324569524437036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 8855419050058031251528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856897103) (lf 130851816718356) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473609) (lf 136354877988966) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 1116992775226048564) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1117024664016519264) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 122056126218266) (lf 16712130743) (lf 16712130743))) (node (node (lf 6715326495144419672198) (lf 900803493190172696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 531458844581576742) (lf 1116994974383554614) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 46734814781461) (lf 8191210127429340741640) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162407) (lf 7231979452087373643814) (lf 3162407) (lf 3162407))) (node (node (lf 10805829783) (lf 1080962874132037660) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866527) (lf 9371900854828492554298) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101313184) (lf 8191210129628363997196) (lf 15101313184) (lf 15101313184)) (node (lf 98959536390155) (lf 111063425695806) (lf 98959536390155) (lf 98959536390155)))) (node (node (node (lf 13490135177) (lf 119852807749639) (lf 13490135177) (lf 13490135177)) (node (lf 1368201) (lf 1116992774689177644) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 1144050658216755272) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 7305649325995941199894) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 954846689523630104) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 8043681235024925491252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 7305541231908302716936) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773386943) (lf 7453277327278972731424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954912905) (lf 1117002668951797784) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 8633977046484216512566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64876689539094) (lf 7305577262904345001996) (lf 64876689539094) (lf 64876689539094)) (node (lf 3162431) (lf 8781505956480817807402) (lf 3162431) (lf 3162431))) (node (node (lf 35736342732817) (lf 136351924568092) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033746499) (lf 1035937872303685696) (lf 5033746499) (lf 5033746499)) (node (lf 6644342821) (lf 6272586620770541846548) (lf 6644342821) (lf 6644342821)) (node (lf 810742494416699403) (lf 122059347443786) (lf 810742494416699403) (lf 810742494416699403)))))) (node (node (node (node (node (lf 548869) (lf 94567328645164) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 123151745286172) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 954875276826345536) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7305604288900155785236) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 126452897726528) (lf 614411) (lf 614411)) (node (lf 1450121) (lf 954857684640202796) (lf 1450121) (lf 1450121)) (node (lf 58829979639883) (lf 9371900864724097204300) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773485231) (lf 7305703369191469744150) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 1080947480969052184) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1117002670830846004) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418129) (lf 6493920521460625080328) (lf 62127843418129) (lf 62127843418129)) (node (lf 1148553160883421374) (lf 891813892027105312) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 720660063086346376) (lf 8043735262827291246616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639129) (lf 8633995060882726027318) (lf 12416639129) (lf 12416639129)) (node (lf 51683154083866) (lf 5903633720499123699724) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227973) (lf 855785096081817648) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 981883680853491723) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 136353132675100) (lf 11476967587) (lf 11476967587)) (node (lf 5704818693) (lf 136354475016256) (lf 5704818693) (lf 5704818693)) (node (lf 1892553) (lf 828753600833699860) (lf 1892553) (lf 1892553))) (node (node (lf 918813498284261508) (lf 1053952273028038728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6862972516324592599178) (lf 8043735273822407524396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058123378647646346) (lf 1117015867118059604) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194321) (lf 130851950936086) (lf 16175194321) (lf 16175194321))) (node (node (lf 29139004465157) (lf 810731500105793560) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187603) (lf 8486484157588052852788) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 7453205256490795139080) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 114359947362336) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 8634112137980363456536) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325083) (lf 8634112154473037873206) (lf 12819325083) (lf 12819325083)) (node (lf 6510338079) (lf 6125039685380314759180) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 882809992917844030) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 1053942377423388726) (lf 13221568645) (lf 13221568645)) (node (lf 3557072901) (lf 136354475016220) (lf 3557072901) (lf 3557072901)) (node (lf 4899528771) (lf 1117004871196311624) (lf 4899528771) (lf 4899528771)) (node (lf 130857656139978) (lf 1071957876316946452) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695879) (lf 1008926169741606923) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 1117019162968637484) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362968260748) (lf 9371981937213971415130) (lf 114362968260748) (lf 114362968260748)) (node (lf 1728691) (lf 882806692369694746) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 9371765728147973521432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557179428) (lf 9371999930721760002100) (lf 3557179428) (lf 3557179428)) (node (lf 680003) (lf 855785093397463048) (lf 680003) (lf 680003)) (node (lf 3195163) (lf 104464611000356) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 136350984929308) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 7822320309438543102010) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621381278) (lf 828759097855049740) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 954846689523597323) (lf 999913478834339920) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 1630343) (lf 1035930175722176523) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 8633886968994110799916) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 8855446071655795523656) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 84672461881366) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940489) (lf 136355548889095) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 900818886352961588) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1144050660230021222) (lf 16040730831) (lf 16040730831)) (node (lf 16712130745) (lf 7453223284083444187168) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 1035911484024553496) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 1008906378532094006) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 122054918258696) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326247) (lf 108862791794726) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 900819985864507420) (lf 14966579355) (lf 14966579355)) (node (lf 1144019321196298398) (lf 1117015865373229114) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 843875) (lf 122055186694156) (lf 843875) (lf 843875)) (node (lf 116557292929052) (lf 114362363281476) (lf 116557292929052) (lf 116557292929052))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922481624170540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 139646432968732) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235375299) (lf 1008922871206674496) (lf 15235375299) (lf 15235375299)) (node (lf 531481387455791142) (lf 6272613642368306118676) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 1663115) (lf 16644104256) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 7527172396562072010796) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 9371954907919625748556) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762366017710) (lf 936849887629803542) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403111059) (lf 6715389545532692463640) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 8633995059783214399540) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 6493929528659879837704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3219847) (lf 7305766425083811184672) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635262088) (lf 8855392002071987912728) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 8855392018564662329398) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 7305586270103599759372) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 12349472816) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 1080962875676033076) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 1035944469373550620) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1144040757645852736) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040009) (lf 8781397857995132813332) (lf 2040009) (lf 2040009))) (node (node (lf 385055) (lf 136352864755784) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 1117009267363840044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 9371981933915436531796) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 828750302701420570) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83418980732527781374738436) (lf 8486313005409049673752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 9371927873127721943092) (lf 12282405043) (lf 12282405043)) (node (lf 132505178546321) (lf 6272631650169745866760) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211535) (lf 7231871364596804927524) (lf 3211535) (lf 3211535))) (node (node (lf 981886983751221386) (lf 1117024659184680984) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 8855491097756464660534) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523603999) (lf 7231844329804901122060) (lf 8523603999) (lf 8523603999)) (node (lf 123154362793995) (lf 999903583229689918) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 11074183301) (lf 136351656796214) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 136354877718556) (lf 11611185285) (lf 11611185285)) (node (lf 6912794691) (lf 8486457146985404858440) (lf 6912794691) (lf 6912794691)) (node (lf 1071985919098699946) (lf 107762072190996) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 1035951068658057312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1144050656337707052) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1144050659424714842) (lf 5436465223) (lf 5436465223)) (node (lf 1040503) (lf 8191210137324945391642) (lf 1040503) (lf 1040503))) (node (node (lf 30238650343447) (lf 7822257240352062128152) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170917) (lf 7379535399074901999670) (lf 12148170917) (lf 12148170917)) (node (lf 14698586323) (lf 12349145096) (lf 14698586323) (lf 14698586323)) (node (lf 3178785) (lf 122056797306916) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 900818886352863260) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 1117002671233499194) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510329936) (lf 882806691430170636) (lf 6510329936) (lf 6510329936)) (node (lf 1035911486239457304) (lf 7674728344649111994430) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 9739988966106397196292) (lf 136351925231674) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 7379517379178834346028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399367) (lf 1117019164847685704) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090855) (lf 7231844335302459260950) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715081) (lf 139654620831870) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1035926877187342388) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 5460866824533992112136) (lf 14966972615) (lf 14966972615)) (node (lf 69826908110942) (lf 91270202834976) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 18143619751945) (lf 7527172385566955733016) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 136351656181814) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112082825364) (lf 6051198665889813790732) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260715) (lf 122056931524646) (lf 3260715) (lf 3260715))) (node (node (lf 8191210140627843104918) (lf 1053942375476805660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738289045536) (lf 1117021362931449914) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181492323) (lf 6493929535256949604372) (lf 7181492323) (lf 7181492323)) (node (lf 123151744991243) (lf 8191264204709729747014) (lf 123151744991243) (lf 123151744991243))))) (node (node (node (node (lf 1335429) (lf 136350985674796) (lf 1335429) (lf 1335429)) (node (lf 123156108132496) (lf 1008916274136809500) (lf 123156108132496) (lf 123156108132496)) (node (lf 46734412128323) (lf 1144030862041055296) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040911047) (lf 7231844334202947633172) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 918844280247222279) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8486403088396713525292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1117024662674341964) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372022478413690945710) (lf 104463671476246) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 7822194189957278826520) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 8043735278220454035508) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 5903651732698609958920) (lf 132505178595533) (lf 132505178595533)) (node (lf 3318163) (lf 7674728328156437577760) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 8486484142194890063896) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8486484158687564480566) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 6272586616372495335436) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178833) (lf 7305793455477668479024) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 136351521865739) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1144030862041055260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 136355548889152) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320979018) (lf 828759098391920660) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1302673) (lf 136353133191244) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 8634058105779951190060) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336164282380) (lf 1117024663211212884) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 87971265249306) (lf 811059) (lf 811059))) (node (node (lf 99516071190661) (lf 9371756720948718764056) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 1117015864970575924) (lf 12550856883) (lf 12550856883)) (node (lf 8855378520966094717072) (lf 90169080578056) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326223) (lf 7231916400593078714404) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 94562295316508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482925) (lf 1144050657008795702) (lf 1482925) (lf 1482925)) (node (lf 140202833862863) (lf 8191075021639542636556) (lf 140202833862863) (lf 140202833862863)) (node (lf 810731504870522904) (lf 13154844740) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1105927) (lf 900822184887795719) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 6715425585324827770924) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 9371900862525073948744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929871) (lf 8781559987581718446100) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473613) (lf 136354475368544) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 9371981940512506298464) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 7674737332057157451802) (lf 974903) (lf 974903))) (node (node (lf 100615582834835) (lf 8855274908481676066840) (lf 100615582834835) (lf 100615582834835)) (node (lf 828761849185206420) (lf 8486340043499488362550) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 7305766411889671651336) (lf 14698569875) (lf 14698569875)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 1008905279020367900) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 8043735281518988918842) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510215200) (lf 7231979437793722482700) (lf 6510215200) (lf 6510215200)) (node (lf 1143997877564981272) (lf 108864402407486) (lf 1143997877564981272) (lf 1143997877564981272)))) (node (node (node (lf 13490004101) (lf 109960223064128) (lf 13490004101) (lf 13490004101)) (node (lf 11879637129) (lf 8486322023603420708908) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 9371999941716876279880) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735783) (lf 6493992586751244533782) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 819738698689249304) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 1144013269854847028) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434573) (lf 6272523563778688778248) (lf 62127843434573) (lf 62127843434573)) (node (lf 140204310388959) (lf 7305676353091263610912) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462613) (lf 8486403077401597247512) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 8043681236124437119030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986733079) (lf 828743704692031500) (lf 7986733079) (lf 7986733079)) (node (lf 3244337) (lf 12349423658) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293663) (lf 900822184887795740) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362469408) (lf 954873077803057216) (lf 4362469408) (lf 4362469408)) (node (lf 15772442819) (lf 8781325800401094754324) (lf 15772442819) (lf 15772442819)) (node (lf 16643227659) (lf 130855172161606) (lf 16643227659) (lf 16643227659))))) (node (node (node (node (lf 1597575) (lf 837768490630152203) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 136352864206876) (lf 2617548835) (lf 2617548835)) (node (lf 5167980613) (lf 1080983764853276736) (lf 5167980613) (lf 5167980613)) (node (lf 16175128777) (lf 8781370836397368541204) (lf 16175128777) (lf 16175128777))) (node (node (lf 112709673787525) (lf 954873077803057163) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167038635) (lf 8486421102795223040044) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 1117012568583127124) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584202800) (lf 108861718052886) (lf 7584202800) (lf 7584202800))) (node (node (lf 46732801122323) (lf 8855211858086892765208) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 84671522357256) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260681) (lf 7674737335355692335136) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 8486511163792654336024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820228122) (lf 9371927874227233570870) (lf 34088820228122) (lf 34088820228122)) (node (lf 6510338139) (lf 7305604284502109274124) (lf 6510338139) (lf 6510338139)) (node (lf 3309935) (lf 111062486171696) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630814725) (lf 100064886784054) (lf 4630814725) (lf 4630814725)) (node (lf 3557072931) (lf 136354072313884) (lf 3557072931) (lf 3557072931)) (node (lf 954873085387358340) (lf 8265060189303468556360) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407411962059) (lf 8781442893991406600212) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433739) (lf 136353669611527) (lf 1433739) (lf 1433739)) (node (lf 24741830492172) (lf 8855446056262632734764) (lf 24741830492172) (lf 24741830492172)) (node (lf 112713566560397) (lf 8855446081551400173658) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 91269800181786) (lf 2023635) (lf 2023635))) (node (node (lf 810731505810817156) (lf 8043600154838469885976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 1117019163505508404) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 6494019600652427411464) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 891813892295540772) (lf 3162391) (lf 3162391))) (node (node (lf 17594132414476) (lf 981879282806915100) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244527) (lf 1008908577555349562) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144037465621479630) (lf 91268860657676) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 837753102903230488) (lf 999907981276201030) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 581639) (lf 981886979388424203) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 7822230229749414133804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 1117012567777820744) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 5903651740395191353366) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 136354877718539) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 9371765743541136310324) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 9372026976508780085344) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 130852219371546) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 918817891968090136) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 531458844581576726) (lf 900819985864589366) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 5704925252) (lf 107761266884616) (lf 5704925252) (lf 5704925252)) (node (lf 3211559) (lf 104464745218086) (lf 3211559) (lf 3211559))) (node (node (lf 12819112095) (lf 136351521865756) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833775) (lf 8855419042361449857082) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709957996704) (lf 107761535320076) (lf 123709957996704) (lf 123709957996704)) (node (lf 102258473926667) (lf 114361960628286) (lf 102258473926667) (lf 102258473926667)))) (node (node (node (lf 7379382255801213173892) (lf 119852807749643) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450149) (lf 9371765739143089799212) (lf 1450149) (lf 1450149)) (node (lf 50033081294923) (lf 8265096220299510841420) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773485287) (lf 90170020102166) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 981868287690506264) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8265042163909842763828) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 7453115184498247565320) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204243271902) (lf 96767761055776) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715631349909) (lf 9371846792941266337816) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 8855337975369133785142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 531476438579724310) (lf 7453151215494289850380) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3277119) (lf 107763548586026) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293661) (lf 1144016568389681180) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1053952271081603136) (lf 13356277955) (lf 13356277955)) (node (lf 802884) (lf 6493947549655459119124) (lf 802884) (lf 802884)) (node (lf 819749699241558060) (lf 122059750096976) (lf 819749699241558060) (lf 819749699241558060)))))) (node (node (node (node (node (lf 548875) (lf 900814488306286599) (lf 548875) (lf 548875)) (node (lf 87046201075363972919820304) (lf 126450682822684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 1035940071326974016) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 84672327663636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 126450682822667) (lf 1155211) (lf 1155211)) (node (lf 1515657) (lf 981879282807078956) (lf 1515657) (lf 1515657)) (node (lf 58829979607107) (lf 1117012568046256204) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203773452495) (lf 96767089967126) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 136349642620952) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 9371846808334429126708) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 828743704423596040) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162371) (lf 936849888300892192) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278484) (lf 8265096191712208519192) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622839) (lf 1117004869988352054) (lf 16711622839) (lf 16711622839)) (node (lf 51683154018330) (lf 6051207673089068548108) (lf 51683154018330) (lf 51683154018330)) (node (lf 3342661) (lf 882806693846089776) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 981883684142137396) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 1144026463994478620) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 1144037459110920256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712081609) (lf 7231871355800711905300) (lf 16712081609) (lf 16712081609))) (node (node (lf 7527046280383705464964) (lf 1053952273296474184) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 8265096202707324796972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 8634112170965712289876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194289) (lf 6051252716781923729434) (lf 16175194289) (lf 16175194289))) (node (node (lf 46732801187861) (lf 7379508360984463310872) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 8634058110177997701172) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579089) (lf 87970057289736) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 122056528871456) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 1117019161626460184) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12550824107) (lf 8855473083357955145782) (lf 12550824107) (lf 12550824107)) (node (lf 6376087631) (lf 6272613637970259607564) (lf 6376087631) (lf 6376087631)) (node (lf 83571943604235) (lf 891817192172601406) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 10000375941) (lf 1053942377691824182) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1144037459110920220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302198343) (lf 9371864833728054919240) (lf 5302198343) (lf 5302198343)) (node (lf 130857656139946) (lf 104463537258516) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433759) (lf 136354072313867) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 1117021361991925804) (lf 11611234469) (lf 11611234469)) (node (lf 112713499443340) (lf 1117021365078933594) (lf 112713499443340) (lf 112713499443340)) (node (lf 135255098540210) (lf 891813891624452122) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 954862087250813060) (lf 837753097870065688) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3557179412) (lf 1117024661063729204) (lf 3557179412) (lf 3557179412)) (node (lf 679955) (lf 882806691161735176) (lf 679955) (lf 679955)) (node (lf 3244315) (lf 107763145932836) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 1144008871808172060) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 8265042167208377647162) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144036915530023070) (lf 7305703363693911605260) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 981868290979348504) (lf 14899675230) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 1122313) (lf 1053944576715079738) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 1116991675177533484) (lf 12282355879) (lf 12282355879)) (node (lf 43985364631620) (lf 1117015866312753224) (lf 43985364631620) (lf 43985364631620)) (node (lf 69826438291503) (lf 6493974572352735019030) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715085) (lf 136355549077616) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 954862082686713908) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1117024664687607914) (lf 13893198023) (lf 13893198023)) (node (lf 16712122552) (lf 90170691190816) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143619768341) (lf 1080947480969347096) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 1035927976698970166) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295908548) (lf 130851011411976) (lf 14295908548) (lf 14295908548)) (node (lf 3162411) (lf 8781541983078813581350) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 918834384642424860) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196232862) (lf 9371954898024021098554) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 876643) (lf 5682272796012252938260) (lf 876643) (lf 876643)) (node (lf 116553869918219) (lf 122058944790596) (lf 116553869918219) (lf 116553869918219))))) (node (node (node (node (lf 1106053) (lf 1053936879865249836) (lf 1106053) (lf 1106053)) (node (lf 88521290481808) (lf 918844280247222300) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 1035944469373550656) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 6493974571253223391252) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155085) (lf 16643522571) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 7822320301741961707564) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 8634112166567665778764) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 12349259798) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 774702703086764056) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 8855355988668131672116) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 828744803935240200) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227907) (lf 104464342564896) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1117009266021662744) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 1117009268034928694) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245066907) (lf 82472767504396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195211) (lf 7231979457584931782704) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 1080962874132037643) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 1053958868151468060) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 1080992560946430016) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549855944) (lf 6494019607249497178132) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 81605370723245044590002182) (lf 1144024265575612488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 9371900847131911159852) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8855491114249139077204) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 7010483408616565243930) (lf 974947) (lf 974947))) (node (node (lf 99516071190675) (lf 8633886957998994522136) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 8486511179185817124916) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353681) (lf 6493992579054663139336) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244303) (lf 91270471270436) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 1144050654995529752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 1117021362663014454) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195727) (lf 7305631306099873546252) (lf 123710025195727) (lf 123710025195727)) (node (lf 83571943637016) (lf 1071961177267748926) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 13221666949) (lf 1144014370239397942) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 136355146186780) (lf 12148056197) (lf 12148056197)) (node (lf 6912860231) (lf 8634031099575349706824) (lf 6912860231) (lf 6912860231)) (node (lf 1957999) (lf 8781532965983954173972) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 136354475016199) (lf 1187857) (lf 1187857)) (node (lf 11879686285) (lf 7379517383576880857140) (lf 11879686285) (lf 11879686285)) (node (lf 6376005711) (lf 8634112177562782056544) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 7305793443383040573466) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 8043618169236979400728) (lf 3691192343) (lf 3691192343)) (node (lf 12148170901) (lf 7822257256844736544822) (lf 12148170901) (lf 12148170901)) (node (lf 14295916739) (lf 999900281473581064) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 7305703377987562766374) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 918833285130780700) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705583) (lf 9371846811632964010042) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510329888) (lf 891813890684928012) (lf 6510329888) (lf 6510329888)) (node (lf 1080947482513244184) (lf 107764890763326) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 9740205138888510980100) (lf 1144016568389681163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 7527091331768779194412) (lf 12416508069) (lf 12416508069)) (node (lf 13490512009) (lf 9371981927318366765128) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735787) (lf 7305631311597431685142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456905) (lf 139654620864638) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1053941275965259828) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 5682227753418909384712) (lf 16040714439) (lf 16040714439)) (node (lf 69826908110910) (lf 8191102054232423186464) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 17593863946260) (lf 7822320290746845429784) (lf 17593863946260) (lf 17593863946260)) (node (lf 135802505322647) (lf 1144014369366474806) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295793812) (lf 6124985642184786214924) (lf 14295793812) (lf 14295793812)) (node (lf 3309867) (lf 7305703380186586021930) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 136351656099868) (lf 1318945) (lf 1318945)) (node (lf 4362584112) (lf 1117024661466382394) (lf 4362584112) (lf 4362584112)) (node (lf 15772475619) (lf 828744804740546580) (lf 15772475619) (lf 15772475619)) (node (lf 123154631229468) (lf 8781560015069509140550) (lf 123154631229468) (lf 123154631229468))))) (node (node (node (node (lf 1597573) (lf 136350985707564) (lf 1597573) (lf 1597573)) (node (lf 1008894837821472912) (lf 1035937872303685660) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5167947843) (lf 1008926169741606976) (lf 5167947843) (lf 5167947843)) (node (lf 16577781959) (lf 7305631310497920057364) (lf 16577781959) (lf 16577781959))) (node (node (lf 80999653353768227677749252) (lf 918844280247222283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8855337969871575646252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 1144050658485190732) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 8191210135125922136086) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 8043555118842196099096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 8265096207105371308084) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 828747002958528520) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 107762877497376) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 8855419023669752184856) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 8634058111277509328950) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 828747003226963980) (lf 122060489179290) (lf 122060489179290)) (node (lf 3342673) (lf 107763951239216) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 136351522578484) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1008926169741606940) (lf 1351717) (lf 1351717)) (node (lf 954875284611965122) (lf 139654620758080) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 60480320978986) (lf 7231916391796985692180) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433745) (lf 981901273039798283) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 1117012565898772524) (lf 26941055082509) (lf 26941055082509)) (node (lf 43985633050636) (lf 9372026969911710318676) (lf 43985633050636) (lf 43985633050636)) (node (lf 679987) (lf 7305649328194964455450) (lf 679987) (lf 679987))) (node (node (lf 117108257235077) (lf 6863008534118911098904) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 9371954894725486215220) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906966672) (lf 828753600028393480) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178773) (lf 7305703376888051138596) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 900814488306286620) (lf 18143888187405) (lf 18143888187405)) (node (lf 12483723436) (lf 900822184887844922) (lf 12483723436) (lf 12483723436)) (node (lf 140202833862815) (lf 7305649320498383061004) (lf 140202833862815) (lf 140202833862815)) (node (lf 819738704125280280) (lf 1071964475802632260) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 73735) (lf 900822184887795723) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 810742495222071340) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035937878814244998) (lf 8486484168583169130568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929839) (lf 114359142055956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 1144037459983581280) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 8486322028001467220020) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8855491120846208843872) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 108861986488346) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615985504407) (lf 1116994972370288664) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 8633913996089433210934) (lf 1499191) (lf 1499191)) (node (lf 981901281160872082) (lf 7674701293364533772296) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227941) (lf 12349390886) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 1035926877187244060) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866551) (lf 8265096210403906191418) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025113761) (lf 7305766414088694906892) (lf 123710025113761) (lf 123710025113761)) (node (lf 94560953008139) (lf 8191246185913173721150) (lf 94560953008139) (lf 94560953008139)))) (node (node (node (lf 10268844169) (lf 112159514787904) (lf 10268844169) (lf 10268844169)) (node (lf 1450151) (lf 8633895976193365557292) (lf 1450151) (lf 1450151)) (node (lf 14027399305) (lf 1117024662405906504) (lf 14027399305) (lf 14027399305)) (node (lf 132507192058031) (lf 828752501456273430) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 83567178907672) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 7527172400960118521908) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 6493884492663606050824) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204310388927) (lf 93469226123296) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88520954929289) (lf 8633977029991542095896) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64877494943814) (lf 7010429357724455305228) (lf 64877494943814) (lf 64877494943814)) (node (lf 3260721) (lf 7231979454286396899370) (lf 3260721) (lf 3260721))) (node (node (lf 35736342732825) (lf 981886979388424220) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 981894675969933376) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 6051225691885624573972) (lf 15772442787) (lf 15772442787)) (node (lf 16644136988) (lf 8781650087062056714310) (lf 16644136988) (lf 16644136988))))) (node (node (node (node (lf 1204363) (lf 98960341893131) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 1144024264971190300) (lf 2885984291) (lf 2885984291)) (node (lf 5704851525) (lf 136354072313920) (lf 5704851525) (lf 5704851525)) (node (lf 1974503) (lf 7231862348601457147924) (lf 1974503) (lf 1974503))) (node (node (lf 112711552868493) (lf 981894679258415176) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 8633995055385167888428) (lf 129204361715875) (lf 129204361715875)) (node (lf 8043708269824413548682) (lf 9371927890719907987540) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129789599792) (lf 111060741341206) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 29139004497941) (lf 1116987275788779544) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 1117009267900710964) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 6493974564656153624584) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293449) (lf 108862389141536) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 8855446045267516456984) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32438948806682) (lf 8855446061760190873654) (lf 32438948806682) (lf 32438948806682)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342703) (lf 114361021104176) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9463472261) (lf 900819990092513334) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 1144034160575987740) (lf 29140078338053) (lf 29140078338053)) (node (lf 954875284410613892) (lf 8486421118188385828936) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411962027) (lf 882806691967041556) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 136353670029396) (lf 1695883) (lf 1695883)) (node (lf 26391299260428) (lf 1117015864433705004) (lf 26391299260428) (lf 26391299260428)) (node (lf 114912724033677) (lf 1117015867520712794) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 6494019610548032061466) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 8486322012608304431128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6863008549520194945170) (lf 9371981916323250487348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 696403) (lf 93467615510536) (lf 696403) (lf 696403)) (node (lf 3277079) (lf 12349374500) (lf 3277079) (lf 3277079))) (node (node (lf 15944663597068) (lf 1008900880973791260) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244511) (lf 1035930175722225722) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926708908190) (lf 7305676342096147333132) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 83572212367384) (lf 1071965575314260038) (lf 83572212367384) (lf 83572212367384)))) (node (node (node (lf 1122439) (lf 981886982677020730) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 8043591158634331406380) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 9371927884122838220872) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 6272586621870053474326) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 136354878021734) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 7379535397975390371892) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1144050659827368032) (lf 14027448523) (lf 14027448523)) (node (lf 17114783927) (lf 7010501426313609642016) (lf 17114783927) (lf 17114783927))) (node (node (lf 819738705199775878) (lf 954846689523925016) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091763) (lf 918834384642506806) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704925204) (lf 108860778528776) (lf 5704925204) (lf 5704925204)) (node (lf 3227943) (lf 107763280150566) (lf 3227943) (lf 3227943))) (node (node (lf 14966595743) (lf 1144013269854748700) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833759) (lf 1117012566838296634) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709957996704) (lf 108861046964236) (lf 123709957996704) (lf 123709957996704)) (node (lf 4295196683) (lf 122058542137406) (lf 4295196683) (lf 4295196683)))) (node (node (node (lf 106507) (lf 119856096297024) (lf 106507) (lf 106507)) (node (lf 1515685) (lf 7379535393577343860780) (lf 1515685) (lf 1515685)) (node (lf 50032947060803) (lf 8486457149184428113996) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994831) (lf 91269531746326) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 1008889885857382424) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 8486403092794760036404) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 76974940848136) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204243271870) (lf 8781442900588476366880) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101715094446217) (lf 7822338305145354944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 1117002670965063734) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 81373255860236) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7674737340853250474026) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 109955995140124) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1080973869248479296) (lf 13624713411) (lf 13624713411)) (node (lf 802852) (lf 828747003763834900) (lf 802852) (lf 802852)) (node (lf 819749693805658123) (lf 130855843250256) (lf 819749693805658123) (lf 819749693805658123)))))))
set_option maxRecDepth 524288 in
private def p37633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x413e045904ea05f03d4817449f811a127a055c0870155029e04380a68943023425044a5811a1292136c06304d90ab604582ac854b022c15242a781160a9a154c08b0551406e045901a8557022c155445580ca11520adc06102b5058e030816280fb017c03e40a5810e0292051c087014502a604380a882bb01840ae50138112404a0d4c0890351069e04481a6835b02240d6445780ca115a22cc06508b1410e2029042a017018c805513785f2435a89ac6d30d7105d60ba912ea1e343c40365133810203fc0d8819aa26317d4015512f820a057e030815ea25b1a1417d50cd81b64332895c0e7041d44a60ed816180c20582893c2db01be0fac18447498106073c1cb8749033543be0e7805b06b243ba81cc5d72071116e032845aa24b077c2e347498e920a5a3b6c66f0e051d263b68748a24703d429a47438f461d0a875c07f01aa0adc01c80968ec700348758762a24303f40b38152a23f009c21f4473804e004c239843ca23b041c015511b86421ae288cc1db0199445e0aa81168ed31da414b501d81164072811c045204544561798694a17f1b34377425b80b6096a398c05f217d02be39880aea227150c80f511181ee42de27180cc93e742dc04d49e193c20f1c4f9473b86220332095c12b0f361cea101c3eb04051e263c48716a21f0e141ba509585be42523c7c7a50f1d128e04684a2a21b0c5c06644a7811a129a885c4e30b8d00061ac8000a21313c42e351078daa1ae287dd0fb094d4416017809aa20709dc35651018e361daa87ec4cb00ae0fec87e50ff80ae43f62318450a1f7007406647618ec202ba39ac735015d1cae057872b0f461c5c03750f98e5602ba84cd09904b51ca63948762a14f015c019806c8e8305ac06c82d9000100261f5830c8003015c00087990ec609640048003214d000602b871f0e8200023bec79b0ef9427e00680af213e1c2a3b7c7990edd43de0f38374a1eb0414879c06103d205723c2c7a10f091e363bf878ca16f42dc057472d8e5a02ba878d0cf040543be0808152a1db150c2ce8584a1970bac1f3429381060a4a497c3c107dd1db63cd876c8e531e6439442cd810e03a416690ca9207240c4978b1b02422762481c903023e048c51749039316049c48150eb8f321c4a399c733015d43a61908346a1cf148c35650e58d9a438e2d186f0a1c309e41be50df864e0f341cd50dd81ce42d286dc321073543662d48ab6a1af1394066475b81ca1d6a846c0b50176423286ac0ed041d434e1908344a1a30a543b4c0af213e1da23b3c7a30ecd1d7e3d0875ea19f1d4438dc7a10e35433602d90cca08f010482350cd806201b2392c7a50e494246848830aa197012405150c98eba1e943b450c180b64302863c1c5036602bc04c90b78e561e8c391478b81aa0adc185475b810e00fc0514715938209044eb47098eb61d8c38487150e2e1e2c85b472f8e5e02ba85bd0b700dd43160f3806106c60582861c7630f321e2a860c22104b542fe23b807c800301b40008152a17b025c18490bb8e4a1e943b950b9811a137c0665045815e1cc482281528ef31c543bc50b7800a114285ac08721191cf63d1873c8e1b016438650b380b200cc06c816b216301b4847c0af211e1c5a857c79b0e91428e851875aa15b07340a950ab8f461d6a3a2c7a50e8942a627485c68f131e8c3c4509f8f4a1cb23a6c74d04091d8684f8732835702240d5470d820202bc395872d0e121c343a68745040a16740ce473f8e7e1e6c3b050a782a601b4852c73d21471e8c38b50a18e9e1ce63d28738a12f022c84b5041811a410284fc259213b1c543b1509b8bce18d284cc763015e1c54399509785e20aa20d7c089035d42561108258835f04340d75093861242460578771211f1e8c395508d808e028a845c6cb0ddd422627984c0a10f02240d743e589da17621f1c3e5018e0f8a842c0c907cd420e33a86fea10310bc2b3422d845a08bc363507f8a0e173283ec1f90b9d41ee0ca81baa0f30bf41f7507781ea085283ac53f0abd41ce368844b0aed41c60f583e701961712837c227005541b636786f0a0d707fc1f850698a861612833c1fd07e141960a7835ca0c7149c35650618dae1bfa82fc6c720bb009401385f8a0b708cc17982a6a0b31b540a78578a0af0bc4152478185de0a9a2a5c5410a96109c00687810f461c1a29dc497098114c629880b90a75415636783c706b5414e29f855ca0a3377415b8f96a09f089416382a4a0431014810504d811a139c20284a6a0970c2c3ad87a30ee1412605a80b90b7d1dee3d1877a88a70194229504780be03b40bd807ca08b1e6c39f4229817e03140154227844e08a4363504380ca139c229504189d2129a81fc0ed03b605dc107503d89e2033281dc10b0aad40e6271903783be16fa10cc0b301820852109c219016a084a81aca8b20670ecc5e050318dae1b9a817c5d7205b138c29c502b818e0852814c0f30635409e36b86dd0c5d40961768692a0430234273849e8b8302341ff90208b7b170406485bca047017c078847300f9408625c84df093d407e2408582a03b0bcc154501b84560a9280cc4810c71405e24085888a2f145c29580cca02b0e243735013822a06a2808c54f0aa200aa807c3050d45403619383bb0731402e11582ef04d940262ce90078a86160a802c3050571400e27f85071915) (ReplayFast.packedGroup 6 0x120431a4dfb811a02246fd50658daa4192936c127068d18ee2f3828d090218ea6fdc54d0b31379e6fd83591bce39740db8d829d57166c2c2460f8c1e1b1a6fdc08701123aa46fc81b71b25224e279869a873f0a341cf484f810e022c0448d951d5606dc6fd483d9126213c1e0883c91270eec1e68892a4d70c9c9325269811a022c8bb52678bce17fa700c087011235de6bb8e009c27391c0da8dd89aef35dc70981b51b5538067008eaea4cb06541cd5263856a0e7a930c5390989497e2cf8584a4bb3b2c78781b31bb1496e1dd83f0a4b3007c05d8162a4af15042af52558cde1ab2700ce01036e36626bbc1b1036635da852c1b51b65217e2cf885e82a742940a952538d5e1acc2bb52518cbe422a927c28d0731493611882330d8d492e04182d70e6549262e280b50a6d1c1e02d821d0e0d491e04284d50f31491606a80df19e1490e10e8246a483078c1d681a6a47f03cc91ec1dd019948ee079923983be033291bc4ef08b10b0617482c1246b089415252339e0a3e247d3922583ba4892918c04300f948be2a08584a45b179c300522b860a0fba72dce330c66396a914c2d905ba38b2913c2b10525066e2328e9882030734080819aa42700e4909522585d60f82911c08b05e20332910c0db00d9487e159822105254876028802aa437087c15a8292a43317c437086c6a42f0fe41fb8f98a42b0b5c10f82b10529484e25682b70136484685d830a861b1a64186520f83c204340b1488789ce221a906c1e3075a0bc41f0520b875a415a1c1c6db07061b9a7bdc28d0ca63dea904c5e50d71481e2f285fe828f041c0d34141828e004c0a052058ca61bba901c42f0add23762a6908091b315342b34887880a1152415c53f0ac1202e443882b1015221e46e807f01060aec4438629060a2362220c241057910de21b80170881480607580a6a3ff0c7c1a251fd8a9a15a28fdc6b50bf9162e2d4858aa3f315342b651f787820e728fac07f0106475a8f9c6a50c8947c603d818ca3df0c7c1e3835ca3db0cb41aa51eb892e164a8f4c40f0acd479e04080852379479617883e6a3c707fc2ea51e18d5e17f28efc54d0b2520ae040808307660ed4415510d861e44328eec1ef0bb5476e33d80cca3b307bc2ee51d7860a0aea8eac127037d474e20784c0a3a313cc2ec51cf810202142a18588a39b0ee41f84865853a191a415c8651056472e190839ea393089415344b38a0612ca8e3c08100fe47160fe81bca387138c29780cca383179c31d51bf89d61a3a8dec5410b1146ee04284d70f3146e604380e7019946de02580a4a36b128c25383ff099145be07a916e8f1311443c4806ea367077c07a90b6a36317bc3224db19f3634962308f9699fb33f469280d11b6133f606c80d319f946be01f80a4a35b02242da85b1019a46ae00c81a8a353078408681a6a34f163c80951a58d4e0c6a878c3eb039243c28d1c38502c546860e9835902a543fe06d82df044243fa8cfc569087d4676083919b83b2069a8ccc1a7035604542c947618102016c17181cf0ec1465e0f3815ca26317dc89851958afe16fa8c9c4e30b8946462a1857aa31f17e4363518d85d60c6a8c5c6df0df946260ee820e8813102420386c68ed3020c17083970ed11cfe1ac90ef0e7e09628c3c35901fa425439f8152a30b43e421c518389c211528c0c6790df945fe10e90a7214609628bec06103ce03328bdc5d7042d45e634186fca2ef19bc324511980c244628bac5e50c0145ce068802f00d945c60658532a2df175c10a516d83d60f82888c2eb03d6444281ec1eb207945ae349869122d317bc32551678ce203328b2c10502c544de0f38061226d1d3e10280990e4a1d3a8add0f908790dbe278915a86d30dbc1b486c6a2c713b422d503d85f240f28b0c4ed08b1433e8678204a2bf0ff48aec4ed08a5456e37d914ca2b30c841cc515789c245428aac4e108a5454e193839aa2a30ff4229514f805210ea3a6c7990e99453617c8692a2970094128514983d616fa89fd13f07c1451e1fe845aa1ff0acc01790fea28b079c0b05143844e09428a0c3fd08a944fe17c86fca27b0fdc228513b81960f823cac10502b514363ca850ca2730124073912185a2028a882c6fb05f20fa2880c71b00d943fe14a910100d943e620184010d8d431e03690a52159426616c80d500720adc84c50c381ea14ca1bdc10502b90dce1b986bf06f542f615784a9014d42ce86184508e1b0744386509980fe42f24f9c07f13e51e9602d90988a97034c86345498a92152a384c05d0e111e8e0e390b28e930b843a4400985b600223d0c1c722411d060e387408f3f133487f479d80fe4412037c05700dd01b602b806c833702040cd425980b6096204dc07f01350a560418294833b02040ce419f8102067a228c05d08a1025e03f809689170214245425d80b6097212fc05b04bd054e02c815289130214244409980fe02623cdc50309610a5e04182968e1f1e8438747578f421d5a3ccc7a321f11c1e3d187068eff1dfc3cf47978efe1e5a3c3c77f0f0d1e0e3cc879c8eb31e643ac47538f361d4a385c7a50e151d563d287828e271e943aa400d8e260032388c71100191c3e387800c8e171c2c00647078e0e0032878c0d900ae43c284ac05b212942b60808059215944ce0e29132a0b7022c82d478181161e0282bc08b20ad)) (q (ReplayFast.packedGroup 6 0x3e8c7438f390972136c1728f9d010a1e8a407c2e300011e761418f9e8f07096c1ab8ffe8ee719d42e6448b818a02cc29984a90a721aac34b928700c61e0c7138e4f1c6e136c3ce848b1c9612ec6bc807f04321dcc15b827f1c3d122e0318e270c0e0b9426d80c5016614cc25485390d2e030c00d83fb091618c431992d91c611e760318e271c9e181c17284db09521a5c061801b0f3a392c1fd848b0c6218cc1568e308f3b018c71386ab1c6e036c72782e509521a5c061801b097635e403f8d69054a38c415990c10e521e723c1c4a90d561a5c25c84bf19fa203c7298cfd0186006c04284d31ad20a943c18fc502ca38ec6bf8e5b21fe38ca6b4c0c10166015400c82af034e08543b98e0f1ae638f46fe802f05ca152a3b9c06100aa036c16c909106161dcc392879d1ad6071c6b4480f818202cc031806100aa00647118de91c5235bc06d922909a600bc40782af13e6069c10a81cd038e3aa2407c0631c5a38a4061801b054a192471082b30c66203a67ec0c10166018c0308055076608543c18e0b1c4637a47148d6f01b2071c914808509a600bc4f9854b056637e41d48e208f07018402a87831bea38f470e8e551b02036c16c816b038e0214269802f21611e0e030805f00aa136c6b88cfd1c3237c471c8d7d02d6071c03f802f0f0535c630382e509b6030c0308055003602141fd848b0c6218cc1538deb1ae238bc706802f01a205ac0e3878380da1c6c3c152ed9d1e05ac7844fb388c23eca680c01d001e10f233ac0650cea34047dd52df8766069a680d2df25da3402759d2f91d6606d46d752f9836e06c46ce52ed80c2017c10c81849a034b7c68086750f9a01940308e9d1ca205a43e852df8cea1f341a8811910660d1c8d5c6b70d6215da68ac06500c239bc0b48e169a07125c3224d018cea33c602f80651abd19d628387cd0cea239a431c21d25bd19d622f846300be19d46ae4843818246aa41dc3bd073119d600e800f08ba19d421e47cf818603041f4467588c613dc284850709e6031406180c100c2017c00d883b1a26353497c86e90b7e47f43e7884325d2051c68e8081039a19ac33786750df60ab46ac8d3f072e112c431466b80c6017c69d80551ace4bec172866a9087018c02f8d3b00c2344c4218d590df633be14186ac90870ee41ac90830896210a3e7c06300be34ec0308d130dbe1bd436e86f925f61f3c6ac4ced99de340c67681b31a0133be6778cf1036a3452677c1b7036233ba3c4c2410c05002e3ec8d488007002c00187889f630c7c9484e698d9a1bc23ecc46308ca3ec23e7c35910851f3697e87cd0fb220ec73483870f9d20ee032805f1aca118c7f947cf818202cc10b806100be18a43e792ed1a26349c0a7883aa5db019403084631d3a05ac78f47cf8f92141c3e747d98c5a4bf406080b300c21f049768387042e1f6441f92ff829e39c297ec39125d91f3697683910f994bee032805f1ace181c6af4fff818201940308ea11fe20d643038fdd220a3ffa3e6d2ed018a0304059806500c6018402f82170c5a0a0c13f86230c5214e46b18ea11ed23fc47a58f251f3e05ac3ec82d90f4e1f3422487a2a5f3031406085c4a5ef0ee41be52f59cfa34d40b58ee6a5e7018c030805f1a7639fc0b58eeca5e3017c6b252ef8d9619643764e69818a030473452ed818a03047e38e698dce1b5c2e24def9cd205ac0b68dee9cd338440b48e68a5d705ac7854fc5818202cc10848a18a723f12420c3c720d920ee42081ff10751f6645087c103fe21d23dac7d90f694ba6031806107ae0cd41be47b786b21eda973c7cd08961f02972c6d124114b8e29f9072a50f03140599286a5c3048c83a52df85b21e92384c70904b54b7636086c504694b6e15692d987660a9a96bc21d25ab0b9412d52d38ace050a968c03f01ca01f23c8d0110ad51e1626584ab0912109c3c28790a59f13bc22a52cd87fe127a3c9c6df0dfd1e0e16e80d50e5d163e2c790868917122c33487830f254b2e2c0819ea593039c05152c7881a1b1a962c0b301620ffc027802a82e305c40ae52c38222058a960c77f0cd14afe275863d081a1282411d1b509891f960ca839e8f87063c1cd47b58f5e1f0c09387b48fb3208c3ec81230fc9208e090811f10454af60ca8584a57702540e052b98cea4ade36e86fca56b1b6c1c386e6a567107c958c5e70bf94abe20e85fca55b15342eb8595233a47f2955c1dd24454aa6359855b0c014a9e24b84c6a54b17942fe52a3812a12da8fdd1fb068d4a862cf8582a53f194494ec5ed0c694a6e1c5807b0311447e009911ea533012c0555169811a022c8b44fbf9f6e35442308fbea52f166c2e84e5f851a053c72f5295811a021c2625293824241d2948c6d30bda1ae2841c6dd21054a3e36483b90dfd4a3619383cd249d4a2e27f869aa5130fec84f52878d4a14e2942c5030b994a0e35e86e6a50314742f04de7811a021c01180111bcd49fe21185fca4fb193c3774d759c2237fc0d98d749bcf131c262851d0879213e4278e01072e379a93dc31f24ed49e618f8346a4ef047c1a3466b8cd61e0c39952758482434a6b6ce09036635b2939c47d08fe427a6cccd831b260d646cc4de7810e02246f38e00a4e3023404385230989369e04680890b62165a427c08b109e369c0d981b51c19369e4278087011635c40d88da6a4df) (q (ReplayFast.packedGroup 6 0x5340b680d9018201940318061003208140db82d11b763acc6c681a7074a0ea46eb91871b7d0b46059800f014a12fc25d80b3001e028c0d8816d01b200c4060806500c6018402a801905920b441d981a71da63adc7608ecf1d76398c1fc90a701fa1eb438c46758b9619d23d4c1b70f511eb604182210e151ea606980988f47030400c878f874a069a3a7c1b70e9d1dfe1ac87408e7f05ac867806c8e1b0adc04d448b843a0962224c28d20190b2e32c860883ab19641e3908a829b0534030805f0596075439f84490efe33c2224c489089201946b9859b00c23fc47cd8e9d099e0b6413f8f490bb235f478f85cb0f5a1e8a224c06108c615cc75041d5859605342cd80610f521edc0ea84491c1a37ca224c14d0ae61ea40a682cb0f6e07542cd80651c1a39420eac45d01860304032806300c24a1c2248e511f363a747b28ff501b60b640ea84dd0f1e3c7c0b5874100020d5c7ea83e107660e8c1d28deb1f023b5c6ef808303661c32224c45d250e0314059853308c2122c3c787cf0892018c03085731cfd112606d84610952018402a85731ce23a640e5827f097e39f46c7803308911f3e2308efd04fe33f23dbc065029a01843b98fba8f530534032806100be357c3bfc5731a250b2e16582831c851cfe0328d6b0e37340472842cb829a0b2c141848885970bf42cd845d018a030c06080b300ca018c030871b05061aac29c85db03de40a410782c307660b2c1678165233a1dfc7458f531e7a3dcc6e78ec70066087416f80d1218e1cfc1ab92328eff01843b9c5731d1d1c6e141806500c2017c6a485731a1d1226032877f1f76119e2318fc2829b1edc466848908ce118c0a6871b05063f0a38dc0c30166018402f871b0506062c355831b0032003c1da813c8e3b0a0c7da414d8912119c23187b7119a05343fe8fc2829b1edc466848908ce118406180c100c6018438d85db029a3c5c74c8f5f1a4a03640b581c70e820b6400083571f9e1f3c1f086fb074a0e8c7f48ed11efa136c303808104421e920a6c7b7119a1224233871b00c6018400c800f029a39c47478e871cfe0d4413f82d91cfa1c746f58d8f056e1fe409e471d80c2018c73f821d01b2030402a8019001e0ecc0a3813d1cca059404081c5214e1c5c8558d690f3105363db88cd09121c6c3b9845d01820074007814d1f1a3bf41a8827f01b205ac0e38f39214e1c5c38e87670ea608143d483b3028e3b0c21d81b3097e37223d4c0631ea237ac1db8dc9072a06cc76183a91ee20b7c90d414d8f6e2334244871b0ee6018c06d814d1eae3bb4979827f038e3cbc019806d0e3a1d4c102820907d63d743d483b3074a37ac75e81b31b791ea606180c100c6051c1f08ebd06ae431a38dc5d70f1e3f1a0a6c48908ce37d425484b90f5212fc157871b029a02146f047a98912119c6fa88cd0a461edc6f587a9110a20b46e982b71e7d2216007801b06a60942416c4670f6e0d44225882d060a22143118e20905b20b470cc24106911ea622e801d001e1ea421d871b85b212a425c814d1ba636cc6f0827f09a61e8c6dc414d85b2036c0308055005e026c393871b0ebe01b4976816b04fe3b9c10e8449029a0962233c7b7119a119c03287fd1f75119e244806100ca3a7446687b71c32175c78f816b01b23eec3b984671fc600d4036806100ca3a742eb8f1f038e05ac06c80631eca031406180c10166015400e87170e3a1d4c102820905063e6c16c874107d60d5c7ea83e9220a16c48d68ff51dae46ec0d98feb1bbe12ec24f446789e6103c2334e2191ce0c144464e1f8516403270ec02f218d38660328fbd1c1b1e3c2ed4dfd9f8e0a0c7d04489919a1edc244877f0ffb17843c7c17d0032003c1a8813c8eff017c6a6448980be353446692f10ffa1222334c2b721211226059845d018a14d434b85d701820194031806100be015400e8d5f1a2634ec69381c71be233fc03f80d31bea35741fb86ab0d4a350c97d8d6705b2136c39687350cd61e3c3bf86e90cd218c42e384a10afe358425784889beb117400e800f087537c6059800f01491ff646687b725e2175c06180c100ca018c030805f00aa006400784a90ffa09fc6af8d131a76349c69a8d5d038e00f41418d4305b2037c1a8844919fe12ec6f58d61027a0abc1d9808509a60e1484983e107d63562224c2d9043a0adc2244deb8166003c051444993e6026c22487270ebe096a3fec7b704fe12fc02f8019001e0a0c1a88deb076604f46f887f91bfa0adc69a47f98ff20e1493c87fc9bd71edc46692f109720d4425f85231bd61edc141827f08ba37d41a88019001e0e4409e4df5a04e37d43174dfd80be33fa6fac3510186030400c800f003604f41db838505a60f84156867d0dfd37c602f8d429bd703040a380c51bd615942cc85c69bd7006400781449bd31b7c9744d819e26118c78a4d7d818202cc0be82109af31ac41a34d7380ca018c7b247b780ca1edc7284d71897e0292466c7730f9a23423dbcd6b08c21dcc22e87b71a02031405980630a724a1c2458e451c4a181c30f88cc9a03118c72b47b788ba35ac23084631cb2395c06280c100ca018c030805f0bae39347158df31c3606140b592e71a0247f42b485c70d7a1b0436286190df6391c1be87b69ad7017c68447738b921dca6b4c44904b5152e040854a99fb018c0308f511f2e) (ReplayFast.packedGroup 6 0x112c12d425f8a82157210cc0370e9d05462c881a882030e8c827409b85261dbc9254055800208642318055029a006c2b98ffd0f3a018c7b4816901b6433416c8717215609fc7a5917f043a1e0a02ac14d043205a4000805f0232018404d81850f4e11840318055088e05447af871d1e2e349406c81c70201054600084470896053410c816900be0464030809b030a1e9c00d806300aa1d442088db31dda03441418efd219a0b6438b90ab0f32054412f441180be0464030818502d20b4442191fd08221eec1d887b48823030400c8395034d0b4602f811900c206143d78255836e06c46d0409b84aa11740008219029a05a407e81190bae026c12a85d70432000423085731fcd026e04d87510ae600040a680310036018c7b68de51ff637f403f83fb219a1c5c383827f1e99095600085730002095410c814d02d2118c08c806100be1f343e8818503de174a12ac8d10ae61f3210cc001088e104402f814d0232018410c81850f4e349c0318d3b0036000422e825506ae0d646ac848900be053408c8061030a349c6b182d10bc21f22244c1c700c6017c69d80c5018202cc02a82831a860b6406f80af0ea615cc97884890a724a1c2e286970dd219aa244c0c3018202cc02f85c9040a06c41f491ad1a3909563d381c700be03f402a8757208a037c24442198822006c000814d00be09546b1845f099a35743ab82190e7a1e3c0e987791ab11e3e07e805f00aa411403f808519fe358425e8df08ef3017c0e687a31a39086602f800104aa358c10c84cd00c634ec06180c101660d5c1ac8d5907d21ba42ec9105235a3474040878f039a1de46a1478f8506006a3bcc05f1ace038c34c866a8eaf018c02f8d3b05b2122239ec05f01c612261418d4284ab000406080b3042a017c12a44398d7a1b141be441180be05340b281671a4e0304059820e84ab175c2b98d648037053402f801b04aa05a46a6425580c23a3a0cfc08f098d006e02f8d4d0036036c068800108c611840cf8f8b1f0e1d446e2419f80360344000846108ba0314059819f0d5614d46e984bf1f69067e00d80d10002118c059800f1ba20b3c051401b829a00c403684890036067c0308e8f00be00040a6811900c206247e285d70ae63f1a0cfc7170e7a1c640a680310002046422e806300c2017c02a81830f4e09547848e8f1eae026c3d081c701fa3f0426983fb033d095602f814d023201840c187a70e2e1cf438c800108c600c403180551e0e3a347aa87a1038e03f42228447033f1c2c12a8798803700042308fb4800301947dd806505063e6c22e819f00020534678806501b61d5c0b4801b1ae60b6486687170e3e42ac3bc827f1e92087412d8605018202cc00780a3055e0c2c34b820f072218ba04dc01d001e12e42e091fd0871006e3ab816901b600c422e80651ae6433438b87190e7a1c9413f8ddf003a003c00d84a90875006e032801b0132026c0da870d055e0acc2088eb724163cc23abc06500c23a723a8c0b3001e35c2393c2b7043a0b643a887270eae1d7c921825906820d5c1c94751856e025a208c06500c239ec7a180fd2341067e6788065029a00040cf84108e870c141fa4739883e3f8a0cfc28300ca030c060806300c201546d880db1d3a3d940b480fd219a0b6438b873d0e8646847ea82190bae1e8c7f98ed703a20204856879906ae169c1f08395033d10467f184651fe1000603280011e0a10441418ef88ceb074c4074411829a019403080011cde03f40318eeb1e0a04646788d150182006486682d90e2e1d9c39e91a11e1a104433a8daf1d6649040d38ef5072a487a33ac14d19e2000403280611cde03f408c8d1500c63bac86687170e7a468438f877905b2036c059800f01460abc1f88308882301940308e6f01fa046468a80631dd6433438b87190e721c9406d803108ba04b42ac86751e3a1d44789841b082202646d7827f1dc61c1c04287ab09763c6a3a8c065003a003c21c84a9097e02646d7467580ca117400e800f09e6119421e8d8085a3172433a4101a19a0b64847400185a2178416887ad000233c40a6816d01b200c406180c100ca018c030805500da1c5c39e87430ea23d8c74d8ed50f4206c408090ef06ae0e541f08fd28ea333c40a6816d0cea1f241c888d0800333c40a6816d01b20194031878f0ea2071c3d48dbb0506371c3a083570f6e0b640008dd68f6f030c06083a507c11eb61688cf1029a05b408c806500c2017c7dc81830cea1f223d4c14d036e1e3c3a881c719e205b406c80310182019403180190e7e19d47b181a707520e947bf8fd305be000239fc1c701b21cfa3a8c14d00ca018474d8d8d0cea1d423c7c0c10166006400792df01451d460db87ea85a30304032806100320b440e381c50392398c3c78e9285a3117406280b305a214cc254853919e205343a886ab0d2e05b406c803101860304032806100aa01b438b87190e3e1cf43a187250ef21ea46c68dc70f4200241ab8dd707c20e941ca91331b391d4606280b308ba0b4429c853319e205340b680d90062003c25f84bb00da1c5c38f877922421aac34b80d90062019403180550d4a1d443d68f611ece0b748dd47ad81b202cc00782d906160abc051475180ca3e64042806500c601847a78e851f2a3cdc07e92170e0d0b46678814d02da036401882d122021d42168c5c919e2)))) (q (q (ReplayFast.packedGroup 6 0x27744ef909b0cbe186c4eb4aa99c262aa288ec08f03812e2e0c783ae9557148c2ee461da20a18749598a98955328bc532c62916851cee18c873a945f11ec84d8a65145d24ae0fe81f71255299630e92b30c362c12517ca2f0cbe2cf431392b315fd28be3148b4a939f09a488749b98dae1bf2394c3b30e5226e485889cf13ce288e55591871715279e858847b2136193c37e86d7171e461c55649cf8e5226e423d8b1b144e2c7a4dcc3b30e524ae451789cf1372288c4e18a49084609048ba49b9a16243bc4f389b8939f273c87789d8945f1ca485883b3145e2994093847b22de49e48808a7694cb0ecc3948a2f216211ec09390ef2136193c37e86d724f22e1a517c47b14ca11ec8778b11144f1b5c7e286fc8e530ecc3948a2713a226ec5108a2e944f0ecc3948a271556320404a847b096a107462786271961289e39483b3144d2a7602480aa944f11ec54e8a2708f6433c5108aad0c362aa254ecb21163e426c32f861b1631289e5578a218482499a394c3b3153a44743948a23138609042118a4f0f3b18042f2861b14911ca61d98a9d0e5211ec3ce847b144a289c867861b14411ca639492b093cf279c8c3c24123fd44764d8847b13b2273c3cec423238212d415a879c953b0ecc54e911d024e11ec54f910122df18a4649513388164b1a54fca9f2243108c415511d88f62992882cacd219e2b12589cc97219e324254ecb1307662a74551c1271c312a76877847b15462a84867861b153943be21192b0962711ec2f3927f16262c4430d90ee961b1b843d642bd812a0af2532ca65161a440621190ff812a12d241fc001107d43c60c791d4a1df2c2c867c65f2135433620685f89c57137c71550c789be1282860c2370c0542c61eb90ad8dbe1c0268acd150ac142962119052a11f168c2e7505b9fba3f5422f8fcea03747045a14fff8a861ae27e2c64f21353ef617c86ac9f47023c8e24f9d8972137c2b3854f0a9a129a7ccc4df0a713e5636c86189f17137c2ec4f7f83fa3a127b9c6cd0b521bc27b3c4a709be13227b1c1f90ba93d8606483e89eab02342b3856907fe44727a9c10702793d3e8ce85da915f00044574f43800222aa43ac00110e93cf60ca91ca9e5f078c1f34f1d86424b9278dccc72012336278ac119068d3c4e29080cc818b00740624f0d83de0fc2783c5230bb13bd636783c70ddd3b9e20792b0818b03142534ed5881a129a760c3d71d813b462918e389d9f44343564ec18dbe1c1275dc12721d13a6e27582f31d353ade36e86189d370ab401484a69d27078408681a89d1b03d429c4e858b3a173a73dc5e500a9396e2d485829cab07f40e04e538a82393e2f28e4b863e44d2657ce4b195d30be61786591851392e32c8ca698d7194c32f8c6a99a3194c32f8cd09c8b194c32f8ca89c7b049c09189089c77194c32f8b3a9c730c543564e378a824a82719d03b0d8d38c636b91809c5f049c09188f69c5b07f42e74d1d83061e044af88f71a3a258a715c4eb0d5938a63d1818a9c4f19446564e2588961822711c6d10d71388620f90528ea31d446384e13824e41d2706c62b087937f628e84c89beb148421884c89be3049c2af4def824e49e26f5ca51024e32d26f0c6592115375e0ec80cc9ba306143c089a09b8b049c1a44dbb889625926cec41f245936061b986e29afb07f428385d49ae707f40dd4d1d824e3472479c1ff11e50bbe11582ef055935c605b80b5055a00940d34d6b8dae1c026b4c1fd186935862258f1e9a4b076410a4d1d9c36395c2e58e589a2b1adc1a34d0f85e61a42680c53f252133f60fe85d499e301448cf48d183d2058a3b4c1cf0ed10866069821885971b2c165478587f21e12466c41d25490c36071830c910b138c92447a98d861ea2386c0390e1907460e892ca908700cc921482d85d648fa2c5c5430b15002606f800882a307940a8417183b605c2407c0db24891ff60ef916e822b079408a410185e204023fcc1e5234d1fae31f905a8f9f0bbc80d47cd809209423e4c61f0c5611523ddc4a3094215341ff856c8007181c00147b78102020c8e547b589e21ebe17980cc8f5b0cd41ba47ab8d9a1bb23d4c3af0766416a3d3c6c506f11e8e0b0916503191e8607580a88e1313ac17986410d1d000e00187088f3b108c916478f88464a8a3c1ce131d95095612a90a51d691e066f78d4c8ef31b443668ce48eaf1d44637865118e91d4632c865318d1163e65584231921045608a858e8e9f087417182588e7b03948d74731808204140b9813e8e5326e421189ba8e4f15342ca471d83ca051a383c6c721f21a362f9802a8c2b1854967468b81e21cc2335c22b0f01174e1f3918b07c112262fa84950c8910460189220845b0234030837106d608b4363840d00550b4634580cb0d190a4e02580a2829b011423a807c80ab0c7c35c401b8c0e4b52000c0c50166018c030845d029a000400d8055082200c423084631cfe3a6475087510506363c74380d1052614cc94384a91d4a181c13f8e7d0e1a1ca496b429380c2018c02a8001029a006c2088e7f00be118c75084611d320a0c74387511b1e0344018811905263a8c2eb81851ce209fc0db816d21e239f41688e950e4e0e1c3db42938b36176c06080b3041e018403184111cfe09fc73e821d05063a1c16c8165219a0a4c38b441180c2017c6894293a156) (q (ReplayFast.packedGroup 6 0x92c127802aa6ef194c9bad2670d3a0ac49ac53738c9e1c1204dc2d701354dc620785e30c014dbe2d48584a65b35ac9ab85bea1f7023487d4cd199a24cb466e536d863e441a9b5c59b0de14da628185d4a6cf0ee49155365881e18026bccd790de14d8e2c286b706894d86120935f868a1ad42ff535d860a48ac1dc935ba5ce41829acc5e70c6d4d5e83084f11ad54d562dc848f0b2d4d4e27485bea6a313ac89984a69e271444789534f84820d129a6c41d25614d2e0919278a693102422d534789fe12c29a2c1230ac54c3e9878598a687032429953418c9e166c4dc533f8222057a99dc30526754cf636e86fe8a6f032429b533ba66e0fbc32783b920c14ce623d9088a66f0c1434f53358b360ee46b550598a86167482c533389024a7a998c40f0ab94cbe2cd8d6aa65b194466a532b81721712994c4e909414c9e20d9052a64b13cc991c59b0b994c8632786fca63f166c380531d895a1a7a98dc6bf0dfd4c66091897aa4bf150492f5251997232c49288caaa4c3021c04680b1017e49823e0c0010f814c5e0ae8372a62b140c2838af6a62713a427589b8a62317b43288636a61f13a42e2530d8902396a985cf0f1fba172c7ef433d86760cf40154f679ece131a984c4c7260f03ac29c530585d20a9a850c0cb0b7d081609690a104094c0e1ff84a0a603168c2e647ab8b461eaa976c53d0d6e4bb24e7c6e1139d4bf62d487aaa5f7194c34d52f98cb21a6a979c2b10d394bc62d486eca5db3c542b64e5b8a86396a85fc653217d4ba632986350d5e1bba973c64f0d394b7e18292caa5b30c1434e52d58a061a8a383c6dd0e0d4b2e0fe83f4a0fb168c83e4a23856e0d223cec44b059512961ff84a489471b2c32c879c803b128c511801ca58f167c3784f1b8a86393a00ec01d094618a423d8f1aa54307e40dd44a38c52007425183b31686103c3c48ac68947236425140c586220a2200ec629003a288c06250358d7e4602062c01d018a40d45958b11166a44162ce9112a06b007406290352162128c25283b307fe102c2b68119144249e453d5035803a03148828b2b16222cd45a5859f222503160628b35003a2cac589c47b2011031600e9105076611ec1ca909b0c9e03143818e2b07720bf45898a21206a2afc94ec1fd07e54a1e5cd8c1f078e333291fc6e1245317cc3635105876611ec510861f22092b2602380e9014509ae36086bd04d61862511c3b3144617747c58ac8a3d315342b391fd20370ffc586c04f0875007625183b30a9a165480d801d16262c342a685951e0e063c9148abf0482153491f401d89460ecc2a68595203600745894f5583fe241a00ec4a30a9a0ecc23d801d181247a4545401d894615342ca801d076611ec7aa8abf191647a604a91e90969406e0c7847b14ce4a1c78389dd15e62cd480d81fd037606f408c82b50ada103c916528793ba2bcc0c7801d16222cd4925c095238949261c28ab4a47f48b491f8348a48b09942f98234a48747a42fe4e8b8896053c74552419dce159a7aac54d0b2a063c914401d9f161284014801d002e3d5291fc40f023215b2914ce531ae5485e08c91fc9ca704642b44d1d8a9a014430ec04d0ad9128e31484a30c3a32c24f3c3c707dd1876314861d1a3a128c1d989e69a3b128c65c847b2136197c30f8caa8e530cd41d7461d963e128e31487290c3a4ae485884a3168633845d78e53198d128e39492290c3a128c36b92170df9128e8d787290c3a128c68e847b1f8a031625383ff018a023438183d907b6033429386ad01d2132268ed0b10172032428a84eb1c561c0c17e83b905060a1410a87a3031605041f78d1c89471ca430e84a31c6246bc2528027002e38ac85880c902c638c405c8a21062a0a0c14281450312085c0c48781123d1876314861ca43f108c20f8c408c3b1874394847b19d2487c66352338846157230ec6290e521874914c5d91447137c5114e37883e1572589ca2113892c365108a8a9593129c8da801725912aee028843c9573197c36586ec956b09a4586461d87661874394847b14a62ad455c8e3714892ae65108ab6956b2cac71b89d49447148c251461d8c3a1ca41d98ab9024e2b2423d8a231576148c55a4abb9592176455ace19156a38dc55d4a23824e38645114ac99c322b2255cc47b164e487c5a24a2f8846158230ecb13076628bc39492291e0e049c23d909b0cbe386423d861d0c362ae471b8ab2a4530ecc51792672566090454d862715992c4e23d86290c3e43bc5895221824224d290fc5411cb52a7e29485de9447049c54f49c3824e108c68a479d8b461bb2394c79d13861ca485883b3243e288a8d3c1a307b6165458dc6bd0e01270e394879d234e193c95c847b16364a7458c47298f3a42c41d98729243e27644e1918713d9487e8d392178c9e482e23d909a944f07bc8e647298f3a1ca41d98a2708f6482c8588629024e49e45d7520b9f8a469e38186fd0d7a0e942ca4a2794ca11ec51392b908f63c1c57991a714cd46be95991ad8c562c128d3cb35167a406c0fe920705620fd28d0c5ed0cbe38923cec6290f39467e27985d48f3b0ecc3ce8b1f19622884556518b8d9e0f1c871516f8dc20de2554c0c7041d270630f8a4c8f3b2aa41d989c113b2270c52782410f3a107c3138a1893832aa41d9847b22de28844e289c72136197c30d89c0a2df) (ReplayFast.packedGroup 6 0x37e66fc81b31c15365e6d481b11b2d3ab60da8eac840f081c3bbc7530eed52866a6816b1d1d527e6a1816b1d0d5276012813ca937008c21d549988e21782a4bc1090279525692682a4a927078c1d69198a92313a4966548f83d215a42a8815ca91b15fc0d44403880610eaa45d24d20ad39860e48e6088d311a48ab5489816a032429a548789be4c0aa42d2b11355520e04a891ea903069ca3fc01328fd37b60f281a69a1b07a40b04d059bda3434682547f804e10eaa0cc029004e0cfc87c4a0781060b5c158909289cf18b496842cd948224040ff8a06858b0b341628234821b0434a0c440589ce101422d547da8fa309c4b581f9141951f6a3e8a4703ee268aa3ec1ff03fa2422a3dc3ff265151e62a2870ea8ef125c2cc54758b6216527c5c5af1f16164aa39c05104a151c636085950b321034994546f85161922a36c4e9093d51ae255869aa8d340442b354678a721244263546585164562a2bce2b0ce21912a29c6710c8d514611f90d2a63f038c2679092a5d707640d3801923711c461fc803d0e211cae02b872aa16f03c402f81eb216d067607f81c5033908ce15482a504661912687c6411a1d49ce07584df0976029400b849e9bdb05b40b58deca34b140c2e850b38cde191a822cf5706b23eaa80ac3b9263d3a6e874886a9c3b0ef41f748658bde21926a7c0d11c39352693c884a8f87165419387c29a6f03f42a38578975b3a449758d4e908f136c10e8846974b11ec3224b978482481a5c2c19521d92dee36186bb06f12da669b86071a911d8e10e87630e9d0c3616e830c96af190474d470d81aa1c320b8c10502e129de36d90149447021493949ed80b241124a0c2ed2349211e30390b30035211651183f48d43515c3508b69128251445c285250a2629dc42388450bb616c42db8b97019a0f645ab81ab13da07dc0ca8eb48d432da45d786d728a22e1428e8b7b0a462eb4292851309e629dc42388450dfe35ac32785b7019a1a245d284590d42112c78f83eb1fa95146a2886a528a5518e020807ca8a351442798bad28b7193c34d5453a8a651465d7862d128205944dc85b702c251442548a7728b618145bd853508b2112c07894619e3e357c0b58e9ca8b7188c5d254518b6a13944dc8bae92835144a2d8940a8bf1b7434486fea8bb150c95e545b87222ebaa2cc44b1f7551468188baea1af16dc2ee4a77908e2114a288a770dfa1c040ee82f928ae03d486b54578bb229de5d78b690b622e5c2a1859b28a62eb44f6935d14ee16141d9819516ad515607a85d8a8a718a45d754518dae2ebaa27c30507e549de1909276a3b719e48ed544d8a82512e090855ea8930bb491d54478b621772a22ce431a9a05a474754438b3e41b2a20c6470f9e1862a1fcf8d1e7e374c84c8f56a87b021c04684c6a8770224046859884df0ddc137837ca87305541bc40a781ca029aa1bc3c115bd34360b681671a1950d636186bb06ed50ce13182348e8b1d1438c54318b36176aa17c3c1126d50b60f583e6a85715342a890868287013c0a15407a80e30daa14d3e50d59509e1969218a84b0a348fb54238ce6507435654218ce6191aa0ac2b107dd3dc633686469e67168c6124dc3811a50526dccdb91ee2372415a8f389b7336e415882b71b8536e66dc82b31e650ba617482a8a83f17142cb541d85d20bb4323541b85d20a929a1c0b5268550660f0815c9b973e146e582b71e75505e11282aaa82b0ffc015541387fe38ac24f541181960a926f9d4111c3634240b58df2a8235044689816d1ce150460b381691a4d4fae9f58a66a81f102c24f519786f2465c1ba540d8b52168c65f539f816a4e7aa05c2f90d2950262768454a3df1b3c8f7540797e20eec5da540587820fc2a01cfab28033f1c3758fc8a7ff4ca42cc53fd8a8614fc64e53fb87822f4a9e6d3cd1c8d4f7e37093e30d8d4f0e9e193dea7f30f045a653f78b462f92468c8d103054fd6190924ea7e7304c1e08bd8a7e30de49f7c1110d8d4fb605b80b507cd4fae571828d16854fa6325867305494f9e198833300554f8e19b93e2a7cb02dc05c8694a7c70ce401553e189c614ca9efcbc1079a2db29edc37927b60dd264cc5a319314f761e086f0a7b70bc40f383e6a7b32fb432f8be8a7af1b141ba53cda79a3a529eacfab27a73e341f58f08a7a30f041cc53cf8776256264cc5a919314f360b48d58a797168c2d48992a79316744cd53c78dc61b1a9e2cbb9079a2d829e1c3c707822d6a084c10902161b1a9e0c0b90192085a9dfc1dd07cd4ef6190831f16a54eee1e08de0a76f13f49db53b9961e13f458153b788363f929dac55309414ece32986ec891b13148da848d20814ec61208a78a75f1af42b353ad86360a229d5c2e905114ea605b80b507d14e9e562824116794e961fe8456a1f713ac87d52f78d9a4bda9cdc4232735441e2f391069c4b194471253a3959609045a35051a0a23d1a9d0c5e700a94e7e05c85c6a73b0f1c915539b883e31129cac42327294e661ec867b0dfd4e5e9038c2aa72b107c61d53938ca24dd29c8c5250a2603329c7c5ed0c6d4e3618f9388a717046493c53899e2a15a2346c5f10d194e1e91f802aa5ef150c2d485790de2052497b53858b361c0a9c1c42d0ad94e0608c937aa6ff09049be53218b364c829bec349068a046435a93650ad94dee207856ea6f3))) (q (ReplayFast.packedGroup 6 0x3bec3609476aaf7107c2b1557987224a0aa1fc3c121c93cee898864a9e574f54a1f4e779e563cec1ac8e76aaef05ac67f5575823e048c5005573aa6a17e482e8015027955c62a68497296615b2ab7c0f3041d55b636e85b50d0e1bf2740c1a7035a07942c94e73811e26ec73982b71d0155ae2048452aad30054012813eaacf0bd48b64aa9816e2aa2ab2c04f22b528b651695650242049c49655659312047c58c556381ce02a2ab0c04b22b5557e36e8700a27f44fc380555da042556423c555b87760f34601555989be127a697c0851a5d555e0ee8215016e0f82aaac0b101760852a13c28d262149be1c581390ad21b142a7855124dd4e1e1969427270d554e08381d90351029602380a482df047c0b755518812115aaa7d47d04263c22aa6d40d19bd552e01482a505560bcc2445549892e45daaa3c5f71df55516281869aaa8719bc37f51678ce6459aaa0c4350ad954fe1968381026a0d52a9ec28b073154ee0fb83f0808701340218188aa730b4c1d98b57098954de27985deaa6b009c00b813c93b754d4090812313b554d6518811f163954cea998a29023e2c52a99c1210246274aa98cacb157e140c5505239811a13a491c4ccb997a168c665552f804e127a9a9c1e526a554b635e86c506ed54ae5f584651abd54a62f7862e8807100c32254d1aa1e534406654a1a9423c22a93c6510d350a7614e864a9dff00ac2fb82a31df7125c3254ef183ee0c1477d8eff0c663bc2a92c4c72a4703ac0515521a81a1bb2a8fc6c30d760dd291ec2f92479361e08381a8928b25146c383c7079a251aa8ec0fd06b21d8aa8dc2d10d2613ac3255519892246c23ccc6550f310c2e157830a9ceb0b5c73a475988e21c7e25c853481bb118c06e425d8eb21c7a037c25d006601ba89ec4cd08be44f2923c1cb248d545e1ac8258aa2b16542535513876619ac1d754b98dee18fc36354878dfa1aec322426b866e09ac91f5407802e01f2354c6a90a714fbe25c9342a79f101c2b6522189de116a90ec1e702c5428e0799118821f043c9f7406fa14601ba8aac1c905b61e62893c46d22a942f687c921c81bb03740374e7585620c2a71ac4e92971365e0ab83769b1712e4a434207a24e0fac0e482068a1f038c26886990a1e42f4185460f8c26183a6bac1470ad12fae5f58d5d08c63f925f5c45f08c2358a5dfcd971ae92eae5df8beb07762eaa5aacbbf078e0f045aa4d87928a4f3c4b54945a44225125ded3c3280d29765b283cd177926ee4dd82b50562362a4ddcd87056639d24d8cc131416049c57949159c7a2642485c90b122a26ec09189b0922b047c0908a5c921724544788127121538466bb8e351b2e384271ac3eb1b2e38d2a88c0fd13d938260418e08aa1f16d48c0550d808e0512a85c04f028954260f18116aa0f0ffc21e5505a81e127ca7c86c6a85f082c2ed4a2d920228b409189d6a44350bc49c4e3d9c7a48844ef4f958bde3e52a81c3c1078e2d4aa80c113034d518e0789462a7f30f1c9fc54ff97222f6c1dd8c14a4df4de41aa51a3802a00a421e4dc1824e34526cac5ed24dd22262a18eaa90a706348d18184900b214c402487f812a0a348eb487783ee06ea429c7e1111221fc43b885310cf0a3404680870116022404a8dc11b2a12040ca88669c0f095470348d58fa623546fd88c3017602c400f80111122085c0ff813f1c3604843fb541f8b3a1732944c6c10c953c0605f80bb011a0224a0f4eb3851a4d62704c2e113d937de11b82d29b4b45ac3244da39e0205ac7444d6d9ada37da6bdcda31d4e06d470443ed83ee0fb2697c4d3251133de0da8da499eb3acc6bd4cf399ea34bc67982b119ed34be15982b51a5d53f605e80bb07c153ee18a82d29a7b022c04483d70e5134b6046808b0c9533d667a8d2d056e34f28c1c88723061312a7cc029004e0cfa914c6dd245153de013855329eb16646f68592a9e70c9408d8346a9e3189482154ef85f2191aa76c9a10a06260aa73d4e7163d48c60769230a9d7166c8f554e989221912a73c4231621088e10e82230689097610e825ca9cb1ad41a254e3897603ac26f8534a9c30b6412d54df880a1302a6ec4bf236d536e1368288a9b3049c50e54d783d6176aa6ac185050e061aa69ca45024e3292a68c52f2795533e1208932a99b28cc09189dca997269c0918b3c8a5714ac9e5c20d0bc14f269e593c913455326370837ca98f1b3c1e686eea98b17bc323546b8ca251ac94f54c38bde530633e8646a97f0eec1f754bd851a4012a5dc3df02b952e6205858d094d52de084802aa7e30dd41bc81e727e20572a5ac3d7156952ce2cc871d0b25453e00a914ea963036c85354af808e02aaa24c4f12891529e27884e92361344602b8d10a2230c8c1a34d1180b2017468842059372444483040a781fa071c102403f807e029a7b8c04f0acd3ab62f78f709b2f529c7568d96882f1d74392870d0bd2105c2fe52018976011c90054ad820e042c2ca54ab8a461302a54c66d2361529e0db8d969b2706dc0d88d92a7af1af49eb4bbf985a2efc1e68b668007136c00154a581a201baa51c2d10d1e13c43804eb185e60ab2702c4e108b115ee1ae86b70af537e62ec80f50bb536b66fc81b5036236b26fccd9b036e3ac26bdce051af535be6fc8d6e9c0f35fc70381b31c35382e70181b31c29381670b81b31c09) (q (ReplayFast.packedGroup 6 0xecc4fd8a45076a2774a1f8a530f321cdc096832126da27bca9e8a4f1382193c84d847b0baa13cc28384c1085e28724e0d1cd0f251e661da89dd076627ec1908a0b0bc6179c527953d0cfa191c70f89ee8e6f04b45228a250e6e4da4528473793822334aed412d948a57648dd861f076a27741d989fb14a2434c12290e9141607fc08c9203143a141c10081f50ab20ecc4fd83b513ba1fc43fa8a0b0d461a6c18083eb0c9e436c8ac80ff051604b4a6287370f32293aaefc64f1a0546ee8dd861f14a146ee5228a250a060ed44ee83b313f6282c10081ff03ea156419087f1068e434c11b803b0d46551417e830107d6436c8ac80ff051604b41698737011e46ec25955dd853617dc11a55d9949a57741da95d913b957761d989fb076a277490b86d1064228f42a19208abb718ac50e55d98766575e87489faabab0e1c4f455d3832a56da85dd27916b537de0478df68f171c3485d878aaba34fe45e755cf8cfa46c2a4dc0112935570e4ff811f12b554f633e87932a7a531206bc0d72b853e8e7d182d2ab9b27d408f8948a1bf065486f55cb83ba44faaddc08705a53ef61f382eb1f790f9627083e49c0338043fb4e3d8766432cadd49159c7a245451a811f1641572608c90e8ab8f007c09e55c5804e005c0a24777801e006402f8776ab2f176c0bc81db2b8154ce0ca9596941b1a048d849e193e227823bbc14503110c26124824d0055082606f83090eee08224f8c9f1141a0f344f14985839e073474a4929aa6626140938928ab8712b426589f2ab8337e410785daa99b5704a668121023e2c7aae0c98f120e049c49955bf822e1a32adec3b906ed3d567aa8a44ab77479416955b78776454a4f8c3c1077627c2adac41b09fa158c2ea81b7096d3e167d48f850d323ebaad3d50120be069aa95c1f72809545e24b84c4a9ef107c6e054dd99a6336455c8cdea94b078c89f541f855a0b4aa06c27705de0b4a9e7d47f29e93cae7648dd303663caa9a9cd7105a548fe10e9213882e211a4cfc99f12ce07f44824d6999b635a4528521191f227fc0ff8a14812f06cc04b51d1a57e164a8d3c1b1280945ee1e090daa2af37d42b4513d822606b287ec5430b5215da837c6cd0daa2ed27e0d40d199937d609881370055343e07a95a6908f0b8ca8b475989be1d623d7c49329ed1e7e0ef917a8d5303dc3544797805e52923bcc4eb1a1d06760d8819c83c31ba43bc41af83c206ba3c6c0eb29b9035606a92128ecb16ec8d3450f866e48fa25ec09d1be911461fe93ce86d7410c8ab84c4861b191432584ef0f5d0c2e2c8935282ff013483740dd827a050402788d8807f009c0af836b06e21022003c17f28c5001610e801b21561c5c3b2878d0c0e136c89e8fb5007e374c003845d08a2001406e84751a9900fe10e801b21561c5c01c80dd1a9a105c1428f8c800f087400d87650f1a181c89e8fb50ebe1dd4172823704a6001c7e084bd23a23e3414480e30d320c2c01f4007843a006c3b2878d0c0e44f47da804b000e1d7c3ba87970eba0b9426d805d07f643f43cf8d4d1f1a039496880e3061a143c90887a503ea3c22003c21d00361d943c6860700fe0214003880b1ba63f04423861f08ba538c7e1913d1f6a4b5e02583ff097a10ea908d04702ee390c747803b01fa1c2a8e8c60725ae42ac38b879f000a03748e8479f8c0e4b5c3b2878d0f3e47461428d4c8e3f137c38f466981aa19a27dcc5912081025e06a9211012d1e9e35e87a697d72faca958fe28017002c7dc4b438b9a4ce42c14b4188f61302598c3010cba1a724ecc9d916852bbe1dd95b2944f048470d49d98c5227648e88a2716622bbc6be8b40a643141ca0f51818a0e1a6c99085cc968b16e48c04b39a05a138c05a85c4964f0f34872412b825602ba580c1ff0b9d29960908e4c944f56d45808a270b3629945a285b1164e150cadb9073167156e61c89030ab6f188c5a14a659686188c513859b14ca2d049778b38ab6b18b45a155b3864e4192ad8c15d14ee058aad7d2c314ee057408281110ad14b0e96191650ad156b621585669d270dd41bb8e932a2556ae1e08f72a3a318b45804a279686188c8e88a27167229945a092f9168956a60f181aaab4b0ee48564a2795de17642798a65144e5692ad3c4e52479289e51385daab4b2d04a2d8702ab472aac291820b041a476c37e87030d5a1b7c17583e11556148c1d9801d29561314ad0c04b2591567e2f28608ab3b027c246559b82424aeaa95d52b1fe156666fc85350bb1565e09381baab2b10dc21e804b098943ae8758ce30cbe339a875c6530cb233826d1cce519d619446744d459b463512354c4e50d51105e10e805b056e00e403f875d082e1c94389870b21d653cc12355938b76165c2c981e30d7a1c12760c0cd0b721a0c2cb859323321af43608ec10e0a48343265591812a0afaa5dc6df06ea52ec1bc558f892e52cc2aa813f009e011c95350d18c961914739c2f30d25362604190d0937739cc4dd8d889d134ad45368e89271629620b7c14f02dd56361518234ab170e24818558985ea09b2835c3bb20d53a267448119151e14fc2af8a8eab0b07dc83d4e89870629b409c89112b0a0ec41a88a830dae29fc1dd83e3225e053c74455878d7a56161a886e6ab07179493f553d877254f2ac0c64f0d324a5c382557f8bc61abc93e8646aafb) (ReplayFast.packedGroup 6 0x18400c800f041e017c09e837f25fe212a02fc06100be37ca419c62d0f83018c7a1838d00021f0406080b300c2017c00c800f1065229643a806100be0c14a4f874291470eeca0a900c9067083c09e8df28003018c1c2800080cb19444ec400180c6000403283911155030e32792d880cb030c032806307160e44030805f030a046493c88328187018c0be80c30ade103c03183910c4a4a9446d40c38186018c1c888be90d70ee4ac095448fe70c7c68047778ae63a1a061c06500c60e443f98063071637bc419406590960e44031c065114a1f44031806500c2017c45f960d0316046409c81ef1066030c6a48139106604646f48e9a8187019443a88ed0186228c4254063914a019443a806100be1ddc41987d100c63c340c5406380c601841dc837310960eec1d8886a8eef019445283410ab201843bb87d0818721d406180c106ae0f1c1f48faa914b018402f88a5294122a68228e8e914b03040598165041d228e0308063239a0dca032c87500ca0184031800106e60ee402f862d0c46228c903823720f20a2241fc5e506250196314883f0c5a21d4457800111523bd403280630c9e196432988a31f2a2292457d0310c5a22ba41fc62d107d223668584611cdd21d643a862d1119583e2f7867d1d6d5806b008e94ac1b017c0308188ac171b142b454958c8a192c1799494a183103c8604ad5864e0c8456a56099a1a45146b54dd7abd21a6a6bdc3d72a850bbe1d182ee9adb35ec6b64a37946e16a45234d918112375a6bdcd7b036e06c46c84d9f80fe02146cf56078b1a13a4a07450d8b961432b02c0bb07620f9a0e9c0fd03a5580e7f886991f3558067ef85731fa957fe0d5811682a3009c0a855fd8d8e57ee2aa8553005557e65d98c3507762fbaadfc6c12b7d382637f85c683a7074c70455f78bc2077c2ec55f58aca40eaaf9c7010bb6343c2ec55f18db61b9aaf7c0c9093d540620e93469d5f14bc3564e6b8ba61c0a16fc44b19e9088611082df05291d160ce8745006139862fb829b0c8d397672e81cd038e074c7574e5d9cba07140e78e6a9cbb398472e4cd199a2335a923c7cf212e0dd263fc555022d1ed604587b48a1b132c07092470a190eae0f183ab2a0127f661f841f18fd27c605a80c90a7127864f089f113f957ae2fa85f71be957a62558634a64b14ec99291eaabb700748ef54b780be0104a5b44778d5a1bf4078847727c10db61b69588aa7b0bc4a7754658bea127432651bb80f618ba875c9db120a049c49850738de2294a06cc1db02c501b637f94490e0100c601880d902da01b2002cfc91e7e3f0c7dd80051ead368e8758da29c7b045438e85688f33131414984c08627107c2fe412d825a28cc29f855d06262874096841f14650c4e18986d10c4a2932189c12d146614fc1da89dd076627ec19092090d7229343cc812d146614fc1da89dd076627ec1908a0b14a638f436683c10dde193c189412d825a0ed44ee83b32bb627ea189c3b313f6282c1da89dd0bce1e645278a53298a0f04a32412dabd2150c18983b513ba0ecc4fd8321025a178c2f786b90da22932096c12d20e657a42bf95ed2bd627bc2a18313076a27741d989fb0642282c325828b07320f04529953d237557b6a4885c10bb157aeaf485430afe0c4c83983b513ba0ecc4fd832114161b5435c900d0bc60a2c323864b09d64b32af4ca3d0a9a15a41d989fb076a57244ee55e7853617dca1955e58dbe16c438045758b3639a2189c3b513ba0ecc4fd8321149e179c18989ef0aea28f48abc54d2bc515d636a8ffe8627293c2f383b513ba0ecc4fd83210626009c2a783ff29ea28f42a185751c7b294c36686b88aeb41cc51285e70902150c31a864f0dbe455c37e4313949e179c839812d076a0ecc4fd8a0b062615d452986cd078238f452686e11ee628f48fe80dd020e51c4084457593ba0c842ba95e3ab9215a22bac6df149e289429e86c10d8a153451e84a509021ae43688a4d04d24fc4889859b0aea565c74f51578b36407a189d073025a0ed44ee83b313f60c843f987f7070a455c1898a4d0da217b471e95e30a7a1ae2af1c6df22ae15a43638df5045e547c8a7837907be0f7428b81710bc138f65058a530782197c3774313870a0ecc13486e1221e0de40aa815706120c4c71e93ed236d0c4eab68312a2af1b1419b915686271b841348385221e0de41ef83dd02aa0334184831328b701dc1445073825a41cc18a862b0a461ab450e861f0c9e2934902c6d10896567a839c3b313f6282c528907314a60f04a2d86cd0dde1bc4902864f0b52293c51e95e1892e46c2aedd0e9023215baa2dd3bb149941ce52883b513ba0ecc4fd832120e629343689209254a4bb620792eca0e7516c83955d987ba517aa2dc6dd025a1fcc3fb83b30bc6179c527867d256e1bfc32385b705920bc49c883e1099209a4217836b0c3141ce09687f30fee41cc279851d0a4a17f4207945b0dba55b495b86ff0b6e159c06686c10d8a0bd4a60d56b0c3141ce096956d0bfa103c26484c10592159c360854d0a9e530425347378aa204f2096c12d14160ecc39b8a510c3e18ac5268a1d0da2112c1f88a4d13f60ee41dd83c113de294c3c98e1f8c9e567a4e0c5430b3a41ca39bc737025a29141da89dd076627ec1908e1f138246ee9728a4c9c3f27742ea8507143a10bc97649c19416))))) (q (q (q (ReplayFast.packedGroup 6 0x18a42864a138d7e1b0c198825faa86415c859405f98a6017c5e68a1304be31725e1c2ad1d620bc437f425f8a82300450e8c67032a33f412f84f3081e162461d91c49427143402f8a1315222bee2918f070bc2123407392c90f32005c8204a91800249c4291866f0d5a2a442db85b50e752be62f79440952319bc2ee876d0dfa1b7c9124a198b36160a509c3b518ba2c1450e812724ad22768c389109137097c2078b428a93273447c81230abd14365e1805f095214346248bc518a2284c57c8a110642226c44e819507360ee46b586230b36313495e92a5240e00f411e854894270ed4547935d17e914365e1805f0a1a3b3a410d0432881143650c850d15f63aec509450d943214345ff8b031436049c548927912f2562c5be450d943215042548b75032a150495e859b237a26e46b5864f07721a6c34e90db073a0b5c57288210a1a0fc25bac9cd0642188c9728a16952307dca994a19876a286462d8bf715220e0c5ba83bb2455286650c8bff07062df41dd926b14350e7e193839e9433474c2a0917923a6150419389b713fe4b648e68e23201a193c23d946f1431474e2a0928f032a4af48de859b08f626e46b5864f07721a6c1cd84f30d6a474c2fe528f87062792919c3bb20cd45e60ca92bd266a454a767cbcb176e3b3c56f9179024e27d28bcd279169a44d61c390309d9f0ed49ae8a7e9c47179c9ba924f0d72193c9474bc39786314a62cd0050bfe0a2c2f1864697872f0c62e4c3b811e11ec2614bc380be2f0c5e68c7718e6499c11b8c0118b230ec5bf4c59864e0eecadb924f032a04b454c4c418b364af25e1cc5d00be2f345e18c5918da19f46204c59979a2f0c903823718ee300461dcc3b18831b7c2a086fd0b364af450e4c3b8c9e4b6434d869d153213cc17e9539143a023c1da819523aa2c125e1c541178630ec600900d0516530c6364c3b96f2573c33e847b0b06166c95b4bc38a8217945bf832722692296000950f23863b3a206c2f1046640f4a45405f881a18a402f4897a2ee2294859440d988a103462e48958902426a206cc530846097a148c47b0b0508c681e86c680bf08c4206805f18762f0c6208bf31872188c6218897112a30fc32892a516624e4c903929f26221a6c34e8419084a2a3411b848505160a4417e80e305a645e4047922f0a1a06f4507405f8462017c624939518b1017e2068e230902426c327805f1371388e118840d189e487c952862318d110366228231081a312462784811c46313436e909b0c9e017c37e5179832e066484f4e23a53e314262cd2b118b110361188423256231ca118c231207a573c118903d0d82103461d8bc317e6310c322864b0c9e0a2c96c8a8d076a4bfa206c40d046214f48bc8c4918a231342f28e23151e2fd4952933b095647328bcc40d046214f421194d92c251036622840d18a540f635e940f2c0e45e2206c2310a7a48ca118c23108f652e436b9313093e1034363831d0c4640f461d8c4318721504a828a8d17e6473696c93410b0540f6989849f081a473481e8c51189a17947118a8f0c8e193c96c8bf49c470ed4711503da07a108c2a0961129b30ed4a6c5505893e10341da92b52a094736989849f00520a2c32090611372415c2cd83b5239952e611890210c5e17bc33e8eb704d21b7495b95670dfd08c6118949329725434b0b8c43151a58545f95617a9265434a49961318a22a3c5fa9615a5b2193c324561388465846b0692a5152a1e2457f560d871a40c2a86c3b50c96178c7118c3b178630e461f8af70a823c72711ce2318924e5429f94d89c4754345e28c4d15f20c842a18e22aa1b150421194d9a54a2bfc50b81270ac152e6118862f292717bc33e864c84630a2c11895cf282a1b5c8308d6b249a1a1431f859b054a1b1c1da831d239b473461d8bc325ff2bdc79e8a0ea39b4734a4992ff0a82108c95292bd1791524e5088a170a7e4b92a0ad5cf0c5d4736624903d98ae4e54952423185160ee481e82310dae522c1da95cf239a30ec5e18f3d15ed4736a0a91cd189150568e692ff978a3cf457c51cd88464a945e4915915fd08c681e82f1051647341528231245218ba8e6c3b9239a0ed4ae792ff1892560c62b52ff960a4bfc79e8bc4a5ff15040938a2ea39b30ec5e18195073940f6178903d054a08cc11894b8a07b0ee414583b513ea45644e643ad800251dc0d291eb092e0eb479d8649207a149c04ec09d098945fea0e80e9063544c685383ad28ed429e24b8efb0c9217bc1b75079a3d61b04822c4971df6524c2cb4f95a736314a7a1c5b10d821aec2c9863d11d93bfe12089cc9d37000421d9477034a3bfa737cde90d8d389636b8d489bd300048984d49800216c46d395f311d9342ea6c8c529a030834a2348658cfa2192476c5b10df9239e1d1864891b7000412593790bea57f245fc49b1d8122be185864491570f6434286fe914b17d4a3648758cfa4ada425c5b10bb520ce0ec820e815b03448bf90a7015a054a40ac001010e543401590110fa310b42b3410f821e05723e0c13d0ad1109e2f68e2487ef0fdc21340c188e215ba059cfbb1eae181c7e44063881e4a92030c5a31f8d017e2cd900680331a3c37e400f8d8a15b2000c00100c61f0441987d10c560a0c473800f114a2052007c875106600043e8800f03ee04b2007c83300021f4403180c10166) (ReplayFast.packedGroup 6 0xe1c4ad927b16b9227644e95b911f325c447c8b0526be0ecc91e49b7a796033244ec9f5206222744bc8a1b071a2c0c93d838716f922764fa88f9206226dc56783870766273449d889d124d27360fb874315bd26deb0689cd26be3bfc1d989b695bf296493d8a6c959f58344facc7711f228745fb897a92e30ec447cc8f92b7225c247cc8f9176e27d457295c321d127d6b068971980223e691d9031072248ec8188387159e23e491d86d700be188c4fa89710a9a47f446c80dd0212041ca3f94772ae527d64fa906b13c92b3eb06923a91f348ecb06805f1e9e40c447c838712e32b7c56783bb2b6e0fc40ca81f712e12b3e49d9277159d2b7e56f8b4d2b9a49e247cd03113ea0e1c47c8aef13c94f8e61d8568a477017c91d8bcd18ee319c50e92cb060a2a641da8b0506420d1c08c91fd170a317291dc05f1e9e28745e688ad18ba06542a192bd2b6e166c91d8b7ea7bf0ee4aaf4f4f8a9a47f4a3a85b11e9d4ed60ca8543202d4e56a5680dc97ef07dc5fb52118a9a51d2835d06b07760c841f88347242206c486d539183d642841f053879802319c50e9067179a30041dd8b7ea05702dc81553798e0607742e9535b81720324107436786ce0a229aacde90c994d062db955ea67716dc380533584ca3ada989c59d0ba14c462ce9284a0d72bf4567906b124d4c26a4f8efca39b1b5c8e689b8a5ff125cae752ab84ca4b7291ed23d16094a3ea7c956aa4df1b0436294c0a47b090454c523b8dbe283e8e686fc80bf017c3148a0f18a548e607480a8a44b07dc0b74791812a36ca000c0010f211ed600087b49b2300046c85223800257f28edc0012bf5474e00095bea39b0004af951c3800257aa0bfc00102fd01b6000806c861300041844df5800237d2186c0010619343e0008d0ea37b0004ad1473b80021cea79dc0011e7546e6000926ea367000491c468d80021a328bcc001270d459e00094d0a21b00048b350b9800242e285ec0012179441e000923ca0c700049ef420580020812808c00128d13c7600091da9e270004a244dc38002370a786c00127cd3b3e00093909d8300049f14eb180023c4a712c00126f10cf6000833c8e0f00043834e2380024aaa69bc0012475342e0009222905b00044164c5b80024432624c0012371310e00091c2987b00048d940cd8002033228bc0010a2d00ae000802a987700048084c39a4f22dfa547c27d0d59017e5078bf500be314c54795b912dd2a3e6288a1103ee1d0c1d98a8e96eb17449a0869a941f2dd402f8a0f076656e461c9293124e244412092070c4625d261cc8f925c227321c7c38f206108c6118864a92db108c4b64bf9821a0dda5fbc74307662a625f9cf0d0bb92f160fe936896eb017c1d883b3143a2c145518a98960316c48f54a0f8762017a2a4c1e3034e1554ad3450b8b6251d49da85968257108c507405f8a9218a4629805f0a92142c45f8bf7025630046338c73143a14fc67e855d0abe13cc2078d0b09822c1423d83b523820a3454c48bf800219bc93484972a9222fc57b9593053244348318ec095ef19bc24b95491a0608cc35d82f12a852a4e8218618917f000406580b9019222fa53fc66f0eda1bf435e86bb0dbe165490690b290e719bc2d888ed1e861db435e86df21664834a3a45498a9231444398b0100be15fc57b8a7f189e4ac4933803d0c463134328929f0f0a1a6a53fc4972b9e3134952840f0a7629fc4f885b923324d5253fc497261214ea2a4cb010256152453f8a97178a40c253fca1b076a384c5814549960240c40958b010a9227fc75d838d15c9152657b8b01152604ac5808af7055e0ed453f853f20ea15241c48bf3024e2dd25f9c9cd24662b3a2a4c5491d76512c4934a7f94fe3aec50a4bc5978a25e41c7927516052f16970838d16052a4e5f9859b178a0ee4830864f25b21a7454983eb0b9d2fce6b583b9178b48ac54983f103fe0e444884af79602389402f4a8da332165a439c87318a24294621487380be21cc2cd85b1151a30e49428c4a951b2a348528bf2951b04ac580805f10e616c42cd90a5187a173c54683b907d64d6a439cb0100be26e4327885510e630e4aa28c4a90e7017c0958b0110aa35ac1dc8af717e621cc5fc842325aa4a149b4855d0ac61e6c06f81cb0d6e4aa426a8a0707312bde0958b011ad60ee4546d22b214a2a34852853f0c460ed461f8f1d15ed2c06095805f0a1631dc6008b0118ce2f142cd8e2d14392f166338bc516fe1b7c37e87010c9e0ee461d8b05076a2a64a2781fd143930ee8ac90db0516063cabe8597241631ca5e2c3272b6e40340c7828b0b2a55f429e910718e52c0658086c91a912c0600085b1180222b45808b7f0dbe23b438083b905f20f7c9c88f0d288d2c0619395b7201a063c14594752afa14f463985e70d7129fe54983b515f9215e2d885d890ab16c442a450b8a16314a42acd492b321af47c5450ba14a31121a1c6dd1a910b5636f8d48825704ac3148bcc82572f2c5e68bc500be04ac16a838315bd0b563118bc90a7e41d490386d106864822095cb4d05aa04ac56f42d59bde27d2095cb4d176e38945e3885510ae0d041da8a7f201e4b6428584fb0c9e41844dc83b903d6166ca2783e1160238b482990750daa07d416a84251a6e04aa5fbc5b11e0d143600092710a4616dc88686ad0cde56748ed405f80be)) (q (ReplayFast.packedGroup 6 0x38bcaba895e8c1b112c30648a39146481a627cca71902233462750ebab1604fa4edd0eb13b626327e4c2d11f9157d602f8c5494af4b6c1d7492b93ea295a479c92b11e5290e2288456941328240ff8a4295bf115c203856687ab0f5456f450d8b62143287ec6cd21f90eae35f83aa828715940a153919bf64e42a8ec523099151e620095f4a70705f4109479f81ea1e7a6cfc0811b3d45562a793828207040ca3c4d7580b654723b1c05b0ec534be02e8d2e8af71b542bd49d581be4552103c0df040d0b96a158d7480070b940014711810a1c42213c6d1084d23ce47989d4a93f0a0ca4f56338d7a49bab18c5c72b8158be00b80a1009e3d9a132c265046958b60b48944aacf551425080c9028e559a1d5c6c5075651d2b15c04f087d25fe20f841d12fd52060649480aa271b74a8947078aca1c1ab14c6c50aa2153c7128354ac47588c2b34bd1883e10745e8466980fe19a2b13cabd19ae2e7c66e928d17c5544e3469512ac0b02f4b0255418d8a4e0caa056258a9a16c4a3a94a50e01550619893f92a823c32497c305125d511e2d894472b97572c3805623886610ac9fc93e2ac43194c3d551f1871647c25edccb317b630542248aae8e57036c395561f82be44bc2a88568ac3b236446e854d1f16585c21584a0ac33009c250521d8316586490e561b8b36444ab0cc18d020a062aad6c42f099137d62b495ad1be93aa636086c30d76045c6c9c1e903ce1c026b7c1a30b312eae00e859696ab2d545d54cf79ade364c67b8ea8ac270254b0951d18d764742a25c59b28951f9619387e4ac2f55148fe43ab8b620eac3805615836e0d1ab09c1211afd58468ed81a10b31583605b93e0a143031c8505167abd61b7c99d9166a3a31b042d891d111d9488691091630df9365e1ef8d96abff1a0c24f55fd821204faafdc9b70b6a283aaf9c1e906f957ae1ee867b0f25050e0858142aba34d6c2ee55cd89e217626a7d4a1279237946b28ea31a9e3b6aae1cde51db606cc79355bf880a130a4cec2cd03ee07f44ce4187830e062403b8d24ab4f4d0c83b55a389d21e62acec5270a2a0332ac9c0b901920852ac5d05d02114cee36f83df26754e468fe939111b155ce9958798a02b173c80a83f28a330f7c28c55678e4e13a4aa25561aae6525aaadc029093d55261198648a90347e4a408726aa8b1534a59551398761b1a995c0b5265554361ef83dd0a3154162a686c6a9f3065480b54d99ee200aaa68c0410ad914b661d90628a33146429680cca9830f7406654b98aa61554250919b0b2d52b62b493f982764fe22f9c5f30ad2159c2168df48be7153c61d8df5086a15ba2f8c5f30be1528e2e281e50b3117c636085f11bea15a25fcc3350f5a2fe4a89546f898255842624f719ee215a2a34d17d0315512e23d91dea70f15349c3544989c255aa10cc219057d510e0f580cca883041c0d65439841a441a9fcc13300554f9e19a83d721620df42db810d02ba0ebc01292da936f2a4428b89b6a733150c2d492bca2f31b8413483850d1248ec8bc5391885637d2344c33928711a1e344868701994e1e68e9142a6e30434a6452e58d1a488a91ec10506f148ee127953e82cf30ec3e840a782ce029a1e6c3cd28852dfe5bf9386a42349b46294b7f80be31ec6008bcd16fe0f343678c3987e207bc61c506b8a46178277fc49d0c8930e69b585da97fb04e48fe4bb78cfe1a040664b5d97ee2d745fb955b176d2fdeae883bb27f22e025a6ce951ab205ac7874a93952646c2581d24d05552b7e19a81e903ca544c1be4acf83fa4aea456d47f000122769f086ac912f4ae49c8908280bf2274314805e873f150c97243818b7e44fa06ac6d70cde550c4dc81eb0a1a19bc9349543112e0bc4452405f81aa0e7c4bd8c01113a017c56f8b050702319c50e81fd07662a6491e918716fe1b7c1eb90b10f26550c2cd864f18e6174484d922d09e611ec20784ab098231121c0c8ad07022b3c08c86df18710e062b486bd159d035644e8b03070203524e6d0d3179903565828c01179a319c50e81fd0d2e4e1c96590d320ce1b7c1dc83bd0c3e550c3c9870118da31cc327859b0bca426c31b85d1072e03548e2438196060e7c4bd805f027222b49c386df07022732581c05f113a0e7c4bd8f4f143a317456f8bcd160a0c840ca8a91180222b4adb8b7f0dbe0e6c8e5950f22ce0ee4145873b0cf6099c17d4adf80be0e7c4bd88ad23712b3e548939922cd2a462db942e8a1b16d42864a1b82aa57fa4e6c32d23da08dc127824b187600049b886c6873f28741cf8c0103ee0ec4582811f07662a642a4c84503810e7e50e839f18ce30040fb8bcd113a017c2e78e8515de166c62e8b7f25721c9c53f8548873f28741cf89cd076648f458289ff823e0d224e6c39f143a017c6008b05179a07dc08f89cd03750e7e1da83b100be28745e689cd153222744ff88730a9a51d42d8839f25722dfc2a4c6df0a9127fe02f8a1d179a273454c8165113a31742a189ff18e60e7c31d8b7f188a1b7c291950f10463aac50d49ff979a300444e89ff0dbe56dc5bf45498a921c0250dc6df0e022aac1ef912a873f56dc1cf8bfc93ff19bc4398a91081b550c37e840d112d27d60fc816e939b063c0ca921118b9208633e85ef2b9e1b74410497198920b4a47cd4a30dfd227644e88f9206227fc4b88ae50722) (q (ReplayFast.packedGroup 6 0x2fd40ea8b729f9b329465a85031905333e5f18e2116b9329e65a86531971323e2de8cd11fbd3226abd8be298d3499c30185ff18d2107c2f28ca6989f499c301921f189d2f8ea7f8b4fa78a0f041e38b4e949329249338c68949317fc90385e71492333c62795b5191d12b6b138be3191237549528fcd256212b4647487190e22d72a80c6bb27d13226a808be3254a3222b4fccb1214a324a7d9cc97214a32e26cecfb31b3a329465c8b8f193a0f345ec569d9c925a6e903922d19c15a661408d569d9b10dc29890031c923f32179c64b05e61912724c41d083e320a5d6cbad155931168018c449bb733442de8ecd1c92376c0da8a531ee628f2b4bd1550e7e53d424c87ba9c035554700567399724a4c5295623955240a4144862504d94f1e0fc81f71849497606380b529b53c4661d96229d2f1b046968c3a9ab737a433693c6805f3b347888d5b1d2e376c017947ca49f26840fe8968a1334f547a28dd91eba3e4c92e90988b870f8c6fd85c29f5f33942d18cd2980b1d447d74bd1829e2eca5d6ccb1249e2f625c1c3e32ce521c65aa85e50bfa233420f8bd117060eec602485f9fae289241ec3e30fab2ef47d547cb9fba35642318fd48f8f118478245c3a4b202fc05d82130b861f1c6a28bad107a218442f88708f8f1ee43e587d50f7a0f343e35695a3d255129e1c3e31f564f0caa74fd797a6321cac28c089fa34f246ad8fd108c23f5ab49d20716a95a4605b826c9c2b38546ac567396ba35144a4432f865e3c34aa59672ad1f0a045f5554988aa4b3c44380cb2a915a36a319654a7d34fa432244039b864fa420152c7a7aa22a449c473f804e59aa017c02f03664b1c39f568b87c65284b40c9452d015a2606380b506355a1e1f18e0313c2355ab42c99d12c95a0e6ac84611fa9250606380b5054a3ab4323826d12820a22b40c5bd27923f7aa6dc31b29b550463e78288973f2f2c7488b9f20122e62963d2c711f9193622c94110c9959fe933920719c159f64d5899912ae260c31d891eacf728cc5ec8aad19063274b2e8d83812a06546c15679931e42944c15677893a5512b3ac45b08f159a65659669135959ce36184951e1959c665a9121192959be3d78f01005559b615288a6ab372b1c5278cb12b36324ab35c49d29e959a664a8cb52b362942935cbb314a233249358beeaccf325c65c959b14a559962b18cb9146632749cc8bd8aa9b16f4aa65663850211e2b30c5f5113e08a43494495892a192ab2bc27306e557f66528c8b2b06334a987d30f0b2955366688fc6a1df43bc566528d949a269c655944d198543be52996572576325a7e0c42319693ace66192571955335e5288cb5199251344d64cd1aa9a16747e04c7d94a22fbc66d8b85199131d64d5898321de263a638cacb19ce2fbc5d9928d19d531a66348c711bc231d25f1c41d083e31f254bca9718e12af66688be3157a3acc66b5355a4c237a27d9d661175d3d467d98bae96ef2df45bb8b709bc74d546f146759f263a1c7a893090ce93f2e27185349c2b3f742328fce9aaf38546ab846108ca3f4a70acfcd1aa6118c7e54e0399ea33b42308dad1afe38540d98e029c2f4b348684e159c2a118470b5577804e10f20cdcea10336344a7cfcd431f3e118c7cd54539b1e55dc6d95001855208d2622cc77188a140c6334f839ff640043198f82a76f053c4dd4d579aaa117c6ab535588c6377a326d0430c994366a29849e96ef140c5bb4fb399d2293c5f690df198d3e1e86c8acc92f326642d489ae92ef2adc5408abf170a2712488c05108751d5e48889768ea31d5c3a8494992f225d44be865912913da629a84e5217202fc9aa464da46e19327a5d003192a32d49db8cda9293252449d94c712f9119e7dd84671a99097612e8842914f546c32342f385e60a9244fc6470c9202346f44899809e57f242ccd351e96118c7a44809809e10f23f1c8a71132216440487e310ce227a69dcfb31a753d6669d8f6508c63da26a0cf891f0e11846a04e919f5a3a441ac8f58acc3293c5f6926b198d443e0138017027d3ece7af84611ec9084605b80c70421352e370910e98d71024114956a8eaf1d5c6354911922225e23ecc4e30bb5002e00587d91f66352aa70cf8d1997087420b94e097972f2c665565fa2c248dc4dc565d829e2e3a8a2d1452cb734343805655acaa3ed2488c97527262442b2cca1d18a64a4c4bd5657935e337c0fc8a5298d731ac63c4d47851a2ab266ec4fd1929332e66e85a919952f2e2ce8cca8fb31f6422f8d46952f31e45be8bcb251a2a5a7e4cda31f91318e63a90e518c559566a684611f753d8e2838f628ea31d4463a56538a4614342ee50a99e0e148ca5595f721514ffe835852327fe44aeafb912aa9bf01ec28e94deac9f4cec36f964f0b6223b454684eb0942142cb28c027034d593e1eb95e4ac9b1b7c4764d01a67655b4aec8ecf1a0203329ffc523091a3c1a90cc54d27fe0ffc2cc483ba4321a34831428f851e20ea8d3d17b234e43a2b25d0dd0146592629285e0ac8f0bdc37f564586aa04d46fe92c92501537e23c862529bd590e1dc9580ac8341ac86e951ca09b147494085d921ba05ec2d8904d098558fe9068702ac7b1434783563b8e761ab2b1cc3ab0d8d58de2028478a09b413423c4b438b3a2d0a9ffc54d27fe1c9ab1ac1f91511562e0fb8a089903) (ReplayFast.packedGroup 6 0x5a64a918abd016e59b45cfc5e30bfd2dc65ae8be3083e180a524c02f0496093c1a98a0d9d2e15a2438c49723d658448c995728fc7092c1d883e3076a188c2f78b7f05e6125c3f19165191d1f8e930824f04960cbe1a993e280e300bc127824b06a608dc1d883b5153a01c4197969314920ec41da802f00e20d4c125824f153a0cbc3f1949b27c51f8e54e85310ada47e4000854f0aa206b405f95550fc6116c1409686865f0ed41d883e30c462dfc5de8c711c0230ec00084a5087651fc74096971bb501c61da802f0a62093c1258353046e0ec41f1807104560cbc438864d2d322792326d5490bea1932197ce970ad908ae21d947f1b8617d47134071849e092c1a983b107c6188c8b485ef16fe2ef4b52800128fe370c3258a0d209d00be038802f06aa0c7411592612a820cbc35f86e70c5d0cbe1d883b50c462dfc5de818b9c422eb2038c02f06aa0cc4361822b24c20ed41d8832f00e2062c4b9d5f52cda191ca0e9410831708ac930802f06aa55041d883e30c462dfc8b28faa80e31d6c0228071157900be6e58973076200bc08c822b076a333c0c5840f10121ebc4158b7083172e7c11583b503161d6c03b84c91f32131a0c5c3b11b9600bc4b983b5199e08ac1f1818b09822e0c23d87512136318a0c5c3b5173e04d4097822b13e2058ca9184c709be3a340c54b9f9b9600bc11583b1076a55a4887912f042620249aa94a1278649743ab86e7028e1af49874973805e08ac93083b1076a25cc09781351bd22e7c3ad8077157a12544044b9f8456372c1d883b5005e25cc09a812f1d9a49846f482892d1250740b19029031525ce109912f221e563c3ab94a110124d523abc3e32d0100be6e5822b07620f8c1da8139027604cc109912f107a25cc7c28b9f1a8a1d5c7e893a50dce1b2401795451b161f2a017c2131a8a51042de87cb27921e340174fd1842644bc1f18d45170627c47029193028e1c9c7e84f858eb6518c03e9355098a02d405c932b085a15940a39514973f25148978213294125ce897821324c20f8c6f48ecd28ce25cc3ad946300fa0a142628cb3265611ec24b8f85173d25ce109828929422b24a0e831b152e4cac07b836b26161f2c4b95467a25e2d544a294a100c64d529bad41d152d4d563ad9463099145967108be296e71d6c5b94ecda0164d5444f82f7114d372e311883c957b519c264483d876220f254bcac9063603dc264422bad4208ac3c744ad93c22d7416f8b5484575a84311822b076a0ec455e8ccf095a2a5c6318e890ea24dd2256c3b12d42188c55e8ccf086e08ac1da853107c65aa4a3d813501562e0c823905b22c24c2c2564b839aae116422b80cb017200a4a6d4abdad42188c11582d107620f8c5c18c0517060ed409c82132d42188c11582d10a620ec41f196952b0e16f42b3930b274a2af43e582851f092e0e1d896a10c462d54952840f1293561c2b3422bad4208ac3c7c3550d7e1b9a115c3b1076a5a843118ecd07c62524a408e890f1e556cb55813501561b9c35e822b16e70a146e5422b8bee00a4b3090d1093e2dcc0c5902b205208ac4534b73a35245940f485948f1f0ed43118b730f1e0ec41f1812f020a084c5c1827b11515aae1da96a1290225243118e8907623b341f1955b026a02ac628966d283a372aaadc213225e04fc0208b82a9035a844a4843707620ed43118ecd0a620f8cb5494810052556ab54c0272ab7115c82d5481ad42252421b83b1076a188c766853107c651ec09a80ab18a21934b368d57018e40aca0e827b028e4262a3dc13f008238524a4c34f07620ed4b5086231d9a0f8c09c813b042644bc055947b1d1225246a2807d01de372aa3dc13b027214c4a3d80290bee453c22b8d5704f601f411a80b7016a02e4659932b0466051c393849ea8f704cc09d813918a234b4326966d27f202dc065967700fa385c6ab4c519bd23144045889e9d9b27845ae8b5508963b341aa86c306620ccc326966d016e031c81580a9034e33d2766cb5d16aa112c2f286d10a62333c09c813b02661824952864f081e227c0458de90c8a410c005807d016e02d405c932b2cda051c393955a8f7704844a244a5894a51eca4087ba98e33b3463856a1ad420d5436283b107c62dfc5de85692d495a9e0b18182ad4304641d883e316fe5a8464496a5886e5a8e7248fcead430ed41d883e3027204ec109912f01565a54a20968b00fa03bc13d8bbd2131598606580b9114e0c6c115c22b05114f669ec8bd28453102411493489cdb39247d247c79a421f1c781488d911a39b27bbcf771e820ad46ea5627a8360a22afaccb32b694ede5b68969276e2a2aadacbdb29b60bdc14454ff9c923ed27bdd4630bc11a463488f7a9ed33da40054f6181963d82963d4a1258d3dee04583e311c6205c43688ef11d22ef47bd53d998122e1c550844919253de67e78f79083e32ba9e2d3d917e139169528d47a5623382657ccb11a8e2f625b8cb7113fb27f47228caea553107c6584c998ac64aa42ae4b7196e23264379521f8bea1256aa5849497cf2f9c61383bb1745389e86880cb2cd932ce05b80b90d2531461688de90c7e02f4b304c4d8bea4fa25edc2ed06352dde29990c300ee06325b8cbdb172129b6b31968f16fd27f665b8e27196527965b98603240e108c4fe478f94da27945bb878f16e12dce6268c512bea)))) (q (q (ReplayFast.packedGroup 6 0x148c6238f5112921ab49f287991c560ffc34a843d05ee093c06249498f7600bc2e1818b0c52372c37183b107c62dfc1da8a1110863d444a4852304fa0c4418c83550f320ccc46891b30bb1311e1da83b1110e355c4a48941049e0d3455e4949869e5592421cdcb07620ed401785c30f7618a45088b7f02ca0f8c1a084371ab625247248dd51aa645cc38c87250e26210c7c78d47189e2334386484384fa09dc1748f411eb63ddc421494987620f8c1da802f0f7618a45088b7f1b9610dc4438d8a831700bc314818a8ce31bbc62a90a5188d062e1d883b5199e1eec4a483e314222dfc338818b046e093ca0b8d9d0f5e10f47bc418b876a0ec41aa831d0315333e1d883b5005e1eec4a48a1116fe19c42e183e30c3e221c4a0824f069a2af46ed494186aa1b1435f86c306620ccc24a8d2d292a00ac248807312821cec144900b284209b2508d16516fd25266e583b10f762ef45bf89490f760ec42e18a11208e0ed43ad8353177a04d41a7867107c62af49539441199d28466e583b1076a00bc3dd8bbd0b8604d41a783e316fe25244438abd1b1519c63dd83b116fe45946e58949142200bc2e18e0105020d541998dcb00ee01cc1d883b50f762dfc8b2843707c619c2700c3b1076a00bc50887bb16fe459421b85c307c620fc30f818d0312362cac9902b2b4e428c44386950d5928463dd85c3005e0ec41f183b5025e04d421b8b7f1c0201dc30f8bbd142219c6443905b0a6602fc06584df0ce208cc79d4e019b960ed43dd802f07620f8c21b8b7f177a362c4438a119c923912443c8872a9200a462649499c4249423ddc5c3005e1eec314894924e246e24a4c7bb0b8604e41d8894914220a041aa4a1187c655045de8e009293170c09c8071107f4964aaa8182907b50f45bc47bb8b8604e43dd949b00e11eee09c856e8b8700bc315802f0c520ec46e585c316fe20fc3dd45c3805e20f450885c324e201c22e1c949107a284421a91550b86053414080b11e1a0d522e1c3b1107a170a508c02f0c5628422e1c5c300e128464a4883d293601c421b496fa17a0d524a4c02f0c5600bc3148948825704ac508496d92da25ba4a4c9491b9600bc1d883e316fe4f0c41f8f7b0a4652ac443905a9ef72dfc41f83e31cd93d4629194ab110e355a6add2390f4202ac3568d57002e4b3a4a4c56f107b00bc315802f0c5220f47668d5b175a00bc6e5883d1ab60d3c1da83b116fe013c20783e312923d44014914f0a46592c8c187ca9ea304cc02786e321f210ec938802a9ab720f46ad8ecda21e20226adc83d009e0d3c6e5802f02661594766902300fa02c418c86ad1ab64f92766c83d07622dfc109840f1b960f8c4a493a5225e5a2c3e59695097255124a4d2a516a920f6017862b005e18a44a4883d221e372c1d883e316fe3b3482394630bba502441f8fa91f4a117c7d34ecd87622dfc41e910f1b960f8c41f84571b1520fe5aa883f17c5252601783b10c524f0a41ec94910793a26022807c9a8b04e40c68189191f076c9614c6998c6588ca4c4c6380f2408c5b94b83a4b201c2017c02f0c5a20f25b9d5f7041e1782524c9451f55279609d8f1092e7003c2b6824b049e3a5a3a8c5f718a119369958a8c8c7b507418d439982764042017c3b107c600bc6e5864d16ba0e646318a49076a0ec431e86e70d7a1afc2b48355049e2af231ec35317050e661d8864d16ba372c1f183b518c618f411b83530496093c37386bb0d920e6416887511fc10e662b78b5d2cda02dc05189730c9e191c1458b5d0bfe1ad42f28399179125ce4b984f30d361bbc63c49738992279231ec64d07622d746e583e3149219341da8c6307622d746e5802f07c61b9c35f83551d122dcc37386bb0d7e25ccb3090d10c7a191c64787cf053e17843c7d029051119366e583b10f1e08dc6a2864d22ca31a2713c3e508b119366a2878f069a093c1258dcb07620f8c1da864d157a45946edc2811b175a0c7e74abda2b62af421b4d458f1e0d4c6e5862f250615a2638cdc309891e3e6e58c710f1d333e13d8285213131c61d893a507c627f47d54b83876a0ec45c18c71086d2e0e1da83b102722eb437386bb17062aa4453902928212e0e2f085db09c643442e084b923d127f6a2c8b548f1f318c3c783b11b96318c4a4916517060f8c7e782d1083e27f47f04b8398c61e3c0178c631b960ec41f183b5069e25248b28b83208e1d6c2ed827b050a1c7484c4b83a2ca0f8c5c18ccf1a8a19243e793ab04653516afa84e50bee4342667c3e322ca2e0c31e84df191e1aec3734c8f8c8e32243e7853501ee0a22644c6470f9e4dd4144463d8c7a57d43bc951b04c208d2638d21f1011318e6e5862e98c354942604691817a02fc3484c57a5623d42602d60b06a92eb609c90471ef5003e007835496f358a42b64b719c4228ca197c437065e2dfa468c8d10bb91eee1f18faa879b27845f187bb19110cbe1f196a280e358a42b4402f876200bc11b83530496093c0389261079a0cbc31193e316e231a2524c2d118090cbe01783cd076208dc5bf832f0c06499c954432f805e092c0389261049e0cba3f1ca4f13f6282c4e2942514a50f36038802f069a093c12583b507621f8c52483cd22b62af621e86bb09290f3611b8abd079a4a9ca91853a879b481c5e48b7918ae31bc1e68c60957b08dc5b8864d07c6) (q (ReplayFast.packedGroup 6 0xa043fe8e28a29319bc291851522e642cc35d954322921bf28b9d23520ae031c2df876ca2d7092c57b916b093a31328b5c8730cde2a3c9348e25025e29fc2dc87fd23e22dda70bc40d2ab254025afd46d093e1c0c06485d284bf49a453f849b0b761ceca2d80cc82e70ec401892690cde097c1aa8135025e227c01587cf20ae506caa5876d0d5a0a2431587fd02e62dfc9ea88a916ce23345af425f8d7e1b0c12f447581765814696815d28690ba613182e9232e18bc14486bd08ea159a1e6c3cd04c64fc411a86bd0ace385c06491e5262d0f3609d81330ea234b41cc83cd045545961399196a22f0cb47ad8c3b026615a286fcdfb23fa59dc9fc50cb865a0dd48f683b121963f42214c51d085256fcb3150ab8bc2176423c84ed22490ba6b4482e92196547c11a50a78a2e598a84cca0f0b6a26dc3174fe1865a04bc7f08354a11b1b7c1ee826706e9416e133941d23760a22822c24b23b659ac712501180f614ac9d64fe5a446098c9ed82349fc30554344827103113f6e6f48fa50d8e00a481d4fd186f23ea639882889f4b37a401591330c8a192c34282a49f3301ec91d832d23da04bc6f492230052098c144917f0c7a02e407b845b08f2545c21f442d885a17e401586c70aca50f27c9d39f16e53e3e8f68139065a12549fc826327e218bc35e9080914707fc451496fac520004363905d12dd3dee6fd950523f2417485e4f79a3da04e4099813b0dbe0cb421693f904c652ea216c42d226631827bbc54d092e52cc8fe4f5d8dbe30ec00090bd02aa445c1bb83df03553d6e36f8f519bd21b1c9f882631875203e6fd880e9d970cb4ac7849706aa092c17986c10d7651dc8f591a91d9650d27a5c5e50c153d1627890d09e87196496c4e959d2a3c3a7a0c62524dd21c68ed88709e1f579499d85b12c9a0f748df8a8c9dfb1b04a1d4eed892e092c179923b065a236c8ed8155286a47ac765d48b214d3a5636f832d267616c4b268da71e862a349118709049650ca736d637098139ae01885b11602212c6a48df91c562aa49ad86bd1b2251d2723d1b90272022c04692890ad138ae01885b11a922154a1786bd28ea483c0a3929a9c2b1b7433e85ef256e4cf470a85b70c320f84312904305e2524a70ac7cf2985354eadb8d532019380609c8de3a40618ba6a2c07b1a89376e217862e9bab153439f8dfb00621b742f79505066252b26e5c37f006219bc439862b19de0ec41a8840d0d7a1aec2b690b30c8a453ca0d94128a6719bc20686bb0c560a0c3569457268614cc2df80b71cd536761a891fc9ab73c443174af98dba19f457c91b0881b19bc2064cef8a4633ba580c5b11e862c048228b1a95f353c457c4be7886e5a32451c1f7137d1f0e0ff81f7148900c601883b1005e0e345de4031876a00c43e1802f071a228ca9d89ee914700c43e1802f07620e34ad9953b13f500c6017838b071a0ec43e1803112ae250c48f861f1146269a3e1c02f071a282c1d88bc1186e2db4018861f1856437c60f83270d9e1bc4904859b0a7a1f0a52ecbe72a0629726abca8115de247a6a9c28b031e55f26a3d1e92c2d333e9e38c4f03fe2912639d3e51d5d315e92b85630846321a62acc730cbe31b2407cde92a09000e6938efd1e523bb478f8f17101e11840014c4f92d24f1c5054c4792d2282c61293c7211d2f4648f91e3157d2a4e4b48757151528464d68c3519d62fbca0281f714a125e66189393151500c6018802f071a0ec41da8a1112f233aa508cbbd12f20f945664979977a25e46f08acb186a2ecc4518bee92f330ac6718ba9273a2b12421c04f008e37f2018c62500611de6b3989ae8d2332c45568bd9171e1124609468183ee271230ac1211559184e04a82ba885727ec4ab953b17810f969158c36879b10ac9fc432f935e294c5668c3703ee599a018c02f071a18bc01782870061096e2f78a928437051c393403397a226b2018c02f04f209fc1418031071a0e2c42183b104b615a48fe856f06960ed435e86c1081e00cc8a78c5715261a0433f82a5259a45aa019c5690aa2153c36086bd076a587c2b791fd076210d40198691005608d4154901d019649ba019c1ad07c62a4c8b486150056086c11a8779177a35647ae8f931e8a391c74a8fdb1d963f5406d803305b203f40e68d2e84b7096c1d88b7f079a0cba12dc34b07620f8c5bf83cd0c0a0ed412d83e5081e315c3d7843d00963d747c98f45199637621f2cd8b0c2e0f94ab5425b87c62dfc1e686050bde125412d91b105e6184c30a801522b6362a12dcb7f079a0f8c7ae8f931e8a0b6410e825b082e376425d92d71c29210e1a8802e8d230ed43484795935e255c4b4897927b91d5ea2992f5056e4c2238bc9ab135a194c4d747139ebe414474c835914f500c6017838d006218ba123d24f120d00c601782870c0a00bc1c6838b050609fc13c875707620d045bf83e304260f347ae8f931e1e3d146ac82d9043a00cc12d875d2156105c38987171bb2091c01894b1055e391c0b5908d0f2a3a523abc3b104260d442b491fd0aa21d5c3ddc15f1be5170e7a58e491fc90bde25293ce8317378c67f402f805e18ac01785c303161eec1da82f70eb601cc03b88431293148c26495070f31210e1d8802f0f7618a45088b7f07c610dc73642f7805e170c0c586291b961b8c1d883b50f7628445bf83e31086) (ReplayFast.packedGroup 6 0x247c5778a7a9b3b34149cf4d6d87e21d0c54083bb14f52a4e3fb87d310da2244ac288c8913b282c6048c4f25751d665458a81123e2714ac28ab6815353b43e18742806709e41c5838d06fe0ec41a88033016202ec92c94fd0fee21b4426820f109d00ce1a883b1050e09e4141827f06fe00c41c5838d0066004c6b6815f015219bc31586ad10e6367453f805f086e13cc3d08a9281532274019801306fe0e2c1d88031071a09fc1418279050e0d446b6815f015223b43178cf3086647e2054c89d0066004c1bf838b076200c41c6827f050609e414383511ada057c00a834b0d0a0a9470b86c10a9a192c2c6913f016a02a40298759288e33ca70bc6c7257e53d244ec37f071a0e2c018827f050609e414383b106a200cc6b68013002a1af435d8e170c8e4eb415285b1016e399c315889c9ccf00cc13f8351050e0ec400a86bb06fe0e341c58031050609e40098d6d1c2e191c15280b70152014c35e93ad0b62057c92b843319e5385e35e866f0dea1c4c2ca80a9016a069a6b6c017002a385c6b68e670dfa1bfca3690570c91399e6b686850a661b04a948b57002a0a943278013035a399c1b783e1016a02a40298433141e33ca733c681253215b47e58e67230b2a84562958315593f2eafc926a9ccf4b646c1cc2b1812560c6094d6d802e1aec9d58533290e191c5e8c9bb0e0514ce00b80150d0a1a0c152849f0c9500ce1d8834b050e0a0c13f837f00620e2c1c680ab0a6600cc337840d0c561ab402f86fd11da2d5c6ce918509e62a4e3fe8e4920a22f4454940338a660d4401991fd06fe0e2c01883b116ae0d44143838d1cd633ce1098cf2806714cc1d8837f006200cc37e86ff03d60f8406582f119ef191c32485f5093d00ce1bf80310a660e2c0198b57a18a596a395c327241100ce1bf80310d061a141d88533038602ac1a8834b050e09e4141827f07160e34019868107c21cac363940f0c951cae7548de88d034edc3408d8280670ec45ab8032838706ac0f181e50e0100ce1bf80310d060d2c9a486850c9e0e341d88351050e09e4141827f07160a9401281ad1b3e18bc22e8e6707720f840ee81c300662a2c37bc91f2a762712019c6f725b2294464a8033135a02540fb8d848def282c4b48c2b19ee33b46b68cf50486341422782d90e5514ce055835107620a1c13c828304fe0dfc018838b071a1af435d85330c561bdc3898647275a34347e553adac7e16527e5c5b1042615a4679cdf32cf11c4e35e86f50b2a164c0c7920f19e51bde35d86f70c8e19144dd87031a1a1c4a4ddd05705e20f8401495ee8e271aec323828b0c8a1af43819491275615b40148027054a06b45548e0f0e26247c4e28ab7289a2ab2389cd99060a34144ab900d12851bde35d86830dee3f2c325849f004e057c0d68cf3276e360c4dd8a81138a065455b453386fe00c435d80ab07620a1c13c828304fe0e2c1c692570cde42cc356888700be19142998d9d14fe127421f8e490df23434389453386fe00c402f828704f20a0c13f838b071a14ccaac85c11b9600a40138e4920ae057c389c7131b15495e1bf9027006133ce38493b724ae1a0634089bb99e626ec019816b24564e7e4ab83bb1285495e92b8a812b6e29ea92bc9bb0e8600ca7e5c64f0d0a1bdc152802502be06b4733cd8303de383c7338a8b0d031a0448f4e67a5b23662707ca512bf235da6cccd991811360e6c18a8b150229ec4e295d3156d360e6c18c950e8630226c1cd990e86294466480331b062fba6ccca0b16da2f0460f80951b31347e8b686fc9a0b34147078d1f02d2399a76ad53f24ad37667b380472a46028c26080b91da937262cd86ec9b7b4eb49cf8fcb16e5363e6d98dc919fe36f46c7877f1bb136660ca8d98a75b566406495c0a7571bd4a368644a73b00ac712826326e9400693891b927390316062900082cf04ec0b393f8a73b0cb436f92cf04c610b413991ec885b04ec099842ca6eb1aac1445317863231ca96bc0a301d231ca967c6df297641749f852c3ac0a476c7974e338bf238ca954c4751f5142a6291853b21514a263d381172b520dca626c43b28fe370c626528385121d6c2624d4f8b7a353a87bc6492ab2440a865c32d06f243dc865526fa3da04cc09d8de9065a0ec42a6873f27f2098c11a829f1e5e4c5c1b981e923521c9a92bc6c11e5e50d48d490f30b29493e8cb82890d761a9c3235239a4722d5c70684c0a4731ab4564862b157a132290fc023011a02c4a1e87990a3e10f27d4cde9092a00aa3e7c7cf20ae506c7d48372a37f3bf46f48fe50d7a52cc24e849b0056098c11a829f1e5e0dcc39881570e760a22797cf2f285a165277ecefd1a5946ce015849d1e753bfe44f808b1bd23bfc0154233a3da1b7caa192690cde57ac1d8832d247604e4097889f1f4a1f3ca4582330052097c2ab42c196be092c018840d1c2e1aec01390b302be1f3c91a82c120ae0a0405b80c7041e4b1a5afc35316bd460e3378a8f246a415c05b876d0c564f825afc03115ee21cc509866f151e093c9348a7f208a343463f859122ee08cc315960c86231f3c337862b22fe0c44a0d802916bd45fe35694630511385e3378e17081a1ab435d941b21652f9e88792690cde2bdc53f85bb0b72458c39d86ad0c562f9c5bf5173806219bc547824b22d6452420686bb216648d482b80c70eda))) (q (ReplayFast.packedGroup 6 0x2aa42b3914f04da0a24355831916e5045e0d6862b0066000c08b832d055347b413992ce822f045c019903100060ed42b78033050259f4a3f815f288906b61da8003006640c40d6811902760d4c1a78a9305524b3c1318d5a855340c408c94af2cfa44bc3ac84a5055201e43458b72855352845549029055106b600180330a660cb48f686df2676092c127941712de02340d64533800659f401984a50ade2e0c631944487030d54007833118d218ba0d6c0b1041e06b208bc0331809000e001834f022e000c199832d02be0cc43628033076a284c1c083ab29ea023424e802b206218bc03a8cf28703000c198832d0d7e00cc1da8705227a045c199815f0d86191c29980ab2062382ca10967b1fae366208bc0030662437c08b4311a31a4182185c0b501720e0208bc003069e000c19886c30d7e1b1401983b50e0a0d34a4a8647001e1a0c9664003806640c400183530622045c0198003061649a4ab483b5295e29fc5f385b90b761f3c39d90b31b72178c550927f15590c2e6c183b50f720c2c36f9421230a0c1440795fd0f864052407c0c32c990c2e08c8d8328ce59e2001c0332062045c188803306aa10fc1da8a9d0496382c40793c714fe19bc9348b5f04e6460c8bb82130b720c2c2dd8793151e42342028e070e7642dc7aa8002901f00cc1da8355153a0c44705824f022e203c74a82132cf21f0c784480f80660ed41aa8a9d0622045c73582130c2a59e221fc24f223e10fc01190448623045c01983b51bf60c4408c81330276203c7ad86d71e9e22746ab8acf1b324f6c9a44311822e153439f803306aa33c48fc42c1989e112c4ce41178066045c08c82c12062360ca10948120ea3274ac28a328583045c08c8033076a04cc09d82c10dbe42347ad94bb081a008404580b1017608a4549862d04f6017ca4d8f68858300cc818811706a6045c099813b02322a4c6f48033076a0b0433790b306221912160c11702322a4c1da8759058204cc09d8de9076a27947d286c7005251e481e8c7d141e191414f85b722c61ed431785178a2e01e423c4c7d913e57fc32549e58d7a04cc09d8de90c5e27942b3802908e24eac2ec42c1913a4f74567411780660d5411b811705820e0c427d20725191ee680e89ac858300cc08b8355049e092c13994bb003e445a08bc033076a0d5408b9031153a08dc01982c11c16335c7078d9903ee35b208bc03306aa09cc140824f049608dc1da8c7d0426522c36b960903861e0408b94fd0f721ec442787bc822f0d54127824b076a58a408b8fa4a91700cca43c6030bfe103c2f288df16f131f6a438c7d081a40c431754878ade11c478880b116e552065f48bd32b062f62a3dc3f11ada57e2707d207134d382e7078968894b129402f4dada4b236b20d6c0b1017a0c6c0d64dada9fa1fdc436884f109935fe6d68e0b1afd38de5198a3d0a8238daa33d3492242516e5c78aef17b151665ad8a7b173618ec5d75447971e32c4556844917b150ce83a8c12a85f42944c7542da06e572aa12c9831332268488289aa8e9f105c3a754219306269cac1898ea83709b4ac49646a8271f0c5228e851479504655b8e85157d502656789689aaf355c53d53dd90be36649edc7c325754f3e20e93c92562293a9e4c1f70f21185670793491b321f0c6d98e1b012a18529e3c8732787212c2d8935b2972142c2c993b7ac32466a9d6ce0f03ee3f5cacd8c9d19064ed45ec4fd7824235fc3ac80951fad4d265e98aef170d4a665058c091782307c9da8c30a3bf07dc6cc5039938a293c9c98a4ca03b29440fb96689de30eec5404e0f9516282c604961318252b3e48f8983120e2b3c4d04d9993de2bbc4fd4c7599ce32545288cc9276a2fba019c351006525e66188c09184a441460f456b8b6e0f82154caa9055236e2252d3d9255e23342f38ce0815330d44bc8c2a80670ed41bf8031015218ac02f8033050e0e2c1c684a51c9210dc7268d5d18ea05b40b48f1722523a62252c0a90c560ec4019828707160e341bf84a5042647f4b3e8df302be0444a3f856a894b02a431583b100660dfc0188d990b6247e425291de9b330d2c1d88033071a02a41c5967d06fe00c4315805f050e31f45ab95511b3237ca6ced01d212e1bfa6ccd5cb20722fac682c40f1c8931f635e85688e274a9467040a9876a02a2340c9a1120e4e7c833442b83ba1c020d6c0bd017e1fdc3e98891102e238c474868f1de102a61d88033050e0dfc018838b071a0d2c0d680a923fa33cc9a4920f1a1a04442ca40a9815231f20d6c28704f20a0c13f81ad085616c46a485db2ac62aa4389937888570a1c141827f19ae36740128013055602ac2158d0d2b2d10ae21593b6835b06b4b12961d204d06b631785690ade1b042a7855108664a640af81ad1a0a08d401594fd0d0134160d6815f2532407415490970e062aa4707859b1a0a36645454d05a75a34149cf86f6a75b0c145508ac722262ada019c3b500654d260af8cf2913b22745454e179c2e1bde91586f6815302a495fc96916da307c82c8c24815302a448f8a7b156e416455f40a98152403a935c69b25b254c282bcbef135a30d45778bb28e0b0a9482b80c701961a143825257a456385e70b8d6c9ccf0a9482b87eb018e032c382ce090e09385e3e1939e9b3b057c66b8d83085735b421581ef07d63672215d22b0856) (q (ReplayFast.packedGroup 6 0x3134115400f99ae315c8c28fcd201d000e0199031076a000c007813901ee18ac019805f086e53fa07bc0f70006003c09c8119035a17d4b3887bb24d61944b4f41ad81ee000c01981ad065a1b7c846964f094a42620d6c0f70006003c09c8e2b0c2903de1da80f682e719bc68f954281ef06b4001800f026a00cc0b980f7087e097c8b5823284bf1b7c196812f027204d401982a9069a236c7cc40f782e6000c007812f026a00cc07b866f24d245cc44f8eff1bd2402c14f825f0c8903de0b98003001e04e438287bb240e08dc0978135027238ac1a68de900f6046401987910bea59c4935864f113e1914805830d080a0a2407b84788f7732ac8528c908f2358ac200849d29651c160b98003001e04e442a82a882e7000c0078139025e04d40b9832d0dbe0d347ed417382e618ac382800302e601ec0078139026a04bc08c80330bea59c4389920724d6193c3c88237113e402cb134791825e04e409a8029066217dc81d86c72756227c5e886448e272fa45268cc32ba62ea2382c1730006003c09c811900660eac23bc23706db0db423b463d9f8232522e1ccc914a232545658bef012a06546cd44778c021acc2f2856119550eae315812f026a01ec295830d113e1a1434195b5004226da186c08b201637a418641738006003c09a812f006618bc206866f22e61aec322889f13761c0c9d5802902e5006695284b11921003e0018033001e0eac8f6801917fa40c411b838f86da5a6a00cc38f0c56000c1d586df00660cb4846838f001e0ed431684a52bf647c4ac9903700310e3e001800f07560cb436f923b006647b4125838f046e40c4b4e805e871f00cc1da838f094a25ba1d5c033206218f4315863d0006003c2e18bfd076a017c21b8e49075611dc11b94171efa326465744778006003c0198bfd00be392421b83550d8a1afc1998b4529ea11645bb847b17d60a1423b8fc50e250eae0198003001e170c5fe805f07560d5411b969c8d174c9ca23463d8066000c00785c317fa0ed4317807b1c5617d49ec94470b7208dc211969a8b7320fc1da83550d7e0cc4199941b24ba0a240b1913f030616e48158d368b87003c1da863d0c52170c3159299288e14fc9cd855c8c7b003c01983b50b8640c430ad29918ea511c81c93d928b2108c9528be92ba6330a2e1c00f076a000c1c784a5237110fe4398e94801f00cc1da800f0dbe000c72391ed049648ec1968a771fc23e941a6c8c311be560c45a400f806640c40074271ab2650b2007c271001e00cc0018231055201ec41f834d0b86093c8f8929b087e41148159593004e446422d80f514d917d660490a51825170e1da83550d8a1afc36183310666506ca4a925d0512126c0b1913f283a34dc0c1434d8006003c138803304620aa403d834d0b1f08dc301836da40e163a1a6c3b506aa1afc361833128360c2c186c63d05110aa621b805f0a62170a138c033000608c473580330006003c8188231076a18bc03d91f125360834105925902c600940138333223e0d54aae82710d76399c50786490b6a1a144db4271861a191434290a684630ed4509917306a9003e8fe8033000635141da800f1426000c1c7862e801f0ed41aa824b049e003c3828231022f1b042fa843b0ad9003e35e86bb0ada51fc6e1864b0c8a1a1491a4003806640c41388003001e045c19686df04ea55a41da81192c9e084c0199409259e43ac009804110be0db4a504275aace44ccaa242718006045c19680330551045e019903104e2045c1da8213023252bca04889d1aae36649a487c30f2109c60199031076a003c08b821323fa59e430a875b0156004c3dd4117801e000c9e1400f806640c41a6800f0dbe000c1968117045355a440241178006003c1da84a5069a52bc08c86df00660cb49238117042604cc09d94bb04c608a49fc913321f259f4345885f06da18ac40794a1151609c413a8db890bf1b7c1bb90f30e01203e3e1805f1e2e3c8c78f8db3282612bc22f8cfd19151a2eb3e80a90f86504ca0881c1012a32546488bd3284e324a252c8e30fee21b440b88b510ce23221a6c033001e0cb4252400f801e045c001803320620464a1283b512f24f743ac400f822e000c019800f20624a64a128d992526516a007c033022e000c34586290c5a1b5cb2f805f0a620c2c007824b0502002ca3f949b069a42f2007c6d70c520ed41aa83312836003c0a6828924ba4634996468b80660ed410992991aae59f46cc87c3269202546028a9d1b51045e08b81ad806640c208bc117000600cc0d6832d0dbe4b3c131868b100b443c719468b835a0cb401984a580060aa20d6c117000606b408c83b52cfa4a6442f9121288d06b608b8003076a59f494c9447035a335c315843700be4e6c5328e36835b4a64a23967d20724eb40fb81212239045e0018033206206b41da967d0c56017c08b84a5065a1b7c967908d2676543caa88263065a09eca57868b019a083c40287f7102e4f2445a468b816214bc9fc90f90015129608b8119035a18ac02f80332062000c1da967d10be10742528533846e5a6a252c117069e045c08c80332062000c0d683b52cfa18ac3ac9299295e04ec2999551175a40c408c885f152618ac02f93cf094a2aa4ae594790b6e310c5f545338c56017c81886bd094a518c823807d0bba0c6437a8eae894b046442f862b279e) (ReplayFast.packedGroup 6 0x95400c434d865e33bc337802f27fd0cbe017830d99ae09d400cc019286509d6a3d86f723be4e7a12ac68128f6385cac5422d80020e2c1bf822d0c56017c1a8856f0ad247f421a86bd02022d5c12a821306161a0403e8df284ab372c57d422d800218bc1a89202843725dc92b8c4f184a3a1460f410192d22db46158c1f0da6053c22591908067022404380b101761fdc1078254805f35242d8884b0d7a57040ec85948033282c4b481211825000e9f9925080030ec400c862d020204640018001006600bc196822d043609d423b8001045a00cc001802f065a040410d827500320ed4865826305d21b04186923b069a3f92186c1190c560cbc0f08da30dde41d49f942e9a9664334363421b8202046410d823706da040400086bd296608b417483ff11b1086e00081010d7a52cc116847b00060ed410d8fb30f76433c6588a4f1926440456342e9a966128499480c9028e165210dc0030202000435e94b308f61b241da822d295e046400c8bfd2c3a559c1099409005243bc44e82ab0f860ba410d8edf1de636ac37882b51f5e433c563421b9e5e41c4063821a85d30ba41e093c5213508b60808353020200cc001802f065a0ed400080f7061a00648658267079a0ddc1c78105065a52cc3638ed504590f361da82671e5e0e3e360838e861b04041a981010066000c00080f7005e0ed435e94b309361aec00c830d071e0dcc8d481050e62165414490f303d21714315941d20210e3e31581ac861b1aec35e953d1e5d04060198003005e47b4080823700020c341c741018066000c01791ed04e600cc00180010202100c8d4802f23da0c341da824f04960cb41e68375287616541dc90450b36055419781e10de1100e01791ed049e092c196837906ee099c96141018066000c01791ed00020c341da824f04961af435d86c9287641140809657235205542ca832f0b361bc49f990a508050406961810129dd0c366fd8070827f46a40ac930e81ef00bc2a68dfb02721cfc0998e2524dd00660198003005e4ad407b830d0456163c299858f01ee04fc0978119061a00cc001802f000208ac91d832d0bea098c13392c300320ddc8d4947124461b1c461853d0ac1006613382630c5e1af4a59943b08f600ac24c8695220613cc11580188beb00cc001802f000203dc186822b0c5e04fc86586bd296650ec23d85f506e646a439881570b2a0a24274873a8beb3cbc17c82eb0d5a13cc00c458f81ee0c342c780f7027e04bc0198003005e0004186923b065a46fc317443f8e620dca1e6d1db2c0a4f5a186cbfd000103de07b8437045604fc08c910f08ae3f8c2b182f79956112c629413f81ee00cc001802f0b1e47b207bc0012d2a00042a6800301ee0bdc2b6412b97d2293483d8cc2801f0cb48f6824b049e25ba000c033000600bc95a800f00060c34315800300660ed40078001023204fc18682d11b4604ac6c1807b1a0a3edc31e926b0d3613cc855430d861a391209fc00f076a1294000813b027e092c7888003001e04fc11b830d2d350e0e7c985d8827f04fc315800f00060f34186838319a216f47f34383800600cc01783b5001e1294000813f079a0e0c13183988707000409c813b0066000c007931700fa4dd45b9430d87060784186841d19224684649430d83c231541864403a7f630221e6c00f1a090e0e64b8c7b119a3392174cce918620f045f6413f8066000c0178001027604e4099800f076a1294196862f05d23c42000c033000600bc1c1800f0066000c01791ed027e000431582372d3608ae7248f94800300cc001802f001e47b41da84a5049e092c11b8001081e5a6a09fc00f0066000c01791ed046e0e3c0198003005e0ed48f6800f094a093c1258d5a801f003c31683cd023208ac23b800f0c5600cc001802f076a08ac201800f079a0464095923b025e37a40d6905b20223344b388fb325de1eea095cd83065e1ee475993bb0cb24b64540400f879a0d4c0198003005e0ed41e6811904560cb409580150026005ca9f80410f9e0e0caa48437065e0784007924f21ee193c3528beb0619003e0078d82825700cc001802f070600cc001802f076a08ac1e68119065a100c3178887027e04bc6f4812b0f9e00ac9f4889f2266193c364830d1c925992095c02f04c6432c3648403027e04bc6f48029023204ac398828506e6515c1dc849f0c8a193cb328e490ce104ae017826300520ed4201813f025e37a421b9441295e0464144939d0d4e191424f946d0bb23344ac9966517d6570c095413f805e51041da94af06ae55a4887813f0f9e041421f86bb286a432c9f6826721ee443403e93bf0d4a57dc6a7443fa1b24fa2007cdbd001d100e477886d112256ac46443cd845600cc001802f065a47b4127858f0db609cc1bc83750202079c1f380cb05f2227ca978648845708ac3158033000600bc2018139027604cc23a8de904560f341258f10879b04e40998033005e0ed419683cc880700cc001802f04bf47b4125824f141908ae0198003005e0cb407b8133027204ec23a8de904564fc436382631d2d08ae0198003005e0ed411580f7027604e409984751bd21af412f84030acd0c3663d92f118b9097e8a785668457000c07b813b006600bc09c813308ea37a4017832d076a06b49f886db0c5d06b613182672cd903de019802f076a47b4125824f12e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed469681ad092a38940aa928880eb003c018837f0002376c41e402f82b25424137400f876a003a00cc66f24d25674b1d400f801e08b4017832d211a1b7c000801900ea02a408087af168a0d4c114812f026a08c490f873b0056098c7e842298dbe43ac009804f008e217c26484c707be149c85c4101845a006401786df001e000403a80a9065a491c114812f026a0d4c08042318dbe365a080c6df065a487c315915b020200ac899952528dd040601482631bb208d2054c32d000204e4099919704c610b203ac32d211a1b7c33792692a860f7c054959d0466440c1bd8378801f08b4017832d0dbe000400c91ed0496093c03a800e815319bc934959d151d01d657b87af1ef617e490f9222801f00bc11691ed049e092c00c86df065a00040e180a9001e18ac8ad805f2aa25a3ca918f672266131a007c6df065a18ac02f955100ea003c04387f711be555416f40a98cde02a203ad1ed0002148c800866f151d00be00c862b005e046400c800100ea2bdc08086912af6017a03ac02f023201d40808380805f04040178019045a08c434882718c5608ba080c02f027247f40178001045a006409c810102cf341441e410180022504337824b015345245474075805e000400c822d0c56148c42b92712372148c03a85d9069e16dc2da873b0d5a19bc37a935128dd01d6291823100ea52aca8e875b0152009c00b92c911a102a682084a71556032c33c937880eb49c48dc852300ea009c1ff84c50eb656844684075887a56541279041094e40d41aa402f803218ac00080a90f5e00bc03a822d058102a60178075003218ac1bb40758032000403a8af71a0a236203ac0a9225e04640178019000218ac116805f0426040454981670052115c03a8271081e4d54a5089071286574c4cc4271a54a1c4a054c02f042608b4602856904961af4b14941b1b5900be00c802f0002148c57d8b730cde0c64757407597d22d6c745895680330ed400c8075045a0cb484686df000202a43d78271023204bc09c862f0556389415242aba0ea230a152c139025e00043d7923b065a00ac1318fd1152e103c7cc8e4484e3006403a80a900021ebc36f822d04e20a94a1d88c3287a14f499842a5a3da092c196923b0002488c7128eed20b909c68f6824b0dbe0cb40008f771ef502a61168075065a423436f8019015204e4152823704e10a9600c80a9027201d408c822d054a0d4409c8119065a423436f82ab081e559441588c32bf50aae00096450c5d0a9608c82e8815308b403a832d211a1b7c00c91ed046e02a4138c271054a481c5268cc3170a334a152d20711be32acafd822f9c42017a054c22d23da092c00c832d2476391c7ae88e3102e237c436942711d101d61178237000201d43d78019015204bc7128da7054902a6117823701520a969cb8271054a481c67142a5a40e29345d48ac519a60eec182929c84e3481c5f440a9845e093c125823700ea00640008da717fa2c048ed80a928ea483ca23969b083e4a6c02f422f803208bc08c8001045a04ac03a943305d241d45c78d53288d08be03a8019045a0a948dd85b880eb09c408c822f00ea08dc155422f9516282c5b68c2b1782307c1938195240e498c0df407584e20464117807507030ba41a8c331066741d45194331a0ea0cbe64e8b8519490ba683a8bd880eb09c41178019045a01d402f832f05d101d608c8001075641342078074865f1c4c02f8b71254a107c5ec8b8f2ba63272138c271046e0aac9cb4271865e006411683550d7e0cc419982710c5e01ec92e96a6865f08bc00c822d00020a9411b824f065e147494085d9259216d4214845b2cc6103c301432f80be0aac174ce2118250aae9038712854b00041aa8331066618bc28e838f0a561e642188dc2845f00647008000825704e4602407590561a4200cc0190dbe0cb4116800100ea08dc125824f0256213c76587af1e1e17e446a9222825701d41168019065a1b7c0008ddb107a04cc8b24075845a0064196908d0dbe00048f6811900ea55a488782a502563b2c17485f921d614f444c80470abe2a5c6dc8aac8257443c08c86df20761b1c2f18cd70bfa103c54b822f042641d409593d3182508be36f933b06f656f408c812ba0ea304c5198aad131e0c141f64075803208b48f6811900023de46fd8a92803308b4000832f20ae0d44095862f045e23541558075046e006496c864f18b259fa155c1192ad244bcac782ab20ea32bc4c7965d1d0501d600087af06aa1b141998f0d29ea01d42188053080a12ec23c422f861a04ae197822d000208bc11b824b02561ebc6fd93f923f904ae2ff94870bca0464615899d025508be000822f11ba18ba117c22d065e301409d800120ae0d44317842f257e000496c900f0c9e13cc26084c90eb62b241e680a3051200a411780b91912129a197c381065d0f363ad8ac9008e0a24b4880a2871f00041aa86bf066237f4a0d875b051203a45ed918d0dfd0e060008381049e18bc1c79202870308b40008381027618bc1c7c42f2c9637f2160c45705810d466ab8a8a8583084cb2c8f0905823eea116c3b504590d365278cc7196251344d5422d845a0e2c1bf8001069a084c1b6862b00be0ddc3d7845706a20e3c6158c4f1ac10e3e340945b0f86289c6cc43778426017c080868128b61f0c6cc841f02423c5c7668e1a86db) (ReplayFast.packedGroup 6 0x45e406582f91e8101c600780010152187c0388119070101c6038803323da0004134802f0dba1a24054800f01570314312824b24760cb41da80010dba017c8ad8c6b24c25a3c8bc802b2a46102c26340a9805e01c491d832d076a003c0198001027218948f6861f04963d748b49261094901c61da807100eb000403a86910c4a08ba03acaf9000101c6019802f02720ed4000800f112e01c40448087016202f4a7e87f7112255540ac4071806600bc0078d45027201c45bf8001112e01d4aa08c750a62400c7e14075805e04e40199629001e35141da80010dba0d54363824f0d1a0c2c0e18b791d5251fc89f85bf09c6568a038c3b510420002017c00f0066000401780310b7a334419686e104d245bc1ba9197035e079cb028027020a044408783e723ca17bc06582f92a2a01c47c1834c805f00cc00086dd005e0cb4134916f29764fc4082812a805f003c000889700ea003e0198001001e0cb4370826906ea00bc054816724761a2405590cb2c0a092c8ed883a8157369cb268d010cfa593a054c02f0002003c370832d006609a41ba916f03ce059c91d86890152432cb0283e71c4a1a3417c84090c3102a600080ab0c3e02a2055c001001e09a4019832d22de1b841ba802f02ce1a240c3956d211a0ed454588911782307c61880ab0c763022054c00f00660ed400086e1065a09a48b78375005e059c3448187248e55b4846923b035e02a405580b10fee205c43688e3119223a48c68195051a0c1475f40ab83ce45f476793ca815309a437084a5015620ec34685570802101c31286190456017c32780a90b85061e2f7867d06d23adc203855682cf000400786e1065a00cc134837522de079c9f8812f86f604ae8f68237173d00be0078033005e04e42b790c123d900be00780010dc20cb4019826906ea45bc0f393f106f61b048f690c10ad9003e007800100620ed4017834315f204ac5458a0b16da2f0460f87e5186104ae30f8af91f96511c0958167256604ba0b3c6a1149e574c663412b95023884182805f07ea07bc940402f800200c41da8af90c3e00cc01791b90256205c436889111d2238c11b94bc82b30c6c708402f800200c436e9145001e0ed457c96250386367430f8033005e103c41e81190eb20564505896916da2f0460f8c31032a397a0acc2751f9504fe000868d0dba544c363824b255504d633e94c510ea4cf414c856a801f0ed4007402fa56230c45f686a115de26aa007c00100623854007956d0dba00ba007c0010062385494c84a5001e46e49ec868b025d003e00080310c3e003a097c62500bd00ce1a5803281531a6c95884ff192500ce000861f06fe00cc1c58031000202a409787af026a0ed41b641358a9a47f46fd922927f104be1bf803307160ed482b8255181230946279368818b189415440a986fe00cc1c58075876a086c82b40338002187c13f800106fe00c41a1837f076a0e2c186837f0062000436e81c300ea0ed457c8d9d0716451401980a90ade159c1cc86c104c902a60008435015204cc38340a98ad2474c1328c3a806700cc549407580020dfc1c58031076a003eab686dd1c2a003c017c5b10a165294aaf400fa53209d463a4001801e4ad4000400f80020e34818803080073b3c2624001876204fc1a9813f02320564054802f001e00c41da832d06fe00040b382e90666000c0978135066259bc13190cb0d7608d403a80c482cf0ed4000862b02ce04d40d6413f82b202a4000802f001e00c41da832d06fe47b4125824f243e06b40f081ed2cde476c09f818718fd07b666894dd0b9a13cc54793e501461e64275882283c306b490f827304261de462381e12cde476c09f8c7f06e6063c0d087e31f7a0a042798cfd1ba107860f0834d251a197ca9041ada62e4b5c315894882b305641a9815901520004017800f00620ed4196837f035a04bc09a91bf243e51047d48de90052098c11a90cb053e48e4364851f0a46548c9ce959d0b7a3344398904703da570c1dc9072835b02a4017800f006205641da837f0002563caa6862b02cf3b34b20415981520004017800f00620cb41bf83b523da092c127862b157a487c7d490a910e2553207bc44b12f502a6054835301ee003c018837f02ce0002054c0f7001e00c41da802f000218ac196837f06ae47b4099813b027202a435d8159035a08a41338371045a1ebc6fd93f8845b510411691030a46548c1098d4e845b4f9434a86a50f32032487d422985124dd418c8ac90f32370c26441ad84c603120acc13902762eb47c240f7801e00c41da802f000218ac196837f02b204cc09d813901ee11d49548de91ea2092c13182350d921e540d6917f0d560e0c10985bd19a2333c79341ad8d4a1904353928282b3003c018837f04bd04062258c7a805f003c018802f06fe3f2203ad097087d000e3bc9075000500be000800f00620ed41bf802f023201d4080812f026a1d4469681ad092a38947d4905b0c5e404403d82892cc2409454b840f1a060ba4199882b065d040608c958f19ae1de475992ef0cb23e1c96c943280eb0004018837f076a04e4099813b08ea1d44954824b1f1d00be007803106fe0ed400091ed049601d40178ecb092e0bcc36086bb28763bb2017c075001e00c41bf91ed049e092c11b832d109e040436086bb18a200bc50d410180620dfc8f68001065a)) (q (ReplayFast.packedGroup 6 0x9043e747d98d364ce431a47d1a51e114a3e7c00115b51f0e28e95ac8f8302dc05a83e08f7707740ef8d6a8813102491047b99a7e3e042308f7c8f433c5c78f84611a4d1e7682493e08f2b458422c8e052ba11d6e00995768d534f04746468982d23a7229bc0b722e111d63cf8a0e85ef116422b80b9280d0816066911903ba54b20e2cdcf19f211846e6410d88a2115a07ece411a0e118471f40f785b2071201fc97d089626a2018c10d00be00fc30f86230062084c78484751c421a2201fc10d00be00fc07e86df01ee1a2cb2f804d0082013c144800b0d52081207ec10d0dbe00fc8188e4302a610447dd856901f9043608686232a9a0bdc29b80dc85ef188c17b410d821a57c407b468baa6a04f4760923c821b57c4aa6810d080e3eea01fc2690eb618a401f86df0f2a10468b092370df903de07b953508ae3eea17bd54d23fa104201fc27b0eb618a4134803e821b47f472180fd8d160bda01fc2132a9e03dc7848fbb189e04348b0923708ae00fca00953501fa0fba3cac0f71f751a2e345844b299503de1098f09189e1f0c07b899c8f23190c169477987ae0eda3adc2692be218ba338c4e50d251046a668e42806317d401841c5882e122a0aed4cf123d054e35e867081fb3a3c6a68357288a390c20880fd02a504460ae811102e215a2086c1c7038a3a3c0868ec88eb301f40a694d08ea3166c507468386120b4a1d6c51d0bb20eb4afb86830b8d101e8b0840508ae101c2c9473f880a38149d284c086f70dec2b747138b3a1c4a39bd59d09891cc627e93008e27150444d42b5856a3dba383c40f2111187612894730c391c1629188228def14f472946a79956049c52646a1955a049c4e243398d8a0ce47b887c088a354d42284695938a047c48f4691832a2caa346c19521b51a2e98c8b048d13263c65281f914651a16087905d02b919b6a9a915488eb1b8423a826905e619b461d802b0a6e15a2124c33704911a0e05c84910a261e62340d203108610fa338c6c10d8a4fc229bc339020a14da336c0131ee21b148cb463d83d62aaa31dc50725f11866024952286d7410c1b584c6892b1b7c24a46158a36573435645f5988a336c66e8c7684930924af345c3a3d6340c77d9477265607943da4101820233922dcc6df1af610322c7c44b192115ae9588603254a27641208ac08aaf09043c49381069114de134916e8a6706c4876452b8dbe0f5c5fc4511892e14ec28890d10d8251dc8f581e52325148605c85212ce9130e71d89d880e70f7cace405380e6014a252c0a1086237f2011c011004610f4a1e449b81960be4229861880a7028409b843500a5126693389d8892b0f5c3d64477811656ea23ac025066e098c8cb443fa1021cdc901442d987637d2214c0450879102e5f18fa688073d1432243ff8912191c151802a87db00cca7443dd8516530a1e6c0a108790b3e291866d1c7106869388523092e14ec262804b013e0b3c16486ad2afa3cec0d0910c855349a433788bf1a061b0435d82a92a850eb628e842f0bb2159c2b785e11c6a437426143ab8d422ec21ccc54d29d50e3e026914b02790c2e19d830a845f1b04117438dac861a6a1c5c6df2bf602dc1c0d33b0dbe00cc37e87930b6a53021bfc54d0a1e4e421bcc6df0cfa09a4312825a86ef14f42b443758dbe35ea1aac6df267619bc934835486e315348e8963886db17bc8314355abd6229437e43538afe408209ac86502690d4614593d0869f18ac02f434d848256421a5c5e50cb2182a199c5e50f390cc64bf896c865f388c4b8432d81e214d2186c5691ee2159ca3f813c861717dcac642f38a9e1f42174cf2b1e11040e93891bc80b3016408142df8002450a160c04710290aae01d8d7485530eb48989078854b09cca0642a1a72a47f214ed651218d09d624089d884df19f499e42659bf61534831425f82e243cc2ed42558fb21782127d28b268e193c5d2424ba1c250d2119c53f223508c6b038644845f40f4322422d81964212114d61723fa23641ff95668437086c8fc422788e21762110d56d0cfa1b74ae788ed2599086ea9a956684131394ae641ed892e340c14e90d109e2032454641e785b60fac10441e196ba112c5aa41af83ca03320c6c20b041a443206cc18d01b206220d6c4971a06434465984e50f31061e15b8dde8037087420b801a82cf02d429b41598d4a2faa0abceb1099104fe5e9848117bd04ee76780031892178209cc3df298104ce1ee8700825f425486482208257558c3d085e0818b26642408982815719bc77f40a987b20a8489640758df21bec4524071844e463a019c6850d060332018c5311f8500be9268bc2801f1b543688ba880030ec40008623000200cc007802f00e200c419686e104d245bc1ba81e72c0a0f9c06582f900ea3d048bc4075865a45bc370837503ce05740868555261d01c6000861f00e20cb403a800f005e02a4019800104d21b74344923b01560464062824b05564b92062c32d000209a484683b50dba3f4431282a92aca2a5a055c00104d21b7434480ab23d902a6000854d1bf645e203ac03300e20cb4000826922de1b741ba81e7025e043a038c3b500ea0ed401791fd005e153400086dd00e22c0c6fd81330276551409f8f0d0f5e18948f44071805e3754000402f80660004017807100620cb4370826922de352c0ab960507ce) (q (ReplayFast.packedGroup 6 0x1f34a3984c909e6122a074c3a907660e9c05183b1002e187c315827d04e606942a68d1d270e35bc2cc81ed074a03a435282fb2b3903a607486f5151d06960d28abb09810ea605183b30762005c00e95db1756164c35e83a50e02069430f80e8834b147c55d8619098d028e051809d0349068e98d83ae813b125c77e957d2a8e192446181a30ce64434ace809c874f00446fd921e81d313143cc80e92851069630f83a9034a1304207862904c34a941b841a58c5218ac1d480a30d561a942498765074e37ec2a6959d0b320f640d282fb04c20bcca6c43a78a4613cc011959d07b24e141d344938a461a94355852709e618a430f8f010916166c2cb81a31a4a567441083a527aa09e417d448b8b9a53721d4c0a3076202342478493003a164421e83a9002a0cec922881511c607ac39d86ad0a4656741ec9192887b007404686bf075e07ac37c873b0c3e238c356852323250ea630f90cd0762007471a8493091e023423d86c7066a0cf43e483a9086a23621d4c629001e166c1d485230b6216cc39d86ad0c9e426c3768ce8875318a431583a709e60ea45278c311c5a33621d4d09b0c9e227435643a7887a173463340a38146125c24985151c6a0e9c30f83a90d8e49342fc43a98766028c24b848f0752145471a83a30b8a0ec4314862b0c3e166c15394750dea017c35684f30972236421ec5cd1c42122a153c48f092e445435685230ffa12e425d84f31c6a166c33591930dc6031c0f48373054e0e1400a80251f3a4b4c703843c8b8b18a430f866b01164c1439d8283249a16ec0f48d808a2b0ec400e443d887a173451592e3148110f62e68a1481470e8c1d485990a9a154c05184c5098e148c28f8515087a00542e240a387660ea41d188bb01461e6400a85230a2a171635285990d821af42cb8d030dfe4b6c06385c491770ea42cc854d0d7a0e9c293862b28dd22e661b8cdf03fa294a2bcc185258d13460008ad885cf1b342d1853f211e41d498086ed0de2072407084d105ce54442bc43ad91ba0eb2443cadd0b522b4a0a8c151110d1d760238f528e1718a44984073abd61ab40398792802f00a400b82508c1b2da46a840a78c1a328400080a7162d18363118ca4814f029c651848b8c523292053cc0d26be4a941208aa716623294053848b07662f5a245c245047a179445c88bb21d218b462584131456046c385875d09161b4430640a7a6be0914120831f0da649e44a08bd70776454c1f783f106ba0c1c0d880a692830ecc5534499a6be1262099c133227d238e27886fb28151dc62eb93e0801300244ea877091b7528c2de47878afe129a3aac57f0b81080e06f82028e331c643aa83f68217050409e810b0acd1c863c387210f2d23564c381fd11f5208e36b89b922da1bfa188cbdb0621085e3dd8216891b1234ae88822886310c44cf42cd859a5a123f1c3c10fc51ed668587b51c111c6e38d8d0891a337ac5a3489d850609dc00248898dd617421b8c37117d20ecc0008b3d274e4d7a353c1f70a910dc6615837117520eec52688e3149a30ac1b88ba9113a3394adb818f032a330ca3a86bd1a910dc6526888919c2227467286df00022cf419088d119220d1c08c86a71282334c1b88569198614f4a7c48d191b623544688cd3128322746728a4d1856245683383b9215a237e2cd8e2c91ab29340008b3d064249b41a38cab0232378a444ca4d11120ee444e8ce500022cf461588df20ce334c1c09277134e0834425868d198522264448001167a0c8452691cb031e0654661926d068e32ac08c81b50a9a47e42cc9477081e11ec25a8c90911330ac4448a4d11aa238e8338cd291ab227467286df2bca1c0445f8cc291130a2c1cb8c2b113a339436f88db00022cf4526888919a6434c965823705fa3e8a444c89d19ca235438088891985236e0008b3d274e434a46ac89d19ca30ac1dc83bb2bca2ea244ec8d5113923461d988db11a20ee46158be907760f045d48ce52bca19bc8568cc319c214342a18c9129f2293246dc8d1077230ac1d98be907760f045d4879319c9234646888db19560ecc47183b51679238e5f48a4d0c9e436c0c7819519861c9c2a694750b361bcc67248db949a000459e8ebb07662fa2468c3b3062a2fa435684f30a52148c6368c9100022cf420e88d091ab29348d38c2a91a30c846488c2b149a0fc4b0a84b6918706948d948bf8b365172452c6370d6a0d1a44ec0011679226e366865325e1226625c85c10e3e453c21b947f258a47f244bc9ef024e2e3a448cb5d2799221e2c8946c90e3138ca2142f786ae05940a7819b1d3a0a1c89481751abe3c7c0b68e508337117417b93a508ae3814013815f0335097613f828304f20a1c7a48f9b1abe3d94a58830504b9219e00a949c90cb15fc2de485f8282500c48a8e4290ab1a8453346cf8d9e31da04dc1fb01351b3e02f8c7910aa1b3c8728c648d9f2ffc36792b516f91b3e02f8c790d9e30e442ac05f18f24ad45be83c717fd213e1c38ab4907f0f5c37f449b85ea126a41ed56d26765764066483b939a2c12415d43715c920867998c36902b0cf41d7480f80ba0214269872e900b0b6424542cd82ca0b344ce81f9184110c650481f92b16308a024c51f03da10c402484c883db08940008250835b07b40d647e5a1d22d6a1a8c6b506a255fa3f1c65325d21bcc2c0917a8f9f) (ReplayFast.packedGroup 6 0x1ba42e48f010dda2c9c329907d0b86188c2a68717175e143c2f945c3a0fa168c36686ed0ca62c9c0d685c311c20b9c65845c38c461446a1f81ad0d2e168c36686ed0ca630ba0d6c4a306fe06b4326943f0b861a5c37485c911ba14442079053181d193642b8621035b215c0d68623094650fc2e1d399183106b642b837f0d2e0e5437485c9092e170c0d686c123d61f3c995902d09e21e6426282c90c91170e24b85ef0cfe1b642e186c50a9a51bc29c89f10c99215e1bf84a306e2215c43095e10c9e1eaa430c5a3273241fc62e4857894617e2425d0db036243a21bfc84b09460dfca1f8621180d212e425862306ff22cc2d186970b92128c593939906e22e1c643907d13060b9c641837f0bea1732425c84b094630fa425c5a320fd20fe1f1889110411f066d88d428f7b009400f85f30eb50b5e16b821f244d155e4a380010f82255c3de8557094224da2abc7c10676155c8c589588f83255c31687c100020974410883f048238643018119081e107c2b7894c907f255c314803f12a91f064a588210f82255c314824f12a91f064a5934d12a5155e4ab85570c5225522abc7c11042155c710894c8aaf1f04410883f0676040c4a789570f7a00048e6854304ba166c425894b0aae00fa425c94f203e093c4a945338a663a1241fc9570c5a20fc4aa89570dae4604410483f8c52255a3e0c62d12ad1e16510825c872700041c944bb9fd615cc74f44278ca24a44952909b0d3614fc2a184270f09122e085856e86a3351c6de403f907e00fc1d98351256a0f8a1a8c6230766208481883870f820d0408186d7050609fc5b984f30a26122c2db86fb0f6a0b4c050878d0976042c324856f10961a6c9528651083e262a01fc83f06a240c401f484b92a2262475d8900807f0ecc311873f2be225144108fa7007e36ec6f0893f101619ca1a8c83f07660e1c425894510420a1c31187951b16103c4a292b1254a17f44a8896513520d444d2484b8dae040c8308d6b26ae193c2db828304fe212c04f889316e5212e16995390a4a1ed241fc8210c52247431192b51236243418f86d10bca0ccc49081031ffe245a414c27f10b1208641488210d9d20a64bd895b1052017c4be862303aa25d2414d2b512752086314897a8f9f125c46d91ea8f9b54d45864673878e279c1f883070ce51f26554935b0a46077c2e38d3716e604ec24b8c728407072410140d5820603523b8c0f50ee11d9636f883e8cff19fca8c425f808e592a082c10504bd01d62db807482af50f40ab475d8dbe4f9a385c11f25411be6190921121d204648fe939918b919ce18f8ef5108247fc82a84dd0396218a127d2af083a178c127450b8a1619cc59746e387660cea2d8c3df18b5142e2f285b106761b8c57e92a5081e107c0538b350da2236459185430a162b5435c45b1876616c2371c62d166916c657585b1166619cc5978a610dc61be47a18b368df356e459a46e395d616c45998a6111e61d0a339c623166916c63148b348a1720a453b84a1870e18b4018434384820c1415f8349036e1d0a19dcbe50c5a2f94000833b070e218453b80308677188c3168bc717c200045708b53254a103c20f80a7271615ba176cceb078230d216ac9011212378448241038686040a14eca7b1de22a2a081c84b05aa16c414e887302061b5c7188d6b0f7644fc00b83a50a15040e14e88730b62000417681dd067623b435e859328ea00743e083e10196040c107433b85da0cec14e4103803a040c9db433b83ba000443985b105f20f841d28baa85db000414e88730b621c0438182ed0d7a19e433d859328ea364400e80e71ae20edc169823724ce0cea14ecda70b62128438087030d7a164ca3a81d90ce600cc42b8d6b03b21c0c23d864f0c5e147414e83b32136339c56392d9186119ce2d89454894316c46fc8da70b62128468785d88943077447686bd28ea483433980cb07b223b435e94750b62164c35d89b92336009c2ec864709421474317467391da1af46d38f8b01990bb607985b10e021c0c35e82ed0b2613ac33946759902272a339cda70b6236448838b1b28e901960328b468cbf481c2fc4619a4f22e822fcc62506e117163e78a7a8b23047c5224579a8322c3212ec4d71266097438545278d7a147e031856689af24cc26b8623256a248c4968931126a0754492451583de13f627985e089af18a4499425d926618b4492825d09ae24b212ec933124e1814225965f04ba40c226bc62312651356953854d23f21d74a3b44939bee4712247c4fd096d122e36b85db087b175cae5429d853a46621d4c3a909aa13747f743a99fda135c7fb43a79b6a36bc2b98d848743112c17b40c5818a26aa19dc9d921a62fb2153c001160909f61458b8a834b442488586ac82b3276432f8b4a81d319d46a140a3912e2b6a04ecc7b180250145e640719306520c483404995022b341e08a8a802f028c1d883b300e2125c04e81ed0092005c68e81a480e3028c1d883b3002e0ea4074848f1f7238d430f862b04fa09cc13f82810f920a9c3b285b1092a0564038843d0df207b48e48013009a40ac0b1857882b3017c35f833b07421bfca398158854f0ecc05183b1075218a430f859b054e0cec1d387cd28e65472153c3b301460ec400b83a901d23ee413e86290c56187c71a848f00e210f41d182a6874f0ecc1d880a30676)))) (q (q (ReplayFast.packedGroup 6 0x1e342e085db0ff2367a253c081010647da246c85108d71edc40f4451a3ea18a441743a9883e1e221c1c08100fe47540df8121824209721b9c00110690d4600895c68337587c0cd8e9c85ab186428542c9944a30240fe8c8a855b1a4457140db81b60b648258804848f333c12342a59f123e9c1f58f0485431a545334277946e168c42b40418ade01042454227844e457213ac46b22b9096e3fc8f711ea615a2126d1291a1a176a117c46d2b7d089e3109162840b27d49a580a683b7181c7f1417984ba05368748556827f3fcc7028ffc822305940a7844b03363a748978e5081bb18b436740d58f7a51fa052cff51fd211846b3409d95520ecc0ee92b507c1023606b80d5208e084c1da935b014a0234554809d0f7635ac1078c490bae02c400187cd17d5027610983b526b6029404683b301ae585c06a9047233a05c400f8aa9224a0ed4052809d009e04f401283b32c2e0e0c3c695350876148c6d282c701ba19148d886bb256a1b9c136960116aa251422582f71e92377c6af8ed71fe60ea47b28887047a03443b040dd8ce218fc36c8108813b0eccb0b8383076a159c04e86c123e60d4206bc0d5208e0ed40b8821326b6029404683b301ae07740ef95f70f760a8493985c10ace122c35e804d0dce0a0c311838704f258045ae8b55128a112c69d82f71e92377c3a78f9a81af035410983b526b60294046801f15520ecc1078c4901ea03cc06b80dd1145035e1d980d7070603767bb8d4681af0ed4a9a81030dae127c264804f027a042413f879081ab084c1da935b014a023400f856923fa15bc35e86c50dce03743dd820f01620354af68435187609fc13c95dc81ab0ed49ad80a5011a084c2b48aa901ba1eec6248623041e03d405886bd0dce007c06a82832b82435408883b30aa2466c2a786c1055e1914325836f053600ac02f92b5005a20a4a0d8f59043a1f2c1718d111f3e062c9098e9f1cca3a844c280d681bb084c2b486c10ade47f400f8aa90706170432286230d4a19c2052c45108a5023600f8213011a0294a54813f01ba49c429187c90bb103761d9813f011a084c06e808d014a1a9400f83b50c8a1b04186413f803e0294109866f1da204fa052c01f011a5054052413f8426040c00f83b5045e0c32052c08d04260ecc05280ddac2e0e0a052caa907664efc046935b04260ed42eb92ad224658c433680bb03b6027421a862f091a09a4152409d89160284263406d905a01b2046c2131552007c052864105860a6c04e808d0766037413c813f04d204d49df87d4827f2aa49ad8213076a18bc1368eaf1da2081418640dd84264d6c00f86410592037416182890726050c3178cef23d204fa0a1c6e104b504fe00f864126b6084c1da8cef281e0c3206ec0ed0eb209ec0a686bd0a9a503c12d951d0c5d029604e80a525a20a1416940a5814a027404680dd05a6039c5b9821281bb2aa49ad83b3214620b4141827706e6119c5bf40a5813a0234554935b04260ecc2eb80f5255a49cc2e095c122320b4c2b381dd062a09dc21c848c813b084c1d983b52462093413f809d255a1704245409d846e119c41d401f814a084c00f85690a9e154404e8b7301620c2204ec2130bae570405d8308803f0274052913926b6084c1da8171009a122c06e85d708d257040ee813f2b820ed4026813d003e122c1d9947f0e0a050c8e6933b0919050e1d981430c464ad413f85c2828709fc1398373091904fe1da804d044e122a06ec3b5014a0134245935b013a046489c823703de03741d983b50c5a04b41a48b2b20f62b8a06ec3b52a6a129c2628b0c813b029489c8aa904260ecc0f7961d255a48c41d982292c3a15340818f2f04fe0dac1d9809d2be2188c2e1409d86d60ecc233809c814b2aa49ad821307660ed40bc80a51bf61c9c2d98d3718920b4c8fe82ad004a0372005c2850506002a052c143027e0294554821307660ed45b9848b01e60054a0f4143827e0294554821307660ed42eb848b0ade159cae08015002205c4b1786bd03ba0ab450782d30286522413a84390c5a0a0c3ea414387660ab4a7d413f814a0ecc9ad8aa902f2084c09f85d72b82076c0ee822704ea050c9ff8315229e507a0a1c3b3044e570405d846920460ed4a44866d086a0a9424691cd0c4622cc14186e505a60ab49268143107e0b544a28b5508963a746af81691ca10b569e6878305a922ceae080bb239a188c1d985c39f5627f45ae448d8c5e0e4caaf87d4854b0dcc76094c9070e18ba13ac3b3054904fe207813f0c5a1894130413f8b8602941d9935b155205e410991b5091a07bc8a8813f07062dcc36b80f305a6453c5e1413f87660ed409688b3027e09d45959277133104fe5f6813f17a63fac22583711ff2187c27f8bee84eb065483d88bb018a047c13a8b109177346c76c84631da522ce4108b0524ee2f32451d0310705170e2e18212814b228c07380a5236e15ba451caa926b631240ef82130142228c3c685d891470ed424541799b224bac07993528223076c0bc8110913b0834b244891a6f64ac2439c001168d2186000850a90af167451f442b8b6e10ac86b47cf9e3a033437f82eb0d59193674381691a85170e0768b728a231444478890f03fa2462288c8a32c6a26d21bfc8d512bd06b62d192852c420dfc0d6943f2732306a1bfc511035a0dfc34b85a30d9a) (q (ReplayFast.packedGroup 6 0x66c036809d02d30004038841f254a05a204ec19b00da0274038841f254a188c559409d875201c2036d35d154901ae02b80711c42302a033c6231975015e0cd95b900ae25841a7805700ce01ac157806d132601c46be88fc80db01c422e803f13022334311899480d7019c02b80dd122e090431192071329019e02b819b000256e412e405780e2015c0cd8001069e019c41386d7141e16d48188ae9013a297c182806b09e613fc2f08b0900da0bcc11382871f3d02761a78057013a019a0b4c623164902760b2807108ba01ac27985e1013a0232035c19b0002209c36b8a0f0b6e56bc038903115d21a8c1838623070e09fc13c8ad303e60bda033c19b0002142c03886d72301015e0cd903100ae0e1c038819b02ca1b5c8a2834f08ba188cb2f848d00ce2e4c1d08cba80cf059422e850703fe019c2258b95029e3a843548e7080cf3fc43548f1e80af0e1c0b2819b085a0d3c03886d708ba587c311827f04f20a0cb2f848d08d611dc507807f00e2066c22e965f091a11ac23b806b00ae019c36b84330602129c7a48e9d1eca08f40b4816b1ca23c7caa9902f1dae580c7f881cd1fea13e439786fb0ebe211c3e544a780e201ac23181f380fe0594038819b088e112c5ca814f1cfa39fc750886308ea07cc738448d96c60e8460c446b88660c1453883a1156510ce7cd84630d4510b61c3828702ca066c36b807108ba188c8a2965f1a26357c0a7844b17290d3e0cd903100e203744cb83870c462e641d08cc081bb56e40cd407180e20d3c06e8cc8869f0d3c0cd4071833611ac62e84a7091a16cc1d98bdf06420d1c60f88c90bba0a6c09685c3023e049c0388c9d086610b22eed4c306e24a9420785c3823204b4093856f193916ce0cd846b18ba331c2f3862506e24a94328929f0d36103c6eb847b09e61304643452b87662f7a253c19b091a11ac62e8ab70482197a246c46b00022caa235c62d00bd066e666819b0c5a317a0cdcccd0c4611ac666819b14ee2e72235ccc5033633341c88001165a0c7c2358c9f08ba112c7dd8f151485066e666819b08d6327a0cdc623256a3314225899b173a053c0cd446b999a18b42358001165911ae62f841f1b8228fa228c2b3056e3cc21eec641215a44521c1c2f10116388ca34421183fe029a0dfc62d072506be27181ae83732944527865314a505760388968818b57ac29582790eb901c60ae89ab037201c44cc8907018a260c1d993b50aad031606289ad037e01c44cc815d1356179c0dc8907000209741d985572732150c9b68195135e250c86d850d2b4906fe0388999120e3dfc4d041b982ba26ac48f80010f090316000825d018a06e448f8343120d031634b815d135601c44cc8983018a426c32787170ca20dc4b0d92b6837305744d585e700e22664000825d0766155c483819523964ac42a1840f0b1218cc3ec415d82ba06e410889ad13061894127882082bb0dc40ae89570766247c0008b9704b905760df800104ba434c0ae812d000201c412e8999032a469c8e583dd135d06fe000825d0372260c874811906e24a94ac1840f0ade263a0dcc907042226b40df855700e22664000825d03722684123953320f6263c08c92031afa20820dcc1bf0aae0e0c9cf800103720eda1c1c0711332241c0ca800121b609720dcc1bf0aae06e44d780711332241c000825d0fa60e0499d8ebb016e027c2928003131e1f0c23d80d70a8628642ee4211837e08444d7866f0706000412e8557064201c44cc9265120d0e0e1dc8793273d08460df81b90aad06fe000825d076605749af414da6e61a7a038c211130650bc4838211037e26bc08189a1000209748fe81191caa01c41d9814c8423000412e82110706455c2ab43838a9a1f4c46e88d905e63dc42078e9b29090846000825d131e241ca668aa3042205e21b9d09b28961bb20dfc1b912ae06fc108c3b3123d06fe000825d04820d24000825d048253342a6937c8373000412e91a7120d021615d931d0c71020e58889dd012a299a040c211187901fe0408085100601fc04180010882207a040c085037e020400087fa810306fc04280810c322042040c1bf07060214040807f06e61ecc0fb811f03710dce0df808506e629dc3ff95b90c4620640ea880a837f06fc000845106e50e0e2e180850fae06fe03f808308810216042846b037e0e0c3f490090fd90e0e0df846b239e23148e3887c837f00041c18373076611ac040807f091a06fc3db95b70fb6206c0de8a7703ee09720dfc08100fe1f740de81bf03de16ca1c1c00108d6020403f84a707061fa441291d5116d129e040807f0fbe207c8ea887887070004040807f094e18fc0de838303ee1f1231fd1e70fcd129e25395b906e5129e253846b239e232a2d9c1190b65129e23580810106129c43e83b323ee2172253c081010a162a235c4a70c7e11ac1d9886e8c7f11ac08186e30c7e11ac1d991c710a118fe23583b30fb911ae23580010f6e1f6a235c4a708d618fc3db83b5107118fe00081030f6e142a235d1c7000211aa2e1c0010fb5129e25383b30b85129e1d984a70fba0ed440e808100fe475442d9217037d186631483728b8721443db83b5103d0dce2e187f5010201fc0df811923fa0dca2e1c7f5111e020403f88c7037a471c46981ef037e04648f385b311810dce46091d506e516ce2f0856f0ad2) (ReplayFast.packedGroup 6 0x141c1eb83b309f207f451e89bd20c20c14327869e89f31ba403885070e8617449978ab689b30e1c51e44cf80da307a216ce13193910ae46683aa884f1cc402f40c5a2ce03121f6c5f7004a005473083ff076d0a7e2f985f7004a0054548889d07da00cc14f80cc875718ac02f432b81ea388a194c1eb07d10a9e5f88bef0ca62fb202fc00106560ca45fd8329142e017c1d5832926c22a541d991a71791017e15383290c46017c63743ab86520cac57f43298652017c21383ab00022c1c153842d14ee2082213c32900be2e0460183ab00022c1c1d98a1f179e2fdc20cc84b24b50ca620c83290d9e196436583ab00021bbc1d9882a88330ca436786590d960eac157920725f21bbc376823d03ae3d2c34e805b05c61094267807f213a09621d5c05f084e0eac5cb8a9a875710ac403842708320a9c26486290d9e0eac32c869d1bc22cc418386a90796427427c44c98d96179402a91ef0ae22102215cb97084f1064000805f160e296415386291e861b3a212c6590d961bbc34d86ed03ae3d2c34e82e30c6510665418001172e2b921d5c5e50cb21b2c30484d925dd0cae31182a6865318a415341e383c6142a03fc1d500fd0a9e0008b05054e2a641208a1d15460d2462982f182320d1435a93650add0a9e15383b3143a2f3402f86f918f500c61c3803085d7038c23541738cde550c0b9862b0dfa0bac178925522ee14dc24b90a0852f19bc29190e708560c643e7426fa9860e8c1374003aada576499d8103107a3b3c04f91b5000501961d580010dae019458886dd06e2560c213406587560194213827102061b5c35d8de727fa0a5c33785230c8a439c248873b0b6e435c416876c852f1b5c36e83710002179436f8adb106218c43648b471c422c1428e8af30d724a9419583270652103c21284191662003457184c90ede0ecc047829723ae299a1d5c06504e21aec2c7866f0c8a0eac2918491284657dc00c43ab8b1e18ac1d5458fa04e1b5c36e8371084e09c436f858f254a4b84ac1840f02ba537c5c3458f84e2040c36b93fd0cb90eae36b865b084d019636f827102061b5c9fe86dd06e20004364858f0d2e0eac56d8af300ca4b6453383b30e550eae1b885e51cf6040c37483ab1736194499992a5170e103c3ec458f8dae1b7c21387130b1e0ecc096812724f21f922c7c6d70dba109c1b885e50b1e0c4c02f458f884e1b5c36f87130c56163a389c0010ebe2d1a32dc22b20a5163e5d991871595109e138810300021b5c36f86dd0d920dc49fe8761163d09c6138865b0f021c4a138c2710e26196c18f875d0b1e1d8c36b86dd06e232c49038245084d09c632d875d0b1e1c4c36b8271014e32d400b8bd90eb249d455647598dae04b4919863a84e31d742c787630dae1d641388ce68eb31c4c32d86d70dba1fcc1b8465b8e261b5c36f8b8f0dae1b7c3ac458f8dae1b7c2c78b8f214a2e1a2c7c6d70b1e029c8528c8a8b1f1b5c32d858f0dba320c1b8862b119a314a2c7c58f0dae1b741b8853f0e260c7c82984232522324a2c7c65b0dba1aec3378645080a18ac36b86dd06e210dc02f822b1fc623342c7465b8e260c7c32d87818a7e1b5c32ec31f0dba0dc436492088cb71b5c64186d70dba0dc43898cb50a06179445e86c90d36197432d920926d24a142ff92a525aa151c2a285a5007a08f406f863e8ebb1b5c9fe87130dba0dc436f86c90eba1d8673d8b8e8ebb1b5c9fe87130dba0dc436f86c91be239ec4f747138dae1b741b880010a162c7c3b08b47214a2c443ae8a67272627643b1871316551d8e35d86bd1a061bd48f5475d8dae1b741b880010dbe2b6c36483b30eb91d8600086d7163e38848d6472b8e562b8a3afd1af13b11d7657183270a7e48223acce1313dd16462c8850a853f0a7c44f4753abae27723a7c24115c51d3638084f10dfd1cd68298c82843308641a447339a3206cc67d472f9b1a06cc73142338da208ca396ce350df90f7e36f83df2be61c02039c6ab0d4a01ca38bc5bb21591c3e23b80728b631e4c2d886ac8e0b222434d46e39dea210426e83c7063e0fbc1f891ff20aa037c0e58618899f038c26784f88c77304c95a863a8d531b2c32c85e5240e2014305463b96c218ec1d98a850002461c573463b9402304c31d8717181e1c146088bb90d52305400086d70206070c5738c0b032a56e43718141190237fa354cb4f1bc118ee3878bf50e0a30440538c130e2e303c354863b18291c5e3118c128e1f18b460947058c52304a371c95f070e2d843168bf50c460e8460746a98b9256e44af86a9014e3d8c50046a98c5a2fd2101c1c905b6080c3a980ae8d2b1a943ce86fc8d2309a44e793708ce7038432f407f80fe19ca004c07f00110b9e03f82e68cbf01fc3a642ab80fe0aaa02cc07f00b1190603f87628c7f01fc84f463380fe4c7a30cc07f10c5177603f89ec8b8701fc39a40af80fe02ba2d9c07f0e5913e603f8732801b01fc00644a780fe1c3a246c07f0f4911ae03f9090886701fc84941838f02060c0ae442d943e047c87483b3179d0ea67638ec508c2345a0f9c4351875078e98a93b8839b16d43da4169a98a0dc204ec1e303ca35aa036c6e900d718a402bc34f00d6015c04e819b000256e40368b15076628a45ea892921d102760b48071083e015c00080dd268a027449488fc813b01c420f8d1480db))) (q (ReplayFast.packedGroup 6 0x11c03783b3075901be46e80470b7a015c01a842f19a201bc90181370ace0ecc29e829118c101be1c9824704263c2a023c8dd085e480c17983b306f6237421780470ace1af40ae86c105e6480c1d9853d026e04c402b8d2d18c20ffc23d80790b0600cc2cd83db0e01011e00081650d0218941d983710002237402b8035008e416455f91870a15011e2e2920680833ba475385811dc900d61628001085e01ec34084d50c5a0004162842f00f601040a99203008e091c109803519a2159c19c815704f20f7a020c0472406054c162807b085e50f485090f5209201042b38e6d04f221c421c404180f600042178040806b00042178041085e156422e8d29084a3c6401a84a9098e36d420287970e323c82023c001058a01ec90188670cda10bca1e862d06ae117430285ef0dc20de4134852d296e0bdc2de8cd1009a011c12382131a523bbc7748db501a201ba0a9c42f0ade0004162807b085e18b42ac84a908ba159c21f804102a600b4023884304d2091c109822f1e063c146d48d210e420fda03dc42f287a01ec1c29203238604dc2f9856705e601e4131824927ae1e9c85a8c612b5a124489b83830c8d0b16217943d085a01ec1c288d9240604dc09885f30ace0bcc03c8f671d82098c36090b5058a0c24144442d885e15bc00088dd085e19b47b38425808e122a1bdc079216a3d9a1b5d3a324cd055e2a6854f0002055c217843f008e3d9a03cc42f00f2189429041578d821af40008157097a525a0abc6c1085e0dec000843f008e055c06582670872342ca77434b86d6138498343338cde1bf213bc4dd0cbd069682788a683370ccc02f41698ca6276206ec00104b901c639285b280db5394300406b883a0eaa033c64f0cb205a202bc34b084a01ac06e8b9b034a332451e827700da0d0c55b8057190e01fc127807080af01ac06e8b9b00ce1b542128057119217cc14f8e6103364a1c93e442584ee01ac06e8b9b063e28f4663926d193a1b5493c86f727410cde27f805e81bb01ac03680dd147a09dc0d291a717be33241a1857081bb01ac464805700ce066c06e8337069701ac51e842d04ed0cde1c286df267622742f98a0f066e16d484680cc81bb066c36f8067267601c40d2806b1992232451e827700ae321c27f838501ba2f7c0e190e91d76046464e85690ade1b142078a0f211a12dc2da808f019a08345df40dd834a01ac0388cc9190e13fc03683b3201e2ada035c05701ba01b402b8a77034a01ac5cc89e904ee188c1a18b9514e24eec1d98b5080d7015c13b81a5063e01ac51d926d193649e408c95790ad101ae036806b00fe09de0008057165629dc5698277034b00043148b2b00ce015c314861f06e20d2c1c288c90c56017c8b388cd190e148c783873f2bee119c14281a4869f189402f434b8c5201b41a5819b17360d3c30286e2869f01b41a5819b173613241b8434b80ae56e45cd861f00ce015cadc86e900e20dc48c38ab7119a58f4643406d80022ba41a78c1e80af015c03689970c520572036c00100ae09744b08425127a0574036834a884b015c95a815c871b107c02f434b80fe066a17bc3ad094a10fa02bc2f700ae13e217bc05700e228f460f81f7280a2f7c1d982f700022cac51e805700e21ba402f8067156e0eb45518c9c85ef0004595805700e2307c51e811f03ee50145ef838d0ae1015e02b82f70696047c21290e90a55109602b82f70696047c70c8ab6871b4aec643434b8002015c59542f7947a015e02b806708ba059431187951472112c7dd82f72ba9015e1a58623256a18a402b927b172a0ccc5cc434f8c46306443d8629256a307402b8b63230e10921a5d2b50c520004569827795d22ca43118b2503aa015a129c0df08d506b626486e280cf06b43148066835b307c65f81ad17be15c40009361165506b60008b2b21a6019c51e8241156e469c18a81fd0642066c038861f06e206b43688253198e467c92a4253a5624bb490441ada9ee3272033c25300ce06b46648bdd183a28ec0fe9405069d06b613b81ad00ae307a0d6c25304ee019c5dd81ad140509de0338253069627dc1c686e9147a128c1f189e907821ba413b85bd15de3eb41c888fc8947094c033834b147a27dc1c683c10dd209dc2de84d90c5a3eb402f822d27da141c450438d84a6019c1a5806b14790d2e0fe834b00ae0fc427c85070e090d2e0fe834b280a2f7a1a5c1fd033601c42838bdf24b60d2c36f8b9a869707f4351838d07e1019e1298c17067632fc65e80572776019a129c34b099e094c65e8c170002142c03f805686970d2c12984cf0002128c3548ae889471aa460e9279023e258431195b91832128c0cd46a983fa419c1dc83c7033601c41a78d6b0a0e4a5a129c34b04a62d8c5c986a91731133e1a58cc9099e307a354d2df076629c22b8c3b3156d133e65f81fd07661d0c55b434b947a094c51d80570002274c4f4807f1405094e267819b0ae2094c51e8a0306960ecc4de884f1e8628e22c7c3351d250d2e1dc8253140615c41d9922b1379094e2b8858f04a60ecc54342538ae2094c2c783b31561094e26785710b1e07f40cd83b3156e1b6c1f883b9070e213c3d68ab304a61b2c1a5458f80024d8428592df15d115c660e8cbd147607f42678bcb0b9d13e6316805e899f1ba4267834f1991133e267806d197d133e26786e900e2) (q (ReplayFast.packedGroup 6 0x8c0008019162216e42a18b87052e543caa1840d074633da14bc0230cb907767278370803319bc29182970d761914a118491003216dc86b81dd0e050a5e934950f052d0e0e30f838287bf008c30f83cd8c560e0e1b88369919a017a1b2cf070a1a2bea197cead06e10cae588824115410be6053863b20ce28ca164c2c907e23022177d2b104ed08561f88af280eb0c541d9821503ba0bbc03a83e3065e0e4c21e817d0d7a15a4032407585de0ecc10a8365070a462455480b127da01d450742ef842a0ecc10983852aad08560ee832b07660be4815821507ce039c076925504ee499c11b82d305de0a22197c3e307c219ec356432b85f2077483b42f986d20cac1d981dd1f7a1ab417c80ed03ba19e4140832e86570da428d852306560a0439e82d286d307741d983830a52146c29785230ee20cac02f9189076a1a942e982f506d259542078437236e4ab41698cf7046e0eb6916827686d3389c23491270c2e1844b1985672b8a1f441b48188870707741d98fbd0d5a1bec2ec42778706000413b4383958e00049b089d88603187c1b84277870630c45278ce913b2469c1d641cb8d9a0fbc1f886f125c21bbc06f8301039609da07bc1fd01ed0eb61d98bec87070e0c6184399883a123a1c1c38307320f5c1d6908306e21e4c327920507550eb61cc838307ae1e4c3278ce707664b645634399975e00044ec8383230e0ecc56343838706336408180570a86293c081805717da065400089d906424af42cd95b7073656945d7438387060e621d0cd7d00bd0e6652781fd17da496c5d74383922a293a1bdcacb158e194c5664169969605a45a34339897247ca188d2f70613153402b42f7866a1b1a038c07101310b661cc80568407037c10142c58b5619ca15bc1390e2e0332156d1f900ad098e26283cd0981092e35d824a84b3164c02b421d8e4e015a103c3011c39079e253876a839b106c02f41c3a43247e20c3c1f7023e1522088d4f3012a0c1491591d70e865644170821f03de07ec0f8823f0bb6288c50c410b8772310485640f7908a3952074c025115902869589053196100fe2b2880880470284adc81e7038640c4011803f0c5a017c3148623070e0a0c08580a901ee061c07580e881ef2b0c53c83a1123900fe0f382590216008c34b80f70a4a0c4428e805f2b7240c436b91350c464514074803f022220041d0880c8223079cadc802302061b5c0008475239a16dc7678df304be54d40e6403f800200fc12e40e983ce1f040e186d7030e081c04380e9239903de34b95b903ce070c81880230206015c00082630c9e41844dc90c50b6a18b43118387050609e408580f700be02a407580f50f8234ec0c3811104ba246c78d890c822337cc97a8119043a23340888a6e84c7224c0f382598152042e316810a840f081c3dc82b11e8d081e10384610f720ac47a442079a6a0ac469f41878f82061c69a82b719fd061e8288461030e3d220f3c2872061073600083b711563d9a011c023038709fc81841bf88e22442054cbeb08f2017a028c43700a21d6c638402380460a0c81840238dae11dc01182d30152283c074c1030b6e0732054d031050e56e41c380a90c5a017c3118477004647348b08beb01ea09e469d8d0d0dae033c05a80b7055e040c02b85c90766070c1f08d8b1cba081c2ab81bf03ce03a2103d2f52612081c12c8263088e1862103c2070f41098e22582598f421ccc0b5872e843b332ca29410b8c46597a07bd0310dae18b4311828700be14d42088bea814340c41c383910151008eadc8477239a16d42db81030dae000427380f709e611d43c6927301d61ed427c845d076618a429a80a10916042c311903100460e1c0b0402388ba18a40008df304ba155c0118321068e276c48195271459079e0e481e6837f223475a8359032a23d207bd12b0bc102a681881030dae06fc141827f00be02a43dd80f7087a44fc2da8aa910460f84624821d2a72023421b421d81ee062e00083b681ef02a43dd9031037e017c0008623274a0a1c13c827f05061b5c2078aa926b6083c62480f51eb221642ec821d02321f3402783b32ac2525c26286431b7203dc9528a6281ef3e7c0c5927901ed08760549031037e000431193a50f76083c07a827f050e017c42c935b1552312414186290206015c2cd821d0766096412e826304822472131d031037e000412e8241007d096612c82630e2a0e847cf818b056e26ca131c11f0e35096612c818b0e3606d4834421d81521b5c81881bf0c464e943dd820f01ea451413f828700be216413c8f5926b62aa46248283043a098a12cc9c90742275a10ec21d0e3619340c582d91996105c1d0825884c740c40df805f0002188c12e83b30482246c466891282bf00fc48e40a9a06206fc0008623050e09e413f82830dae103c08185e102be12fc29285130bb616dc68687b505a60edc0548df31b72098a011c6490c9600cc3608569004502a6000804f02a602a4ab0415fa06206fc00085e10c460a1c31485db04aa14d4075815e84c74a9448d415fa8fe057c21b840f0f9a096c124cdf3045f381c0abd2a51201054e1a887cd1d9e1782068c10300ad01ee86d833a806b18b4000803480df142c4ee8b8515c500d603788dd006a01ec4ee8af315c62b6c15695b680f701bc9018119006a42ecae4920280f32d2c1908bf080df) (ReplayFast.packedGroup 6 0x5641b840ab87820ecc57140a584d218940a140a185aa534c285409f9e860dc204bc24125b2193ca62828b200901ce14b80731b7e0ac46e3407388a20ad2026c00113b9011e0008b4a805b0dc470f8ed0802f46c41b84013938a07f4545400f80be078439c8be2801700b40078013002e011c026800b0755013600086291621002e0008019008e142c016800f0026005c00583990c52020a023c00b005a003c00980170c52011c2158aa1230e2e1a023c61f0c520dc2009c6290c3e18ac02f8371009a004c02386fb003200b400783d907b60ee400588cd05925674356873b0632568a026c02d0016000412b4047808e103c1778013005a003c19986bb0099011e009802d001e011c37e86bb00e601361d190b2808f0004016800f0cde0074327866f0d4a09dc00c80130772015c2608895059100be20e805e8027015c00580010c3e0064009876d1ad60132009c013012e006433795430d76191414181730b824952009c01300ae00b4007800b0c3e006400080970cde49a4aa183550346418435e86bb04e20a8c1b886450c3a11ec27485bf03d200bc02f8569008e37d4a9a849e805f027c0178e7720122e8204fd0090a15025e314807380ae002c000861f003201361b8827724ce18ac02f829d005f09044e08abe8027004c00c866f2a861aec457401383ca06a401380890016187c00c9041051e1bd48509049002606bc3cc401383ca06a40098d870112006437f82710c5603a2016c02d00161b7c30f8001076e0f5c19a90b107aa00bc13c83850d0a0df2017c61f0c561b7c01683d7005e1a9402f84950b1e09ec2038466805f002c00087790f2500b6005800106ea0eda005c61f001649a404f9543005e03f4a868e05001619bc04f833324d200bc07e8073005a1b04118402d801600bc1ba809f0666028438e804d01fa49a403980192a8654343ce805f2bd621c407584e32186040c355866f1cc20abc34b94b32036190c08486c701560d7c01683a91f7e1f1c0e28d4105ba025a050c04d058e002c04f954324d200bc07e950d066601cc00c81030d5619bc05086452c0e1b1c1af836681430134163800b005e03f493480730032027c19995432a1a1e7427190c32bd621c408183750d82190ca7a8599002646a408b80a106c218a40c140a1a8fe03ec07586ab06ae18a411580c51be63d7c6ae8ddd015a3a62026c00b005e03f493480730032027c19995432a1a1e742bf805f2bd621c407584e32186040c35583750cde187c00090b305a645dca3286c1046e09cc0df8151009a15b470180a501410136360827f009a05fc5bd81550d1503f604f833324d219bc92a85b1058613a48bb40a5814a27e486989d6814b10dc02f80fd07120d8c69d8df3014a0cc40ed40fd875218343e3874501f902861b8827f0165002e005809f8dbe00ba005c00b005f0ecc007400b80160ecc1598b45013e499c11b830f055202d4315802f260610dca3f9545034e070a017c62b001600041d9862905662d1404f9267046e0c3c15481390c3e02842a6821b005e01dc16980eb056d028611580a0861f0c5423b409f87661ebc04f80111bf63834a1e409fabd601cc15485b1016a027c327920b0e6d002e314861f06e2018c00582b3061e1a943278b4121350c3e00582b324ce08dc18a870e8017006431482b324ce08dc30f83712bd64a94207800b0d4a1aac34a86ff08ee1462005c61f001618ac15bc4110151002e31482b30c3e002c237841080171cf493382370756187c1b8800b05a61ab4145864f271d0ace314827685531b7c5a295eb056d04e618b86df168a04e438b8c5a853b142c4ee8f7f15e50a3e0d490130226417a12bc817106e461c426400f8c52003a0b9c6bd0ace09c2007c18b001e09dc00c831524aa18ac12b828f02e61af435d82710672159a147c019268614dc1f0879d0ed9095e00782770c56017c30f837100320aa412b88cd1915095e007827705520c54315805f24aa13cc30f8371119a30242ea81fd0259016646c805680ab107c1d5400f801e0a3c159832100aa4d3c53d4055851e0acc007861f06e217b400c8697230e0a745458abf0da60c84187805521a652fc92d8257048a08041ae900d1cea01643ba42b38002003c159428f801e00045718a211501003e1d5861f001e0dc400085ed003204b41b2831315b62e844248b6d064233f471686b9254a17fc28484f70b4a15142a38421047a0a3c31f43138c3e0dc400085ed064e0c4c1ef8b1f254a4a44207853d0acd0f7e30f83710bda392c30f8371025a006429e85ed06260f7c92180a687bf17b491992430c750d962f68ae316b64acc952805525da2f621aac61f201642cc35d85f728350c3e540832114f60a741ad42b395b62b8c533844915e50a5e7988db705663cda081c537216d031602f84371c9239e479a8f2d1a621d04770407b80f6142a00cc0c5020600641b240c5852e008c1ef800116222a84062927517a5031601183df052e2a840008b11116a00648c380c5170d0a5e0818057004658f41ef82970a86166c51283b3257a2f4a14bc023052e01d42ed429780464ae41b881032c7a0f7c0008b11003209dc02b90ad170e150c7d840198cde006414b90e70766594c286830f26f10a5e011801906aa04d41b885e500020f7c081805716222e1c2a1936c803319bc1ef810300ae))))) (q (q (q (ReplayFast.packedGroup 6 0xe664fd812717b10e260538503196900ce327868700660dc46ca827686fb30943a18cda86ef0f946754375a6fe2d1a1b9cadb078e2bca1b2c3650bb501b6035806c813f027c5a34183830617621b3c00115e50d9612a81c486c7000453343618c9e196423d801682e705cc0d081ae86bf4024612435d8b3a2e821aac10729190d3e2f78cdb059211ec32295cf0c9e1eac675433980ca1bfa0d5c1ab0dd90cce4f7868d16b50cc68748d7917e10cae04480870fee0d445df4327968e0cdc5884319992a194c64b43178ade17842ed9023291e37ca189cb4b023e294a089c259035e044c6f6430f977a0e4c7d542e38612394a164d00919b50b0e16184b106550b0e0368b11056f299c95189dc856b4ea47b0853885670c242b442b19e523a940b58d668553175c07a883304390a762719194852f16a42ce8cde851f00041398275805e17f2139cb1126c22a82132c5a31c5908560358b1080c713cc291852900c5055600e8af281072d2c3668f7303561bba031cb11005e4a8a02bc30904b1007602b91dd003a040c5a3401d80de00740418b1114ce2774418800b1696018c0de81c107e2063c07f83b9039e0f041e383c915c62b6c39483f505160c0c15e862b007608ec01790ff08f6288c0df406380de015c00e8083162207bc54f802f2a6e12da00ec057003a063c10a8b4700162aac5a581ef00c62b6c1e38ef507e6193c17e90e680c7002c55581ef1696148c1f883f5280a0ee417e8ae30e52439c30f837102aa018c260421580ae01bc5338265042a09c632793670e0509960378a67060a1a5c00e805713ba2d2c10a816900ce0a2c15d81b30e85085699b84f323b21d0a0d5cb4b168e193c0b4865906e206a48d8401d80ae00745a391dd020701bc3a18a66803b015c03789dd00162aac2918b4b03de06f404784c508f60edc2c5801c80af277428581fd02062b8c02b81ab1ae604648e2808f042a21cc0058b4b04ca167c92f858506ee2c7a132c50b003a467c262401d8352007210ac50b13ba01bc96f8a6683572774285806f14ce492c588412f835206fa02bc18f02062b8c4ee850b03fa01bc533812f0356087458f81bf00ae06a429e86c5003a157c5a381b5289e475c1dc828b075d04be03789dd0a1607f40c78b11010607040d5821d0a164da4847812e835727747bf850a825f2d2c00588d08207277428581fd00de299c08194051695040e1ca850b03fa002c01c8b471622513c1828613072e492a037c9dd055e0ecc0558ae300162d1c01b8b1115e6040c0d5806f0c62034443a819506e256dc56d86df215a1bf41dc864f07360e7409786b50d62182a0d5c0ab00162d1c01b8b1113ba0ecc5718af30b3603a4285945d01a1040e4ee80371622276408183b3276a2b8a081c0ab13ba002c5a38af3006e2c44068806f978a142a01bc10313ba142c57988df015600dc081800b168e2bcc4ee850b03fa01bc0df847b035227642ea929f0bf20792037c3b300dd040e05583b315c6277441b80d1032a2bcc2a192bd0b3656dc56d86df215a4cec08183b91d9e2fca01bc4a901560ecc571818f15e600dc28580d1035656dc99d8ada806f0ecc57180ab00162d1c4ee818f055e20c45798d7303fa471401b82152596081c1df830713e613ec2d085d080bf111402f4263888e017a12fc45f00bd095e280805e849f142402f423189ee017a115c46100bd08a6231805e8437119402f406980d2017a10bc41300bd0796283805e83b7112c02f41c58afe171a0d5c57f0355070e2bf908680af165402b41bf8b2e015a0d7c59900ad06a624b80568347163402b41a1893a015a0c1c5af00ad05fe2dd805682e7154c02b41598aaa015a0aac4eb07b90236046805e82a3002c47c40818bae02020a1c023042d00fe200803e82730ff413a412b84be04aa099c00b1f79040e063813281fb34b41ff4019803231ca074c1fd234902ae1d98b4b15e62b8c055850b02060f0487140ab95c602ac5a38b4b01d22bcc1e08f7300ae068458883cd0156187c5a340e981562d1c5798b4b15c60f0413b85e701fa015c07486cd280a1bc40f7859b155608a4588927f163d03a65a580ab01d2198c3308af307820abc418850b280a0fbc10081f508d5040e3668b4a81d32bcc0748b4a81572d2c34b8139015609dc0b4810306e21b2c952814306e6539a081c103069d050e84d847b25621c1c97d410396961a5c055816904ee426c23d928b25624bec3838b1081572d2c09c80ab0bde050c02f824f1622040c1d984970f5e1a6c57184f3298e14ec262826315b6012c13241438c4a02ae5a582af10620dc436585e50cb24be430592ef211602ac34e41398286015c5a5815104ee04e432c8371236211ec72d41519696226c02b41438c9e04e602b8117a5fa2d2a081c6971696193c32c81692bc20dc2055c2e303ae02ac31940fd969656ac57940e98d9a02ac377403981fa00e45a3850b0206015c0748b1f20a6103c29d932509e61b04aef869a82072d1c28581032642017a081c371006a4a942078b1f0a822d0c28540fd8c4a017c36e8b472302142a074d2ff2ae201c60318370807303a45a382770cae195415793eb15c6142c254883115e60c1415c82bb007248ac96f8743077e080403840e9855e03a207dd07f00bd03a613b93eb26b1031600589c515022b348d38a8a815b) (q (ReplayFast.packedGroup 6 0x1724032818b03fa0fac1ce814c836700041e68b10832701640c58193036618ec5e28a328367073482941938cb6320a0c5c00b192a062c8528cb48317062c000800b168e00cc19082e3068d062e02c800100162d1c0198b85025a0f7a067c3bf072e0ce202cc0590016000466d80d10a8600cc5a388e914a20654874811911a215a435e8eab141d0166067805904ee00cc0c5819301a2120484d864f0ca20dc495b859b0b0e065409641939812000458888b501a200cc51290e9032a047c08c840702ba56dc2b48261170e1b141c2908c8317322c02c8277256251ac2fc802e819f016413b8001014209dc06880cf102e2a84240929f06e21b743a89006819f062c068827700660a348e593f50772033c80c86391162302424283bd23ae1d0ca28854a8317000457980d104ee2c442408033072a4fac533863924560ee4067c64f0ca209c437f40a18a16288455f405980b200cc000850b21d2028417194d2814300cc00080590a160c84050839f06e102860198c250cfa573ca6283530516583c80682691741016602c80a106f204d2050c059000201bc1b8803306420e7c068405980660e540c5403380160164110803301a2033c66d8abf184a0c1405092e70ec9064636f833507ae52d48468150819f064c11080cf06e252d402c8033065a00040c840cf819e00cc02c832d172e0cfc1d44193832605740008059006603440d9850b157e291461285910d4d06ce01980d10326091c0058059019e0cb49b483de8327000402c8033070a0284196819183220b8c44b918710a906461a492790b89028601980d100020b5417180a082230b8c93c40cf8066034402c800b192a2a8464583ab144900ce00080cf00662772067c0cf006601644e28a25022209dc0c88b9706e1064633e8a0b24560ee499e41118902444c94f859b14160dc49ef922a819f00cc0058a5080670164110800b02220f5c69e834d006623945658c95186a336c2a190ad0b36033c18182ff0b0a06440c9911304ee0de41b8858308fa08e2067c22102220f5c0058033215a166c02c85431596325419a858504fa184a019c221022234f41eb800100b207c499d8793215a166c0d98a6715162a8440985430b06161480f94f3006611f40c88277019e0de41b88b3104731b441ab86e9015e1df41e9953b02ba17741c581db0af906ce0d98001047106ce110811107ae42b42cd8335047e3024834818f075e1d0c14581b323ad08fe110811107ae42b42cd8335012a41a40c783af051611020f8c34d044204441eb800100b2002c6458c25157e142c4678095060a150c15d83ef2b220a2c10f82e1047e53cc394837d031e07c4204434d80b2002c1a6411180b2002c088834d865a0d341e283c3083e2a2c1cd8aa0883f4c4c87681b11c310f0e2e483c32a610f1602c800b07bd0f0e281830518110d362e4805900160f0c1a68503075654c21a6c5c9069a0f0e0058c351ad20fd21a6c059065a0d3455083aba5be30221a6d313069a004a196c00b00022d1c1d58b108223000402c811114ce08e65798b110a8600040058b47060a0074309859b0516160c80f847b04ee524c1b892a50956403a088c059001608e45c38a7b16da2ecc4248ba10a86044211cc00100b2002c1968cdb1916309455f88cf05aa48ac18291ff078a150c092811b07860fd411c81b1081307ec19cca230b110cb6204927b02ba0ce402c831f04420d1c08c91870ad2205c35e832d04c10ce6204800100b20c7c005833907720d1c4688855245626c2204c00100b20c7c005864f083e0d1c4688855081226c220fc64f083e016493d815d15220c7c1a38119230e205c01980b704c1107e02c800b192a2a846048409a66e14543a143818dba55b434380cd065b0f6437f42618ad21af450785b50aa22a4400580cd136e0cb2110cbd300b22a04000800b17de27ec3a79591060a2f02074c1fd13f5016607483b317a609dc110833b04ee4414958840f084601645ec422180162fbc0688481253e0dc436e909b0c9e586c37e4109831e166c10e40a180020282074c3b302122f4c0058bef1782088419d859d01d227ea110c41f17a60e0408c856f081e0884130438180022b8c436927916b61b7c99d838106f20d1c05b8371063a4a94204840f0a2e00ba20fcbd300022b8c0848bd90a820e64517410987662f4c084841f06f20dc220fc33f214a2f6219fc3090a3d04261d98bd302120dc48528bd900022b8c1848b5b254a103c9c5856c82130ecc5e980d10676002c5f7867d0dba17bcae78e6108f604245ec84230f35042600083090d8e0cfc0848568865b08342f08255065a214a20ec213048e3c2220dd1950e9a21921a5d04309820d2c2984417800202aa03fc07f14a1104e0008b1e882306a4260440d86924bcc452407f94a627bc03f8a0a880f320c0938a24880b0a2c45244018b3606fa1ffcacb03ca2afa1fecb0d0acd0fde0ec948c87cf30dc1828acc87cb000456d8b4b10822bca1bac00106e90bc66e2834905e232d21efd36115950f765288c3519d6469c5f742718dba0dc201cca67072a00e4068854315e6299c1ca803901a209c42cd92bd13b909c65a3827125b10f568f086f0879b2c7c29f855d0952539a0aacb4b15b605542cd837320d90eae57989dd003a166c07443a9938a270c556439da64629121cdc59d01d1) (ReplayFast.packedGroup 6 0x1e1c275872c81ef00cc006856905e6159c7b88131081e0bbc0068033006a002c07b91690c5d03de19e8e6e81a70b7421940a38612015ca5388da80ff19fc03f4099802e09da049cd4d1f6a08ac7dd4091992e4c04645403b861200ea047c30926f902161ff869a80ff0c240d488db00df06a402b40678a9e159a032c5a3157d005e3278659002d0156a6b8364809b00049d1400d80aa003465a88731bd641d2006c00d00ca2a2c0268a0b154618ea032c04d068200344d890e920650036026807f001a0ecc08e400d80fe01bc032804d001a3714529400d80fe01340378065001a37141a487f1138a048c3a1900501ee0c1491581c905160afc1e4821900ce024432f84f5266d01fe032804d068201fc120885520e901be037804d006612a4374806500fe2714182922b0e86090486991ff013101fe096806f809a384c032c065009a28cc1d9834315590196026834114662f64874806501460eec20c4065809a28cc1a08bd9010a32e4037800d06ae019487481250236434c190837906e21b4490485430a8a034405382f907720fac32095811e9501be1f794bf25960ee45c780a7215a22fc068404d882601341b38001001a00742cd907500de14fc049810280df01bc5338305003a166c5a592ef10820dc456d85ef0dc21d0c49781b1036e2b8c91782bb05ee068c145864a801b00040478b1f20ea003403f8001011e277458f806f0a7e299c00e859b01a5024e00081fd0125034e00092df0e86024e28581b10b0a0342047c2770bce003413b807f00ca034c519808f014e0be40fe92df07720fd455682fd2b020ecc31b8bd9023a0a2c1cb8492811f034c519800d011e03442a1936d171e024c5ec810b0d19024e049800c81a714fc0694117871a414a069c55f024e4db444b80d313f608cc1b88625071a1572069c00d011e024e1c2819080ff00044d890750c750036049800d000226c483a400d80aa024c03f800d01a600040b440d3808e05cc1e086f30b3600f6000801c801b09dc069803d0ca6003201ecebb17e100360938349022e0f041e4886924da3704a799111114a1ad401e863507f21c4400690af0ede486c35891d503a21bb20cbc30703f60fd208bc6ef0d6249b2069c27714a627ec0dc83c122f61f8c97486f3031e11ec200407f812601541d9800100fe294c3f889c50372277407b933703964b84366874307960f2416286ec80ff0004049827700aa0ecc03f80d306322a8458881270819034e00080550766024c13b8117169605a40694117822e04a61a18acc822f370420786530d9a4bf484d86ed08f6166c0df818f033e4752069c01d022e166c36681aa812709dc65c8055194e024c1d9863b25b22ab203fc05504ee01fc65c863b194e024c1d98aad060a1b3499b86ed09e60e242cd91d907e9024e5ec8001010b18ec51991a7163d01fe13b80d30ca604a403f886913f60004571926d073237146e094f30d6e0c8c04988a5007a1054253869f0ed60b5a03fc0d304ee42fc0cb827701a6194c77a812907960f2400083cd076601fc0c7853f010a03dc99b850509ea1d0c049812702461fc432f40938ac20d1c35a95e8810b204c4e286a123aa0d242b094f322222294049921b082a079a03fc3b900aa0ecc03f86a114f61014394407f87720c14042828b0e520ebc03f831d24d9065e29f8001136228ba094c0d30252282c75d8366825309dc1e090be81a709dc61b8a5301a62fc443f8acd1d76105a069cc3707662b3418280950c260a2c0698bb51bde0ec45a540d3866a48ac1dc83b1075e43c45a5409983920d2415c82bf02520b84069809907a61dec3914039800200e20c9c1db1f7504be0d4812f035e1b04201417f84ee403414594c303b905ce0008ae282b306a493e91b080ab05cc000800b00aa32e458f817f155a0ecc0ac417f80aa00040bf405580aa414a0c5c00b16962b8c1e083d50b3600720b9c17317820004579863b1d76282a0b9c00115e601541d98789151501560b980550c7503de97080f714a6462c173417380aa05cc0008aad02ff4d8458f41738002002c1d9806f00aa32e40accbd9234e28ca074c0e906750536207841082730a6417d40f7824e03da08ed0d307320d22057c1a921a100ae0b981af02b200aa047c001299a05740479075146618ec0c38aac811f0ecc87492e117b10166114821b1ca204e4726403b9d0206ba019c11d00b200cc0478b85141601640c580af0a0600040198395011e4c4c10090ed032e0664804847f08fa2e143f8875321a6081c01d823d0c7d04760478059031602bc281800115e616742e881fd13b9023e0478033072a0c2408e847b04b206bc0bf82e4823b023c02c80af03160c242b3840f0f3502be01980011622023c02c80af081e0c84512834702322e1415640af8066016460480af170e4a941b8837905dd02be9198a24811f023c39a808f190606cc0198321068e156c86981930bf61ae431286d106e1023e04780592622062a047c08f214a18ea047c0590b9201940c5808f14660be496581fd10d5023e01981b3064201640c581cd029a456414581f103fa08040fa87f1068e434c10383ef245604a408e819d046e087c17e86a10e8e1d2c85782d3094e1dbc057808f052a120c25941f187e2053602c818b0a0605320e6c033036601640c5850321b605369b483b900b2))) (q (ReplayFast.packedGroup 6 0x5740fb811f068e0d2488881bb063a0914697818f2992396c10e830921ea15a2050c2690c0a0e147ab86250446098c246405f800601748d38ceb040e01fc1df801f0c4a098c02f8084813f000c041c3b3001a282c61b8bc127320c2420b8053abc60032004c0830012014c036809580024d84579406d800201b49b089dc80db01ac0ae806d012a09041a182f0812b0f041dc837315c6492404f406d800633ac0948b4a80d707dc3a18187168d014e001800901060ee40068a8b00922b3456589c507920f2c1e38a7b066a065c0008a6729e6007c13489cf29920574150907d0692444455f82451a5e041472d82b2803f01741b8844f089a014a004c083003e02840048a8b07920f2c00089c515422a2c34b8a6729e601b411e824500d602541fa81ef002607ec55f8d2f09fa12c204acaa100ba025425b82c309a619a204ac05d099a0baa004c0a10106007c0068009144a00044ee8241011e0d143c48e5b0b524c341928323095e4d8c3a484408013002400f800104e5002603586970106017404a92a3099a0024309828b25624a941978276812b020c04a805d254643fc26683fb037a07040e780ff0202090c11d8241094e040c1fa836682070b6c071880e82034a8c15e95910c0248b407185eb0ed1028600f80030201020e00f800301060284080cc9714a62b34023806b0201011e0018047159904061d6810122ea0dc2080d4a908f643fa050c083003e026e04d800d007a282c60486cd1ee60254378859b00d6015c23d84b4807b00343668f730de20c242cd937f0079026e54589c507e21b3483381ef0de250c455f4083803e00340418097006e2a2c40b8acb0d9a3dcc6f086f106120dc4000859b0ae6299c02b91ef1ee206841b68a7a806f003404d8f73006d026e006922b1ee60c249bf8366812f000c04b40478482011a041c00304ee020c04bc0971599020e04190bf1595020e85f800d192a4c3401bc30906e9007e006801f006e028404d808304ee025c9bb804d10e63dcc047409780060dda041c09b0006003401a8103186e040467580970002020a081c00d01871b347b982d90de1026e001800d159a1b347b986f10dde166c037837a806f003401a80df001a00d401b825f099a007c02e8003256209dc2fe85e901862a2c5668acb138a0f241e5809a81874a941b8860300064d84026800116960dcc57980c3014900de050803681bf076c180403980022d2c57983c115c500de00f803715964d844394037801a00d400f8037042e000c02e803915162b344e283c90796098c04dc05306c500e6001803925f24bec34d936106e209dc32786eb014a0f9201cc003201e30da01bd2b104ee17f4301804d00061a8c1f386b30d361bac00b847b0b0606a200fc0030766003401a805d0072007c4fd8263000200dc055401f8072000c1d9800d006a026c00080ab014218bc096868d01be007c13b40df861217bc0ac81a90d92044c36340a18c3e003401a81db06e1026e01c8003082e000c5298c3700ff212c1f840398006003401a805d000202ac01c807f186e0404529826300be187c042c3bd077e000c02982ec80ff00e4001800d000202ac1e08a0b21d24e6417140398006003401a83b3000202ac02e8bc117e227ec1e481db04c6017c1e58371007209dc0298bef059e52a419d8b1300fd014e9af823d048a065ca79863e8073000c1d981db06e22fc4958825f0c3e4bec5f7403780060ecc5f882af1ee6000c5f8800d0d9a2f0401b806f00ae09dc23d926723821bc41f783f1047a16b404d4037800615d45f84033801a4dac10e4003801600340198035000618ba00fc3092481000e042800d006600d4001803715f2007c13b8039113a0bcc0298a21102d00e600080a1010a007c0068033006a00e40f28a210026175201cc00100160daa01bc003007200cc157800d006a002c01b80d3911630d461281e50b9a1a8c34d85d50b4a168406f80d2807300cc0068035113a0bcc01c827700a63b9ca1e4053aada2a4436e86870be2033424d933c807345a414f40378066000401b8085001a00d400580390c62573c33e847b035202942a180f70b0605fc1ae40398066002c006803524c2000401b8003010a09dc24c85e7046e03dc8748039023217f420780530ada0d2c3ec8c3b0d82193c99a40f797de0cec07480d183ca175201cc00d006e43a408c8cdb14a22e14159401f8066002c000803880070214019800b0002000c00f9361007300e4571401f94ce2a0415090e88007034413b8001001a00cc01a800b006e007c1c98287050609fc23b8003048e084c9588d27081e08ac1a58f1e803f03440ae8001001a00cc20e812d003e047c93d832b00061f92068c37915f20e4c09a841c810b02141378033001a00d4005862e810b00cc0068035001618bc04280f7083a03441ed934081a3003407b8001006619b408181ef048e0cac068956d07021e1c05b813a820703dc08583d91e121074ae0935b0205042e36e955f0e9a517c081c001006600343368f09083a1e7c62480d10f0e131207bc6dd07260cd413483d729921a446c987930f52043a042c3b3010a003436e852706e1021600680f706121544360800b006600d40818d2d053e17cc00a82a301fa192c327847b06be0b2496c80848207003413b8891001a03dc0198035026e00fc2a7830918c2) (q (ReplayFast.packedGroup 6 0x2ef41ab83b90d2e004c00483150c3e185422c806b02ba0e1403682a480e7004c00188ef078221b2036c20d04160c540c680cd04ce04e2035c2af02ca07dc0468f051df209fc13c82871dc63bac06d8d2280930074001802d0072007c02482410c3e027a01ed04300ad00b600e80010006007c009803d005a2fc43668c38807b004c0088215031500b600f8003002600b403f8a52805b004c00891a7025a026a00ec00100060ecc008801f0d2e004c01689dd169620c4588821514ce007436682b70b3643fc2658257007a1bb41e583c90b864ac495292c0805b4d841d98011003e0e0c550401f803e0ecc00080110006003401b8acd15962a8453389c5005a0cdc0178119051e12dc15986b3036a4dba01bc01300da00dc04b402d80222a8401791fa803f000400f801300d600b406f83c1006e01fc4e2406b802600445338327201e2d1a016c01115022f4c0178788803f000c05580030022004c006812d29e6007c4758c9717e233ac01790d300fe014c19b8207032e08f412283bf0612288c258401f802600448d38bd317de00bc958833704ee1a6c1b084b08027000c04180951515004600480030026004487e8c368023007c008802d1389004600f8011000600b45668265157d00b600093610059007e00183b3003e01ac0398a53078227ea039c003076601ac00f8011002601cc66f8b8517e101ce1e08265067501ae008800300260a5c0048c370a861b342bb401f80060ecc009801100d60fc445c95ab01d1004e000800d0006007c1d9802d0612004c9bf8acc8027003400f83b3005a0c240088033211e00340088309003e0ecc016803326fe004a019c00d26fe2afa016c0110006142c4ee8b4b04ca2bca00fc01101fe000c0088033186e294c66f90670006003401980350022337c45c8bf114a623ac61b802d055e007c34b83bf077a173c9658cfd0b42093c2354033802200cc19d93f7178203a42e74033801a0c24008803500660f041e883cf1116282c612807304ee06a40378e3d035d01ce36683210bce4c0486990e90d72093c118823d048a046c2a2863e80671b34019818f21b500b600f800d06124dfc062401f86820edc09682af00060044006803501a6007c07b83c105da337c45c80d0803f0fc403f80e88023004400f802c80230404008401f8006007c00883b300c60f72038cbbd0665018e00183b300d60abc01d812d032e150c0318583257a11ec5f8889b01324bf2031c1d700064d7c11e85430b4e16a44758bf1032a3cf41de80850b12121c6c4403b80060ecc035812d00fe3dcc5f8402d8022000c0068001015600b400f83b3061201bc02b827708f6426c02982a6805b000c00883b3001a166c01683b90076000415980ab02320cc2016c0110766003471e8001005a0c240d7856703520282016c003002202ac016935f046e13f4031406b8006282c61b93991781018e0018011076602ac00f83dd0d460bf423b800300220ecc00f80ab07ba003403585f300c501ae008812d000602ac00f83b3001a00d434d864f07da09dc1538653256219543468c3711d6085c0424063801a00b42f084f3002204b400180ab003e0ecc01a815d1422047c34d90e90c9e0a9c18780a50c5d00ee11681eb038900b6006803505e6457400887fd252a007c00183b3005a08b41f193ed231250e42f9826b0c5d00b6008800d076a1ff494a8003076638f40ef801f006a023444e85f3005a0fb45db8209038a04ba016c00d00221ff494a8035011a17cc012802d05e645742cd8003003e0ecc13b862f007609ac83780628077077c001800d0c9e082484d81c508f600ea031c003001209ac5de8fd31f221bc47ec869919d500b6006803505e6457400887fd252a07bc2cd8003003e0ecc17e80f31e262dcc2f9862f04d641bc5de86f107e630da00fc011062a148c00f95f7113a004493880090c2a439c066867706e21b44016401f80220ecc00f800d006a0234835401f8a4601d431e813280230004006803500120bcc038801f0042022c0088087016202f405f927104a20c6c2298072803f003403185f3004a005403882f3006a000c0478b4b15e6007400f803d0d9a166c8ae80390dda01ac32786c101fa09ac056408fa6c201c6006806314ce205c2f98025002a000c566800d0d9a205c54589c505e600240d68a7b234e2a0403586c1061216a47b9906925fa0ee429e857d031e193c40a814901fa19ac21c406b801a159c287807080c70034004815d0186018c4e28a6715160a841a38877235643f4084406382ba018c5058af3048227fa031c0c300c609dc0ae800d001201ac4ee824121fa023a035c06b030e00742cd861f15720dc2061c00302ba2d2c56683131c31018e001806302062b32031c1031516057403189c5054254ac540927b14f607dc0068009020a0dc42f284a901860d241e481c105961e2c1fa4105866a00342f786e105ee09a41884103a6c2018e0ae8009000627745a58af3003a299c035859b00c643f4929814d0bf90406001841681ff00040018b4b15e62b8ca1f850a81bf011c86940a1881e0bba04fd20706e1017e36686f10b3616a410e401f80060552004c0090c56037a004c00300120ecc04f8001015604b402f8bf117de06b43668b5b003e1bbc6f0864f054e02941b8401f832e53cc00683b907920f2c00f82690142) (ReplayFast.packedGroup 6 0x4c006807304ba023c0fb8091003e2cfc03181db00de2cfc0ed8b4926b611647dd82831f360c140088a688123000c039808f001a008c109862300c6000c12e81f72cbe024403f8b3a8123000c011850b03ca478a047c00300e609740098af50046142c10981f9003e2bb403180838006597c03fc1db1e3d01ce0018623000656e40098b3f0bca000c2fe840f2af2159a037c10d1e3d004e00186290025006600185232bee3c1c835861b16e601ccab780188027000c31186cd00c6004c578807f15d9004e0018623256a01bc2688ef50026130a037c06f0006023c03192b525fa0244184825d0106096c0fb801d035e1d0c77a85e101ae2952048c00307221b9c35e85670d9a37242ec889900ad01be32989d90027004c048859b0b5201ba048c0031082024432c8623256a2b5a048c003256a2b62047c0630a16003413285a301f62bc2046d35b03be0712009c01f00c61ba4046808f01220034a4495c10ffa004a048c7950bb21784afb8b7304b64d6c07681c501520acc184901b035d023e001808d003e018c53b862907221b9c35e85670ad2103c80d808f09e617642cd809106d24bbc587409196160cdc59d408f803e1b3404792a515da0f1c3788f730b36015a047cad925f22b5a046c00300c6023431483910a62078c7e1408d801a142c12e81f9042614c40f18f24810f1b9c00140858c42000a041c5d90552176a038c07900e2029c132863a80e3000c31680030106002c000863b00f2029c0fe807500e22c745c682052b722632041c079014e018c31d81fd000603443148cb680f3000c03a80790c5a000c011800116422e4404183910c4632b40ed9187155e02141b48c84810b000c01183b30e7e0f8c20540838c7648944c8407980061b3403a86290c5a188c03c8b8d171201fe0ed86592b3d01e60018075000218a43118079035a18ea03cc63b15a22c740ea8b1880eb4ad4001407383be000c9ad8aa90046083c0e280b1035204ea038c00303ca2dd2036cd7f19ea08ac676406b8da619442f681db0c110196313800280c718b40014053a172015a026c5a90b3a268a024cfcf1faa08ac6ac4047a0a62f8a01dc63b04220dfa01cc003006e00e401d88ff140a1fbc00084a10a1627ac18f9065078e51f481886d7228a0a1ca4f403b800600e42888037000200ec0ff88f30f62128447a918b28fa40c413f828304823ce201cc03903fa00ea01cc51100720004285834312c500e600181f71102000402340378006000401b8511060a00e401d89631102011e28584a1023e49e45b2403b800600e401d800103f209743df84a112720c7c1a381190a660aca01dc0010c7614fc01d81f91be2097201dc0030002258c440850b040a12845b240398006281400089cb0fc223dc25089e320b20444aba9278806f000c0008213006e00e4784838700760c1402389e3029e39c40ba933f0ad1011e00180011e120e1c0238b6502de142a023c0030baa18b40f2403b8006084c0008f09070e00ec4da8a6b12562a2201dc00304263c241c3803b137e26cc8c5814f138e5824738403b8006000478483870076142c0b78a728077000c0008f09070e4da401d8a6f13ea296a01cc213000200dc01c88f11232243c9b48913007700d41d04039860a258c9b485d512ba00d40f240378282386c48583050c7619d47178120805b44fc20d913b2329007e3118002802f000c01183b3076a00442f085db04b6005c835801d06ca01540f4802d0ade159c08c86bd0dce05e45a68623070e007a016c003004600442ed85e1076a096c00b906b003a01541d9840f0f1a00b401f83170c4600ce00192b5095a35dc0ab402d800615a41da8119004600442f085db04b641ac00e836503d201541d98623256a05e45a6801f83c2518200ec309035e22642b3401780060ed40118011001a004e0048309061900461d9808d15524efa006c6290005002600180230bc252241b24003805a000c00685a9200e11ec97e801d00220024550911304ee005c3158aca8013000c00e862b006d000e0018417001a00ec00983b3005a003400483b9003e1b342a185a925fa401c889857d0c9e11ec13b81490c8a1b0c1254013802600b40d68003076601c4006c01d001a0c2428f85f8805b0074315800314a6004464b88eb00260034675802d159a0ecc0008bf1169601e41a390d300a601fc092811b047a14f418483bd032e033c79e402d855e00da00fc0130022000c9fd8c96803b000c016801d0002007c01992b104ee02ac95283710c3e018c1a74033805a000c1d9801f0022004c0178c972b562f4a016c00100220074001801f052e21940098273005e0da43018371008e21042e2861f04d214c42fa93a31ed612dc66586a2803f0074008800d0612007c1d9800104e600bc3018047084e00cc285401f8002007c0068309005a2b8c9bf8a80805b007c00683090ace103c008801d00264a942fe860306e21abc023861f07821bc42fa804d201e019200fc003000202ac0098011003e187c1b88369192e28948d38bd2803f00740088003001a17d4048802f06d24ac4258837104ee11ec051401d8006003400e802d007201ac00f830900a5007e0018013005a150c0248011003e04b413b806b0782065480b8c9680d7004400f82770bce007413a8bd2803f003400f8049025a007401680730006)))) (q (q (ReplayFast.packedGroup 6 0x453419482f5231a38147ab80b31e7e53846e94045801a028401e80051f860ad404386bd07c6003c02a8044808f003c00680a1007a4ea40028fc31ec20ad429a83e30766009c000921d294209748078002808b0e940d7403d801e4f5417e80050d46009a014c0151719009e00f800d0002021c35e802516762e9c18f9389001a007c0128001167632a41c68dc1149500960028fc3003e38140c94021a71a18ea00ac38d25490016031800f003e00549d28f0901c201d4279800d01423eec02e84cd007a0a14022828104f63e3479f8005196601f406a8021229a39cc7d593d51eea07245034021819213c40b187731f8d005603a84f3001e007c0508fb51e12097c7dd845922c213bc7b08fc70bbe500c2e5802e801f01d400a9593002a4d6c05080151ec2018c007802103120094140827b1eae3eac7218e8f1e7e085c1554021804200540648063003e05dc0b1802700a1009600781891f6a021c35f80a1002a3d8401080cb00c61d6c8d184370852144c2ec80291f5613c4023848914ad003e00080630042024c0b89047010e1afc35e80a1002a3d84064801f001a009c0548049205e137c007825906aa0092049c75b2a15008603a8020807b08a46a6402181260054031801f01423d840108fab03c2564c04393af002a323c0648063010e1afc9ad80d5004a00a4a46803c804b028400a8f610196007c00683af0766402c012878e8043018c82380208127018c00f806f1f75010e09f85811dad00961638042802b0054031801f001a009474684590416018c006902f1f8e3eec3b9903f0146014606a8092804b00540b28063003e3f0c012817702f60a14140827b1f1a390c07184591d1e3f0c00f800d014200147dd914d1ce613347d588a903a63dd2012cd4d043608a47da91411f75005610980992bee007c0318459002a026405080ad004a2aa4136820f189203cc076828900a202a200ac099003e018c22c800d014200041098aa90bb202b4afb8b73038a005407980ed0566005c136838f0511033e07480f68133018c00f800d0142000407a80870d7a1afc35d8099019e159c2b48899106643441db8aa92312219c52b40cf81ea462400f8063001a0284067902f0002217a067caa90ce10266031800d1d1a03d4056824d205e007c22c80a100020ecc8c4801102820264050944514910266031801f01423a2406b4043808607b2048c4bb1ff5009e05680010f2a115c01395c501b100968d1802480ef3f746ac82291fa90096054828104f601dc18583e3004901de054828704f60034168800480530fdc0c14025801e3f547ee825f1f9d00560368001002a01dc159401580da0a1c00a80218ad21af40434015819e159405080150042009405c802900da03c48a780e5098a1e1c6f480b701320cf415180910c1e229a04cc0cf00da03c405080150042009405c8029229e039426287871bd2037c05a80ef016e070c9f680870132069413d82e880ef01dc43340cf80da159c35e8287010d01b600680fd01ba0a8c00a8021004a37a40368029067a000405c801f016a02dc453809700461b1c18491952162033a073cf970206350a067c0a1004a0054067827f04f204f407340dd803e03f400a83b300da000406f80b500ea0404245840f0ad501b6006806c8123009401080151bd20a8c323406d812202e4014801f08aa468c05480eb01fa000406f80b5004a00541d983a500ea0514036816329aa37cc06e936111e10246082827f01420242082c0fd003e02dc082809181fa00541d980b7003e042400080df016a009403a814502c653546f9856b071a0242084c015004200946f482a3114d041604b80a102a209e418540fd80ea03f2081c22b1f3503f605c8029003e115406f8015001a03f4081843b00e602a40048530820702d406f80fd020200940b18001016e0f8405c8029003e1154b248867056637cc8ca809f128a5802080c0951c5103fe04b802d0566051c00e40fda34602e4014801f08aa02a407580b5016e0f84024800101be009400a81a7028a01b44f080a1012a056c6f9855711ea0eec47b40fb9a4e08a478f40f79ffa35941148ff281d316742d4802e81cf008c04b80b9016a0acc2b4802d232a4b741d1809e81bf037c01180cf0425037e07a80290172037c229801f000203cc07380b5004a008403a80e90d0603dc2ec820d038a219c15940f7800203b407a800d196602a42078213012a021c35d86470ad503a605a801f01ea03b407980b920160894144809b012a493418481c50bb2084a06fc0f501da02e401491a308a602a206bc00f2c01034e27680d188b6451c033400382be000a011c0230005033eadc8002813b027400140cd844e000a062c1430005030e4118002817f1eec00140adabe2000a055d65f00050296ad78002814756c400140a1a062000a04fcd6b0005026e372800281331b6400140978dae000a038c071146102561c88002812301c447d408f9cae358c7ee962d1d4101fe03889d080e70c241fe82b280a7004c4ef403d819202e406584e300a500c68af803c805f00042858a47005e384c038402f948e309c0178213006101be9d28ade805f000c311839119aa4a940ed802f1f761cfc6464031802651f4037807300fe000c46b927b00622e8a03fc70b1c5a3a1408440738006188c4d4406fa8fa1814086807e8027) (q (ReplayFast.packedGroup 6 0x2dc05a80b91bf2071418485670022054a00cc091056615bc2b48019016a02e403693e303e600b401181c51bf100b62b7804b008e018400680910a62084c07c40298b5201aa00cc56f0566007c037804700ea587c03c805d00c200340488001000e008c00b8b73052613cc38f8019005246240408aa90ce2006a014c001003215bc207801f008e0c5c11740198ad21544159804704b60fdc2ed40078ad21544159801f00de011c03a961f001a024400082131be6001c12d948d13e2027402680f6800f011c03a961f0122084c6f9856f081e007c00283b3052608ba002c01f000a018c0558091003202a420780068033001403a800b004627c407f4007800e018c002800b00f2017403a8023012e006401489f1028e00b400e4029800a025c031805d00f2001c00c8001008e024405580a9086a525c2f185fc8033001403a800b0046025c159856f0ad200b421a86c10d8a02ec06380b5019227c461d823501861a3c384829b0f31001e0028075012e018c0239145012202ac0118001000e103c2bc941908760acc025802d017e02741244007800a01d40058023012e159c054830902ce00b2002c075008e001400385c90425001e03180050b920f8c003801900522194024930a805300142e483e306120acc018809100ee017c10e805727de051a00cc00700320acc0188095012200ca00cc091000a16742e488651e4e006472c8d6502da25140c2920f1db606c44f04019812a02447518d6502d60162003c087000a17242b386c506120244432859d1aca3f9c10d822b1ffa51247f94005800e297400c85e10bb600bc0318029012a0014019c047003e018402e894516aa0784984809b1e3e3a743bf8f648033018c01a801f000e01bc0f08b55191e00cc00280190022251402e8079013601a474e8fe31e923d941ac814b042e1902019c00714ba00d42eb84f3003e01bc0f082b30ade15a43aa8033008501660238944806b007c0038a5d00de07845aa8c8f0bb257dc01a82b30ade071405c805b008e0f8c4a2809b011e1a2402c4035803e01bc0488011015100ce0ec942a80530f8c019856e800f0f8c003802900ce00d404a80c0806b00d42368065110a5802033c049000d017e271919327de236a024c3e3010e017c2b3856f0d8a5124024405f80520f8c23480472c3e003459c960080530f8c014805f00ce00ce2ed8569022a0acc238840f005e011c00f800d062e002425f803280cf11c400083e3023202540028b4d008e05e202fc3e30052176c017856f00c601260028048805f11a403380cc8053007c2eb8c8f2c021384068400787c600a400f85d901a6001a014c02907c6007c647802f00c601bcb0080772656016e0498e88805f007c2b383092b26219406896008053178443085e107c60d049de805b00f6150c014805f005e2e8c04286d524123352014c5e1005101ee2f0821d0053063c014405b8b3639a4031802e80534c2c03d402180c600a402d807500421964006807900c2017426881db1e923e6c7b2824101b500a603a80210cb21814031802880b7018c3028659004201d402d802980de0034014405b80b601d401086590132003426883b3276102663748659004201d404883e3001a01745b58b590782026202dc0790122017402d409b83b6357a04ccd550c0e34e202dcd2b0c0e34ca010c00100b6008432c800d15e1016e01080010dd2011c26b8063078e053c0ed857a8043199432c8667230e00841e3809900b6026c8f740219c9e14f4010865900c60e342b18123008e00344b3409b87e20fbc0e3825281330c7c1e386cb06b5001e031809100ed00160038004812b05d4002409383020012048c2870009021e04d800480f309fc002401982fa0012008c04f00020044002817d1ea50046002801f013601e40008565009e05f400881af03525582008c005002205f49c18023003101f62ec80ce8033084c04685d88023001403c8565009e05c40be801f09e603d425f84b90f3e031441981af013600449c18aa923124d6c00c828305be1a4c13c801a80f30014000856502fa0c3200dc04300d6006c2c0809080373af476e8ec31d72006c6d0406b9e9a3a8c7d08fdf1bca48fc7b6404380863faa030c2830009017613c800480a33e6c3bb8fa0808f0254002404581f63c9201ec0791469009e3078692804b0e349a2400f8bca4be495284f3081e0b2c22180a8800b018c03a803d000a3f0c00f800d0142003c4f89193004a30840308c2c801f00f400780870d7a1aec3648045018e176c0f581e9004e17942fe840f071a159c31d40278b3600f4013801f001a02846168b67276630a4453900b1151011604386c9007a00147e1801f1c0a003c0508001008a1e8c05280a302c20a1431d847302ca14fc0128c2d15da220ca188e69071a37c43768f971e2e3f8c26d8202808b011c022827b000a3f0c07880870d921aec01e8027001e007c00680a1185a2d9ca1893b3185201747b084e31d21011e022827b000a3f0c07880870d7600f400f8e05004e003c00680a1008e2dbc028805d09ca02ca02ec53506ca02ba028c06b1865011ea1892ee808b00f4013800f003e028471494a112ca066c4b5403d800a3f0c007800d014200f415a85db03d601143d18046808b00147e180a1007a4ea47b08281001e003415a85db008a538c1f183b3003e) (ReplayFast.packedGroup 4 0x11c00088670022154401f82c1098d004600283b30012000400c80472a6a000c00f806f001a02440438f71292e558400880130746027c03e8087001a007c00180010032011ca9a8009000a0ecc7b894972ac2159c008806f00261fac1d180752c3e01e402e806109e61e3400d4013810e003400f8003000200640239535001200141d98f71292e55842b380110c62103c254821300de01d4b0f807900c20244009804500821e341098051074e1c343918767242a3bda009c003003e011c95282cc80230014432801106de239a008c005102a1fac37f400980020064023953510ce007c043830900e63dc4ab08f53035200aa001c0030ace0c24048801f00de006401680230232011c00b812b0012462404680010ace0c240308023008e01d4b0f807900ba00440098e190052014a009c029138d004600080130046011c03a961f00f20174030936124f200a453e40098ace0c2429e800d0bb600242cd8291098d000e00f806f003200b40118119001a00040238005007e004402785e104aa176c29a859b09520ecc17984bf067a096c00e836500aa031c013802104ba38640014021808e01d4b0f807900ba018400f809100024bd49848b4d05620b6c01080131b1e1d5c93c878b14ea4bbc53e40218e2a00840298e19138d00b60118001008e))) (q (ReplayFast.packedGroup 3 0xe346e08904800f001c048800e800f018c0018047002a001c05381e500761752003c003004600f2002c00300fe018c08b400380c6000403a8003000a008c0034005817a02ec0458089008e00141f483af06a2582a003c003016200040238351000d000e00f806f001a024400080470032000c00480130022041c7a9948d009e27c405440138f9a14c405440118012011c0018213003e01bc0068091000a0ecc00880130eaa011401c8430802700141d980090032011c001801f00de01d4b0f807900ba018400680910152039c900801307460ad41098db9006e14440418ac2802702a44f8829d013e03a403540118032) (q (ReplayFast.packedGroup 2 0x45c0018007001a00240028075035a0042001c007022e0024011800b0006003c0f2804723c6004a001c003014d004e00189888023000c5c4400f800632a2006c00319590026001863b000e001400f804700ea25949a58b66800f0024003800d00c60014012800300e100260018007001a018c0238005131a) (ReplayFast.packedGroup 0 0x318001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37633 : (runProg 6 (evenMask 217) (s37633,get4 s37633 0) p37633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h50 h54 h58 h61 h64 h78 h84 h94 h96 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s37633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4196,(R (R Z7850 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z778,(R (R Z4981 u78 78) u96 96),Z778,Z778⟩,⟨(R u65 Z1694 65),(R (R Z5596 u60 60) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z7059,(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4444 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5233 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1879,Z5713,Z1879,Z1879⟩,⟨Z2864,Z7227,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),(R Z4746 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5359,Z1191,Z1191⟩,⟨Z2043,Z6732,Z2043,Z2043⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7444 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z589,Z4851,Z589,Z589⟩,⟨Z1423,Z5453,Z1423,Z1423⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,⟨Z3632,(R (R Z7669 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4265,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5007 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u50 Z1728 50),(R Z5633 u96 96),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u116 Z2700 116),Z7095,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z292,Z4486,Z292,Z292⟩,⟨Z1064,(R Z5266 u60 60),Z1064,Z1064⟩,⟨Z1920,Z5769,Z1920,Z1920⟩,⟨(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R Z7283 u44 44) u108 108),(R (R (R Z2903 u52 52) u64 64) u184 184),(R (R (R Z2903 u52 52) u64 64) u184 184)⟩⟩,⟨⟨Z453,Z4783,Z453,Z453⟩,⟨(R u57 Z1242 57),Z5381,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2069,(R Z6783 u28 28),Z2069,Z2069⟩,⟨Z3359,Z7471,Z3359,Z3359⟩⟩,⟨⟨Z638,(R Z4887 u60 60),Z638,Z638⟩,⟨(R u94 Z1474 94),(R Z5492 u60 60),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u43 Z2406 43),(R (R Z6928 u44 44) u108 108),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3854,(R (R Z7727 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4342,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u50 Z882 50),(R Z5037 u78 78),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R Z1764 u114 114),Z5659,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2761,(R Z7130 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),(R Z4583 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,Z5303,Z1103,Z1103⟩,⟨(R (R Z1971 u110 110) u118 118),Z5829,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7336,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z489 u78 78),Z4809,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1288,Z5412,Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3428,Z7531,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4932 u78 78),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1557,(R (R Z5519 u60 60) u96 96),Z1557,Z1557⟩,⟨(R Z2450 u107 107),Z6976,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z4002,(R (R (R Z7755 u28 28) u44 44) u108 108),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4396,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),Z5201,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1822,Z5688,Z1822,Z1822⟩,⟨Z2839,Z7179,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),(R Z4715 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5333,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R Z5864 u60 60),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),Z7403,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4830 u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1372,(R Z5433 u96 96),Z1372,Z1372⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6870 u44 44) u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),(R Z4952 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),Z5567,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z7023 u44 44) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨(R (R Z4072 u78 78) u96 96),(R (R Z7793 u44 44) u108 108),(R (R Z4072 u78 78) u96 96),(R (R Z4072 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4208,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R (R Z4988 u78 78) u96 96),Z783,Z783⟩,⟨(R u65 Z1701 65),(R (R Z5606 u60 60) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7068,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4456 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5240 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,Z5733,Z1893,Z1893⟩,⟨Z2869,(R Z7248 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z421 65),(R Z4750 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),Z5365,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,(R (R Z6744 u44 44) u108 108),Z2048,Z2048⟩,⟨Z3318,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z596 u108 108),Z4863,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1430,Z5468,Z1430,Z1430⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6905,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3642,(R Z7690 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4288,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5013 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,(R Z5643 u96 96),Z1739,Z1739⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7101,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R Z297 u78 78),Z4502,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1073,Z5272,Z1073,Z1073⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨Z2914,Z7294,Z2914,Z2914⟩⟩,⟨⟨Z460,Z4791,Z460,Z460⟩,⟨(R u57 Z1250 57),Z5394,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2073,Z6790,Z2073,Z2073⟩,⟨Z3378,(R (R Z7485 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z647 u78 78),Z4897,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u94 Z1481 94),(R Z5501 u60 60),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u43 Z2413 43),(R Z6936 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3907,(R Z7736 u28 28),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4361 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),(R Z5047 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R (R Z2769 u118 118) u125 125),Z7142,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4644 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1110 94),Z5309,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5835 u60 60),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3018,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z493,Z4814,Z493,Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5416,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2100 57),(R Z6841 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3446,(R (R Z7548 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R Z4937 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,Z5527,Z1562,Z1562⟩,⟨Z2454,(R (R Z6988 u44 44) u108 108),Z2454,Z2454⟩,⟨Z4022,(R (R (R Z7765 u28 28) u44 44) u108 108),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z156,(R Z4413 u60 60),Z156,Z156⟩,⟨(R u84 Z952 84),Z5207,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,Z5698,Z1845,Z1845⟩,⟨Z2848,(R Z7192 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z363 71),(R Z4724 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5344 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5871 u60 60),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,Z7408,Z3211,Z3211⟩⟩,⟨⟨Z548,(R (R Z4836 u60 60) u96 96),Z548,Z548⟩,⟨Z1379,(R Z5439 u96 96),Z1379,Z1379⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6884,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3519,(R (R Z7623 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R Z4958 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u96 96),(R Z5579 u60 60),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 (R u50 Z2515 50) 57),Z7040,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,⟨(R Z4091 u78 78),(R (R Z7814 u44 44) u108 108),(R Z4091 u78 78),(R Z4091 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4243,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u78 78),(R Z4992 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1714,(R Z5614 u96 96),Z1714,Z1714⟩,⟨(R u116 Z2642 116),(R Z7072 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z263,(R (R Z4464 u60 60) u96 96),Z263,Z263⟩,⟨Z1041,Z5250,Z1041,Z1041⟩,⟨Z1900,(R Z5745 u60 60),Z1900,Z1900⟩,⟨Z2875,(R Z7254 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z428 65),Z4772,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R Z5371 u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2057,Z6757,Z2057,Z2057⟩,⟨Z3323,Z7458,Z3323,Z3323⟩⟩,⟨⟨Z603,Z4867,Z603,Z603⟩,⟨(R u84 Z1440 84),Z5472,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,Z6918,Z2336,Z2336⟩,⟨Z3665,Z7698,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4305 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5018 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1751,(R (R Z5648 u60 60) u96 96),Z1751,Z1751⟩,⟨Z2719,Z7110,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R Z4545 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z5285,Z1077,Z1077⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5784 u60 60),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z7299,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,Z4796,Z470,Z470⟩,⟨(R u121 Z1270 121),Z5399,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2077,Z6798,Z2077,Z2077⟩,⟨Z3386,Z7505,Z3386,Z3386⟩⟩,⟨⟨Z653,(R Z4921 u78 78),Z653,Z653⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5505,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2430,Z6940,Z2430,Z2430⟩,⟨(R Z3976 u78 78),(R Z7741 u28 28),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4371 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z915 u114 114),(R (R Z5054 u60 60) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1788,Z5669,Z1788,Z1788⟩,⟨Z2826,(R (R Z7154 u44 44) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4666 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1119 94),Z5317,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1987 7),Z5844,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R (R Z7373 u44 44) u108 108),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u43 Z512 43),Z4821,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u94 Z1326 94),Z5423,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u121 Z2119 121),(R Z6847 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3471,(R (R Z7584 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R Z4942 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1569,Z5532,Z1569,Z1569⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6996 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4042 u60 60),Z7773,(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4420,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z999 84),Z5214,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1856 116),Z5702,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2854,(R (R Z7198 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z367 71),(R Z4734 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5349 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z6716,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7423,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z573,Z4841,Z573,Z573⟩,⟨Z1387,Z5443,Z1387,Z1387⟩,⟨(R u43 Z2202 43),Z6889,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3545,(R (R Z7639 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z761,(R Z4965 u78 78),Z761,Z761⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5586 u60 60),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z7047,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4113 u60 60) u78 78),(R (R Z7823 u44 44) u108 108),(R (R Z4113 u60 60) u78 78),(R (R Z4113 u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4251,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4998 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u50 Z1720 50),(R Z5627 u96 96),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2665,Z7076,Z2665,Z2665⟩⟩,⟨⟨Z269,Z4472,Z269,Z269⟩,⟨Z1053,(R Z5256 u60 60),Z1053,Z1053⟩,⟨Z1908,Z5761,Z1908,Z1908⟩,⟨Z2888,(R (R Z7268 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z440,Z4777,Z440,Z440⟩,⟨(R u84 Z1227 84),Z5377,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2062,Z6772,Z2062,Z2062⟩,⟨Z3352,Z7465,Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4881 u60 60),Z618,Z618⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5485,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6923,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3756,Z7712,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4311,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,(R Z5031 u78 78),Z869,Z869⟩,⟨Z1760,Z5653,Z1760,Z1760⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7122,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),Z4561,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5293,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1951,(R Z5788 u60 60),Z1951,Z1951⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7316 u44 44) u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z482,(R Z4800 u96 96),Z482,Z482⟩,⟨(R u121 Z1277 121),Z5408,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2081,Z6809,Z2081,Z2081⟩,⟨Z3413,(R (R Z7518 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4926 u78 78),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1553,(R Z5511 u96 96),Z1553,Z1553⟩,⟨Z2441,(R (R Z6955 u44 44) u108 108),Z2441,Z2441⟩,⟨Z3992,(R Z7749 u28 28),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z5196,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1816 u107 107),Z5683,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2830,(R (R Z7167 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4699,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5324,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5848 u60 60),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7383,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z531,Z4825,Z531,Z531⟩,⟨Z1358,Z5428,Z1358,Z1358⟩,⟨Z2136,(R (R Z6852 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3495,(R Z7594 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z733 71),(R Z4948 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1594,(R Z5549 u60 60),Z1594,Z1594⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z7005 u44 44) u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨(R Z4058 u78 78),Z7781,(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4431 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5219,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1866 u108 108),Z5706,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2859,Z7207,Z2859,Z2859⟩⟩,⟨⟨Z386,(R Z4739 u78 78),Z386,Z386⟩,⟨(R u71 Z1175 71),Z5353,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,(R Z6721 u28 28),Z2036,Z2036⟩,⟨Z3256,Z7437,Z3256,Z3256⟩⟩,⟨⟨Z578,Z4846,Z578,Z578⟩,⟨Z1391,Z5449,Z1391,Z1391⟩,⟨(R (R (R u43 Z2212 43) u44 44) u171 171),Z6893,(R (R (R u43 Z2212 43) u44 44) u171 171),(R (R (R u43 Z2212 43) u44 44) u171 171)⟩,⟨Z3550,(R (R Z7656 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z771,(R Z4974 u78 78),Z771,Z771⟩,⟨(R u1 Z1666 1),(R Z5591 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u114 114),Z7055,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z4190,(R (R Z7833 u44 44) u108 108),Z4190,Z4190⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4203 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,(R (R Z4983 u78 78) u96 96),Z779,Z779⟩,⟨(R u65 Z1695 65),(R Z5597 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),Z7060,(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4449 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5235 u96 96),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1883,(R Z5715 u60 60),Z1883,Z1883⟩,⟨Z2865,(R (R Z7234 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z402 1),(R Z4747 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,Z5360,Z1196,Z1196⟩,⟨Z2044,Z6733,Z2044,Z2044⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7445 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z593,(R Z4857 u60 60),Z593,Z593⟩,⟨Z1424,Z5454,Z1424,Z1424⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6901,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3633,(R (R Z7682 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4274,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z5008 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u50 Z1729 50),(R Z5635 u96 96),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7096,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R Z294 u78 78),Z4494,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1067,Z5267,Z1067,Z1067⟩,⟨Z1921,Z5771,Z1921,Z1921⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z7287 u44 44) u108 108),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z456,Z4784,Z456,Z456⟩,⟨(R u57 Z1244 57),Z5390,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2070,Z6786,Z2070,Z2070⟩,⟨Z3372,(R (R Z7475 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z641,Z4888,Z641,Z641⟩,⟨(R u94 Z1475 94),Z5493,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u43 Z2407 43),Z6932,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3866,(R (R Z7729 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4350,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u50 Z883 50),(R Z5039 u78 78),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨Z1765,Z5660,Z1765,Z1765⟩,⟨Z2764,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),(R Z4584 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1104 94),Z5304,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z1973 u118 118),(R Z5830 u60 60),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2962 121),(R (R Z7349 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z490,(R Z4811 u60 60),Z490,Z490⟩,⟨Z1296,(R Z5413 u60 60),Z1296,Z1296⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z6835 u44 44) u108 108),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3441,Z7532,Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z4933 u78 78),Z705,Z705⟩,⟨Z1558,Z5521,Z1558,Z1558⟩,⟨Z2451,(R (R Z6978 u44 44) u108 108),Z2451,Z2451⟩,⟨Z4010,(R (R (R Z7759 u28 28) u44 44) u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4402,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z5203,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,Z5689,Z1825,Z1825⟩,⟨Z2840,Z7181,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z344 7),(R Z4716 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5338 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R Z5866 u60 60),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3069 u107 107),Z7404,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4831 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,(R Z5435 u96 96),Z1373,Z1373⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z6874 u44 44) u108 108),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3505,Z7613,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4953 u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u96 96),Z5569,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2507,(R (R Z7027 u44 44) u108 108),Z2507,Z2507⟩,⟨(R Z4076 u78 78),(R (R Z7799 u44 44) u108 108),(R Z4076 u78 78),(R Z4076 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4235,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,(R (R (R Z4989 u60 60) u78 78) u96 96),Z791,Z791⟩,⟨(R u65 Z1703 65),(R Z5609 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7069,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4461 u60 60) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5245 u60 60) u96 96),Z1023,Z1023⟩,⟨Z1894,(R Z5736 u60 60),Z1894,Z1894⟩,⟨Z2872,(R Z7250 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z422 65),Z4768,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5368,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2050,Z6749,Z2050,Z2050⟩,⟨Z3319,(R Z7450 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z597 u108 108),Z4864,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1434 84),Z5469,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6906,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3649,(R Z7692 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4295,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z5014 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R (R Z5645 u60 60) u96 96),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7103 u44 44) u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4506 u60 60),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1074,Z5273,Z1074,Z1074⟩,⟨Z1925,(R Z5781 u60 60),Z1925,Z1925⟩,⟨(R u116 Z2923 116),Z7295,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z461,Z4792,Z461,Z461⟩,⟨(R u57 Z1251 57),(R Z5395 u60 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2074,Z6793,Z2074,Z2074⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z649 u78 78),(R Z4899 u60 60),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1485,Z5502,Z1485,Z1485⟩,⟨(R u43 Z2418 43),Z6937,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3931,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z5048 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u43 Z1773 43),Z5665,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7146,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4647,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1113 94),(R Z5310 u60 60),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1981 7),Z5836,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R (R Z7366 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u43 Z497 43),Z4815,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R u94 Z1315 94),(R Z5417 u60 60),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u57 Z2102 57),(R Z6843 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3447,(R (R Z7557 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4939 u78 78) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,Z5529,Z1563,Z1563⟩,⟨Z2463,(R Z6992 u28 28),Z2463,Z2463⟩,⟨Z4024,Z7769,Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z159,(R Z4414 u60 60),Z159,Z159⟩,⟨Z958,(R Z5209 u96 96),Z958,Z958⟩,⟨(R u116 Z1847 116),Z5699,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2850,Z7193,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),(R Z4729 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5345 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z5872 u60 60),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z7416,Z3231,Z3231⟩⟩,⟨⟨Z551,(R Z4837 u96 96),Z551,Z551⟩,⟨Z1381,(R Z5440 u96 96),Z1381,Z1381⟩,⟨(R (R Z2186 u108 108) u122 122),Z6886,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3521,Z7624,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z4959 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z5580,Z1614,Z1614⟩,⟨(R u57 (R u50 Z2516 50) 57),Z7041,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,⟨(R Z4094 u78 78),(R (R Z7819 u44 44) u108 108),(R Z4094 u78 78),(R Z4094 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4245 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4994 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u50 Z1715 50),(R (R Z5615 u60 60) u96 96),(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨(R u116 Z2644 116),Z7073,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z265,(R Z4468 u96 96),Z265,Z265⟩,⟨Z1044,Z5251,Z1044,Z1044⟩,⟨Z1902,(R Z5748 u60 60),Z1902,Z1902⟩,⟨Z2876,Z7258,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z430 65),Z4773,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5372,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2058,(R (R Z6760 u44 44) u108 108),Z2058,Z2058⟩,⟨Z3325,Z7461,Z3325,Z3325⟩⟩,⟨⟨Z606,Z4876,Z606,Z606⟩,⟨(R Z1443 u96 96),Z5481,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6919,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3668,(R (R Z7701 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R Z5019 u60 60) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,(R Z5649 u96 96),Z1753,Z1753⟩,⟨Z2735,(R (R Z7114 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4547 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5785,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z7300,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z476,(R Z4797 u60 60),Z476,Z476⟩,⟨(R u121 Z1271 121),Z5400,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2078,Z6799,Z2078,Z2078⟩,⟨Z3388,(R (R Z7508 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z654,(R Z4922 u78 78),Z654,Z654⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5506 u60 60),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2431,(R (R Z6942 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3983,(R Z7743 u28 28),Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z87,(R Z4372 u96 96),Z87,Z87⟩,⟨Z917,(R (R Z5056 u60 60) u78 78),Z917,Z917⟩,⟨(R Z1813 u107 107),(R Z5670 u60 60),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2827,(R (R Z7159 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z336 7),(R Z4667 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1125 u118 118),Z5319,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),(R Z5845 u60 60),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7377,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,Z4822,Z514,Z514⟩,⟨(R u94 Z1331 94),Z5424,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2126 121),Z6848,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z4944 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1579,(R Z5540 u60 60),Z1579,Z1579⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,⟨(R Z4044 u60 60),Z7777,(R Z4044 u60 60),(R Z4044 u60 60)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4421 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5215,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1857,(R Z5703 u60 60),Z1857,Z1857⟩,⟨Z2855,Z7203,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),(R Z4735 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z5350 u60 60) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6717,Z2030,Z2030⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7425,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z574,Z4842,Z574,Z574⟩,⟨Z1388,Z5444,Z1388,Z1388⟩,⟨(R u43 Z2207 43),Z6890,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3546,(R Z7645 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z764,(R (R Z4966 u78 78) u96 96),Z764,Z764⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5587 u96 96),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4114 u60 60) u78 78),(R (R Z7827 u44 44) u108 108),(R (R Z4114 u60 60) u78 78),(R (R Z4114 u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4255,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4999 u78 78),Z811,Z811⟩,⟨Z1723,(R Z5628 u96 96),Z1723,Z1723⟩,⟨(R u116 Z2697 116),(R (R Z7078 u44 44) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z270,Z4473,Z270,Z270⟩,⟨Z1056,Z5257,Z1056,Z1056⟩,⟨Z1911,Z5765,Z1911,Z1911⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7273,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z446,Z4779,Z446,Z446⟩,⟨(R Z1232 u96 96),Z5378,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2064,Z6773,Z2064,Z2064⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4882,Z620,Z620⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5486 u60 60),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6924,Z2401,Z2401⟩,⟨Z3823,(R (R Z7714 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4318 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u50 Z871 50),(R Z5033 u78 78),(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R Z1761 u114 114),Z5655,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7124 u44 44) u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z324 71),Z4563,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5294,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1954,Z5818,Z1954,Z1954⟩,⟨(R u121 Z2955 121),Z7325,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,Z4801,Z486,Z486⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,(R (R Z6814 u44 44) u108 108),Z2082,Z2082⟩,⟨Z3417,(R Z7522 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4927 u78 78),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R Z5513 u96 96),Z1554,Z1554⟩,⟨Z2443,Z6964,Z2443,Z2443⟩,⟨Z3994,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4383,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5197,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1817 u107 107),Z5684,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2831,(R (R Z7169 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z340 7),(R Z4702 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R Z5325 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5850 u60 60),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R (R Z7392 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z540,(R Z4826 u96 96),Z540,Z540⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5429 u60 60),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2145,Z6853,Z2145,Z2145⟩,⟨Z3498,Z7597,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z736 71),(R Z4949 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1595,Z5550,Z1595,Z1595⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7006,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨(R Z4059 u78 78),(R (R Z7783 u44 44) u108 108),(R Z4059 u78 78),(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4437 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5220 u60 60),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1871,(R Z5707 u60 60),Z1871,Z1871⟩,⟨Z2860,Z7208,Z2860,Z2860⟩⟩,⟨⟨Z387,(R Z4741 u78 78),Z387,Z387⟩,⟨Z1177,Z5355,Z1177,Z1177⟩,⟨Z2038,Z6724,Z2038,Z2038⟩,⟨Z3257,Z7438,Z3257,Z3257⟩⟩,⟨⟨Z583,(R Z4847 u60 60),Z583,Z583⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨(R (R (R u43 Z2213 43) u44 44) u171 171),Z6894,(R (R (R u43 Z2213 43) u44 44) u171 171),(R (R (R u43 Z2213 43) u44 44) u171 171)⟩,⟨Z3606,Z7659,Z3606,Z3606⟩⟩,⟨⟨Z772,(R (R Z4977 u60 60) u78 78),Z772,Z772⟩,⟨(R u1 Z1672 1),(R Z5593 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u50 Z2570 50),Z7056,(R u50 Z2570 50),(R u50 Z2570 50)⟩,⟨Z4191,(R (R Z7837 u44 44) u108 108),Z4191,Z4191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4204 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,(R (R Z4984 u78 78) u96 96),Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z5598 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7061,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4450 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5237 u96 96),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1885,Z5716,Z1885,Z1885⟩,⟨Z2866,Z7241,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z415 65),(R Z4748 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5361 u60 60),Z1197,Z1197⟩,⟨Z2046,Z6737,Z2046,Z2046⟩,⟨(R Z3263 u125 125),(R Z7446 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z594 u108 108),Z4860,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1428 84),Z5460,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6902,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R Z7688 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4283,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5010 u60 60) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u50 Z1732 50),(R (R Z5636 u60 60) u96 96),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7097 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R Z295 u78 78),Z4498,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1070,Z5269,Z1070,Z1070⟩,⟨Z1922,(R Z5772 u60 60),Z1922,Z1922⟩,⟨(R u116 Z2910 116),(R (R Z7289 u44 44) u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z457,(R Z4786 u96 96),Z457,Z457⟩,⟨(R u57 Z1245 57),Z5392,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z6787,Z2071,Z2071⟩,⟨Z3373,(R (R Z7479 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z644,Z4894,Z644,Z644⟩,⟨(R u94 Z1476 94),Z5499,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u43 Z2408 43),Z6933,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3868,(R Z7733 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4354,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u50 Z884 50),(R (R Z5040 u60 60) u78 78),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨(R u43 Z1767 43),(R Z5661 u60 60),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7136 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4623,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z5305 u60 60),Z1105,Z1105⟩,⟨(R (R Z1974 u110 110) u118 118),Z5831,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R Z7354 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4812,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5414,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6839 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3443,(R (R Z7535 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4935 u60 60) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,Z5522,Z1559,Z1559⟩,⟨(R Z2452 u107 107),(R Z6982 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z4011,(R Z7760 u28 28),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4403,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),Z5204,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,Z5690,Z1831,Z1831⟩,⟨Z2842,(R (R Z7184 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z361 71),(R Z4721 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5340 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z5868 u60 60),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3106 116),Z7405,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z546,(R Z4833 u96 96),Z546,Z546⟩,⟨Z1374,(R Z5436 u96 96),Z1374,Z1374⟩,⟨Z2171,(R (R Z6878 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3506,(R (R Z7614 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R Z4954 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u96 96),(R Z5570 u60 60),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R (R Z7031 u44 44) u108 108),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨(R Z4082 u78 78),(R (R Z7808 u44 44) u108 108),(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4236,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z802,(R (R Z4990 u78 78) u96 96),Z802,Z802⟩,⟨(R u65 Z1704 65),(R Z5610 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2637 u52 52) u179 179),Z7070,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4462 u60 60) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5247,Z1032,Z1032⟩,⟨Z1898,Z5737,Z1898,Z1898⟩,⟨Z2873,(R Z7252 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z424 65),Z4769,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5369,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,Z6753,Z2052,Z2052⟩,⟨Z3320,Z7454,Z3320,Z3320⟩⟩,⟨⟨(R Z598 u108 108),Z4865,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1435 84),Z5470,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,Z6910,Z2332,Z2332⟩,⟨Z3651,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z4302,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5016 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z5646 u96 96),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7106,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4508 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,(R Z5275 u60 60),Z1075,Z1075⟩,⟨Z1928,Z5782,Z1928,Z1928⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7297 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z462,Z4794,Z462,Z462⟩,⟨(R u121 Z1265 121),Z5396,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2075,Z6794,Z2075,Z2075⟩,⟨Z3384,Z7493,Z3384,Z3384⟩⟩,⟨⟨(R Z650 u78 78),(R Z4901 u60 60),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1487,Z5503,Z1487,Z1487⟩,⟨(R u43 Z2420 43),Z6938,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3947,(R Z7738 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4364 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R (R Z5049 u60 60) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u43 Z1779 43),Z5667,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2771 u125 125),(R (R Z7148 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4654,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5312 u60 60),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R Z5837 u60 60),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7367,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z499,Z4816,Z499,Z499⟩,⟨(R u94 Z1319 94),Z5419,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 Z2115 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3469,(R (R Z7561 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R Z4940 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,(R Z5530 u60 60),Z1566,Z1566⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z6993 u28 28),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4030,Z7771,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4416 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,Z5210,Z969,Z969⟩,⟨(R u116 Z1850 116),(R Z5700 u60 60),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2852,Z7194,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z365 71),(R Z4730 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5347 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z7419 u44 44) u108 108),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z557,Z4838,Z557,Z557⟩,⟨Z1384,(R (R Z5441 u60 60) u96 96),Z1384,Z1384⟩,⟨(R (R Z2187 u110 110) u122 122),Z6887,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3522,(R (R Z7627 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z754,(R Z4962 u78 78),Z754,Z754⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5582 u60 60),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u57 Z2518 57),Z7042,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4095 u78 78),Z7820,(R Z4095 u78 78),(R Z4095 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4995 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1717,(R Z5616 u96 96),Z1717,Z1717⟩,⟨(R u116 Z2645 116),Z7074,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z267,Z4469,Z267,Z267⟩,⟨Z1046,Z5253,Z1046,Z1046⟩,⟨Z1903,(R Z5750 u60 60),Z1903,Z1903⟩,⟨Z2877,(R (R Z7261 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z431 65),Z4774,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5374,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2059,Z6764,Z2059,Z2059⟩,⟨Z3326,Z7463,Z3326,Z3326⟩⟩,⟨⟨Z609,Z4878,Z609,Z609⟩,⟨Z1447,Z5483,Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),Z6920,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3689,Z7705,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4307 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5020 u78 78),Z859,Z859⟩,⟨Z1756,(R (R Z5650 u60 60) u96 96),Z1756,Z1756⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7118 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4548 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,Z5288,Z1082,Z1082⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5786 u60 60),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),(R (R Z7303 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z480,Z4798,Z480,Z480⟩,⟨(R u121 Z1274 121),(R Z5401 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2079,(R (R Z6802 u44 44) u108 108),Z2079,Z2079⟩,⟨Z3390,Z7514,Z3390,Z3390⟩⟩,⟨⟨Z657,(R (R Z4924 u78 78) u96 96),Z657,Z657⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5508 u60 60),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2435,Z6943,Z2435,Z2435⟩,⟨Z3986,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z88,Z4373,Z88,Z88⟩,⟨Z928,Z5193,Z928,Z928⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨Z2828,Z7162,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z337 7),(R Z4668 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5320,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5846,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7378,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z522,Z4823,Z522,Z522⟩,⟨(R Z1338 u122 122),Z5426,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),Z6849,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R Z4945 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z5543,Z1591,Z1591⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7001,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4048,(R (R Z7778 u44 44) u108 108),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4422 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),Z5217,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1860 116),Z5704,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2856,Z7204,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z369 71),(R Z4736 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5351 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2033,Z6719,Z2033,Z2033⟩,⟨Z3254,Z7427,Z3254,Z3254⟩⟩,⟨⟨Z575,Z4844,Z575,Z575⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨(R u43 Z2208 43),(R Z6891 u28 28),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3547,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z768,(R Z4967 u78 78),Z768,Z768⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5588 u96 96),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2550 121),Z7052,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R (R Z4115 u60 60) u78 78),(R (R Z7829 u44 44) u108 108),(R (R Z4115 u60 60) u78 78),(R (R Z4115 u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4259,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z5000 u60 60) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u50 Z1724 50),(R Z5629 u96 96),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u116 Z2698 116),Z7081,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z286,Z4475,Z286,Z286⟩,⟨Z1058,Z5263,Z1058,Z1058⟩,⟨Z1914,(R Z5766 u60 60),Z1914,Z1914⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z7274 u44 44) u108 108),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z450,Z4781,Z450,Z450⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨Z2067,(R (R Z6775 u44 44) u108 108),Z2067,Z2067⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩,⟨⟨Z621,Z4884,Z621,Z621⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5487,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2402 43),Z6925,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3824,(R (R Z7719 u44 44) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4320 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u50 Z873 50),(R (R Z5034 u60 60) u78 78),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R Z1762 u114 114),Z5656,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2757,Z7127,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z325 71),(R Z4581 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5295,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z5820,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R (R Z7328 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4805,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5410 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6818,Z2083,Z2083⟩,⟨Z3422,(R Z7524 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4929 u78 78),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1555,(R Z5514 u96 96),Z1555,Z1555⟩,⟨(R Z2448 u107 107),(R (R Z6967 u44 44) u108 108),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3996,(R Z7751 u28 28),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4391,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),Z5198,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1818,(R Z5685 u60 60),Z1818,Z1818⟩,⟨Z2832,Z7173,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),(R Z4703 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5326,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5851,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R (R Z7394 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4827 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5431 u96 96),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R Z6859 u44 44) u108 108),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3500,(R (R Z7601 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4950 u60 60) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1597,Z5563,Z1597,Z1597⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7012 u44 44) u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R Z4067 u78 78),(R (R Z7787 u44 44) u108 108),(R Z4067 u78 78),(R Z4067 u78 78)⟩⟩⟩,⟨⟨⟨Z189,(R Z4439 u96 96),Z189,Z189⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5221,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1873,Z5710,Z1873,Z1873⟩,⟨Z2862,(R (R Z7211 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),(R Z4743 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5356,Z1182,Z1182⟩,⟨Z2041,Z6725,Z2041,Z2041⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7440 u44 44) u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z584,Z4848,Z584,Z584⟩,⟨Z1393,Z5451,Z1393,Z1393⟩,⟨(R (R u43 Z2215 43) u171 171),Z6895,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3610,(R (R Z7663 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z774,(R Z4978 u78 78),Z774,Z774⟩,⟨(R u65 Z1689 65),(R Z5594 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z7057,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4194,(R (R Z7843 u44 44) u108 108),Z4194,Z4194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4205,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z782,(R (R Z4986 u78 78) u96 96),Z782,Z782⟩,⟨(R u65 Z1700 65),(R Z5603 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R (R Z7064 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4451 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5239 u96 96),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1888,(R Z5730 u60 60),Z1888,Z1888⟩,⟨Z2868,(R (R Z7244 u44 44) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4749 u60 60) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z5362,Z1202,Z1202⟩,⟨Z2047,(R Z6738 u28 28),Z2047,Z2047⟩,⟨Z3317,(R Z7448 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z595 u108 108),Z4861,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1429 84),(R Z5462 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6903,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3641,(R Z7689 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4284,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5011 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R Z5637 u96 96),Z1734,Z1734⟩,⟨(R u116 Z2709 116),Z7099,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z296,Z4500,Z296,Z296⟩,⟨Z1072,Z5270,Z1072,Z1072⟩,⟨Z1923,Z5779,Z1923,Z1923⟩,⟨(R u116 Z2911 116),Z7293,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z459,Z4787,Z459,Z459⟩,⟨(R u57 Z1248 57),Z5393,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2072,(R (R Z6789 u44 44) u108 108),Z2072,Z2072⟩,⟨Z3375,(R (R Z7483 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z646 u78 78),(R Z4896 u60 60),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u94 Z1478 94),Z5500,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u43 Z2412 43),Z6934,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3895,(R Z7734 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4356,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z5041 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u43 Z1770 43),Z5662,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7141 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4643 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1107 94),(R Z5308 u60 60),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5833 u60 60),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7355 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4813 u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5415 u60 60),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6840 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3445,(R (R Z7542 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R Z4936 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,Z5525,Z1560,Z1560⟩,⟨(R Z2453 u107 107),Z6985,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z4020,(R (R (R Z7763 u28 28) u44 44) u108 108),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z141,Z4408,Z141,Z141⟩,⟨(R u84 Z948 84),(R Z5206 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z5691 u60 60),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨Z2843,Z7191,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z362 71),(R Z4722 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5342 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z5869 u60 60),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7407 u44 44) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z547,(R Z4835 u96 96),Z547,Z547⟩,⟨Z1378,(R Z5438 u96 96),Z1378,Z1378⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z6880 u44 44) u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3517,Z7617,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R Z4955 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u96 96),Z5571,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7037,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨(R Z4083 u78 78),(R (R Z7812 u44 44) u108 108),(R Z4083 u78 78),(R Z4083 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4238,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4991 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1712,(R Z5612 u96 96),Z1712,Z1712⟩,⟨(R u116 Z2640 116),Z7071,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z247,(R (R Z4463 u60 60) u96 96),Z247,Z247⟩,⟨Z1038,Z5248,Z1038,Z1038⟩,⟨Z1899,Z5743,Z1899,Z1899⟩,⟨Z2874,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z427 65),(R Z4771 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5370,Z1212,Z1212⟩,⟨Z2054,(R Z6754 u28 28),Z2054,Z2054⟩,⟨Z3321,(R (R Z7457 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z4866 u60 60),Z599,Z599⟩,⟨Z1436,(R Z5471 u60 60),Z1436,Z1436⟩,⟨Z2334,(R (R Z6913 u44 44) u108 108),Z2334,Z2334⟩,⟨Z3663,Z7697,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4303,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5017 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,(R Z5647 u96 96),Z1749,Z1749⟩,⟨(R u116 (R Z2713 u114 114) 116),Z7107,(R u116 (R Z2713 u114 114) 116),(R u116 (R Z2713 u114 114) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4510,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,Z5276,Z1076,Z1076⟩,⟨Z1931,Z5783,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z7298,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z469,Z4795,Z469,Z469⟩,⟨(R u121 Z1268 121),Z5398,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2076,Z6795,Z2076,Z2076⟩,⟨Z3385,(R (R Z7497 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z4903 u60 60),Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z5504 u60 60),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2429,Z6939,Z2429,Z2429⟩,⟨(R Z3974 u78 78),(R Z7740 u28 28),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z5052 u60 60) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u43 Z1782 43),Z5668,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2825,Z7151,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4665 u60 60),Z334,Z334⟩,⟨(R u94 Z1116 94),Z5315,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1986 7),Z5843,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z7370,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u43 Z503 43),Z4818,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u94 Z1320 94),Z5421,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u121 Z2117 121),(R Z6845 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,Z7581,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z4941 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1568,Z5531,Z1568,Z1568⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6994 u28 28),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z4038,(R (R Z7772 u44 44) u108 108),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4419,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),Z5211,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1854 116),Z5701,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2853,Z7195,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z366 71),(R Z4732 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5348 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z6715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7420,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4839,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1386,(R Z5442 u96 96),Z1386,Z1386⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6888,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3524,Z7636,Z3524,Z3524⟩⟩,⟨⟨Z758,(R (R Z4964 u60 60) u78 78),Z758,Z758⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5584 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2544 121),(R Z7043 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z4096 u78 78),Z7822,(R Z4096 u78 78),(R Z4096 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z809 u96 96),(R Z4997 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u50 Z1718 50),(R Z5625 u96 96),(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨(R u116 Z2647 116),Z7075,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z268,Z4471,Z268,Z268⟩,⟨Z1049,Z5255,Z1049,Z1049⟩,⟨Z1905,(R Z5752 u60 60),Z1905,Z1905⟩,⟨Z2878,Z7262,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4776,Z436,Z436⟩,⟨Z1224,Z5375,Z1224,Z1224⟩,⟨Z2061,(R Z6769 u28 28),Z2061,Z2061⟩,⟨Z3351,(R (R Z7464 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4880,Z615,Z615⟩,⟨Z1461,Z5484,Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3696,(R (R Z7708 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5029 u78 78),Z864,Z864⟩,⟨(R Z1759 u114 114),(R (R Z5652 u60 60) u96 96),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7120,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),Z4559,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R Z5290 u60 60),Z1088,Z1088⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5787,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),Z7313,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z481,Z4799,Z481,Z481⟩,⟨(R u121 Z1276 121),Z5402,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2080,(R Z6808 u28 28),Z2080,Z2080⟩,⟨Z3412,Z7515,Z3412,Z3412⟩⟩,⟨⟨Z663,(R Z4925 u78 78),Z663,Z663⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R Z5509 u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨Z2437,Z6952,Z2437,Z2437⟩,⟨Z3990,(R Z7747 u28 28),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z5195 u96 96),Z932,Z932⟩,⟨(R Z1815 u107 107),Z5682,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2829,(R (R Z7163 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),Z4672,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5322,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5847,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z525,(R Z4824 u60 60),Z525,Z525⟩,⟨Z1341,Z5427,Z1341,Z1341⟩,⟨(R Z2131 u107 107),Z6851,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3491,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R Z4947 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1592,Z5544,Z1592,Z1592⟩,⟨Z2489,Z7002,Z2489,Z2489⟩,⟨(R Z4055 u78 78),Z7779,(R Z4055 u78 78),(R Z4055 u78 78)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4428 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5218,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1863 116),(R Z5705 u60 60),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2858,(R Z7205 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4738 u78 78) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5352,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,Z6720,Z2035,Z2035⟩,⟨Z3255,(R (R Z7430 u44 44) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z577,Z4845,Z577,Z577⟩,⟨Z1390,Z5447,Z1390,Z1390⟩,⟨(R (R (R u43 Z2210 43) u44 44) u171 171),Z6892,(R (R (R u43 Z2210 43) u44 44) u171 171),(R (R (R u43 Z2210 43) u44 44) u171 171)⟩,⟨Z3548,Z7652,Z3548,Z3548⟩⟩,⟨⟨Z770,(R Z4971 u78 78),Z770,Z770⟩,⟨(R u1 Z1663 1),(R Z5590 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z7054,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R (R Z4116 u60 60) u78 78),Z7831,(R (R Z4116 u60 60) u78 78),(R (R Z4116 u60 60) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4263 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5001 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u50 Z1726 50),(R (R Z5630 u60 60) u96 96),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7087,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z289,Z4484,Z289,Z289⟩,⟨Z1062,Z5264,Z1062,Z1062⟩,⟨Z1919,Z5767,Z1919,Z1919⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7279 u44 44) u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z452,(R Z4782 u60 60),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5380 u60 60),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,Z6782,Z2068,Z2068⟩,⟨Z3357,(R (R Z7470 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z625,Z4886,Z625,Z625⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5491,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,⟨Z3825,(R (R Z7723 u44 44) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z881,(R Z5035 u78 78),Z881,Z881⟩,⟨(R Z1763 u114 114),Z5658,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2758,(R Z7129 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),(R Z4582 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5296 u60 60),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1963,(R Z5821 u60 60),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7332,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4808,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1282,Z5411,Z1282,Z1282⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z6825 u44 44) u108 108),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3427,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4930 u78 78),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1556,(R Z5516 u96 96),Z1556,Z1556⟩,⟨(R Z2449 u107 107),Z6975,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4000 u96 96),(R Z7753 u28 28),(R Z4000 u96 96),(R Z4000 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4392,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z5200,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z5686,Z1819,Z1819⟩,⟨Z2836,Z7176,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R Z4704 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5328,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z5852 u60 60),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3057 121),Z7402,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4828 u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1368,(R Z5432 u96 96),Z1368,Z1368⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z6865 u44 44) u108 108),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3501,(R (R Z7608 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z740 71),(R Z4951 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1598,(R Z5564 u60 60),Z1598,Z1598⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7018 u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R (R Z4071 u78 78) u96 96),(R (R Z7791 u44 44) u108 108),(R (R Z4071 u78 78) u96 96),(R (R Z4071 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5223,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1876,Z5712,Z1876,Z1876⟩,⟨Z2863,(R (R Z7223 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R Z4744 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,Z5358,Z1184,Z1184⟩,⟨Z2042,(R (R Z6727 u44 44) u108 108),Z2042,Z2042⟩,⟨(R (R Z3259 u125 125) u128 128),Z7443,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z586,Z4849,Z586,Z586⟩,⟨(R u84 Z1422 84),(R Z5452 u60 60),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2295,(R (R Z6897 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3613,Z7668,Z3613,Z3613⟩⟩,⟨⟨Z777,(R (R Z4979 u78 78) u96 96),Z777,Z777⟩,⟨(R u65 Z1692 65),(R Z5595 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R Z7058 u28 28),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4195,(R (R Z7845 u44 44) u108 108),Z4195,Z4195⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37633 ok37633)
