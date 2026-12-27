import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 972874286601994262) (lf 57349)) (node (lf 123708011454621) (lf 1008922873824018516) (lf 123708011454621) (lf 123708011454621)) (node (lf 1144019870952046750) (lf 1144008871808794668) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 15772475619) (lf 666609718919331852) (lf 15772475619) (lf 15772475619))) (node (node (lf 92368171745412) (lf 3285391) (lf 1071984265669754916) (lf 92368171745412)) (node (lf 26940786663433) (lf 9371702679952213475356) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1053941276905127988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 7453115184498247565320) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 864783496492089384) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 9371900838335818137628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 9371909865326282195008) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 8781559980984648679432) (lf 974899) (lf 974899))) (node (node (lf 2214764553) (lf 1144013269854748679) (lf 2214764553) (lf 2214764553)) (node (lf 4094074917) (lf 1080956277062664232) (lf 4094074917) (lf 4094074917)) (node (lf 9076770979996205891734) (lf 1080976068808933452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 7453376395475658784780) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138823) (lf 3162443) (lf 6051252716781923729434) (lf 1138823)) (node (lf 11476983971) (lf 117655797940235) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 8265006135112823734324) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 134704671129620) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 1044946175365038118) (lf 81000834017446539126980612)) (node (lf 1044931881915957412) (lf 810733699665920028) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 8633995063081749282874) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 7674521149379438624776) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812111379) (lf 810742494416699403) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1080949680529866780) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 1008918473160097864) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 918839886160166976) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362510377) (lf 8633886968994110799916) (lf 4362510377) (lf 4362510377)) (node (lf 14094516378) (lf 1053959967663226966) (lf 14094516378) (lf 14094516378)) (node (lf 3326223) (lf 7453178241490100633620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 7453223284083444187168) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 8053882887) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 7896125296833490157620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 118757994225696) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 3506559) (lf 7674755355251759988778) (lf 253969)) (node (lf 129205167055019) (lf 8633913981795782049820) (lf 129205167055019) (lf 129205167055019)) (node (lf 936861435992506508) (lf 1053944574500438074) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372026984762366017742) (lf 7453223270889304653832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509587) (lf 94566053412875) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783081) (lf 8855247895680004816936) (lf 106114751783081) (lf 106114751783081)) (node (lf 1531287650685304852) (lf 117655797940296) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986798679) (lf 1044917586317459468) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971467575436) (lf 1144019866924613643) (lf 87971467575436) (lf 87971467575436)) (node (lf 11585104750433446215706) (lf 7822284272944942678060) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140202833862871) (lf 1080990361923141732) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 972874286467776532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3391845) (lf 6494001601647080685604) (lf 319495)) (node (lf 88859811084653856798556166) (lf 131950456012912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 8486466143189543338036) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355992209000575352874) (lf 134704671522884) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1433739) (lf 85770967482396) (lf 1044946177378304068) (lf 1433739)) (node (lf 33538124849165) (lf 963856087936204828) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448519) (lf 1035933474257174592) (lf 14027448519) (lf 14027448519)) (node (lf 132507192074417) (lf 7453277314084833198088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810733704834072708) (lf 1008905279020367883) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497320592) (lf 92365688209448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441748167) (lf 131949449314376) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832141422) (lf 7305649320498383061004) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14966579355) (lf 131948912115723) (lf 14966579355) (lf 14966579355)) (node (lf 1581243) (lf 918828890037256236) (lf 1581243) (lf 1581243)) (node (lf 193520556703776) (lf 1103463281693196296) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211569) (lf 7231844335302459260950) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 972885281718435862) (lf 548871)) (node (lf 1008911880453079196) (lf 1035944471588290644) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362477601) (lf 7822257255745224917044) (lf 4362477601) (lf 4362477601)) (node (lf 15772442787) (lf 1103469879031496716) (lf 15772442787) (lf 15772442787))) (node (node (lf 106507) (lf 3408241) (lf 1044928583178731558) (lf 106507)) (node (lf 2751766537) (lf 774704902646890524) (lf 2751766537) (lf 2751766537)) (node (lf 129206509478091) (lf 1144013269855305780) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 5903624711100845686792) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 92368037249064) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8486511165991677591580) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 1035933474257403968) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 999917873659625480) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 864793392096739386) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 1053934679835361320) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159866687700) (lf 8634085149367948017748) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227913) (lf 8191264172823892541452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3375437) (lf 7453232287984164061210) (lf 1204363)) (node (lf 15235113123) (lf 1035951068658057312) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 8855301945472603127860) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 1103492969447112726) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 3375485) (lf 7231916403891613597738) (lf 112710479126669)) (node (lf 1044931881915941000) (lf 810733701544968220) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12248998395249496195084) (lf 954865382295502906) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735783) (lf 7453178234893030866952) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 864785695515344940) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 7084324435803647606824) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 112158239719496) (lf 14430150867) (lf 14430150867)) (node (lf 991349) (lf 8191020978444014092300) (lf 991349) (lf 991349))) (node (node (lf 33537319477261) (lf 105562445217856) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120606761) (lf 7084387488397454164012) (lf 8120606761) (lf 8120606761)) (node (lf 53332690001951) (lf 9371981935014948159574) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244315) (lf 6125057704176870785044) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 7453277327278972731424) (lf 9463472261)) (node (lf 99517413531813) (lf 139646433263627) (lf 99517413531813) (lf 99517413531813)) (node (lf 954875284410613892) (lf 8633995059783214399540) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 134705745002532) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647179) (lf 9329115143) (lf 1071984266072408106) (lf 647179)) (node (lf 8633913991695816810634) (lf 864776895194464284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 8634112156672061128762) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 7305658325498614562824) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704687637) (lf 837768496066019380) (lf 5704687637) (lf 5704687637)) (node (lf 97318390276241) (lf 9371783751342576058408) (lf 97318390276241) (lf 97318390276241)) (node (lf 117112149942421) (lf 123153356161096) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 7305604284502109274124) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 117656804573256) (lf 2214846491) (lf 2214846491)) (node (lf 12550758555) (lf 864785694508711980) (lf 12550758555) (lf 12550758555)) (node (lf 17114587351) (lf 1144042956669141092) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3539301) (lf 7453250307880231714852) (lf 1368199)) (node (lf 11342766243) (lf 139647305891960) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575395639430) (lf 1008905279289163828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407546245291) (lf 118761215451216) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695879) (lf 1035913683047514123) (lf 1071984267817238596) (lf 1695879)) (node (lf 11068316686594672459788) (lf 1144000075715379228) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972619) (lf 1144019866924679232) (lf 14966972619) (lf 14966972619)) (node (lf 132507057660081) (lf 7674728314962298044424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 98965375451188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 1144006672785145896) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 954875279242330188) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310388959) (lf 8781388846397831544844) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1318945) (lf 9329115208) (lf 1318945) (lf 1318945)) (node (lf 1581231) (lf 9371900847131911159852) (lf 1581231) (lf 1581231)) (node (lf 123709622460577) (lf 1103472077786349576) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 972865490508840982) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 7674755344256643710998) (lf 548883)) (node (lf 1335331) (lf 116557293224020) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8633913994989921583156) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105700) (lf 127552745070604) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1155211) (lf 3506545) (lf 7305793449980110340134) (lf 1155211)) (node (lf 128104447402149) (lf 774704904525938716) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893198019) (lf 864793389747929146) (lf 13893198019) (lf 13893198019)) (node (lf 69826572574827) (lf 7674512142180183867400) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715081) (lf 1053934681110429736) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 9371954881531346681884) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 8634112159970596012096) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 5534689831825006821388) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 1035930175722176523) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098977826827436180) (lf 6862999537914772619308) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15034163414) (lf 1144030862041186388) (lf 15034163414) (lf 15034163414)) (node (lf 3195149) (lf 1044949472155140108) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3490125) (lf 7453250302382673575962) (lf 1597587)) (node (lf 29140078370853) (lf 123154362990688) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530236715075) (lf 954862082686779444) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777063) (lf 765696607303057434) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835717) (lf 3473789) (lf 7453367404769078444074) (lf 112711552835717)) (node (lf 58827831877675) (lf 810733702887145500) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 9371900854828492554298) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 7453205256490795139080) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 918828887084204043) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446953) (lf 6862999535715749363752) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761491) (lf 1035944469373550664) (lf 1761491) (lf 1761491)) (node (lf 2007253) (lf 6051207673089068548108) (lf 2007253) (lf 2007253))) (node (node (lf 10478020865789331144716) (lf 1053947873035026443) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 991297) (lf 8264979109117012951084) (lf 991297) (lf 991297)) (node (lf 12913153249393488019486) (lf 1080987063388242016) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391773) (lf 1044925283435839508) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 972886381901168672) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 126451891093515) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 116561924366468) (lf 8265096207105371308084) (lf 116561924366468) (lf 116561924366468)) (node (lf 131957033582760) (lf 1103492970789290026) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 647215) (lf 810733704162213916) (lf 972888581998198832) (lf 647215)) (node (lf 26941055131685) (lf 8265006121918684200988) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 9371999934020294885434) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 1044926382142177288) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 83418980840616371454885892) (lf 98965106786356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833297) (lf 8265006128515753967656) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098995421161226388) (lf 139646433263688) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040507) (lf 6051252709085342334988) (lf 1040507) (lf 1040507))) (node (node (lf 6375596059) (lf 123154631229512) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 963864884029227052) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579599) (lf 1053968764695822438) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244331) (lf 7674755343157132083220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751602697) (lf 3457383) (lf 7453277329477995986980) (lf 2751602697)) (node (lf 15503515811) (lf 7084306414808068325404) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 1053941275965554740) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 134706148081774) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 85770967646236) (lf 127557845958726) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 8855355975473992138780) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 8633995066380284166208) (lf 16040845519) (lf 16040845519)) (node (lf 1085498367919390896) (lf 7453376393276635529224) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256777031044682629126) (lf 1053941275965161483) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170899) (lf 8633995053186144632872) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 1053954470105088076) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204243271902) (lf 7305676342096147333132) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 53330676293661) (lf 954875280517398604) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341535) (lf 1035922479141126188) (lf 17114341535) (lf 17114341535)) (node (lf 1013431976446263456) (lf 1103490769484300296) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522869) (lf 7231862349700968775702) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 999917874599149590) (lf 1138821)) (node (lf 11208532131) (lf 117654455762955) (lf 11208532131) (lf 11208532131)) (node (lf 6644359235) (lf 864790089333997620) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 1103478675661520916) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 3375481) (lf 7674737338654227218470) (lf 1155085)) (node (lf 128104984289445) (lf 774704905868115996) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634004080183119200394) (lf 102262635036730) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 5903633718300100444168) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027071633) (lf 92367030124555) (lf 14027071633) (lf 14027071633)) (node (lf 1450159) (lf 1144000075715608604) (lf 1450159) (lf 1450159)) (node (lf 1080987069898670284) (lf 9371999937318829768768) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 102263910498362) (lf 12550627475) (lf 12550627475)) (node (lf 1368215) (lf 7822230229749414133804) (lf 1368215) (lf 1368215)) (node (lf 14161633435) (lf 9371999948313946046548) (lf 14161633435) (lf 14161633435)) (node (lf 3211535) (lf 7674521155976508391444) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3244369) (lf 972888580521803802) (lf 872488965)) (node (lf 55528357404677) (lf 126452897726564) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530505183301) (lf 1080962874132201524) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 1103472079396962336) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 8781532978078582079530) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 7527109337371195686940) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323589) (lf 1008908577824047162) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485263) (lf 6125057697579801018376) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 94564711235595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491159056) (lf 8264952085320225423400) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728659) (lf 1008923970718318664) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 7305586270103599759372) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 105562176946240) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064422427) (lf 837764096744439852) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321423) (lf 1053965466160939104) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 7453250299084138692628) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 8781559994178788212768) (lf 13221666949)) (node (lf 810742502000967812) (lf 128651921129578) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 8855392017465150701620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1103492971191943216) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 954848888546885643) (lf 127557845778480) (lf 1302673)) (node (lf 24741897609229) (lf 864776898415689756) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 954868679756546112) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107241) (lf 7453250292487068925960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 954862086109429812) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 918826688061177896) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 1144040757645852744) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915397509180) (lf 6125057699778824273932) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 1319071) (lf 126450682888203) (lf 1319071) (lf 1319071)) (node (lf 4362575901) (lf 1144008871808401452) (lf 4362575901) (lf 4362575901)) (node (lf 53332689952801) (lf 9372026982006338224234) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 999917874464931860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92918464454789) (lf 3457387) (lf 1044946175230820388) (lf 92918464454789)) (node (lf 26940786663461) (lf 756690506016423964) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477220814650114056) (lf 8634112153373526245428) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1071986469458493610) (lf 6051162634893771505672) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473613) (lf 774711497837576203) (lf 1071984268622544976) (lf 3288473613)) (node (lf 130304007577741) (lf 8486457122796149047324) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 954868682172563520) (lf 53331750412361) (lf 53331750412361)) (node (lf 958563) (lf 7674755336560062316552) (lf 958563) (lf 958563))) (node (node (lf 188437) (lf 98964099989511) (lf 188437) (lf 188437)) (node (lf 12550824099) (lf 8486466136592473571368) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 1035940072535146572) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 1044928581433901068) (lf 3227907) (lf 3227907))) (node (node (lf 123705863954589) (lf 1053954472319729740) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114292399) (lf 1035922480349102124) (lf 17114292399) (lf 17114292399)) (node (lf 7181475939) (lf 1103503963624030216) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 6494019608349008805910) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7305793441184017317910) (lf 90117)) (node (lf 123708011454609) (lf 1008922871206674443) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 7084387492795500675124) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1103466580496564236) (lf 15504007363) (lf 15504007363))) (node (node (lf 92368641532038) (lf 3309935) (lf 7231889380094826070054) (lf 92368641532038)) (node (lf 2751782921) (lf 6641602571436743295004) (lf 2751782921) (lf 2751782921)) (node (lf 12175328513094859710474) (lf 9371999930721760002100) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15906726061) (lf 7674476113383164837896) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 864783496760524840) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 963856090218020892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 1008911876358930496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007715) (lf 972891877848776712) (lf 1007715) (lf 1007715))) (node (node (lf 270357) (lf 1144013270459334708) (lf 270357) (lf 270357)) (node (lf 4094074901) (lf 92367030616104) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061472918) (lf 1144026463994839116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 972886380558991372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3195211) (lf 7453205266386399789082) (lf 1204359)) (node (lf 12013854883) (lf 123154362826848) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 864790091213045812) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 118757188919316) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 86321394720901) (lf 3506553) (lf 972891879862042662) (lf 86321394720901)) (node (lf 8560081976655523119240) (lf 7527082315773431414812) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388872717) (lf 8855355991966666555450) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 972859992011096072) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1812127763) (lf 810742500255236140) (lf 1812127763) (lf 1812127763)) (node (lf 1433767) (lf 1144000075715772444) (lf 1433767) (lf 1433767)) (node (lf 1080987069898653840) (lf 1035940071326974024) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 954868683179196480) (lf 15944730714125) (lf 15944730714125)) (node (lf 532533) (lf 8855247897879028072492) (lf 532533) (lf 532533)) (node (lf 122059885199514) (lf 117655798054998) (lf 122059885199514) (lf 122059885199514)) (node (lf 3227925) (lf 6051252713483388846100) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 1044925284241145888) (lf 4630618117)) (node (lf 95119098552483) (lf 9060679780) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 8265060178308352278580) (lf 117111747289283) (lf 117111747289283)) (node (lf 8781695141208057757862) (lf 134705744969760) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647185) (lf 3539327) (lf 972888581595545642) (lf 647185)) (node (lf 129205167022243) (lf 8855274910680699322396) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697804) (lf 1080966172667314234) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9372026984762366017710) (lf 1044925282630533128) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007381) (lf 94567329103916) (lf 3557007381) (lf 3557007381)) (node (lf 132503030849705) (lf 810740299956912168) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308434414017740820) (lf 1035951066443415624) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 6051225687487578062860) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321998758028) (lf 112159514787912) (lf 86321998758028) (lf 86321998758028)) (node (lf 94905178115550791936065562) (lf 864785693166534700) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025162911) (lf 126451891093604) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211559) (lf 1044931880505704468) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3424613) (lf 7231871364596804927524) (lf 581639)) (node (lf 10847144904496058220550) (lf 131950724448368) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 8634040095779488186420) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355992207350703931434) (lf 134705745264708) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1695883) (lf 85768618082315) (lf 972891881875308612) (lf 1695883)) (node (lf 11068316686594672508964) (lf 1008892084880998428) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966989007) (lf 1053947873035092032) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 972874285662470152) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954848892909928580) (lf 98962757812231) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855301943827497287824) (lf 1053934678895558696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311441748119) (lf 1144046255204073544) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832141406) (lf 7453223273088327909388) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1302679) (lf 131950724382792) (lf 1302679) (lf 1302679)) (node (lf 12953542831) (lf 954857685714108460) (lf 12953542831) (lf 12953542831)) (node (lf 123710025179345) (lf 1103464381204840456) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244337) (lf 7305631311597431685142) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 7674737329858134196246) (lf 286731)) (node (lf 8265006124671624773776) (lf 1035944469373550603) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1441187618913386528) (lf 7896044232040197341236) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1053968771877191842) (lf 720652914447876108) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 221195) (lf 3441009) (lf 7453277330577507614758) (lf 221195)) (node (lf 3288670217) (lf 7527046286976412385308) (lf 3288670217) (lf 3288670217)) (node (lf 13758980291) (lf 864793387868880954) (lf 13758980291) (lf 13758980291)) (node (lf 1080994218401956012) (lf 7231790284410349322248) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10805715085) (lf 92365687947275) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8634085118581622439964) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1053947873035321408) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 127557845450760) (lf 811059) (lf 811059))) (node (node (lf 32437673631771) (lf 864793387331960843) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517816152213) (lf 1080956277599633448) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687700) (lf 1008922872817385556) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293449) (lf 1044946173620207628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3391821) (lf 6494019610548032061466) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1035951066443415563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 864790092555223092) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 134704671146006) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552868493) (lf 3391869) (lf 7453277332776530870314) (lf 112711552868493)) (node (lf 1400875) (lf 8486313007608072929308) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 8634031091878768312378) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192058063) (lf 972862191034384392) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 864785690750451723) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605737) (lf 8855211866882985787432) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 963886874261880904) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 1044916486805815308) (lf 958565) (lf 958565))) (node (node (lf 10477894764999764770828) (lf 1035933476472012864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 991285) (lf 837764093523214380) (lf 991285) (lf 991285)) (node (lf 69825498701903) (lf 1053959968602800214) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 6272631656766815633428) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3162463) (lf 1044931881311010848) (lf 10000343173)) (node (lf 95119098552453) (lf 1053968763756265483) (lf 95119098552453) (lf 95119098552453)) (node (lf 112163408068740) (lf 8855355988668131672116) (lf 112163408068740) (lf 112163408068740)) (node (lf 132506789404841) (lf 127554355683364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 385031) (lf 774704900767711239) (lf 7453367408067613327408) (lf 385031)) (node (lf 8633913990596238000266) (lf 7527136358968959959068) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 1035930176930496570) (lf 5436465227) (lf 5436465227)) (node (lf 9372022478413690945710) (lf 7453232278088559411208) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29139004465157) (lf 864790093561856052) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030833321) (lf 7527136365566029725736) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311307415701) (lf 126450683117640) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 7453178237092054122508) (lf 2023655) (lf 2023655))) (node (node (lf 2214846487) (lf 117653516124171) (lf 2214846487) (lf 2214846487)) (node (lf 102816283967642) (lf 9371810775139363586092) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967038111) (lf 131949449314404) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 972885281584218132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3359079) (lf 7674611236765148987428) (lf 1630343)) (node (lf 11745435815) (lf 6346436651858344083484) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575865442438) (lf 8634085131775761973300) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130307900137643) (lf 134705745363024) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433759) (lf 1053928081825431559) (lf 1044946177512521798) (lf 1433759)) (node (lf 97318390292645) (lf 8265060165114212745244) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 7822338327135587500096) (lf 16040714443) (lf 16040714443)) (node (lf 132506789224625) (lf 972885280778911752) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 954862087519248516) (lf 1035926877187244043) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1482931) (lf 7822338313941447966760) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 1008918473428697164) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783983) (lf 6272640659568023879692) (lf 17114783983) (lf 17114783983))) (node (node (lf 6509830175) (lf 139647037456456) (lf 6509830175) (lf 6509830175)) (node (lf 1581215) (lf 963864884968865836) (lf 1581215) (lf 1581215)) (node (lf 123709958062288) (lf 1103473177297993736) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424565) (lf 1044923084546768918) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 972888580253368342) (lf 548899)) (node (lf 2617548835) (lf 116556286296075) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 8855274923874838855732) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 738671711003901972) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1269899) (lf 3359091) (lf 7453367402570055188518) (lf 1269899)) (node (lf 128104984289447) (lf 8486276978811053899804) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206509461699) (lf 8486367067296275890234) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 972858892499451912) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 1080956278606266408) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1053928081826021404) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1035933475465379904) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267))) (node (node (lf 10537361555) (lf 1053944574500093963) (lf 10537361555) (lf 10537361555)) (node (lf 134152566636692) (lf 7084360466799689891884) (lf 134152566636692) (lf 134152566636692)) (node (lf 15034163412) (lf 8634112170965712289876) (lf 15034163412) (lf 15034163412)) (node (lf 3244301) (lf 1071984264059142156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3539277) (lf 7674611231267590848538) (lf 1597603)) (node (lf 55528357437477) (lf 123153356161035) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412128323) (lf 963869282075738164) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288199) (lf 1103492969715548186) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552966797) (lf 3506557) (lf 7674728333653995716650) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 9371756723147742019612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 8855401027962940342330) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485287) (lf 7674566185375712411656) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 14161207443) (lf 14161207443)) (node (lf 91880723694654925561987088) (lf 7084360464600666636328) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 1053958868151468104) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 6272568601973985820684) (lf 2007221) (lf 2007221))) (node (node (lf 10478020867438799912972) (lf 1080969472745799744) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 991273) (lf 837764095402262572) (lf 991273) (lf 991273)) (node (lf 12913288357932668928030) (lf 123153356193888) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440925) (lf 7453232284685629177876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 7674755349754201849888) (lf 11074117765)) (node (lf 810742502202319010) (lf 126453166309478) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 954862083760619572) (lf 1630279) (lf 1630279)) (node (lf 15638249640) (lf 909820591472197674) (lf 15638249640) (lf 15638249640))) (node (node (lf 81605370723245044590002182) (lf 837755296490422279) (lf 8191264192615101841456) (lf 81605370723245044590002182)) (node (lf 33538393350187) (lf 864776897073512476) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214727) (lf 1080966173204283450) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 6494019600652427411464) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516339626131) (lf 98960878764043) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751733905) (lf 864783494143279144) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098997070629994644) (lf 1053968763756265544) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007723) (lf 6272613637970259607564) (lf 1007723) (lf 1007723))) (node (node (lf 6375596055) (lf 6711476235) (lf 6375596055) (lf 6375596055)) (node (lf 4094124061) (lf 1008900880974020652) (lf 4094124061) (lf 4094124061)) (node (lf 140202699579551) (lf 1080990362460094566) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309867) (lf 972888580119150612) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899086345) (lf 3359083) (lf 7674638258362913259556) (lf 4899086345)) (node (lf 15503581351) (lf 7527028272577902870556) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 1080962874132430900) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 1071978764957499486) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 85769960259595) (lf 1071984267951456326) (lf 1187857)) (node (lf 130303739125901) (lf 918820093944234012) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 918839885153534016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367650955440) (lf 972886380290555912) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14429642899) (lf 1053941278180196404) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 918826691014000680) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1080976068271964236) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 112156897542155) (lf 6509830161) (lf 6509830161)) (node (lf 1532079) (lf 1053936877919043628) (lf 1532079) (lf 1532079)) (node (lf 123709555343520) (lf 1103492968507588616) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178809) (lf 7453223278585886048278) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 127557845565462) (lf 1204357)) (node (lf 11476967587) (lf 1035945568885194763) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 7527136372163099492404) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780423) (lf 1103490770289606676) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 42334217805837) (lf 3408249) (lf 972886382303821862) (lf 42334217805837)) (node (lf 128104447385737) (lf 9371720694350722990108) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1144016568389795898) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 7231799291609604079624) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027202705) (lf 92368305848360) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1035913684256079900) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1080969471739166784) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 1144016568389681163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 7896017206044386557996) (lf 2023591) (lf 2023591)) (node (lf 14899888330) (lf 1080980466855444564) (lf 14899888330) (lf 14899888330)) (node (lf 3244303) (lf 972859992816402452) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 8781559990880253329434) (lf 2483101701)) (node (lf 55528894275589) (lf 126450683117579) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336097181701) (lf 98964100153396) (lf 42336097181701) (lf 42336097181701)) (node (lf 135805726941383) (lf 747685507328426016) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 7453376411968333201450) (lf 7527046286980976582794)) (node (lf 102815948431523) (lf 7822257242551085383708) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 1008908579166224442) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 6272631650169745866760) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 810740298614734888) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 117654455763016) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7453160222693544607756) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 105561169854475) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 9371783753541599313964) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114603743) (lf 1080987063925211232) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 972870987932844052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 999917875270238240) (lf 13221798021)) (node (lf 810742502202318980) (lf 128650914381835) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217821732469624815622) (lf 954862085102796852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 134704671359024) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 954848892238331932) (lf 1071984266475061296) (lf 1433745)) (node (lf 33538124898317) (lf 9371810766343270563868) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 963875879145504832) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107217) (lf 7674611221371986198536) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670533) (lf 954862086377865268) (lf 117108525670533) (lf 117108525670533)) (node (lf 7084346957107568115856) (lf 954855485617012776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248672326) (lf 1080992560946430024) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007277) (lf 6272631652368769122316) (lf 2007277) (lf 2007277))) (node (node (lf 14966595743) (lf 126453166161992) (lf 14966595743) (lf 14966595743)) (node (lf 4094074925) (lf 7822338316140471222316) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 1144042956669255786) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506477) (lf 127557845549076) (lf 3506477) (lf 3506477)))) (node (node (node (lf 756683911430455428) (lf 3506539) (lf 8781559996377811468324) (lf 756683911430455428)) (node (lf 2751782949) (lf 8633832917002489233436) (lf 2751782949) (lf 2751782949)) (node (lf 1477224663142137864) (lf 1035926878395613236) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1062978719843958954) (lf 6272523563778688778248) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957261) (lf 774711504212951080) (lf 127558248759390) (lf 5435957261)) (node (lf 130303739076749) (lf 8634031075386093895708) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 8486466149786613104704) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007735) (lf 972888579313844232) (lf 1007735) (lf 1007735))) (node (node (lf 2214780937) (lf 98965107179572) (lf 2214780937) (lf 2214780937)) (node (lf 12550824083) (lf 963862687287787560) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 9371981929517390020684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 8781415867995595816972) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454623) (lf 112159246712908) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114292383) (lf 1053936878858616876) (lf 17114292383) (lf 17114292383)) (node (lf 6778806339) (lf 134705744773128) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 7453250300183650320406) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7453367393773962166294) (lf 286725)) (node (lf 864779649745649808) (lf 116554944118795) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362575921) (lf 837768491569725492) (lf 4362575921) (lf 4362575921)) (node (lf 15504007331) (lf 693631316683603980) (lf 15504007331) (lf 15504007331))) (node (node (lf 92368641532036) (lf 3342703) (lf 7453250308979743342630) (lf 92368641532036)) (node (lf 3288670245) (lf 6862963500321660567580) (lf 3288670245) (lf 3288670245)) (node (lf 12175328513094792527882) (lf 1080962874669400116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177933) (lf 972854494452875272) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 92368037019688) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 9371909845535072895004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901283135817486237712) (lf 8634085138372831739968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007699) (lf 8191291192222633558024) (lf 1007699) (lf 1007699))) (node (node (lf 172041) (lf 1144013269854748683) (lf 172041) (lf 172041)) (node (lf 3557072917) (lf 1144006672785375272) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 8486466160781729382484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 7674755338759085572108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3244363) (lf 6272631660065350516762) (lf 1335431)) (node (lf 15235080355) (lf 123152013983755) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 8486367063997741006900) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 134705744871444) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112709673787525) (lf 3187075) (lf 127557845696550) (lf 112709673787525)) (node (lf 1044928033423917192) (lf 7822230220953321111580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495239061920104516) (lf 9371864826031473524794) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090831) (lf 1044917586049024008) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422740499) (lf 837764092583575563) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 6641602578033813061672) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1053954470104891464) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7674512144379207122956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888187405) (lf 105562176782400) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120705077) (lf 810742498980167724) (lf 8120705077) (lf 8120705077)) (node (lf 1826911) (lf 1144031961552814166) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7453205263087864905748) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 7453232291282698944544) (lf 2483200005)) (node (lf 99517145063587) (lf 8053882891) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289221) (lf 918833286741590068) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076843046387410583718) (lf 1103489671851704356) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253963) (lf 9060286475) (lf 8191264189316566958122) (lf 253963)) (node (lf 6862972516324592599178) (lf 837755300651417628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 102262635266106) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855513644349823500462) (lf 6494001586253917896712) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704491029) (lf 1144008871808172043) (lf 5704491029) (lf 5704491029)) (node (lf 132504104607919) (lf 9371756729744811786280) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287650685190164) (lf 1053965465221333064) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17114783959) (lf 6125012663782550487052) (lf 17114783959) (lf 17114783959))) (node (node (lf 87971467526284) (lf 116557292929096) (lf 87971467526284) (lf 87971467526284)) (node (lf 12550824107) (lf 8486367059599694495788) (lf 12550824107) (lf 12550824107)) (node (lf 140202833862863) (lf 1144040757645852772) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3457381) (lf 7453232293481722200100) (lf 1122439)) (node (lf 10847144907794660253702) (lf 1144046255808168048) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 963883583311200390) (lf 963869284357554228) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407546245347) (lf 1071965570817966150) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1302663) (lf 85771235917852) (lf 1044949475913236548) (lf 1302663)) (node (lf 11068316686594672508940) (lf 1080949679992668188) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040730831) (lf 1080969471201968192) (lf 16040730831) (lf 16040730831)) (node (lf 132507057856721) (lf 1044931879700398088) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 954862087519248530) (lf 98965107015732) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8855301943827363070096) (lf 1080956277062434856) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122610110881991) (lf 139646433427528) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884832075870) (lf 7674584201973245181964) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 14966579351) (lf 9060679752) (lf 14966579351) (lf 14966579351)) (node (lf 12953542815) (lf 8634031084182186917932) (lf 12953542815) (lf 12953542815)) (node (lf 123710025179297) (lf 1103466580228128776) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309873) (lf 7453205264187376533526) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 972886381230080022) (lf 548875)) (node (lf 1008911880453079184) (lf 1053958868151468043) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953460897) (lf 8264979113515059462196) (lf 12953460897) (lf 12953460897)) (node (lf 55531981545509) (lf 134704671064076) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 352267) (lf 3457393) (lf 1044931881713664038) (lf 352267)) (node (lf 97318121824421) (lf 7822194192156302082076) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206375243971) (lf 7527136375461634375738) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 92368305684520) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 8855446047466539712540) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 105561170149440) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 1071975467697684488) (lf 679987) (lf 679987))) (node (node (lf 10404224882845061103626) (lf 954865381221548043) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134152566751396) (lf 9372026945722454507560) (lf 134152566751396) (lf 134152566751396)) (node (lf 123159866687700) (lf 1053958868151599188) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326217) (lf 8781559983183671934988) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3440973) (lf 7231889373497756303386) (lf 1597579)) (node (lf 1351717) (lf 1053965467167572064) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9371810779537410097204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 1071939182538899478) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293049477) (lf 3416479) (lf 1044931881982099498) (lf 95118293049477)) (node (lf 58827026571307) (lf 8633886960198017777692) (lf 58827026571307) (lf 58827026571307)) (node (lf 1495237412451287052) (lf 8855392020763685584954) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 7231844327605877866504) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 864785695783780396) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 774711502937882664) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 1008922871206674504) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 8781316788803793485836) (lf 958549) (lf 958549))) (node (node (lf 10478020867438799962132) (lf 1035933474257109003) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 532521) (lf 7527109346167288709164) (lf 532521) (lf 532521)) (node (lf 69825498701855) (lf 1080981566367072342) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326235) (lf 6493992585651732906004) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 972885282389524512) (lf 11074084997)) (node (lf 99517145063557) (lf 1080990361923141643) (lf 99517145063557) (lf 99517145063557)) (node (lf 116561454579844) (lf 918833288083767348) (lf 116561454579844) (lf 116561454579844)) (node (lf 16108036326) (lf 1103492970520854566) (lf 16108036326) (lf 16108036326))) (node (node (lf 385055) (lf 774704900767711243) (lf 7453376415266868084784) (lf 385055)) (node (lf 8633913991695749628042) (lf 7822284264148849655836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 8855491099955487916090) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 7674593206973476683784) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 864790088797028363) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 7822284270745919422504) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 128649974808648) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023639) (lf 8191048000041778364428) (lf 2023639) (lf 2023639))) (node (node (lf 6375612447) (lf 117657073008712) (lf 6375612447) (lf 6375612447)) (node (lf 4362575931) (lf 918828887084433452) (lf 4362575931) (lf 4362575931)) (node (lf 17114587343) (lf 1144046255204073572) (lf 17114587343) (lf 17114587343)) (node (lf 3162411) (lf 1044942875622146068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3408231) (lf 8191120070829955956772) (lf 1122313)) (node (lf 127005338443943) (lf 6641584557038233780252) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 1008905280631341108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962059) (lf 16443572440) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 1053928081825431563) (lf 972891882009526342) (lf 1695903)) (node (lf 130304007577771) (lf 918820092602056732) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 8265060184905422045248) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919587536) (lf 8191237149027105013768) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838659603) (lf 1053941275965161479) (lf 5838659603) (lf 5838659603)) (node (lf 12550840499) (lf 8265060171711282511912) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 8855446073854818779212) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783967) (lf 7453232280287582666764) (lf 17114783967) (lf 17114783967))) (node (node (lf 4362346525) (lf 139646433034251) (lf 4362346525) (lf 4362346525)) (node (lf 2089153) (lf 8855446056262632734764) (lf 2089153) (lf 2089153)) (node (lf 123709958062240) (lf 1103478674856214536) (lf 123709958062240) (lf 123709958062240)) (node (lf 3473717) (lf 6272631657866327261206) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8191264178321450680342) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 116557561659476) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 837768494790950964) (lf 5033730115) (lf 5033730115)) (node (lf 1603345245796859940) (lf 1103473178103300116) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1400971) (lf 3473779) (lf 7674728331454972461094) (lf 1400971)) (node (lf 128104447402121) (lf 8633850931400998748188) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 8633941019886220738618) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574799) (lf 1044916486537379848) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026940553) (lf 92367030124551) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1080949679992897564) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 9371981922920320254016) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 5903624713299868942348) (lf 2007251) (lf 2007251))) (node (node (lf 12550643867) (lf 102263642062906) (lf 12550643867) (lf 12550643867)) (node (lf 1466535) (lf 810742495758942252) (lf 1466535) (lf 1466535)) (node (lf 14967005339) (lf 1035944470581657684) (lf 14967005339) (lf 14967005339)) (node (lf 3293453) (lf 5903633724897170210836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7453277323980437848090) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 123154631426144) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042021443) (lf 98962757976116) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 909811795379175450) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 972885283060613162) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 963872582892437562) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994831) (lf 972865489569316872) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013756563) (lf 1008900880973791243) (lf 12013756563) (lf 12013756563)) (node (lf 91882494582086001678942224) (lf 7527082322370501181480) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1080980466318344264) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 6493929530858903093260) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397525) (lf 1080969473014235200) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405189058732654632) (lf 8486340038001930223660) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 105785658228184424395685918) (lf 1035951067651424352) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473693) (lf 972868788909555732) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 972888580924456992) (lf 13221601413)) (node (lf 774711505958748292) (lf 1144040757645852683) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687899719) (lf 8486457135990288580660) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957033582760) (lf 1071950177655177258) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1187979) (lf 864776899422322716) (lf 1044946176036126768) (lf 1187979)) (node (lf 26941055131661) (lf 8486367050803601473564) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1144016568390189114) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 7231889363602151653384) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117108525670547) (lf 918833285130780683) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607913) (lf 864783495485456424) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 1080990361923141704) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 7305631306099873546252) (lf 1007675) (lf 1007675))) (node (node (lf 10805829787) (lf 9328951368) (lf 10805829787) (lf 10805829787)) (node (lf 4362575925) (lf 1035922479140896812) (lf 4362575925) (lf 4362575925)) (node (lf 9371954918370892693662) (lf 1144040757646000230) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3375405) (lf 8191264177221939052564) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899282953) (lf 3391851) (lf 1044931881579446308) (lf 4899282953)) (node (lf 8486285992611741450374) (lf 7822176177757792567324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 98964100382772) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690250) (lf 130857453920366) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1140957193) (lf 85771236081692) (lf 972891882277961802) (lf 1140957193)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 954868680830386240) (lf 1712209) (lf 1712209)) (node (lf 1085497268139327664) (lf 8191246156226359771144) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14429708439) (lf 1080962874132037639) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 954855486690852904) (lf 1466531) (lf 1466531)) (node (lf 135804653068487) (lf 112158239916108) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 7674611223571009454092) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 1035940071326973963) (lf 6510092321) (lf 6510092321)) (node (lf 1532063) (lf 94566053871660) (lf 1532063) (lf 1532063)) (node (lf 1859683) (lf 1103496267042521096) (lf 1859683) (lf 1859683)) (node (lf 3211577) (lf 7453232285785140805654) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1071975468637208598) (lf 1335429)) (node (lf 12013838499) (lf 1053959967663112203) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 7822284277342989189172) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1103492969312894996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 7674755353052736733222) (lf 80999653353768227677749252)) (node (lf 128104984289417) (lf 6862999529118679597084) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921925) (lf 7822338323837052616762) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 7305586267904576503816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7674638256168252833928) (lf 1144006673389568040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1053928082765594652) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 1144019866925072448) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 105562176553024) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 8264952087519248678956) (lf 2023575) (lf 2023575)) (node (lf 14899888282) (lf 1144030862041350228) (lf 14899888282) (lf 14899888282)) (node (lf 3260687) (lf 1044917586854330388) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 6272631663363885400096) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 128649974808587) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 1144013269854912564) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 1103489671583268896) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 7674737340853250474026) (lf 7527046286980775231620)) (node (lf 129204227498147) (lf 8264979100320919928860) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886822541) (lf 9371954898024021098554) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452495) (lf 6493992579054663139336) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1946329107) (lf 1053936877918584843) (lf 1946329107) (lf 1946329107)) (node (lf 106114751783085) (lf 8486313014205142695976) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 1035945568885194824) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 7674521151578461880332) (lf 8523800679) (lf 8523800679))) (node (node (lf 720662262378037388) (lf 105562445381696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11585104750433446281258) (lf 864785691287486508) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101321375) (lf 1144037459111116896) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 1044928581970771988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3539297) (lf 127557845647392) (lf 73735)) (node (lf 1368103) (lf 128652189565034) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 9371900851529957670964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355992209000575549514) (lf 127555160989744) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1695889) (lf 1008892087498440732) (lf 972886384317087812) (lf 1695889)) (node (lf 33538393350181) (lf 918820090991411228) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 1008911876090298432) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 972870987127537672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 963869285364187188) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320616) (lf 963862685005971496) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104422856248672278) (lf 128650914381896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1999084) (lf 6493992581253686394892) (lf 1999084) (lf 1999084))) (node (node (lf 10671579287) (lf 128649974579211) (lf 10671579287) (lf 10671579287)) (node (lf 4094074909) (lf 8633995055385167888428) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818464) (lf 1144046255204139120) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522861) (lf 5903651740395191353366) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79174032212100) (lf 3539307) (lf 1044949473765752868) (lf 79174032212100)) (node (lf 22542605918217) (lf 8855193845887406506012) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9371981916323250487348) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 6493884492663606050824) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 810740300963545128) (lf 130857454731374) (lf 2214731785)) (node (lf 792728653582860428) (lf 8855392004271011168284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 8634040102376557953088) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 8191264170624869285896) (lf 974947) (lf 974947))) (node (node (lf 270359) (lf 98964099989515) (lf 270359) (lf 270359)) (node (lf 1482805) (lf 8855446054063609479208) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1053954471044661324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 112159515148364) (lf 106113677893777) (lf 106113677893777)) (node (lf 2089135) (lf 9371999926323713490988) (lf 2089135) (lf 2089135)) (node (lf 6778806307) (lf 666609718516678668) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 972870988067061782) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 7674728322658879438870) (lf 548869)) (node (lf 1008894837821505680) (lf 116557561495636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362575905) (lf 7527109350565335220276) (lf 4362575905) (lf 4362575905)) (node (lf 15772442819) (lf 720652914045222924) (lf 15772442819) (lf 15772442819))) (node (node (lf 1138699) (lf 3375473) (lf 7674611237864660615206) (lf 1138699)) (node (lf 26940786647049) (lf 7084324429206577840156) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 9372026952319524274228) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 5534689829625983565832) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 92368305455144) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1008892085149630492) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 1008911877701107776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007667) (lf 1044949471886704648) (lf 1007667) (lf 1007667))) (node (node (lf 270345) (lf 1144013270727770164) (lf 270345) (lf 270345)) (node (lf 33538661720085) (lf 1035920281325846568) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509781) (lf 963886876543598676) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211529) (lf 972888579582279692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3342667) (lf 7453223280784909303834) (lf 1597575)) (node (lf 12013887651) (lf 123154631262304) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 8633941016587685855284) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 1103469879702585366) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 3219847) (lf 1071984265803972646) (lf 95118293082253)) (node (lf 1044931881915957384) (lf 8264952078723155656732) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12248998395249496195084) (lf 8265096210403906191418) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192090799) (lf 6272586614173472079880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 837764098019508268) (lf 10134659219) (lf 10134659219)) (node (lf 1958063) (lf 6862963506918730334248) (lf 1958063) (lf 1958063)) (node (lf 5839167571) (lf 1080976068271767624) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 972858892767887372) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477269) (lf 105559827677195) (lf 33537319477269) (lf 33537319477269)) (node (lf 434217) (lf 9371756731943835041836) (lf 434217) (lf 434217)) (node (lf 69825498701911) (lf 1035945570093285462) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 972865490374623252) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 7453250305681208459296) (lf 4630683653)) (node (lf 99517413499043) (lf 9329115236) (lf 99517413499043) (lf 99517413499043)) (node (lf 116561924366530) (lf 8486421107193269551156) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870068535266164902) (lf 134704671260708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385035) (lf 126452897726475) (lf 1044946175633473578) (lf 385035)) (node (lf 8633859947400709554314) (lf 9371783744745506291740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027648652) (lf 1144016568390025274) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9372026984762365821102) (lf 7231871349203642138632) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3556941829) (lf 837768490630152203) (lf 3556941829) (lf 3556941829)) (node (lf 106114751766697) (lf 837761897721184296) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311307530389) (lf 1080987063388209224) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 6272586616372495335436) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 116557561364552) (lf 1302559) (lf 1302559)) (node (lf 12550824091) (lf 8633941012189639344172) (lf 12550824091) (lf 12550824091)) (node (lf 14967038159) (lf 128650914381924) (lf 14967038159) (lf 14967038159)) (node (lf 3260711) (lf 7453367392674450538516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3506533) (lf 1044926384021225508) (lf 1237127)) (node (lf 10847144907794593103878) (lf 139647037456504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 9371909858729212428340) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 134704671621200) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433735) (lf 1035913685262712860) (lf 127557845942340) (lf 1433735)) (node (lf 11068316684945203691532) (lf 85769960620060) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13893198023) (lf 105561169920064) (lf 13893198023) (lf 13893198023)) (node (lf 132507057856689) (lf 7453367386077380771848) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087049461892) (lf 98962757812235) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466419) (lf 92367030386728) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 8634031101774372962380) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544902529118) (lf 1044925282898968588) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1826975) (lf 8053653515) (lf 1826975) (lf 1826975)) (node (lf 17114341563) (lf 954857687056285740) (lf 17114341563) (lf 17114341563)) (node (lf 123710025113761) (lf 1103469878763061256) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 7674566193072293806102) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 8191246163922941165590) (lf 286739)) (node (lf 1008911880453062800) (lf 1080980468130512980) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12953452704) (lf 837768493448773684) (lf 12953452704) (lf 12953452704)) (node (lf 1603345245797105732) (lf 134705744805900) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 614411) (lf 3482023) (lf 8781442903887011250214) (lf 614411)) (node (lf 92919941079177) (lf 8264916049926136627228) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 7822284280641524072506) (lf 15772262603) (lf 15772262603)) (node (lf 62129856929895) (lf 7453151213295266594824) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 1035920282332479528) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 1008892086491807772) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 1144019866924908608) (lf 132506252353743) (lf 132506252353743)) (node (lf 111830139851395718072385586) (lf 1071984263790706696) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671595675) (lf 102261292744715) (lf 10671595675) (lf 10671595675)) (node (lf 134152566751380) (lf 1144006672785539112) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564376788) (lf 116556286427220) (lf 14564376788) (lf 14564376788)) (node (lf 3178765) (lf 972891878117212172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3457357) (lf 7305676349792728727578) (lf 1335443)) (node (lf 55528357404707) (lf 1053965465221333003) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 918833285130944564) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1103475377529241626) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479093893) (lf 3441021) (lf 7305793452179133595690) (lf 112710479093893)) (node (lf 58826892337187) (lf 8855247889082935050268) (lf 58826892337187) (lf 58826892337187)) (node (lf 1495239061920055308) (lf 954865383637680186) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203907735759) (lf 7305631303900850290696) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 94562832187403) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 9371720700947792756776) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 116554944118856) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 5682272791614206427148) (lf 958517) (lf 958517))) (node (node (lf 10478020867438799962124) (lf 1053947874981527616) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120705065) (lf 7822257251347178405932) (lf 8120705065) (lf 8120705065)) (node (lf 69825364418591) (lf 1144031961552978006) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375389) (lf 7453223277486374420500) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 7453376406470775062560) (lf 13221568645)) (node (lf 99517413499013) (lf 126452897874022) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 9371864822732938641460) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957033582760) (lf 134704671277094) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 647199) (lf 810733703893778460) (lf 7674755358550294872112) (lf 647199)) (node (lf 1417261) (lf 7896071240443822080028) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1053944575440011322) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 972868788104249352) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 864790093830291508) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 7896071247040891846696) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109332) (lf 8053882952) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 206716307161204) (lf 8781343810401557757964) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2080595991) (lf 123151745351691) (lf 2080595991) (lf 2080595991)) (node (lf 4094124085) (lf 954857684640268332) (lf 4094124085) (lf 4094124085)) (node (lf 17114587295) (lf 139646433427556) (lf 17114587295) (lf 17114587295)) (node (lf 3195179) (lf 7674737328758622568468) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4899020805) (lf 3424615) (lf 1044928583044513828) (lf 4899020805)) (node (lf 15503532199) (lf 6862945485923151052828) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 15571026043) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 1080949679992307723) (lf 1044949476047454278) (lf 1695919)) (node (lf 95119232770189) (lf 8633995046589074866204) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 918839883811356736) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919587504) (lf 1044942874816839688) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5838725143) (lf 1053941277911760948) (lf 5838725143) (lf 5838725143)) (node (lf 12148170915) (lf 918826689671823400) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1008918474770874444) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114718431) (lf 7231889365801174908940) (lf 17114718431) (lf 17114718431))) (node (node (lf 6509830173) (lf 139647305891912) (lf 6509830173) (lf 6509830173)) (node (lf 17114341551) (lf 1008900882584829996) (lf 17114341551) (lf 17114341551)) (node (lf 123709957996704) (lf 1103489669972656136) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506485) (lf 6493992586751244533782) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1044949472826228758) (lf 1106053)) (node (lf 2886000675) (lf 1144030862041055243) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 9371783757939645825076) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1103475377126588436) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3252619) (lf 7453376409769309945894) (lf 1663115)) (node (lf 97318121808009) (lf 8855211860285916020764) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772246211) (lf 864793391090106426) (lf 15772246211) (lf 15772246211)) (node (lf 69826572574767) (lf 5682272789415183171592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879587985) (lf 92368037412904) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 85769960849436) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1053947873974894656) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 12550660251) (lf 102262634921995) (lf 12550660251) (lf 12550660251)) (node (lf 1466519) (lf 7527082324569524437036) (lf 1466519) (lf 1466519)) (node (lf 14966939803) (lf 1053958869091172436) (lf 14966939803) (lf 14966939803)) (node (lf 3162383) (lf 7453160227091591118868) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3211601) (lf 7453376403172240179226) (lf 1089541)) (node (lf 55528894341157) (lf 1144037459110920203) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 1053941275965325364) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 936833393143447578) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 1044942877098541098) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 837755297430192156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 9371909862027747311674) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994799) (lf 1044923083607244808) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 94567060504620) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491191824) (lf 7822230227550390878248) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728707) (lf 116556286296136) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 7231799293808627335180) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223397517) (lf 105561169854471) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 8633913990591875072044) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 9371981940512506298464) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 1044926382947483668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 8191264183819008819232) (lf 11074183301)) (node (lf 810740302977712260) (lf 1080992560946429963) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 8634031088580233429044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108036264) (lf 1103489672657010736) (lf 16108036264) (lf 16108036264))) (node (node (lf 1187975) (lf 954848891969896476) (lf 972891880533131312) (lf 1187975)) (node (lf 33538124898341) (lf 8633941003393546321948) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731147) (lf 918839882200711232) (lf 7449731147) (lf 7449731147)) (node (lf 202317723467824) (lf 7305676339897124077576) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117110136283283) (lf 954862082686615559) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030800529) (lf 9371810772940340330536) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641470535) (lf 126451891093576) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007677) (lf 7453205258689818394636) (lf 1007677) (lf 1007677))) (node (node (lf 10805829783) (lf 126452897726536) (lf 10805829783) (lf 10805829783)) (node (lf 4362575917) (lf 94566053642284) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1080992561483350122) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 972891878654083092) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 7674755351953225105444) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 8264898035527627112476) (lf 1384489) (lf 1384489)) (node (lf 1477224663142154308) (lf 1144013269855141940) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071986469458690218) (lf 5460866824533992112136) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731789) (lf 1144000075715018763) (lf 127557846040656) (lf 2214731789)) (node (lf 130304007577765) (lf 954848889621086236) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523156041) (lf 8634031095177303195712) (lf 44535523156041) (lf 44535523156041)) (node (lf 974965) (lf 1044943974328483848) (lf 974965) (lf 974965))) (node (node (lf 963857191810515078) (lf 1080962874132037643) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466515) (lf 954855488033030184) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 8634112166567665778764) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 8191120057635816423436) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910173) (lf 1053954470104891403) (lf 106113677910173) (lf 106113677910173)) (node (lf 2089147) (lf 1144008871808630828) (lf 2089147) (lf 2089147)) (node (lf 6913040483) (lf 134704671031304) (lf 6913040483) (lf 6913040483)) (node (lf 3227961) (lf 972868789043773462) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1071984264730230806) (lf 1597573)) (node (lf 15235063971) (lf 117656804851798) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 7896071253637961613364) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 1103496267847827476) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 972888581327110182) (lf 81000833945388945089052676)) (node (lf 792726454291169416) (lf 7084360458003596869660) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921869) (lf 918836585276473402) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332567638062) (lf 7453160220494521352200) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1204243) (lf 810742499986800684) (lf 1204243) (lf 1204243)) (node (lf 1433771) (lf 9371999917527620468764) (lf 1433771) (lf 1433771)) (node (lf 8855446076609906966672) (lf 954875276826345544) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 105557948629003) (lf 18143888236565) (lf 18143888236565)) (node (lf 135251876954262) (lf 810742497637990444) (lf 135251876954262) (lf 135251876954262)) (node (lf 14899822746) (lf 1035945568885309526) (lf 14899822746) (lf 14899822746)) (node (lf 3293455) (lf 6051225691885624573972) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 7231862355198526914592) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 131948912345099) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 7822338320538517733428) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 134704671227936) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 3473791) (lf 1044943976610185258) (lf 139275)) (node (lf 129205167038635) (lf 837755299309240348) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027697860) (lf 1035930175722520634) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773452463) (lf 7231862342004387381256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3556941843) (lf 1080958476085461003) (lf 3556941843) (lf 3556941843)) (node (lf 132503030849709) (lf 8633886966795087544360) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531287650685304900) (lf 1053959967663112264) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8523800663) (lf 972859992279531532) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971467575444) (lf 1144019867529101376) (lf 87971467575444) (lf 87971467575444)) (node (lf 11585104750433446281242) (lf 7527136367765052981292) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025162959) (lf 1053968763756265572) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309861) (lf 7453277320681902964756) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3375461) (lf 1071984265401319456) (lf 188423)) (node (lf 10846892702916925472774) (lf 1144042956669141003) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768159698950) (lf 963869283015376948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992209000575549482) (lf 1103496271069052996) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1302667) (lf 1008892087766876188) (lf 1044943978355015748) (lf 1302667)) (node (lf 26941055082509) (lf 954848888547246108) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 105559827742784) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074449) (lf 1044928581165465608) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 1008905281637974068) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855234388183685070992) (lf 1008898681950765096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110882003) (lf 1144042956669141064) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 7231862344203410636812) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 128652189450312) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 8855355984270085161004) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457250336) (lf 134701583917098) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 7453178242589612261398) (lf 3178801) (lf 3178801)))) (node (node (node (lf 756683911430455428) (lf 3162479) (lf 127557845680164) (lf 756683911430455428)) (node (lf 3288670247) (lf 756690507358601244) (lf 3288670247) (lf 3288670247)) (node (lf 12175202411205714526218) (lf 8855491096656953032756) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177963) (lf 7231754255613330292744) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 810740301231980584) (lf 1071984269562069086) (lf 3288473609)) (node (lf 1062946280693907620) (lf 954848890963263516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 963875881427320896) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 1044946173351772168) (lf 974931) (lf 974931))) (node (node (lf 188425) (lf 98965375615028) (lf 188425) (lf 188425)) (node (lf 3557187621) (lf 1008898683561574440) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 9371999943915899535436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 1044931879968833548) (lf 3416479) (lf 3416479))) (node (node (lf 123705863938193) (lf 1144026464598868044) (lf 123705863938193) (lf 123705863938193)) (node (lf 2089119) (lf 1080958476622889004) (lf 2089119) (lf 2089119)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7453277321781414592534) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p37998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d2166c09505990b1604a82c4858f025416342c9812a0b2288bc095222d0b2e04a82ca8a9f1cc42a75119812a4462233c06b08cd020e0328082816f024405b40b5812202d205dc091017505de03381768aa71cc42a9454d8e6215322a8c7310aa10e3e399838e87271ccc1c9419b8126066a234c06b08d111ae035846a88cb01ac23251438e66450a89dc4232275494608a9126a49f013c898523f837648fa926c4bb0eb9492e19391e48f9b1f3415a5249830e411a923c60700694916340875c8fb3223c3ec5243830e408a920d0970ada427a91fc10b012202dc88680b4a43b1a2417f47d38fa606840cf8f228fa73d5c0d18fa48f9f0ad43e787d3114e213c3f0879506660274201921ca47b0b541688f62a28b019c8a2523b809a44c291cc689097d48de2f4852088db01ac23652358baa48ce29885a0a46309fc1418ee0904f200c4135129809a44a2917c1d701e148b610c8254a457013c890479d85be03e48cb407f8c9601fa069c79d01a548a608d922789c603c2912c6eb0ca1488e0249130810b013c14e808480fb03c400c807ca44317942c0521f901e1e128a5c05d229548760ce8204a437105c90247c98f92034a8ccc30f2331486608d9214a42f2044411c8a71045485604a831501e10d461a880f0a42701a418b80f0a42311d4281520f8d1e357a906c0390141452e140833922964662904c4cb00ba105c904520b80ba482623984588f371e6c0695207906a14123cdc79b0f1201da3d0c7a101a5481632d84848ef701743bd47978f2e034a901c5572235466e8cd8260a403086c18251ff8bb214223e4c7c904c947f617a86eb06bd46ae00a80d323561dda8fdc84f0fa547e603381e50ad205da406c897101947de10d8300902f200c40b47998f32034a8fac31908010ace04682b28ff722b43fd51f38fa6213c3ca51f1821a0bd41ad51ef829e33da8e3c091021a0bd48e351eda3d6315c0a28aaca3d7050c0a48afaa2931a34324489d913e22723cfc79f01a520fe456883e8f9b1f348a483328ec71cfc2d38762a3d31fe420751938092042489747f98216464a3c1c7830ff122de45c88b72305479e0268080a3cb139407851e3809602028f0c8a50f9945460269150a3bf079c07851dd842e187413347c5912e1f123c4c8970f11476e45c87f8a3b304642f4820ca37f1f3c8df83348f23229c3c851d7a32a0cd288dc70f0eb2446c44951d5a3a21d8a8e9c729230647463ac911b116d473e884885ea39b44f430848af915e1d628e3c053016946d60468061042e471c15a87c32367229c3e747c9a36a1f123e0c201081d1df603091c68eeb1f043e487750efa1e1440a91b290271e6c069477b81a61e5c3cd87750ef61e1440991b3a36601da8e5c897102547263e4884f1029471e10b8260a34701948d151c5882e156422f51c3809644c2893c04d224d0cde19b80d2a38302741998791237f229c3f051bd8096044404251bb812e46e626f80f0a36f040c2049196a36b225c3cd43378f3e0cdc3f2c77d0fc946ce0038458a32702440dd91928f5722043d551a7a34e1f028d8c409066546be45287c080f7019403d47a7914e1e9a8d6c10b081d203e452880ea357229c3cc51a9881a10023d2c7a511021f1a8d3c8a50f094696081919684b7025412d51a3809201f28d0c77d0f91467e191839ea33b22ec43ac8ad10e9466e3e480d30efa1e7a12dc31f0591094e129801d04b5466610b825ea32f0ccc8cac0d30fbe22943cb519380a202d2040c065010146460348323043209d28c7c8bf111b1b4c3c0c7811119463639b87612217442c3a751598a0245628c5c223044a1c928c4c7310eb9461e0f785dca30b1ce43a751838e6e45ca8c0c74f0e5245fe3bf889a8fd322b43f451798e6645e23c1c783115322a43ac517d9156176a8bdc74108aa156a8bcc36b071d45de2ee88ab90a61dfe3bf88ab0eb145d610e8034a2e71d443b151718a2a1bc28b7c7b31083227c42048479172211a8b6d1670e491fae44f87eaa2d70d641a280f0a2d31b643ae5167805e00c43055165815207fc0e0516383fa02a40e051618e261d728afc31f0589202e18e82c68ee7110400a880b114a1dca8aec681091e12fa8adc8b71172221a8acc74f0a47176c44e889f10a9146628c80dd0a45455e39685270a7d455600d80310891454e1e58571812a086c18f82c6827315dc2b88138a2a3019414d8080a29f0e2c0958160871b1ccc1c6514d824e05828a5c7c1229322943ef514781ba03b41035145822201f2319c4670c5318a43198724a2870db41c6514181c603a401a513f8e56185489ec75910c6227c457421d843a087c392457d8e9215f403584e708cd44ee03584e708c944e608881d7040944de27880f0a26b1c6438f857ea26704440eb8206a2630444897c06500f9212e452884a841f049c0b1420b81ae03941054209841e0364104512d8bce44ae2718520a2530194089829700fd449e032829b00fd160e2c1871b0af94496270912380d6106c233512180ca045403e511f89c2119288ec7150eb9446e45c88a8a23319a419082c8a22f08841625115913621864568860a2270b8c888c7590fb2223c458510f8e2a4436344875ca2172264884c8b9116d441e296852f0069440627d9100a20b0cbc171474f8e521d3a881c4fd0a0235ba880c45508ed) (ReplayFast.packedGroup 6 0x27217dc2b70612141c07f8e1d05f6141c15b87cf023203fc10b83090f1e49dc92b82d500720ad48df87d123f61e243ca807709fa221292bc061011a05fc7c38f3b024e47e48cc8f890f8a49723c7c2170612493416a878f23c20ad23c7c7850f1e03fc16a8039110a02748df8077034613f47e847cf85f6141c15b925703b203fc10b8061061202343e7817f1f0e3cec093817723f246642b68f89234249b47c0527d8a961132937c5730c65495e15b82170a0e07643e782fb24991f3e07f8309011a0b5401c87cea49b061479150578386081217dc50701fe0adc18482fb1c3b02340c28fa500c205fc82a8fe503c6049c0bb91f90ada415c8cc904f03a222ce8d0926485f7141c07f82b7042e02340ec810b24de061417d47cd843a096217dc10b03b203fc0308309011a38749268fd31f5e014c3e6820d0bae17a42f28fd11faa1d740e884cf05f612f43cb80b91f8e20d424d88b28f9b3874029810b01fe085c04684030f9a1d7416784bd01723f1c25d803d1fa211d403b91a7233148f63c480768a0f0adc10b83090a0e48f492b8f56a47b085c184923d24ae3a0291ec11123a648f293bc21706123e1492bc2d524f548f610b8309247a49ea283c50723263ac2926c21706120b4493d45078216141c08392231be63be48e08e8f24ae3b0402992770eb9141e0858091056e488c6f991c11d1e495c760805324fa0b3c05c81791d3e4934033849b03b20184184808d1df246643e591a1235e20ec3ef92811e021b3c268833924fe141a940c32701e21324278879f03a23bf293fc5d70806083293ec217061249ee15a87d124f31f1412f527785f649d625d80b8a4e703cc8975271900e1d62937c7f903760b3c3e68403040946fe18491bf056949b60e8926589b21e7a931c02f02620e3c12c5065864e03c215bc2b724c60a14850915120c90ade15b904524ca061c765526b8836112a934c41b0899499615b90450206464c7b681a108120b54184808d231a00143e6525f8d060c0292dc041042a490604e91f3056946f604682d1042a1f3215bc30924b63db416a80f9056e498c13b8111237a3ecc0d1803f013a1e3c8f082b5042a419427bc04d00f50ade7b6926520ca0adc7d9923b24bd0ade7b691c31d9600e4932906500ae03e416a81d91c9a0adc20184f701aa035c08c909d02fe3fd40938177073a49a40ce809d0f261e2403b8473248149a60938057229e082410785290b0e0874392854d084200d227bc039040a08340ce809d0f261e2403b817f213e3fd42f4812702ee42742b68473212d0ade01c805d01f20b54184808d066646343f187e10fbe06743c48791236601dc05082b702fe062c84f8ff50f2e049c107817709ee161c84e92678232081a932c0f905aa0c240468041042a0ad43e687d10f7a0e8c11e526385163b2a20fc421083e1c9225ec05305f612f405c526185f61d7292fc1851d9549760e884cf1025496e8c98ecb1c9a06148e08fb2a4b31d142e08770a4af0c24168923f808a486e10a8385056a08f43de87d0a42347443b3520d90b2176a905c0f900820b7c8c652058232146a8ffc4fd094a47764188894a3ab44e483491d3809a44ba89cc0f90616010410982df04be1f0c8d787910fbe0274199819d080644e28e2c7c523314706028923ea36b472422c519b830e41123e6c3090f99463604491c08f3b02243ce514b80c2466a3e4c0610f9144163a891d48c6701ac31948b9809644ba45ac30b22951dd603187748afb15f42bf48b382024842458c4cf23fd22b60479204914f023c90d48a580c6477244fc4d52389225e3a891d280ff019403f488f899a482a442c0892419220e18791b491031d448c6407780ba01da330c7530cc1198e3a986628cbf1d4c32f465d8ea61972309c72b0c25097e030825e8143022405042b5811a0ad20c6c08b0319116e031845a88b3018c22c409d81120272240c08f0901115e031845688bf018c22f445d80c61172131c06104c5099e030826684c30184130426580c209920b8c05f02e111fe047847e8907023c241409f8112027a43fc4ff09490e2639783888a8b1cb42a245438e5a150a2a0c72d0a8112160478484877b1d541de43c38eaa0f0a1e0c75507810efe3aa83be8a7f1cb429f47618ea21d823b3c7510ecd1d963a88764856f023415b486f87ae441230ac72b0c29183e395860e8c231cac3084863913e21ba40dc89f1035216e44f8862905722b441547b1915a1ec200ac89700291fde44b87f68f7b225c3de47a3912e1e8a3cbc8a50f2d2086452887e9013229441048079012201a400c80910011fc640487f08fbb20243ee47b990121ee242cc85b10b1212642d8848908b216c422483190b620c240fc85b103d1ede42d87b690f3223c43c4871911e21c2417c88f105d2076447881c90cb223c432477991721de2439c8b910e521ae45c886a9007200c44248519006214241dc8031075213e42788828f7f213c3df484d910221323bbc8a70eed1eee45387ba8eb322d43ac489591661d62449c8b10eb11c3e44a870e8ef3224c38740158ef200523bbc7770029495618f86a307ce0b328ccc0612331494e084804900f51d8e3a8876290170254405515f812a457a8a7c057229d447e035911ea25b046489640bd812202f205cc09101710e4639983908933025c24c427580d2)) (q (ReplayFast.packedGroup 6 0x61c70e463b8c6e18ec39247d3830a061c7d246e3886a393415b86e3030a3e847198117061e085c206831903b20814106819d037647547a5817f24821d7481c8fdf059e17941b0839d1e011b8e15b8117086a393418782170fa6103418c81d9041a47542f485e702fe404c1ce87710dc6220e1b08363059e09dc93d47d3856e393421a8883022e01b418c840d03b2081410681bb23aa05fc3e98067024e05dc1cb839d0b821dc42f585630b0e3f540b3801d0032007c02b80f1254e0c0c35c86bd0eb6405630587249fab1ccc1c6875d05ee1b741b047d38506404c2f287d3202a074494d4f018dba1dc217ac7f90376014417c82f52312432a441c117063210340ec8205041a475444181c29de306147e848839d520c6404890790992171444181d1030a3f52441c31911064a6a754c17f030a3e5a3e9d011099e405221ace4d061e085c030808d056e10d43e98ea91d6207247d79041023605f418c8efb1d3e049c0f191f902ee3bf42b68ef109b21e643cf91b323420ad48cc88a5059e09dc78086e306bd41060e4830f00c2023477c817d1df63a7c09381e323f205dc77e8555099e17640699023909a16c27d7ceb103063a3a3e9c2b70226393445c87d32046060c7d047d3a252044c18791a30fa6424c92d8faf03064102849cf2303063d5a83bc5e91df5415e3a38770886b0adc08b8e4d061e10d48e18df303b21034102819d03763a0492d8ec106321d7417b835b05323bfa21ac2b7022e393482b8ea91d1e07640bc8e9f00ce41dc21a81c2a0ef045c918403f822e0c3c77c8fd1225241dc022827b243600fc1678f85249e012405c84bf0632103434283609c9b4adc7658e4d23353fd621384250e49393615b92b71d9639340c28fb302fe427c7fa812703ae05dc2b69097257a11cc238909d2126428495fc5e90dd6146425c875ca57b4adc765909f02fe3fd415b81851f66049c8fc81d702ee158c3a68e4d063210341cb872523aa1d743b886651aba0ec467152bb902e115a95bc2b7022622e495b52b9822622e295bcfb320ae060c8225057856e044c17d840d03b2415a95ac84d0b69112620f8448a56713842335273809649ca958c5290a9949d617c9274a55f3d5c01f9040a55b4ab407b81051f094ab67ab80fb20a547f613b827b1d8247f477f5299873a17148cc87710f861abc8d9929906c14aae7d280f71e454aa63578770a54f049c0f18319022e10341b0835b02ee08341ce82a523aa17043708770a3e313bc233507b86d60e3281dc8b91f7140de81d861d206d41e603381e301e1220e13e810d061e085c046806104ee47c41ad836320f20b3c37586e1056a41dc441907aa54b1a0433d4883a36613443cc4435881a37cc18c830f01223efc0788ec1099209ec94d81d11dfa10d42768f011de21874441877d059e1f2c1b0880325471b3434e52a1803201ea94fc67f253b1a8c33c529b861e085c046806124f349e44095299859e0ad294bc31b06b54a4e18d86e106bd48be033922e8dd31ba43ae526585ee1d727dfc40d0632043402982f51f7d48c620681d9040947562008373079543563438302a1a70f9407850d18632079c91450cd83ce10d2865c16302d604ac1c650ab8d921b1c845c6010cf54126089912e807f00fc8ea50358aaa05da7ffc049081a0c64089804524360b3c7dfc0b906c23966342875c85f7044c8d142b7856e422c81a90ab1cb20184187808b05f63b84918818702fe061482490d11ffe3efc0ec91c1024e3df48fc817701ea4664869856d2342074493290cc85f7422c949908b05f603cc8659049030622e47df50cb81e642ac187919321950bee84590ab061e464c7be82fb2092068492d907122a2435217dd08b061e0bec898529580b61122925c1e300ce492a949c27704f6479c83850cf8c2e119a865cf7d01f6433c91590cb0086470c8978fbf009a41c48eac2d924350bee025804d1f7e41c40d1925a856f0adc030830b05f63944818808b04fe475476c80ff030e05fc0c2904721863fec7dc81d92382049c7b9839d072e05dc8fc80390ada431485d81d109b21e7c3cb91a10f0a097c03b821308e241a485880570a96488e20f844ca3ab09fc818808b061601848ea9047020607240c1817d1f72430c7fd812703c605dc8fc856d218a42ec26c879f2342097c863821322a241a28ead2231ee6044413f929323aa3fea949c1792523470c7dc528f8f060ef2944c4f125114a2e20d8464a26f0e741cb8724886b0c9c89b4241886a09027c4d1c908b922ce30086448f9f19fc33d42fb856e0c2c10b82fb05aa0ad43e887c504fe466217dc2b70f9e3d2c13f88b305f6061c8c98ea8916738cc08591c11f4206148d18ea88f9f023415b830b00c21f3c08181c9251609fc0be81831f0e3cec79181e3024e05dc8fc856d1f1246644598f80a5171f3c15b9193030e4a2a946c4ed08c94a2e0e48103011a0c2c030827f02fa060c77d8e9f1d1e078c093817723f215b477e919911663bc2944c76f24ad496e16c925aa48300e407a9240a50f0da41de52858d9a194215bd029056e4212941c57708c94a06270851aa4ff1b943ae52778066112a92ec7970f421e1440b925c85f70bec811526d843a095292ec077000e115a903c797240d495e19386c8910b054c12280348f9f0adc13f82fa8f1f106c2364507a3e6) (q (ReplayFast.packedGroup 6 0x28ac2dd8ddf0bde07a43da909720a51ed66ef8f97145616ec04580890e661c444b5877114760f7435181af14961ed443c8fd4a09f377c7cb8a2b0b761cc484b90931bbe3e5c51585bb0e62425c82787710d5e1ac44638087213a17bc36d875ca13b07fc0fc80f0a12f377c7cb8a2b0b761d74343893b0b3a0f441ef8991032a23a2827c71d0e62377c7cb8a2b0b76413c849c8e920a71d74045808f01121a1477e89f510fa21ec3dc8831095606bc27a81e90bdd413e3988089011a1d743438efd147624ec43e87dd05ce08b411b896b207705741c84ff39bbe1ffc43c8efd0eb93f4e19782e49f5f1f643ff4ddf949a3e5c515808f011202342dd8fd313ea377c2cf859b0e2a1c6c3b8868d1f5e414c5254faf83be0c9c7cb8a2b118e021c0478089011a1ae4078875d0cd23dcc0878df30bdd377e5268fd313ea40ec505872d1f2e28ac2dd8ff3209e1dc434686670ce23ebc6ef888920821b42842c7dd05cd377e046877f1bbe1d72827c08f01121cd4528874f113620ac8274ff3949a023c044808d14963fcc34690538cc221ec418904e9fe71dc439a8ff314a13f4e7cb8a2b0b763f4c2cd908520a61dc2842cf97145616ec7e9859b091e121c83bc3270d89414e39a907714a13f4e7cb8a2b0b761c6c3b883271fa6123c24386c49fa73e5c51585bb0e361dc4193868d0a4a40ec505808f011a414c52586c50cc2139443b8879108214fc2178fd3097d414e38a9244a0773e5c51585bb149a14ac2cd903b0e6a29443a7889b1056414c4fa9077891e292c7f9cff320b321dc82ac89d0e9d414e0478089209f12ac820c4fd13b140ee7cb8a2b0b7614ac2cd87310ee20c9c27586c50cce1d7281cc34f081d1ebe8ed87aea0470afc33b4f979f2e408c4d6875d0e6625ac1d28a50a0473e5c7d783e713221d743aa808b011a1ccc393896b202722a41b491db07853ffe8bf874e9f5f1d74399896b079e0f547d74fdf869e1bc27dfc36907853e5e7cb8a4d1dfa19fc34388731476292c39587531f7e22a27cbcf971fbe3f944fa8ffb8d02292c7f9cfd514753f9604780891f193f7e51d88330fba20c4044808d0e563f54525868312763f7c44a82e70eaa08b411b8991228625aa7efc6831f7f3efc49d4fd5811e02347784f97811e022443d887910623e5c7e9c6890d0224ec5258a3b0ea61cac4498fbf87a20f5c7d7c99107ce26b27d2c15d07253e8644e88769f2f27d47c6c4ff09553e26045808907b23e1e0f881ae9eaf10fc51d4f0189c6145c0784efd811e023433f8a3b14963bc62fc86629d6305742a74ea98d061d7274fc4eb0d893946045808f011206ac2558e4d905e1ed2714c061102a472c8d088130016098270ec08f09ae1e5a6f9c091021603c2441c459243e01da3e9c1db0232489a3d1c6010ce91b8e7c6861d1f0110d602480b685f7139436242f58b8e0ade298859a84830774097819a82a31a24262413781ba036c92b86010d8d04861ad83610dc20a92042c113010903f629885b70b3503de09481d5036a066a038c19b026e166a01fc2d1042a46fa01cc2b7007e42140388ed900724922061c35f01de147201cc0711db20a0c0bf818521863fec7dc81d7024e05dc8fc85550ada431485d84d905ea3dcc01c80f701ea030a07bce5108e611c486090c7257e42c2061c0770f0a203c22b8411082642c404fc05924f901c60898071208e060c81d4071813e430403880fb05f63dca04fd1c31f7205e48618ffb0bd20bec0e1913280e344a4834821300c240c4860827b252244a4834808b024201141c2924f21620bec7b981a30946027c3c987a30f7a00541208150807f0adc726843501e6030c01f807100e603f408080f501ee414c7ab80910fa605fc7f281270632492c83c81e320b213840bb904f0aaa18747c4919881ef03dc37182f502fe3e1c79d85e903ae103410646e39d52493404881d700ce0c64206924b20f24344106850f23aa0d843b882f90e221d7207bcf8505ea3bc201fc03f086a030c06080f31c9a0adc37188831be63ac407b81f3063205f474091fd1d3e0244033812703c643440bb8efd0aaa466481187c69be749cc21a4883861e3ebc89480f3010644bc13b80492556424c07b92ae8dc700fc21a82b70dc64ae475881051df11b8e95680f323463eba01fc03f086a03cc15b840d03b2083437191c320ed1b8e21a80f3056e00fc0ec840d040a06ec8e18e8101f63be201fc43501e6393415b803f11061b8c0eb840d040a070c70e8efa910717a420681d9041900fe21a80f31c9a0adc441803f01f60c642068e291be63a047df875d05f20d6c1b08e8f8dce0a92714c1d701e6103410281c31c3b075c206820d0632475418782170122494c83c82772531220e21a8883020a05f48084883886a03cc714888311723ac2441ce1d086a03cc726830f042e0adc18c840d03b208348ea85e50e8e0e7c3b887170eba1b744414e299c3a38a47f281791f4938a621a80f31c9a0c3c15b803f01f60c642068e2903b23a3c8ea4e299d3e3e5c7148f3b2252494c7f982771ffd3a3e10685e50e8e0e7c3b887230e420dd41bb81791d1e3c8c032924f01220124078803509de10b270ec435056e1b8c82a80f3081a076410281bb21ea03ec7c346e39fa605e48094435886a1b8c92186e3086a38747264e338c12491a70ec30f0506) (ReplayFast.packedGroup 6 0x4b8610c829104e9485e269841708be485c24252df89ae105c30e845ea5bb023c26a8796a5b709f4109823ca5b3077c1e4819aa5af1cf43b052d5822e4b4e0ec80f0a5a313bc23552cf8dd6138428e52cd862a0bac10d82c4a11b00c4956910702c53b969668ee505064232966c27f05163b4245bc8b7113115d62998575084e1c922c1c0670b054b2e29890c69d63161c2948eb0a59317e430952c78a3e03c404983caa58b127c24e8f1ea5871b4c960c7811141160e0358582a57f13bc3b852bd8232042c79252b780ae059a28fc095063e03c225dc4bb01721a1c28f52af80b600d210ac21505b20aca956c60325571d2c39252a781ba036c3b786c6a5330d34344929181560c0293ec309042a0b4415a527b81de037413a801d00f549ce3678338a4b71594926c4ed08d5282e2738a0a86cb0f248af42f985f2043405c435d86ca036c1ae524981660712918d231081d491e60b83db177548c686885f2a33717dc30851838a4e1502861c5f70d261844311904190d6217a77ec5271df93fee43086109f23177442c88c09dfb1d8c2a08841117938be298859c82d704a40cd416582d6006c0b24a558d221d82528c5b9093129363958892947719fc3ae4a2b821e147a505c42308cd27d6295854c93b3183c4c8c85b10ed25ae02c844a88a3466c2564447888e007c228493b91261e0436b48e9821e02e242ec84511290f961f28a508d6320bc25544b78a56153a1f2c3e51136430a253c48f01f90f9651d887510ba21d425b8efd07ca129c52a87290ea21dfc918893b0d621d7244bc36d07951ac6045808d0e6625ac1ee83cf11d2264415f81951c5d12de51d8a4d10ea20ac43083e5094e295439b808f0112225c51586b1141614ac2a8842f10fe183c3a789f50bea22847fd878113b2193428086d10d1a19d425b84b11f211ac651d887510560f942538a550e6e1ca43a8877f1fca1d3c91889f51146123c49d8ffb10b2286c217915d0d6213d447485db0bc216940d391830b35286e41f88610c1e1c2429f48979476293441583e5011e022444b89f51436282c21f84ac943720ac04780890a56154421790410951225e51d887510c20f942538ffb112e282c2958551085e183c2fa848f0cf619d42cd83210b721b2244bca3b091e225c07e8a1b0a4e20fc29f52438a561542920c089011a3f4a358c0b30d6148c61ed83d112d62644913c36d071d487e45488730cc13d5e3a685849c0721042a24a4b912621e433149ad8a52153a463c8730fa9225e21e89d890bb3f5452543e5894e29543948751011e02241f28f57149a3bf43428687147621ec43c89f5127620c4918889287cb487c42e8a2b0276225c3ae92271322231c043808b01121ccc4b583d507ba0f6c4d688e9127606542ce8e0307ca0f8c2dc80a701e1489e1e7896b20b31ccc3ae4e09857e0f2a44bc4a714aa1ca43a888950f6e129c52a87290ea2022c04488a90362476c4748e091322065444b85a50b393d5e09d84a714aa1ca43a8808b011e022404690591152224c44a8873105e1edc8df81b1149623a434089f5147612b421f8f57141541662538a550e6e023c0469227106249045259059237d490604780890d021a0c4fa8a3b127648c625683df07b610fc474896b02ba282a913c4a714aa475639b91d4a43f04ec2538a550e6e14942958a0b243715048fec84523ab228c3a751bf8d221982704c08b011a0f0242ec85d141604ec8df8853107e15042938a1b0a8a10bc3848875105638248c188c7010e023c044808d0956198c1d889f5149626b4247915d0d02166c2d082f5098a043c0f08129037203c41f1819aa37f04ec704885d1416460c0478089011a176c2d290c3113620ac41f88750a821c24255866313ea292c8d1c48f0b35466e4398828a307129c52a85250a62150450d883f0b4e45fe42985da90bb21747ab81ef11d1431e0ca859c90bb382409d808b011245fc3dc885d0bc138267048a0b094e295439b874f1136228c42c9183230e431a8c1ce0914161ec409d808b011217648bfc1ab218f23a47abc15d075625aa704c4f50276023c0468e091eae214a704d0c71c1144ce4208540a18f04ec86350f58e663aa2863c5d9218e22ec87a50c789ea023c0468f57907e21d42a085450e1210bc7ab89f522ba431a87ac4a723062952863c6631495382670485dca187129c52a90bb8e6e1d3a84fc355081d425e18f8400a1271ee43ac4e09894e29542d38a1b0e6e38247f9c89b0e9d3e5e124907a9c1314c42d2813b0116023c044808d0f6220fc43a81ab0a8223a438486630b3a166c5258195037203dc7048f530cd61d727a6c15b0aa13cbe43988a89bbf150429f813b085e1ac60e284c703d213d42f043518a56166a19fc33f06a1129e6ef8f97145616ec253871b0ee21a8c35786b1118e021c045808f0112023429b85310a7211b450d8ff30b3e126428885ef03b237cc7a68f490ab205dc7974ff38a721c6c3b886af0d6216640ef904f01e2066c28b83c90bde37cc7b944a7894e23a46ef8f97145616ec4638087011602342ce8195031e264482787710e22425c7f983c0a09f1ac435780f1213a1ed628b85ee894f413c5058ddf1f2e28ac2dd88c7010e023c044859d0f6a13d428785170a2227644fa8437094e20b4420915714361d143b881df20a71ac407847b59f2e)))) (q (q (ReplayFast.packedGroup 6 0x259ca0e941ea84313fc7f286d710622242a0fc0890d0225544b3808f095a20b444e885b0c1e1bf43a7897ca83b10e44a9541b9faa259aa0cc87511121b4aa0bc02f0036095aa0ac7210c89504e07f939ca8231c8c1cf540f89d60c8433886c4a73b220c9ce540d842609ec12f540b8b9238ba65bcb0507a632daa04c43f2591501e1ee83df174950163a0873b0e7e375286fc47321bd483ea01920f1ab1500e34986911aa550061e582eb22a54ffe1d883ab18314ff678593c7a78e43c29fdc74d0aee0e7a5acc43f087a2d629fccd59087235ea6bbcd770872354a9fbcd95087e35e29fad3410da510d60848434a7e70a6417593f1843609529f7c52b0b394fb60f0816aa7d71c9420f93e98c0a00d2885c73722161d9a9f3c415093a11fa9f2c62f23e1202e110880aa7c7044404153e1a0ae10029efc6810c0e123433a53cd822e1b0e1ad93c106c51b0636080ef0d853e6e15f82fe9d271c64389871f0526462c18b82748f7b015405a47959d2605fc7cd4793809e44ba11ec30b04260b7c9e687930f2a1ef43f2823d07460cca9eec11327414e5e30e9396a7ab019c9ea847108e6401a782c46f1e094f6e07480e70db21b1a9dfc8530bc14b8e10993be915722ac2f042b3856647ec9714f6d8112023c7b650dfa1be11d487753d98b2616449ebc5290aa13ace7568eb308de3aba9eac06700ca3a6c9e9c46f1d414f4696086d0a79f1b9432b53cd85be0282425c84b0b614f2e3498620a7734ee423b53c988e2439a9e3c47321ed4f1610b914a8efb0c3c3be53c381d2035c25c93b10a394f06343875ca77f09e49cf4ef98046005c399873102cd3a0e77c84a11d054ef638f87190b014eee011801720b2059a9dcc81f11454ea637386568c8f1d249d446438c8e1c6432153b78e6e1d9a9dac48f0ce94ece34480b3098d4ec601380170d0a112a49bc743126d4ebe11b8614a2f71a1433f84989107004c00288829f8b17dc3074e8d8a4e45ea745c06b1d1611cc23a8fc49d1701ac0328e8d08de3a2a74cc06700ca3a629d6c027002e1132807c06b00ce019477a817f201d4eae0a48544a75301ac03385290b014e9e1038fa69e1301947844e999f2a3a640c18e8782fa3a1a74cc0671f2a0194744ce9902f23a227cac187030a05fc7ca53a581d2035c29086850a3548368b9920d11814e8e00b80250d12096249bc06b00d21aa432349099212247c1188235126d41861a782549fcf01a4033836b073d3b1603380651d8a3a840be8eb29d8b061c0bf8fe69d7301a475c828b0512418275cc06900ca3b141428eb8a2ff4d848bf53a1853a020a9cfc30b22954e763ba8260a73715b40bb539984264e5e1898260a72b140c91ed23d1071203602780808883132c24e847f088220344125393a282119a9c8c63525c10bb635a86010c7d05c618e822105da202c33f835e8247073c0918170a71f017c0e9879ea71b14cc9c5c42b0e494e2624382f4a70f0eb41d18b42a70b1ccc886538384064e0628985eea66f13ac336842b093118de2e092590b0e4cdc2f583970a521cc42bd854d224a18dc39247ff8e021bf42ce859b031211f41df87ff0cb94dfe84e85eea6fb224c43c865ca6f74dec0a1814915ed4dee554814518a5235e9bd88cf0292235a9bdc14502862562484d37b121208c44b2537b846e08cc47e537980ce05dc01480f0a6ef01a413a802b01e14dd644d88610c1d45be04d83df22dd4dce35493718e861dc29b7c52926db1d34392536b887a4da62fc860ea6cf14c42cd8a0b0b094d9621c860ea6c7076428f5361887a286a29ec7090a7a184a9afc1c1037e014405c535d891e13129adc5f70c1e4d6625293579062219a9aac893105e12ba9a9c74d0af54d46348934f8bf227664ec865ca69b477443f534b8d1e17fc32e5349830e17829a3c68901660c028b7c1b322de150a9a2c0550179422e04b809521154d0e19486d2a683216c445533f84920bf299ec97f029e23d299dc5250b41446e11986149fbb13f43684f3d8bee1cac88d4f379fba3cf424e8f369fbb127c25090069d2f3f740c38e96a67305fc77453378a5217043a2857ea66b44243b05327812e024401680190d024c9a94ec67f25394cce21f860ea66308b489f532f908a14fa996c0970126167a995c67b0cfa19fc36453298e521d547ff53198d0a4c62993c44d09894c9643287eca647024404a834f2619256e048809312b54c862c389aca63f3e8c0d08f16a63b1d643dc81b0a6374c6c118823712194c6e47f823312d14c6604b80910a22130a98bc5f90c214c4604b80930b76167a4adc2010381236e04b80932621234646881450286256a468c8d10292236a98ac0912627024c0e053118a561682313c6270e494c3e44987810da14c3634383008fff21e43ff488d911a224a985c89310ca183a984c8790cbd4c1e797865ea60b47443b052e78eaa0f449735303812e024c29885c90b454a7604b809525394c06894840ea5ff20041df52fd8a42130a97dc097012648ca97cc0e301aa1482899d133115d4bde42e853ea5eb1a8c37852f38e521d3c44d92f190c21dfc3818610a5df0c741108274a5db0a3491652eb862e0864146827496eb015405c4b6b96ea2dac21c8b5aa5d31d4434c877f11764b5a973c2b1251d089e11382290e494b96392822907954b8e04683090f3d) (q (ReplayFast.packedGroup 6 0x2532334c8f30fae1cbc04780890cd224ac4cd868311ee1d6444987dd105e49044b348f791e61f5c334892b12a6266c341899f129a022c04780890ea219ac2ca89a7095a10bc4a287db0f6e16ec47b8a49036210fc09d8551142d25163a885bb1289269e419882f0fba16ec517499f9fca20cc3dc87dd1f124904466499b92a624ac47986690fae23b44cd875114be16ec526499b91e61f5c397808b011e02243ac88930f7220bc0d78f89095607a44a684f5139e17ca4a9c8f30cd21f5c397808f0112266c34189531326224c4178fe5095a2534217843f139e27d450649938d06022c044808d0eaa264c0ca8e3105e638124cdc92b11e619a43eb872f133624f492087db0fba20c43ac8fe50ea225342dd8a5e933724ac47986690fae1cbc0478089133649044e5899f112620bc7f284ad129a10bc21f8933128325044fa499f8eaa19ac0ca898e933723cc33487d70e5e1f6c3ee87d910621d645108fe50ea22534335898b8b7606544cd466b8116023c0468e350cd638c2495c8f30cd21f5c39789b10d0624ac3ed87d910623f944a685bb1382238e3a888928cd30f54515868313610e1e22883870cd228cc47183d5079e262a471c669146623cc045808d11c626c44c5868306d224ac7d783c291c723cc3eb808f011226347f284ab129a13d42f589cf0d06238a4c6c833105e1f744fb48e391e61f5c04780891fca12b4255894d09ea17ac4a089e7131a24cc51087d9248119a63eb808f0112238c33484ad095613d427e85eb1282267a334ca370d0623cc46c872f011e0234419882f0fba224c51787470ee2199c3348e5292570224046892b13da269a471ca370d0623cc46c86cd0fae126c4a684ff1fca20cc41787dd145e238c82b4a3791e623643eb88ed136228dc526c94d1fca39347c44a378fae022c0478089139e17ac2f684f503d212ac72681ae939f23cc3eb8941139d28ce47987d7032a25dc2ce859f0e460f2c33589cf939e2832515c3d507b624aa4cfc9e71456267a4f3c43f13cd28ae1d28a1291c719a40478089011a199c35c90c114563dca1c3c45111e61f5c1c3894d1fca20a4419882f22121f7447189f7032a4b2c2ce859f0e460f9c1e5866b143a1d8c52f4a2f8e5e224c3a8894493ef28844fb8683132528863978755079e224a4fbc9f714330f3c1ed892493ef1cbc4498755131d238e479872f11b2224c3a8875511c6263c1f38945811202344a289ed1491263e044808d131e27b449248e391e61a0c52f83e7132523661ee83db11da1a0c466453b87ba0f6c466438788a223cc3eb808b011e02241c385eb0bda13d40f48119040212ac41987b90a76236447188ed07ba06ba471c08f01121f5c27a84ab10661f743dc808b011a1a0c25b813b0356238c46683db13db08dc173453b8936114429d816513da1a0c05d8149011e02240468f1b0cd63c8a4f6c8ed23d639421c3c8f30fae250446c838713cd273e4ee808f0112273a4f3c08f0112274c4e7c4fd086e12ac41688412755272e4a98938870f1f5c397808f011210fc256882d105e216c42085450a7e1c1429e8387112523663eb808b011e02240468a0d0d0624cc50283db046e0b9c3ed87b7106212ac27a85ef03d208040d788d8928323cc3eb808f0112161c4f689cf0d06272c27e8439095620b444e885b1281272e4f389cb125e1cec1ed823725e5250630786150dfa08dc3a78940939f023c04489d3148a286427e873b0956273c3a749ed8756296a4e7c89d1059254e3418a3c929b1f5c0478089011a28bc3418935144a0f6c11b82e70fb620c42568439139d23ce3eb808f011225341ee83d512a6288443b887b113a20c47f284ab09ea27dc27e899f11e628dc85d8a3291e727b42f78201217623ca4fbc95313ee2886047808d1faa46fc52449f78fae254c047808910f621e441888bf1fca12ac27e89f70d2227b24fbc9cf0b4a27b43b393b70e7e16dc5104967895613f44974953929a0f3c1ea87d7011e022404689530cc621ec41884ab09fa259a4f9c2010bdd25de0ca93ee92cf0fb44cf49538bf2263c1f389a6929b1f5c397808f011a25347ea8661237e4d2c34683e514924dc43a98893105e3f942dd8a24929b1d4c4a3c72f1e5d1ac635888928faf1f5c3978089011a27cc34486850d0224e451f8a3d07b61d4c4a382e5065e269c79787530116023c04691bf0cc6292438588a923b60f0c1f3898e928f1d4c88849319faa08dc1ed908510f9231e17388c71fa924860a491828faf1f5c49086830d0224c2490c7d70e5e251c34489211279251e39789f712431d4c7ea85f910ee21e442d8893070218423ebc72f0112023411b83db05ce1f5c3ee885b0c221c0c3ac4451928e1144490894d12aa1a044b389710e561d4c7ea85f910ee21cc526494d88a224844a9894d12ee251c4b38439011e022427e84ab105a216c418872b0c2a183c16e8703112911464a9808f01121a0c344896712e2255421c84511fa9293642d861105ba22a24b0c73b0e9d253604780891299251e0478089128e25dc4a6c67f0d0a25c44aa89671faa21ec418941d0959251ea0f8971283650641f2941f12e221d44448a4d0da61a34348898526e216ec4b0942112aa1a2449083d707a225341f38946949b21e4a0f89710ea629344b35419a83e25c4047868f28324d2aa0fc68112aa) (ReplayFast.packedGroup 6 0x1fc0c0875b0a771264019801f083a108c12c8f6f1ee23d6c29d927f1ef114ee044808d10ae3dd20c0c08b0112202c0c080ef09d6139c16382c9045206542ce8f451e9e3d2438d88ec830312640198429218e0b2a03fc45105e6231c29d845105e60e1c3a987d70e5e023c044807f030213d4358418188a20124179866b118e19a4044808d1eee1f5c24d8f7511de007c24c84e71ee2060473d804d00963d6c1c28f1a91df0124044808d1eea1144179866b118e19a40458f471eee1f5c24d88ef09d6139c7b881811cf60a5c7ad83851e3604a40b0429784a60a6c14b86f2830302fc0018473030201da477c089011a3dd422884990066107421182591ede3dc47ad885788de274c11b892e8cd3022404682771216094c7ad4181817e0324044808d0f1a20ec28488b10bae451c7a9407f88a20bcc46383870fae126c3ad808f0112023440582a300fe13d436d927f09be12ac24c882908460602151c01d003e042616380ef093101fe22882f3118e202c1c387d709360a8c08480ef06421264211807e8213202c3eb849b058e00cc24c84eb09ce01fe03f8753011e02343738643021101fe3a9808f011a1bcc03f810987ca251c08442a388a20bcc46387d7093619a401982a3093203bc164466988a20bcc463880b00920e1c3eb849b017e03240638089058e09640778321062a126437984230cd220cc7b28f611ed239e47ac8f5d08e61874140939c9067242c4a246698ea61cbc047808d11ed0a8e22882f3118e202c024808b0112086c15183c91e850a8e228890b128a3a3c14f41818c8621cc1f281098bfe198a051c61d2739012622882f30cd60e1c3eb849b106619a43458049021e042c2f78109021a036c1c386690fae126c0478089011a060405182a3218a430482385d9126a24c451242a381b60e1c40582c7059200cc10d88570545060605f8003011e02349a280bd003a014c16390c520d242c476c90c1208e242c23a923d116101261c386690fae126c05c8051009202ec045808f011a23bc8188ed91f7206dc0c0904691df126c05c801d11e523660ca859e90671144179866b070e1f5c24d88f901ba043c24c8033003e1074214859d11b2238c05e81b90aa211443eb849b017a24cc50c8259106523663978687014e23bc1ee88d891f31f5c24d88c716ea02ec05c801d003e014c47c849901de137c1638933143220ca499c195124b167439183ca90671f5c045808d10662494812906d20d606dc2f7903d0bb2289421f8a02924b24944e984371409249611b8932921708d411889389067022c0478089011a12b48168829106606548ed87dd1216263a463c669070f1f5c0478089011a0e1c1ed88c69217022c0468fbe91f3014492148e381b603741638033093119ae17984510fae023c044808d10ae19ac1c388c7947a08dc17387db106212b421c89dc8cd7114417988570e5e02240468753124a231c471822d0eb2421433548e3811a023c83480891ee61cbc3eb88d9093623e405e805111c523e6047808d011640c40448f730372238e1c28fb8918f249422882f311c61cbc42b88d9011e022440588f901b60b1c164801d0066086c15186e7021a3e2a151c08b011e022415183c91e950a8e06e87d70936022c0478109017a231c8149027127a2514151864b0db20f942339036918f06e446348f988a21cbc179885711b2202c49288e3011e022447c8f6d12a62534129890b1f15254e044808f0dce3e2a4a6c089011e3d8c0458f4b03c23db40438f7d04f2251448582a300ca24ac37984e30a3d24ae278832101e1242e0458089011e3d2c0f0864b0db20f94371806b09da147a47cc80b0fae126c045808f017602e400e804900a601441638315118e40a4813893d129a2512463c08f011202340db892b127a253448588f9128a231a4a6c7530e5e023c04682a311ef192c47b83e4928b242c11b88f8927b24f4760828120e124f613c827d1dc124ae7d9904503023b2a492c45105e61cbc3eb885711b21d4c24d80bf001a000c064808b011e022404684e9093200cc00f841d0846165c12c88f31e8e4094816902f017223a417c8109206640ac753846f050e01dc3c2880f08b223de2ff8a4a91e70c7c16348ed8c3a19241f248e38e5e1f5c42b88d909361a2a46cc7530d0e28fc7978fd490af0f6c1c3866b8fae023c044866912723f5443d8831095a10e449746698fae023c04486870bbf28fc7ea887b097720c4256843913c10e1e52b868712790bce22887d70116023c04688f3070e16943358669105220bc884885711c60f6c46c898d127a0654476894d09fe177c0f481c105e6029c0569031206613a425d48ed8b4a16ec2db8a5f143a1cfc8b948e38cd220bc41987b911e61cbc47b88ed124a25342dd88e314bd249642b85a511e61f5c24d872f0116022427f85df112628840f4875113262514702935f021e38da47bc08b0112050c0d8466991e6022c04786690fae1cbc0448fe50956253427a89cf0b7617cc52f81e904021d4446c88ed0eb21ee40d7466b88a20e1c492892b0cd623cc047808d0b2e394c47b83c91319251647987d7032a262c4c68fe5129924963418669079e0f6c1f08924928313fc2ed4933887e24ca495c4510e5e477447bc4510fae022404784ad11ee279c1d58a1291ef023c04487d7095a10bc4798fe51282))) (q (ReplayFast.packedGroup 6 0x14044554f7390ea3dbe44486d09edb17fc51e4f6b8e7a1a4c3b34a4d845a29327b1c207081d3d862808c369ebb046c1b14f5987ba0f5456d4d558d221a646aa4f538a7e156c23785da9e9700d41bd8ed98a6a1c92701c2050bdd32a62fc8f5326d528fe2fc8f530c1d2866093839e940b14d40b98f56939710f450d889a9383016c22649a787420e945c4499b99ee267c67a493f887a398249eca0d14091ff6286878389d61bc21e0c0970916121c4e580b31e961e0c0c783c11ec602cc04b893d0cc3086c7ad43c1812e122c24380b31e961e0c0c98ca907823d8418243c18782025c245848701663d2c3c1818f1eba3d8c18a9215022e046c92484c702761ff421781890e5e0aac23e93e10d1a19844d38a188cc3198470188768ffb10bc0c482ab133624fc1e78fbf0ffa21042a289c0927f0e9464a43c1812e122c0598f4b07821e0a49ec305062a485484e93808f07070c2ce85390f060c1410d80571db11e0e18a82cd003a059a1e0cf5d19523d2c7b180b3090e122c155847d0312063c1e0831f0a3e0b343a3821b060a1dc4194834902361a34263842f0f06198443b887510b622249b486d318e51e0e613893f19010f0605982ab078224f41828a5b0f0524f67b180b3062a4854166811b003a28fa3c1c2ab08fa08b449e8f591ed60f34614878318453dae6098c0f0f0746fc2fc8a1c8783251c62b8c2718221cb41e6878307813d8610d82cd1db2036c7b04f5d9e9602cc24380971eb93da61e78fbe93371cbc66783cf13353d767b1831f1eba077c0fb81c09ec7009407382cc9ec3016c29093b29ebb0b34078821b1e9f0d341824f49a4e2102a654c0b3090e025c7a58f4f1e9128663978ca91432323a7a7c18f1e9e3d6e18f82cc9eb330b41e68c169ea726443314f4f804a086c19f83049e9706547a4d10f0b393d1622a86209c9b42ec3a7873b18cd24f64cf8e4d12793cbe21e91569397272c7604ee1908a47526add4031ab53b6e23286489db30b3407380349d970da49474ec1a23a1672753c69111013a4e1d28cf49d1f0e9456b4e53874a33f2728cd19074a376a726cc770d2231ca71bc879117e1d8271acab307b230b2718ca3319ed38168f5854496eb26bc1d28a5894bf14442c785ea94b71ca43968c5a94af1a4c96b4a4d86520c12525c3dd07aa2b42524c3cf07ba2af251fc44d098d28f63a98a4a946f0e946c74a33874a365a517c3cf07ba2b02516c7510efe28ae44d90ba944b2abc1e98c12943b26443084a1987aa267a50bc3dd07aa2b5a4a2c94518060f4c54f499b9336333a509cc2307b22aa2506ca0d07ba0f545664a0d954a0f6460e4a0598a6315c501c72b133d26c646b89b094032ab41ec8c2693ef07c40d648cf93ee252c1ec88ce93ef0f741ea88d493c307c445549cb8792121c4f089ca93cf088418e82cc93c3036c06c82cd005e066a4eec12902d12376516895f11ba28043a9896693a70e9456649cf879e0f7455d49cb812e0c7c96c81df004603c24e0c72f134e32aa4d8cfa71fae17647ec49a7879e266a4cfc7530bf2292a4cdc7552025264e1e783dd07aa2ad24c7c3a5162d26361d28b1c931726941d28a4292cf1cb41ee814f2639254e19086c6929b303c1e98aa887830f0460849478eaa1d4c608494587b20f3454e493f875e2cfa49ec753243d24e660883d3155924d63a88753190524c66158c27184630b485d85f91f42198a497c1012729221612688849217049c93148f984f244e247bc0f9231923be39e93ca8883105422048ed88724d6a471c10724e5231e08191b0916b045445c48b181fe22d2456c4f521bd229e3418f9a914b4f24878489f83a2063242bc3b1270d20ce398936e8fb700ec96d47d782364b3a371c31925a91ac608288b08cd7135c456466989a6229a31bc3111149177e031889e8a77016c9f944bb89964f9a228c1d702ed0f963a28636870f043c93a42f38c563a4a14bc31d222d032602d844a817f42f485984711db502ee343867f0d0a012405f80dd126602ea05fc6870cfe1a1402484991266007c05e404991c60a8c05c400b801619fc1798a3f08a21f5c044808f011a1a0c49f83db046e0b9c25d87da80170bcc22883870016022404785df0fad002e024808b0112023c0058f4b011a3dcc34380bf01de032205fc04900160a5c044808f0eb602fc93f8f8a852f1a1c0458089011e3d2c0468f7300660d92064c3c905910316212859a817f02240478f85017e3e04343808d1ee611440648f6304a6086c06282c706420c5437940c98112023c34388331f1603163258466817f0224046808f1ee61a1c4058f6d08a202fc00680c9018a031c22982971ec6094c10d8277058e0964190804d0dc63a04714888e852f114c7b68687011e022441982970dc60f943258642852f1a1c0458089011e3d2c0468f7307924462005c45105e61f5c24d88c700161a2a0c0c4990a5601fe20e85508017114417988c700921f5c24d875b0112023400580dd11c614ea005c45105e619ac46380490fae126c05f800d0016000c0648089011a01fc0c086690d6203bc26f84eb09ce3dd47bd8f7110ae3d6c14b8e7b08e601dc3c2880f235e11649cb86171ef24b847b54857811202347ba808b1e8e3ddc1c28f1b036a3d4c2f785d9126a08dc51246b18092023404484510fae126c33582f3118e) (q (ReplayFast.packedGroup 6 0x4dac61749b1833a1cb463b8a131459042651f83df0ea646fa024c109054601244d84e0587aa0f6c5e04d0b90b63942681c85b281133d65568cf1963e2a545778b130ea20f6c11b843f227d33ae27580f096eb37fc3ae493197420f7c4984a3f973e28fc5cb49b1832a40ca4c7c5250a8124c63968930821300bc018810892632e846388c49087e026c44a883109590fee02980b684170fdc4c7820b078224c41fd8e3104160f044c7893107f6283446e847d16ea1cbc6758d9d0eba1c443898d8f23aa1a3434c8d950c9209bc4d88b7699d71cbc3a983a519d6224c4328cf50bf24d9466c4b758ea6296c61f889310ca314c2fc8e50934f340c1c4498f87ee24c41058b75131e082c1e0893107f628043968c271a3233c43a88d0b087e22544228e04931f0f041fd8a010e5a11f467683a51b8e376c6be843f0ea2263c1a589a699db1cb48f58c8096eb082c1e0893107f611f45ba8ced15b62b64565938115a533b63a9872d19da0f5444a8893106221941d28b1715e610fc9984ceda72a2ac25bac75304160f0449883fb0e5a025c7478ced124a06240cb931d029e0f745ba531da70e30aa747c753041624c4396809707b233b44928189032e4c740a78b758eb2259c3dc8099035a0c045ba81e91d1d4c76396847d276e28b43a9872d012e11f4627898318ee4dbc21f81e9131e3a3e2f784df067d33b610583c1126233b41fdc34f0f060bfc180849900a600cc05b80db021e3f7c37a83fb0d9534163dc880703e20f641e5818926be3e1a676c93104160f0423e8e8f19da36e468283a518d5340e386854299db1cb43a98ced1a0e36cc5878d6f07b24c72676cced15a20e945534ced8ea61cb49be8c211a064f9c676537d87b20e949be53c98312259a9bec7530e5a31a498e8c429d1f1cb410583c126fa28047478dc71bb632046be93cb16393a3e50093c91d1e2ab29e4c72d2792309c6858d1919e24f2e0a7921ea7931cb41d291eaa6fb1cb4498820b078211f43a9937d27922ac458b8af315b210fc1ea93caa7931d4c39693c91a1a33cc61593e7887e0f749e5c895112620c44329330a7931d4c39683d903e24edc3ac814f100e1ee40d9935f81324d7c18053b78ea61cb463a8c4d263b2254449843f10622194256931d25914df610583c126fa4e541d28ad315b64e04565539595522acc9c08aa2a6fb4df41d59387985a308c60d93818bf210fc9ad537d874a07c41ec872d08fa4dbc1ec8a2ca6df1d4c3968c4f18ee10fc3ac898f100e4d7e194840aa6b7183c88a90ba9a031cec6805331a81212b498ec22d01320c0a96dd40925b34d5c25652d58b2615ea515ca1b14554b3e215860a9c6338c462b528f8b264d4a93ac2a9086a0c12939c1891c5d49c61d28aca8f07137c3c152638a7206642ce5241908a15126a6c4371a9924c61f089309ca34d946184cef89be12624cdc69925ad263e44a8831095a0264998830492630fdc498498d8fde1fc442287590e0a150a498c2ab078211f4498872f133624c4155820b078211f44c68a0107aa0f745698acb1de210fc43b887b10b620c4a0484ad045a08d404c8305069629c24c6c9310556082c1e0847d131e280c677843f1ca2053c4c64e518e5e151442288950ea23942677cd7d147b0e94678498f92620aac1e0847d12ca1cbc3a98a3d112a1c244228541029e263a51bc3a519dd266e506899b146e280c519521f8ea210fc42ec85d0a89259668583a51b8d24f621f9156926311f410583c1055624f439687271262259450083d923b925964b291eb945a320a8eecaa3155228fe21f8a3ea37f1cb451e877f0dfa3fca760c373255927762d3917692cb267c5168c7691bb108c2738498919f1d4c3bf472798ea3e145018c8087830654760420b878224cc10543f98e6e1cf46e1420b812e0f042438925032e0fe439388cf0b3206244b2801700ce01ac4ee8b75013212d446e8f5704152dd600b802506020c0c1a58256936308d44c5420b841616344d84965812e0f042438925032e25924c5c7530bf24732467c5110eba1c5c38888cf00ce01a41cf48cf867e233c8df4965867e46fc18084b5119f0c9c3784727890e025c3ae834f25321c5417f83010b3a12d4058819707c63f7c37a80f10d9600941fdc64b04ad0fe624383c1012e11f41fd83f90eba0f9c39387110ee21a348df88cf16ea47544c58964a3ab1d4c2fc937ca37f0cfc94880f0a3630f24760518d8e8a1c9289cc7490c914466378834b0ca5445e1e98aa0a22307bc455407f812e00d40b0807e942f0e8c6864a01942e280285ed0bd180a0f3460c4f4d888a3d3286fc87710b64da2862c7290e5631d2860c0f70bd942f61ea83cf19152dd65ba896ea16302ac263509383be1002842c01f04ad41c61d88c80a0db06240e0506987463472823c347060941161d18d16a07b14cc01a50378a8a14fc1c2853ca067059c0e1503184de190a817c031003e059a816c6fd0e9d377e44d88a3107e21646ef502b8762308a814c3b1184d409e19f86f0945f13d43684939945e24e2812c27b0c45404e42288669fb31d0c3244fbf95560f646124fb9874a34627d9c71f0e3215ea7d7c69311013e6e38685409f1704642904f8987ba0f5456c4f8595620f646154f8189d61b1a4c7c72f133e263c569498d931a2b5a7bed09303653dee2fb930a9eef) (ReplayFast.packedGroup 6 0x2ec0a0814f07ba263c11b81691afe1d4411dc893115e21943f5820b87121c2c308416987ba053c4b24141926a24c205dc72d1ae237246388bf301361d440a783dd12ce22540c488451c5e460c6d0400b88fa1d4c0a0820b07b608ec4b181090d0e1a14024800b0282082c58b847d17b9002e11d8141041604243438685009202ec005809b029e0f6c3a9872d24c611f4449889512ce1f6441787b7031212ac0d9859d124a072408284290556202c15184991eda0b94173816909920ab69718f188477050410581090d0a20b46ba83e1146d082e0a081090d0e1a1402482ad05b6082c11d8a9a87834904433423b82121a1c23e83b704760f5451e423b887e1d4c39691d51126267c34d8865105e502425684a50476085407d850684170ab416d820b02810b8611a8b2e85b70ab408486870d0a01240a08a8b07ba053c3a9872d08fa267c44a82ab0f6e24940c481ad07c207b45df42ad82121a1c0a083e117ea0e945e1420b87ba39420a0c75302121a1c342804908fa082c0a082ad087e258c1708ef105b60b5c96d42e1887e21dc43d885b1062502417084ac855b1a146278aa307be35346264141988a2aa41ef809b0e5a0502105c20b02110126024893284171a143438b9f172e2e9c2fc843f26b62e92084c3f702120ab410583c115ed296e1f08acc946717fc34c8f4492b313d4455410984160ab45f4810907ba1cbc4ac872f146628b46cb4a338e5e2ff43978a2c92b328b45f3410988fa082c08482ad17d228cc24380971732256462b8c53183a296c1ef875d0e2a47542ce868d032e0f8c8b5917101e128ce519921e947f1a3451f4a3394660f64938872f074a2ff2938c3a517cd487e1ec8c5b14b628b25f4cc5d1b322fa46c8872f07ba10ca7a9c1f51155212642c8849108a1cfc7a951dd8b4e44127a9c5270b4e3d4a8dfc37323631d2c1cf50338a624d4a58fc0eb0409248639692f6923f1cb44908894855b247c156820b163e0f0458e4b1f87822c7c5588a99105b0f6c4164b1f87822c5a48fc2ad0416247c81983c10e5a2c7c54a83db145940ce819891f055a082c1e091b1237e0f6c51e51bf8ea61cb4449886526d610cc54451b187820f845695033874a247e156891f07822ab248fc2ad078240cc23e891f26d62a82819c3c11551247e42f886510e6228477882ab126642ec55942ad8212082c48f82ad07560e8c1f08d169f373e6c1c44921908a2482676c3550de10ab61058109123e33b415643a18a2217ba156c2ad0ea60f7439688af10b610cc9b58bd6855b0ab41f08d0c855b0f740a787530e5a121c04b847d115e1d6444988410f7221e41d08dcf055a290c5c18dc32066192c28886f50dc617ba819cdb3230627dc9398da29c7b45ac2074ced841604241d5891f923e2e841ef8cec923f24d4819872d123e501c71e4e31828a151248fc5f9090e11f471883df1d1e1d7438a859d032e247c32e887710b64dac5ca491f812e247c8b5868d0de214541f180f0a33b14442f5503398ee2e7c1ef8d4d18e93a4e28886ec86af0d5c1a180f09c7b22bc42d936b187538c639688af10b628b49b58c3c9a9b1cb4516410987ee04224c6c4ad26ae184a4b2c09b131904268d88933041604244b28af796022a945468af715f61d4439783db115e216c2fc82370c212596105810912ca2f946b3809b1b32315c23e8d8d0ea21cbc1ed8895106212b421c8d3292cb042410589649a17014c05e496592ca316c39783dd17ce2ff62198d8e92cb25945fe8cf187c21ca41ee84331d252ff61d283e1178128fe19486f292cb1ca43a98b99187e314c1ef85f91a1622ba084d1b11266082c084896519e2082c8d889330212259423e8a3f12ca2a641ed875308fa2bcc4b18b16947f24cc51f8bdd87c21d4c1ed927112c60e945694a3f92660e9451ec3e1150d2596541847d126a2ab45518aa912c62a8c554843f0bf2477430782db25b1258e21f872d112a22bc4cf883110b612b416c94088213082c084896308fa25940a783dd0e5a11f45fd8d7d013626346e48751112a20c46a684ac931b1cb411b843f131a12b41c4882f0e0e224a509c499136310a49c5496587ba1cb44c789b10136284c3a88895106212b421f83e112c9284e1f08fb893630f8451e498f829e0f743968bdd17e6487c5fe49638e5a11f449a8c4917420f7c04d8895106212b4157c437186d042608491b104160abc4b1875307ba263c39684331ae9258e1ee8be11ca22fd2157c2af07c2258a4c7c92501364f224b1c3dd029e1cb43a98895108a20b451b809b12ce06244c7859c905b1cb4219c23713150abe1f083dd0e5a10cc1d282af178510ce1d28bbe855f10fc0d442ad8bfe1a6432e41a98bf21d4c98541098212082ca0387530e5a11f444a883118ea31345d2843f029b026c2564141912a20c42568437186904268d8820b08fa04244d8875d124a06240a085f9029a10fc72883df174e1cdc15684ad094a06a427a82af0ec2467432e42af8d1a1bc420684471c790ab6718882c829b1d4c5094141811a1d4c3968c77188a2e7c4b1873707be0ab4157809b220a1d6444a877f0f7220c445d81af036212b42558761039a04140a68141086613448d549b1936228fc7288e8f87be0f645c94e51887e17e43a9872d261538c642d860e947f1d4c4d88a138e5a2e5c1ef88af10b6))))) (q (q (q (ReplayFast.packedGroup 6 0x454c0da838e9a9b0e9461e4be997d23532a14c7590fe205241c44e8f87c20dcc74754278d0a131aa04c43f07825022868c533255928761d18c5a93171aa49b986ef21a21bb216bc72b05ae1dfc454898b111221cc36982d127cd0b5e50e888910c221d498b82d727cd437e86f93e685670c241595425820e1b3c18691d69a071cac3a98d02a8471d3c88a931685c308dc1705335a66a221a9fac33127ea4c5aa10c83f2305507e05781c4a83b207c4334f919f2245caa0dd1cf262d0b861708ba6a833015c9164a1d8bf21b4c16982dd143a4f9aa01c32f08154fce39581a8a7d71a449f34e379c6e4f9e2fc865ea79708dc17393b7262d4b9697288f2a793065486385a103ce3912747c19522a6450c74751dd8e7e47729dbc7dd10d145fe280917ea70310f49b080750a024e029cac50126c23dba984c8930bf24c22747ce8f11e54e2e2a1901326d1340e68188aea70f10f46175381903211ea9bec867103e11ea611c19518454dbe1169142a6bf3fd423653578e56262a4b2c43f12c9498e00e802f24c54d2e27e84a4a66303742ea532f88fa4d2a98ec0ed0a354c5622a90f0a5fb49042ed52f78a66463296dc5330e4949c64209270a5b311f421784bea4e349c42a0488d865e2232939c13b22f149c609d838ea4c7059c7c3524190b2224290fc4fb1ea547f619786d29d1f00740178e8ea3e71d443a98ddaa3d713a424c502b8e7647f48ab4623914221c43114fdf89ea16942ed4f87837e070c08580b89edb1bfc4904f458b924b2a52dca5b18560f5c5d24e8f82ce308a728d3ff18760e8c6734e4589d21752701c091012e035407192fc9b4314542614d99812600ac4794d8d80ca01a41534d7f89fe14046174d7b8bfe1a3c32f4d71972a0f5c60c4d6f8762307a6a6cc2d07ae2e9a611cc2303b206fa68cc5910a9933d606a80df041a4c521bcc37906f600d2678c0930122070a611c1bf0386042c1064bfd885a00d25f9c41d09312fa61ea83db17952f962d3873f24212f8e272852097bb1a4c3684bdb8c8a1904579c4ef08c920c6348865d0dfa1d823dcc23707b644fa3d9c5a7230d1c1e22a88ee8363466c0d7c8651142461203fc30d232d01260058731278214ac2ce818912ee012403f83e7035e32045568ba1126a320c39b83df230106be0d783ab163906be0d783ab17f506be0a58831046e0f740d7809b028606c20d7c3ab1af901fe0058731035e14ac2ce819724c625dc72c807e835f0f840d741b18e5e06c43d987b90fd61d643838388835f002c4bb8049140206bc64083f70e5247aa0d7c3f70e5e01240058977140206bc5798d7d1bb62c7468b8db90ea2278427d8d5c95e71cbc1d28a2d1a3104261ed82370211296e1ea83db179128f63a589f78c0a1c924ecc10d016926361d5902a91e723cc1e5496b87ba0f6c548472789f6176a219d1150e9d08561b98832835f002c0a5c7311cb1042645787eb10b60e2457b861280930f8402440fb8a5625aa050c7370e7235ea024c00b12ee296c29592630b3a065c08481af0e5e27644c684330e5e02840248bc8814311f44bb852b0b3a065c393849b10ee06241db80a117de1cbc02440a18e5e1d4c457889523aa280c42d87b706223e1c4fb813b0296154421789e1259203ec11b821523e602824c6c9d9001625dc52d852b24c616740cb8109035e21dc3978753131a2bcc54c8237115e216c964843915cd2636005852b12ee498c2ce819713b217e452d8109035e11f451e8cf31792026c11b898d0872339a51ec00b0a5625dc931859d032e01fc4ec85f914b604240d7847d147a2fbc6b782370136263421c8d48947b14ac2ce818914792766005897714b614ac931859d032e042450b81af83121d4c23e90c5174a21ec63a8bdb035e1c9e34285f90a2227642f741af956231d461590c50ea631b445788950e4e07c442d87b7035a06bc09d82d90aa210bc9644bdb956230ac0c4807f189a31b404d88950f6e3e1a57dc7490e492766102811702161bc4263868d085e2762084c3ab021125ae2a684b7083a25aa084ca5b0e5211f41d88c23172604241fb8c2c80ff2bec24c8033004e007c03f4afb81ba137c7014af7885e04ec2a84a5b8d0e46240054a3d8ea61cbc1ea88950f6e050c4fb4a378e964faa4e9c52b00b6015c2a84109821228b24c7c6871fbd148e29190ba92cf0d2c182496592624da24b1c43d26d624c69978866924b08dc5f0487b9d1e2a0c1eb8a9e90ef0f541ee83db150d20c61d58dc6905b10fc21e8d248d3710f429f4507887a3912219ca9900922c5a16dc3b118590a8e20e89c082d31a6439e8766828310fc50d41098bf242ec44d886110ea184416b8ef080930f6c219400b87ee002c08486850d0e11f4024814102d236646b3875115f62f9404d8d8d046e0f6c3978893112a1f6441787b705ce0ba425582ab065213d44928189035e07a42f78d891f0e103c67b41698282042434386850092002c0b48aff13a6100c52d416982d205041ee872f0212002c6c784330d0e2f9a0b4c141001604241ee872f0d0e05a421986870d0a05a42fc83dd0ea61cbc5ed88af10b64d945e7416999e22f8a0a0c1090d0e1a14024800b173224d461f8aa507be026c629872b0d0a30fc23e8893105e12b405dc4391861002e1fb81090d0a1a1c23e8049001633d434286870e5a) (ReplayFast.packedGroup 6 0x19d28efc51523bd54ce43888bea7734ee43a75531868e229aa97c4970b3554b6346898eaa57295c8e7919aaa53041c2679196aa1717e443288792a1618427b9cf730cb9549e02d94b4aa4b172415b53098e564c22a91c75503de0f4c45554138616504a8dcc1d5012604648dc51a983b246a23cdc05d0f35548604a809105fa23ea128c251244e457a18ec095063a03c2164c4d3082e115a114c2c9058a08a433a551f8ce2254aa8ec06900ca005c012835504b20a7aa88c34b04b125764ae951107da546e4a5897aaa230fb482dc3ab074626e280cc0ff00ed3e263688f8926d125762c8895c9e130624a8b495d80ce01943ca895d13060eac533495d8046005c0b380e901ca17544ae8f090a56167403390190046005c0b081b502f6416a4aec95f0b4e25741d5951092970eac4a551b589b6084c8da551988fa19d2a8bc369079e0efa807d5170756403aa8bc74712be1d344ae89830b4e22dc807551588e24392a89c40d054d403e3a68747201d544653385a7143d403e07480e50baa257c5338a1f13ca403c22a874b149d403e2d3900eaa1f008c00b8166aa1b1d347f34a318b4a22da514c06900ce288e3908719073d1de63aa83690ef1257e51883ab12be3f9c83d874b045a288c0d88a28aa174f9c116950985560bfaa83c687069e1bba811c74b1fcd3e2624e944e9eb31a0c8114e359eb238d27c2cf891f09430e39e90c2a3831d6c8e048e3861a238aa63c67f298d21ee059815090ef21dc43d535d8d024d72668c75119a1431639790c4aa0b049c228508d80664232090c31b0241472630e92df239209928dac61d236a4e5aa81c04d22e95406395877ea5e31cac97854ff869a0cf4078444980b21122a7ec145226553ee02c915502c553e6124838ca3cb04648f2540387ae500aa7bc75520a70f4c3bf46af8d5e414aa7ac249228553ce038859ea9e30fc41f780f0a9df16ec2f745dd83e2177245bc8b721752cde1d583b3166d3d3e0538f4ea9db036c06e86c6a9d719dc14b8648a9d3024404b84c4a9cf024c04b85a0914b229478554e582e61604a4e857ea90351d4a4054e3937a0e8c4bf54e18e9609bc5ed54df8402427a115c2690455515e39b9456a9bb08040e254db83ce1002a6cc59b0b420bd40f080f0a9af1d2c32254d583fa103aa69c1c5038204a495b54d180b2059aa4ad2fb292a00d2a2ac0d701d2146a96dc533085936a63a692da966750146d44857a8aa215c59954c3838a07040a994c2a99f0dac95654cd8d4e19da171c2b105c5532e1e68b90a99316dc7174cd18eaa1d4c66854c78d4219daa62c76318c93b663a48ed8a987024c01a54b5812e52d2a60d47526d952fe919859f297b138c2ea54678326519a9b6c53126d952ee91a859e86b703bc1ad54b9862a0b1298ec0d9263907760ee8176a52f51dc94b435b81ba0d6aa5bc21b05951e563ca818502f23a8aa5ac41d00694b961d592e497630f6c1e78bb0a9670f441e78ba6a96303bc16254af869e0c12943c3cf250d52b632d82b4a9571544391838ea9530e7ca53c1e302ed515ea029456a94b144447454a3864609d2599c3ab07662cca722ce450b4152862d38c64a93f0c9c365549d89da119aa42d4851801526e1b5936ca9334acc8f886f2a92b14e40c99495292f47ac2d054958b36167424c81932281524e0c7859ca9231d2ca3a8724a91f21cc32f548d873e522e0998724a913036c06c8400a90f30541588c80a90b376c1588cd4a9072e545de83a517ad52063a68ed8a8ff19ec35382c4a8fb054c01a547b86de0dc401a547586ea51d2a35c0e728d551e62b785630e4951de06d80dd0d9551d61bb8034a8e7138c28d54718d961bcaa37c74d0a6a0ddc3925069a20e00d40aa854e985b02cc26142db985a0b6c8344c2d9a3a0eac61642db874a0b6aa2ad45510ae0e9c5aa546d831e16820bac1751ead04ae095812d0e49518e27d9462a8d703942005469814e0702a33c5390b3951962e181750b0936a639c8da8a8c710dc87150d38a42131a1f1c3e321a550aea15838ca8c314dc24c4d4d9a9a33a2a2fc7490c81401e44e90baa007401c74d8473200551761ed8bbca8b317e49b24d01a1761d3c1d28d0094a30dcc5284d99832a1682528cd990e62516472c8a50a8b351646cc945b8d164622528c76d0a5606545285045a08a3202a2ccd9906e61db40ca897711e60f2c8b281e70b72009428f54578e7a369a528c8f300662942a2ac857185529464bb8a510b4141a68348c88a8a717ac2f985c52139514620d8468a58f143c28b92c6a89f17e432e544d854e474c150544b8e6e508aa24c74b0c81511e39d9180a88b50b41c65443876233daa20c69125874b0c85d543d887e50f26ccc3731b31498e5ff823719093dbe4308f6e9b33366493140bb817630fa931c19522a623cc1c69262a76f4edc1744d99832a0f2c18f83f51b3150fe2d289f29b3336643b6819511e6459401280f1090e16e446c543d887a34a2827d04f0ee150ee34782d68a27144c28580f0a8731cec6d2476d86e61db24a5c3b1129504263958108a86f1c7c2968bdaa86b1d2439293e98c064fa2a19ca3d006950c62218550a85f016c225803304a94b961d98b449d1f08cca11476d9d1e1cc43b685290e9a0654972476d9d1e0654398852b12ee4f243b692e4a85b09141268034a857)) (q (ReplayFast.packedGroup 6 0x391e399897b0d5e0b6c398873318b631d44bd868d24ce4b5c64095b111752bfe399897b0e221cc438a820103fa07dc19390cd01e213bc96a48f98176002c398814915fe0e8c67c820103fa23e2715c0bb0e621cccad04e0dab6a316a6fcc7310e6632140a48d9a9be302ec9f083851c9248ec6f84ded84ba0a7a6f5d1150c2537961c28b0c9bc71c4438b9065073d02ee05d800b1bc635be39983ab1add378e39993ff1bc6215cacc87310eb606141d583b1129630740a28a9f1bca30a437a86f10c961a34612873911020b6c3519583184d37963988733183a378c6f587371bca0b6a6f5c43d1fe537963988733183a10f437e860f10ce207c23d83fd09fa140460d8c21271242726f1c733131902ee0058731228a02ec10088f98b2623e472d457b9ce213bc2bd48f982f206147158df70732464c8e98e4f1c1a23e472340bb801602ec8a283e907c256640ec84030e621ccc38a88d7040e03c42eb85bf099205e40c283b31bc644bc00d819b0b39378e6f18df51bda37e41cc8241020e37ac6f280610616022c0e8919501a6220495a51458e62080c08885932b6d419632b8e6b84de1932707d5a320ca39c26fdc6490c9902ee00581d90eb637ec05d86f10d1a220439983ed0756319a05dc0bb0e221c5c32b864d04de0e7c0bb801b228a56da6fdce6d01771cc42c7400b801602ec3988dfb02920e8c2c98cf915fe17944f94dfb8756002a05dc3851c8e44a4adb400b801639ac3ad8733030a37ec92791931cc6383c26380bb09464e1c62253e18e621ccc63a8c5b187610f4731924f1be306146fd4def887a39426f4c185010637ea005c00b081a1ccc42b8299030a37a41c28d6f18c9002ead9829d05320a4cadb9599022e1c4c38887170e621d6c39981d9081a0c641068205073e17942b690791ca206146fa8df108de37bc22395b909d6122432493e100161932adcc4f3185a0482adbc1851bed56d621f8c4cab671ccc2068856ab6321849b54de9a7ba37a2ad7c6490ca5098e109827d04c556b610085ec96230e148cd42dd85ba2c42a66c7130eb65332ad5c7310e6634dc61d95a9829e2b9aad3c3a5186502ee39887330176314a57fc7310e66316c0a18afeab4b2bfc0a48ab0ab3304ec39887332b314cf609d87310e6633c499e8a14ab471c4438a806700d61602ad0cc650292361a1a1c34304d60a9aacfc7332b3b052463d457b89e215eaacdc1491875566667888d0a32b041c8ca559786d20ac41e1545f8cae517aa0dd41b14a956561a48304ab27029c18255918652542aac7c233262d56362b2913aab170ffc0bb5589825600d2ac3c731073e078ca46883302ed4fb62d093ed0b350b8e1e882e2ab0b089c1634ff394363fca93bc01d24ed02f602880bca903520401a48d9891e2362515c4371455017e02e805ea11f0c441878309211d017e02f80631d39446e21c911aab0710cc9b55581a642161cabfc0590a99531e278956e91d31804a6344b5896a0144474557d825204b42ce557b8a2212fa8e8c6a10f45028e26d80a290630c8416646f98ea655ec43c865d10621be48e8557b917e224c37b8760aaf3138423555778bd604642f655758e5a1dfa459c6c711661b22ab9ca47128608dc4bf55718cb6277aab7c3270d8d55b60be81871d4555ae017915eaad304ac0b0556783be0f2403855658c6209d2ab1c2d506120ccaab0c22722bd557e315872497e7137c5f9555d8336556600d9558aab707840cd4e87830607a47ca8e869e8f02340458f46a32b0c348ca88e2a37b3c7478b91bd1e354a9e3428681254d5566018844aaaaf023418482d1232d555608a808283bb04bc0ee514d80964532aa9c04b02cd5546088820caa9f139c211846caa9b094c916954b86d6015c1c75549801a004c8a5554783ea07bc5675543883a47aaaa0c4dd09a2176aa9dd193053d54e634382fea99f123c2d052c38b761672955c6950b561d9a933c6a520c9415626585049f13016c12c46458c0611843224ee18a4e3b842a04b0d8e564bcc37e86fb23992c2e0ae9178961308b483d442b8e3e16742d0842b23d52bd63a285c90ee12bae39994ce95a31a447b79316951f13f421c86d12682183a46fc111040d0b7616e8b0911be4aac5838ad124ce3e243418a8f046e54e2568c6870cfe2a3c5838b0b0d324b0c45d8af485bb29dc46f92ab15a20b74571c3550c962af613782a085bb237c9558ae31f121a045758683151e2c3c5868b070e6e10e427e90550dae1d3c9ad889b0e1621843fd93af0c2a2a9c16882dd22860ef455e5055a0aa222a7c4cb0f161a2c1c39b8b0b0d223e243448a8f258654de45d8a54a587218443a931727ce08dc1588aa722862af27c4cb0d16161a445878b070e6e2bac52a88bb117e218443a87811f114aae5878737160e08b485d942311362c2c43086810c2a2bac21c8ae2a4cf466c42f910915ea54ac5864af58cfe266c58548df95a229dca9d9537154e550c96188df161a427c37881d924cd237e1168b07161e237c0d88b0891bf29dc583822d048a09345718b0f0e6e1ccc46f895f2a8a2bd488395410d222c2c300836b2555551621e953f88661852961c32905320d545868b0f2a7e4b0aaa1c68d2a832204587553f8d1a1a4c3488b09161609bc3a5953d8c021902a9dd5372a7341ec553553787562c3aa9ac7830d4a) (q (ReplayFast.packedGroup 6 0x73420b808f08de3c7c79580851e3a013c08284cd00c61f7c040915104ee0a541698f171e323cb4109840906164e7c19c80d30c2e11543669257109a1d7c2da410784f2084c18584cd00c6041c06e84f109d63ca4791808f284a3c540e685d90f2e20d4281846f0f263c7a281c4cd0a061e4c96254258b52509440a91a104bd50968da8f2a8a1316a478e8107050e00ec03b8785235e142478c830b0426097a284c5a91e3a041c143803b00ee1e3441d878b0fca1e1440785090c2e4f8479684f109d63ca479182c9282b156415953e19e3a0a1c083830d10421b3c977833505a23c6a284c4c9020e482479184eb1e5a1b3c008c0110a114de69e293791e394f1614e93e2a6f304443c98f1f08264de4890807b05a63c929bcc1110f263c7c9bc804d1e2e488478c82950105488613c92210c3a20548d09398a70f4f7478e5379822215549c38f1126f21e4c2098f1ea6f304440eb81770036448403d8f2505a60a7478e51b5882e134c1648459236a3cb430e8f19052a4f8a8dac555236a4e1c78881d726f14e1e2aa85591e4e3ca492785e52486162a9bcc111064e4de28dac55501da13c479485591e2205dc00d91308c37040403b45a988e611bc73b924f1e3d0b4e8da861b1ced004623984db111e482422e80111e4616a41698f289f4f10547d38f1ea6a302349e2533d84f20a047958f171cee4cac9288f24a6573cac98f91511ced4c7e08383130502481e23980a297e712c45f9510589623c7a414c5971e4512b6185806122961e7c8eb8211042e213c1678f1b0d3a0d948af8659078a23ca20cc62f1e550cde0bf8f1085a7165c78981cf05670e647884011882e3c8c2098f1f0022001c00684111e560c343678107099a018c3d080d30f3e481c41d88030f5647ec24d82b30d3a185c30e8f1905a63ca42cb8f130192063478b83b724fa3c6c14b92ef059e09dca1242d3820e1b3c18686b11e2a493c1918e7725c21e6c1438f168567105c20984190026003408384cd00c637f470084ad105220bc43988930cc60b4c19b83cd0565208678e8f2b0c370c34083827708e6028c78c86cf099a37f41488f17007601dc3c2878b0f1a20843f2883b066a0ce428482cf07ae0b4478d822106ca202c789865901161a7434f879b0c3616b488251b5861a1b3c13b8107052a0a6c78c8f170c3a46d49cc846f0f8a3c7c3f1924f0672102478a530d8ad23c9a96ad12904f63c5a95ac56d1e4d488630e841309b6117a316d2210b09189e3168626a543029c0e24f039e063bac23990e29e0711bc2388f02a47b0e348bc920180ae058a8ead1d507560e8c67951d598360ec4626514585624c227f7d0d507a20f5c6014fe9850e41fa79ac56b0ac21c9275aceb502fe3fa2798cf3105b20b4479a4f319e620b547f751158e9a15fa86ac3d507b60f3c5d44fe1830e05fc7f04fd1a58a3f22250d0d51fa2128479250d5894612747915021820248f481050678ca61bb2832d3f71b8541562e292a8906f1274810865b106e208c2405021893a41527d6c7110e2e0e7a7d3c04f00f53e8e97792eb06053e7e1a5834f0e66215a4f0c3d913c13e56350953c9da3419c1448ed095f3077c1e54aab95f205245554f51829205145594b5196a207d40f78a7096a32d440f68a769e93399c0784135826a066a777c23717952ade1ec83cd156d3a263a8875519353a1e7ca8e871d113b4e089879295f711cc2378eee91ff0e9447f49498a522bea493c15d19e1248e493894907a2248a73cce7b1cf2391a75dc097012a1f3a73ec4ff0bc1249e1e783db124d39ee048809521a939e600c802b2a22095a50ac3b10756253a106c3cd1e91008651a88db142a037c01080d5012200b40148019005626f410681f51cf2058ca6181669cf3024404981bd1f4e051447a4e718122025492f4e6781c6037c04b80932975397e16c82d51f59396e341908a9c9f1cac8ea47d585c60ac4a4787d49c9309bc1534e47812202549864e43a63e3e7a71fcf512042068c7d14e398122006404a802b04ae0bf26fcc091012a37e471c8e7905a239f271cc2d505b23af2715c71d2829389e06a92a09c1f038c0708097012a4caa44bc0950126225a6fcce7b1d760b7c769444f805a006446d844e9bef14c42d14df582fa3aba6f8c26f0696192c15049f78e8627da6f3c73b0865378e01885371adf1684243d55b0b3510ce2199368867b131c261842f08fa4d420c7c0b30d12064c0c78035067a48049a3433d8d120cf4a7f84870b3648a42614aff890e16e42cd48f9857e229c181810d016d15ee1ef877e8177192489d86748017002c2bd8179030a060c7138de701764f7472140bb9c7e1cc420780bb1add15ee0058179030a060c7138de70af60e141d18e392602383a2bdce3f0e621ccc63280bb8ad217bc2c9400b8e621ccc00580bb267a37c47158aff1bf223e463a8c5b030a0514558857b1bea04443c98c3b087a397a2bdc7330af631b42808733187515ee399897b0e261c443ad820103f207fc2bd864d187641946f184fd0ada31343248327213a13ac35a86bd185a2944200457b8e221c5472d95a31bee1b3c2bd80f09c1f1cc40a48cf89bef03bc0758e671cb61b3c7074aff9c5637c405d800b11f21cc43998c5b0eb61bc499e8185028a2ac457f88570c963944acf81d91c8e04440ff85931bed) (ReplayFast.packedGroup 6 0x3cb440991cb01ba047c00d802f1e460c3c16683b7113e3ca427684e31e423c9430e920923790c3e79184c90116031c03087a1104e1964183c4c90062006c2428483082a126c2258f1e81a3132408f802f09de13c42758f211e523c8c44f841701a109e613c8f2909b23c8471791b284f3075c6ff83071e421334792827909a63c8a13cc2790a2a145c8f593370d461c942bc85d4860f15dc8d942798d8a1b2433687690e4904e6098812f0062137426884db1e523c947908139223d094679284df09c6168a112c6390c7a1c92068c485076e1e4a066c2911e2d031e06383991e22132c0bf92ae819711cc13c8e76818f0c1c018801b004600a401781d71e320c4c185830f1e5a3c7478d80c70dc6140c78a8e77019a0de406882c7067e1b140658dff0c4e3caa068cf19061e3c6c06683c906263cb429c8834819b3c641858f1d03ae00a418380c70a0639dc01186e31e2a03c41878f1b06263cb40178dff059a457c1a6909706ee0894065c1332369031e78c830f1e360c2c78e83131e5a0c1c0178dff019a031c8d482cd06ee3c54337948d073a1162063c3131e5a13ac79184ef1e42105c2788f2900460944792830f1e360c2c78e80d10196031c08f8031003600a41db837907923c4c44f87a90f5a209c24284bb0cb23c7ca008f170426005401d8e77010a3caa066c3131e5a13ac79184ef1e42105c2788f2900460944792830f1e360c2c78e80d1019a032c0638307023e00bc3af86b9058e0b3417583b707923c5c7898213113e1ea43d6801510a200ec2d98e770bb25092128c3131e5a075c2728250844b1dac3378724844720446ff8223044a3cd47934811806611a23e8c31b0d5e0fb41b14789822e1ac23bdc281203118de08d93a0862311cc08083110c6e073478a83190cd21dec13b80a31e320a4c795477b9bfe4f3231bc4730202136c0318311011a1e5c3c287890c6e187478c92eb1e2e00ec42680768c6f023418884db0f12018c080879f234211cc3bd884d0c6e3c623c4c06302021e8440b847303ae185c3bd925b08ba09dc788855502ee0a2478b9179282d19a620686b0856b0c5c149835f09d2084479192091022208c15a86691e350ad62748f232412205c3c6847302020bac78b803b291d0a7618894ac842304040eb8617053a39dc239948b1e320c5c14992eb25de4ddc13a835f1e2e3c6c27884e904220b3c01d8f2d1e460c4432d82b50fa21e24a47c28900ed522e30b861d25123cb2713c067066d0a760eb807d053a3c5471381c71e4613a490985031e320c6c30e8f2c820b15b4788410182020414957542580fa3c529f2c2832739075e0eb8e7700fa3c540be81e31e214f8e26c8f2109ba13547968f2308464f929e2c22705994e7e16683b703194de607680d90a414b8e08180ff255f3c5403e8e76a51718d413a44f79e22048c27b41d7830e3c540eb8336a4f7136c26e84d71e423ca4ac68f22a4b7156422e524fa5163c7a917c07b1ced46ce277846c8247048c7884b3b96760eac5c1484da5d61f1e1448f168f4b045c91745b1852a16c2358c1871e2916c627b82b2824701f40be8f1480fb3cac091807d1e41048e08885b11e320a54358801f00f501f69bc8f2d02463c649f1829b053a3c5c78e807d09ca041c792412382221e94091807a8f4b048c00e832304ea3cac31a86311e424de479645b18f4a01f227bc17f1ced048e14a8f2a80fb044403281d902463c849bc8f2d064e01f2091c06502224d8c78d91271e2e4f8c14e8f1d061e084c13b81d904be1f0c8d9927d0f8e213427b8f2d0cb63c8c89d925b249e44ec29885551416185c21192b527ae3c440918f130b2e3ca42be81d30b26175c2d847a58f4a3c6414a863524f51e9627384e100ca04440ec84f71e5a1e949e28f1c8f4b0c4c08891271e2e084c7918f2504fe493c78f825f0f86208c25d44f7864e4f94277802d01e1099e046821725c64e7c78b8277050213dc73b412384ce1e94091525b9e5a136c26e8f2124333ca42b28f26a37b44bc73b51b582f63c428d3c131291546568d38076906b19c42d047938cb20b32358c63524f6119a281c065022603c2265c39908b305f478842d388e63c942f18f26855b19648de425186160c3c78e92191e35072e20f92ae838f018c265808f020a094423782791e3e3c9c79480851e3a16d40e388130f2e1e648e588230559071e0e381cb03923c447898569025e05da128c10500c6132c04793dd1e3a16d41288813039a072c0e48f291e223c4c09791f91e4d094626584172396116430b810500c6023c2da82511e5207342ec879701a620d442686b10a061b3436780db01ba3cb4364875f0b6509462da84cb082e472c22c86170f8a07a403282d3039607247888f1301260e6478c861d281a09fc12f91991e5a3c5c1088f1b25121dbc866804d053609441e4903929110b4e16991511e2d0b4e2da8063011e132c08287970fbe105c8e584590c2e1024142919506721e4c79642ad8996023c3ef91511e2e0ab47908417236a3c54169880d09763c7a8dac5a923690ab692d86170c6a0ab2169c5b504ee0a541698f191e5a102497183390c2e1e4e366928884f3023c795846f1e3e021478e85b50b523c5408284cd00c607343cb827901ba1e4a2dac30706120c2c1868f1b1e323cb411082952ac909e62d48f150bb2)))) (q (q (ReplayFast.packedGroup 6 0x1ac078802d08cd048e30b8f2b0526048c9128f248247185c795829325de3c6c0eb81c71e5a0c5c9bb81231e42018c73b82f308e60c44794821109d21f3c791865b00c639dc9758f1705260a245b141c785260c5c9bb80e300d21b8494987d11f461a0c3604123862e088a083c26300764652041d18b04e9018e0318f2a80fb044c04140638246032c2aa80631e4a49441288f171e5a3c9c2b693dd2aaa48ac7908f1d052a3c7c9108f1880c7032c03e8f1500c607340e48f291e2615dc79081c71051018e0319386819702140eb817680c7018c790808503ae4ad40bb406380fa3c540e38f23010a032c78f8065009e52d426680630202075c6ff84091e4e454440681771e2e09dc2b785632aae089c78d40cb899a16d404281d708de104c8a881771e2e155422b8815234250341cc8f18818f3c8478c80c71e2e084c0838f2d263e4e5c73b87c500fa1f8c78a840911c5031e18580630202132406e932b1e5a13ac2788f231e52023c06583790f3e1e5c8d087851e56031c8938e7686f307340e98f151e2201f40988e770592205440b91a10f1a031a083c30b065213ac79184f11e52032c04781010992041c73b803b0a121e6c19bc1cd1e29088679684eb1e4613c479480cb082e023c03181010992088478d8309061e204c8e5941508ad0c3e0e982b28447088c79543078ada0cda111c29304464a2a156cf2723f23ca203bc03b061a4b8c05180771e321e1403491e103ae0c3493e80a31e360c7478c4279864a18c49bb425184a23cac27a8279257a04543588e7684f33c9c36f84e50a423c742f185e91e523c549f181cd08120ab478c82790c2e1932156cf1d25c6075c03483250c624ddc18e82910d8a09dc1564279a5c6075c13381871e3639dc04a832100ca03c2128cf2b0dbe139408d86371cee04e62908f270bd21ac2098c08503ae40d2097c1771e21047e338883081a7187499e80d19c52552422f408581a239dc03e8f15010a1162068c085066d031e045807681830a043bd808b800a097a042c08501160c9c796408b810a022c18c8f1c8117021404583231e31022e04280db0036022c13b8281245d022e97180d11e521374060812f1e26022c06380d31e4218743e440d3810a03bc0998131006237fc3198f2a81a300c406884d109b63c941838f2081a3018497180c1010a04bc789808b026604c406380310f3e4684077831f1e36085c9cb80d11e41030604280ef01b604bc78981330262031c0188023005203040e881c91e523c54866807d0dc60c8c7968e771e3a3c6414080d11e42028c98f847105a63c9478f947309621682068cdff0aee3cac314846c810b04bc7898031010a047c79080d103a24a0c79440d18052008c0eb808501e204e478a92bd01a63cb43d28f1d0d9e134406880f307323c640978f13011609e4256413981a63cb409c8250860f15dc88f4279823e3c840428031219d09460978f130392021408f8f210062433c1cc8f19025e3c4c04580c70052008c0eb808501e203cc06887c8823f034c79680d10052008c0eb808501e203cc1cc8f19025e3c4c063861d09b6047c78a81c904a1047e079807d257a16a40518e7681a70344014802303ae021407883991e3204bc0998131006237fc069830f1e460c1c1ce82790e4a19bc78d817323321f0c411811e860f37fc098813301a60c3c79186170c760c1c790430f8cda0e7439240d381a602140998131006237fca4f86c70c2e18ec79083071e4645ec3ae430781a200a401181d7010a03c407983991e3204bc78980c709a609440e48f1500fa4af42d4939d1ced094604587c881a704bc09980d2823f196430084852366105c79040d1810a04cc09880311bfe3cac06886331e41034601481d7010a0e6478c80d11e5a4cf478e8503061d03460978131026602146ff83991e323cac31380d101a71dbc2ce40d18d921b8413f8f1c810b0e6478c8061025e3c4c04580c7023e006c0148dfd1c0203742648251010a3c6c18384bb1e420344796924b09e213ac7928f291e460744065841701a6204c3d591cb113e0de416483b90776186430f920289770c1c13b83991e3209440428f1b09920374030812f1e26022c06384ed09ce13bc7948f231e5a07443d088270cd63e9c187c2831ced0c1e1cc8f1904a2021478d84c900c204bc789808b018e0c3c79084ed09ce13bc7948f231e5a074432d87a1104e0c1a187c30f1e4a0e6478c8251010a3c6c10b84c900c204bc789808b018e047c6fe8e0109763cb427884eb1e523c8c0e880cb01a6204c8a587ab2396186430f889f05920ee41dd92028977085c264812f1e26031c00d93970c3a1f2c9a8881703a20de4794841709d23c8a187c251010a3c6c26480dd07323c640978f13018e00a4270924b09c63c847968f290c3a07449a84251825e04cc080825081a34cf478e828325aa39da042c4c907323c640978f13018e02140e881c91e523c5427884ed09c601f47968f211e4a39dc30e85a927c9021626480dd07323c64030812f1e26022c063801b01a61e7c40987a10f56468442791cb104e0344796830f09ce137c7908f250c3a0de40098413272e3c7c13b933d1e3a12ec32c869d1e561b340428363099719a473b44bb823e00bc9cf437981ba223c8de430f825e3c4c04580c709920e6478c806101a61eac3d0882701a2) (q (ReplayFast.packedGroup 6 0x23c3cc87a7050213b479492dd0fbe00fc79284ef1e5a1b3c19c8403018e3c6c0eb80cd0ebe425c1db83c904be3c4c007818c819b04040088f1906164b8c0318e7700ba00ec01b8f2109ce3c8c04787a110060a0401f8f2509de3cb436791d7059e03bc0638f1b1bfe1a7c79386590ac215acac240c7807604040088f1900c639dc14092e32535022e01e84750c3500fe12880371e42138403580631cee04040088f190502075c28f8f1b007e4714412403f806e3c84270808b0c2e119c208803f1e463cb40eb806b0a3e3c6c32d8f2b007637fc240849b24fe1472045c03f1e463cb401b8f2109c2075c035851f1e36196c0088f190076040418580631cee0a043be87c30f96208c401869d0d9a147424d8482807f00dc790842309c200ec035810100223c6497181d70a3e3c6c88f8a0b0c2e099c793856d2b1a3c440e98f2880773c9c01d8f11099200dc790806b00c639dc0eb927b1e5a00fc79484cf09aa3c9479191bb141605ec35692371e2900fe93d8f2d006e3c842b2841925a100ee01b8f21010a075c0bb85771e52133c26e803b1e4900de04281d7006e033c01f4037811600dc79280631cee040497180111e320c2c140807704a23cb49ce84711e3e09943e58803018e472479184df17e6041432c92a2818f02140eb855502de04ba045c08503ae00fe27b9035007d01de30e803a807f01dc26984d91e4600fc7944077806e3c9408080111e320c2c97180d3007500fe01b8f2509c6018c73b803f08e20b4c882851a807f00dc792810100223c6418580631cee0a0497180a300770944796403788a604040088f190616018c73b828125c6075c98f80c708e61334796939d0c2e3cac01b8f1b012a0c8407880671e2200ec462805d10261e6c3e2808a806f004478c80631cee0404140830b099a4b8c239939d1e56185c98f8f2d08a6031c0428327006e00ec788907901263c4c0e882ac807737fc0e98f2922d24a2201bc0111e32085c04684cd00c639dc080830b05024b8c02e927880230c8c034810100c639dc0eb80111e4a46ec791803b1e420a2c01b403b80223c9403481d709c203c40168f2b0c6a4aca01bc0111e4a01a408081d708fa00dc79484e3063a03c478d82511e5a196c01d82511e5a3cac271810100c639dc29082d300ee0334483403b84a23cac78d92e30d9a1b9401f86791e2e0a44488403780223c9408082511e4e3cb4187830d082e134c04792e300c639dc02e8813239600dc2ef82b2806f0c34971808f00c639dc02e87a1104e38743ef81d70d620c342f491d908060ce4366868f0a32126c24040119e56040419480631cee048479081310c2e18c47968821061a1b3c008828b25c6018c73b8123006e001c01d888f1e2e205410c87e504aa0b3c19a40118d9e13340318e7708e64b8c3c2878d101e20ec008413182423c84080832900c639dc0eb92e11e2e00ec14381230f161f949f085b104ea08849bb41019e3a0404090c0631cee02140eb815082033cac0318e77024204043758138820f443428e410589621472080c1211e42041479580631cee075c792810108e613340b88f232412472c41c81c91e36025490a92131e32084408386cd0dc2141479692c5062604c429d827d1e2d08462068e9883930aac0b88f231e42018c73b8f2508e6048479581d703923c6414982f304f2484c33e95711e59072608280631cee482440a91a105061df20b8c1711e49041e08280631cee0c541b0836305d609dc0838f1682e304840eb809724263c6479080631cee05c4796831b1c4e03c20b8c0631cee0c4c141813180c639dc080920682430414790812101de3cac0318e77026205c41af86e720b20a241298f1682e3018c73b8b7505ee1f1a098c1051e42048479580631cee37fc0988f2502e24a4c2758f232412205c3c681230076499478b417189923c840318e77020a04c4792810108e61dd444181211bfe3cb49cb8f1903923c8c2748f2906223c6c0b8875c83931324790810500c639dc0988f2508e6040444187751e5a4e5c78c8f2b1bfe11f427982b5038f1b9c3ae4131820a048479586eb0cad048607780e901c63cac0318e7703ae09dc14c82931e2e3c6401d81211e5a4e643e591af102e1e140918f252452137c7948f230bbe4b7c0988f10824711cc30d412180c639dc1288f25020211cc08341059e56018c73b8dfd1c02048c78c810504ee0a6478b803b038e3c8430e861f0c32084c79682510dc2048479282cf08e6133410881c90c363ca43c28787101e46bc40487bb0fb60dfc13184eb1e46105c16485570e1e21e48cc822284c71874796831b0c2e37fc75486c4838f3cac30b81c71e4a1bac32641c780c639dc795810505323c5c01d82770c2e071c26484e709de3c8c796823f1e3e106c23483071e4d08fe27a84750942408420a861b0d1e1e144048480838f185c0eb8319038d088e9f3848482a33c9c0bf939b1e2104160918f190c2e3cac10982231e5a18747908a0b020a3c9437587d7224a05441ae4105842637fc08283150d8504160808f2b0426088c79681231e321874790861714163c8c26b808f0626018c73b8f1b042e08fc78f841b224611a4a4e835b1e520b3c14e91fb1e4e4e3c082423f89ae11d420a9285106d088e370831b06c5084e03184ca839309f4109803b0c3608fc3df878a838f) (ReplayFast.packedGroup 6 0x8c61588f6882f7094c12b868723ed047671987ce822715a40ee40d189e2079c0e0809308be115c71e928901a21c4c38887170eb6115c22c845f064e1dbc0e0809309e2044c2cb90ab032a103c0f3835329fe195c14b93fb29ad044e94480930ede079c19384f10b2e0654855840f06a653fc32b829706ca00cc5ed40d188ae11640f3876f0382117c0e281290312024c278868d0b4a0f842ca859701a2022c22e875d0e964a9c22d872506ce0e5c1ca837506d638f4207832906a6044c08d94ff0be604743178483093e094c09d8339097608c45a08b2b17020c440bd423184620e9c5d14231846230e46258c73087208cc1448f5e846308c41ed83890fce44248ed8767077e1cfc659449f84a60ca41f081370672127c1888b2f168a2e140bdc23702f5127e24f88892685127e43087fb093e32946638bbb2236326a09bd18f0ec90476129811d055a2e2c8858b8c823b0ab43698889110e1fec8848765093e2d22068c1e70ede070422f81c508ae116404984f10b6e1d3408e8e3d251204dc9b68397072a38ac32280d12982012c067411da2d21d340f3876f0382117c0e2812907c216dc2cb859508ae11640c4809309e21a342d29289298e04dc317862729360d9c1cb83750b02120c09d955329a24d7428c811d06a653fc25684b10977321c1d38b8c89631d9445d88c110c21fa442c84b109761c9c5b283a7187112ee6258bdf1ae608dc1ed83888963351c6b68b7d1b62446c5f644ad895a1d948ad9342895b4d0c44488910ff6216424f8c9b194a1c9c65e449f877e545c1e88ba68907056c2a58bfc88af071477c845f0ede071422b80d709e21a343ae916927b61a0428e8ec50906220453089fb09fa2792241ca6513d613f44ff446d8a4e1cec90d445780d601a43b7832709e23be422e840f08ae1d2c459445f864e079c3b781c1032a100222ec76f09e24a2451d949e88b74fa409b804b0db61b7408e4459a626433222bc6dd0eb9108e0a18149159910660c6860b22ce00740b044178a56123c9f68550882713e42d5852287771d0c2e286bd0ee10ee61dc8a87079a2a121dcc3d707a22ad21dbc3df07a62ee21cec72d10b90a2614483799dd2127c773428985120a0c831431b9e6e4012188c31106362dba19cc059205e113216fc0991e623fb416f8ff8866f3fd42324335803a00bc0b1432581b62c7a0bdcebf207e05ec7f8431d986a30bc21f8c3086372dac188843716c10c5e0ac815327d10c465ac8b6a861f2aac0a2814318a90c1e8e7936885e7015c02981c285d722bc381860e85b310fc9c542d3825a40f2164c36b15d650ca161c68723110ad60858051016d0ace21c85f926b24d92156ced1050609ec761429d8b7a524a14ac68127690a1e388910c84fb00cc16282cb06424f7a13cc48f253d099e304803c84c700bc00d825484c34edc308425f8d060afc181425189fe1b4211fc6870496259a111c5290a5a5382110c687069e1bd210bc7210721084e222855083af552c83d41d18dfe1bec89941c9809a09620dec6890609068e27e930e831b00c400f816082e305c40a28149155d05c657e814318b1054604b8069064a33aa003c0071efe3d9c1688f7882732c840a18c8482632dec1d38c64825f04bc7cc81851d4104be0bc817f1d21048e8a385d482433c0c23a8ef2820b07c472089e08203381c7058f7c81a7022418482d523ad03462b284ed0115033eab68eb4819b0da41ee82372b2e0ac44f681a30711032e34786d0818f06441e582ef037903061a3840e811f0f44606408b83ce1752042c01b02a63e1a03bc683057e19ea031d35d088600fe01a8609058600f624792a48077093c0af8390806f00d488394308027043c05a40118d1230b2007c68f0bfe1f52006c32725a5001e00390ad05b241d2003c2df05aa41ba002c6c10d9213ac33d400389ee00140318e770f12032c01e8f1d07323c6418580631cee0a04065855500061e1440791af000e003403b82610026116a006c0cb0aaa000c3c2880f000e3c741cc8f190616018c73b8281235e3c9426684570026097a003c0030f0a3c741cc8f190616032c2aa80631cee11cc7928f2700ee15a40068f2880073c741cc8f1901961554001930d1e51000e18580631cee0a0400284d90006073478a92bd0b52048c060800725761f2a001c00501e6018c73b805d01a201dc792847324ba000c091400d89b2203c00280f300c639dc02e845d08be11cc00692bd066e1e5a002c08503ae00dc790800f000a13b479481d31e22023c0bb4005811e00fc792803b006e3c84035810100223c6418580631cee0a040eb808b0f0a46bc8cc825f04ca3c6c0028617012a553c3c780f11e463c7c190823f1e59022e047803f1e4a00dc79080631cee04040088f190502022c927408f801e00dc790808f1e22074c90c408f806e00f695a8f20801f00fc792803b006e3c84035810100223c6418580631cee0a0497181d7018e3c6c0078f1f007a11d4047879a801f031c78d803b006e3c84035810100223c6418580631cee4b8c02e81d70836003c409808f811e3c8c273851e801f031c78d80371e4201ac0eb851f0f8a00fc792803b006e3c840318e770202004478c828125c613bc2738f2d1e461b3c047800f08d2185c256400f80c639dc02e810125c600ec0088f19061600dc79084e71e46))) (q (ReplayFast.packedGroup 6 0xad2334c67f23a102260448f468c7b14a4ac04637805a423231ac0652a0508f607c823c8c6714c4a6c463186ee5232317c67f28fd0b5e3a982d68c530db4a1546278ea650ea170c37d05c1187e49b898a8c3b006c485461b8e66526a30cca1529c5177e39b8b328bb31d34a3245cd86ea28f22dec6850ff9109620d84250aa116d602b91748b5305840b2805913e915de38d941082433c0c09090dc8adf056c0aa93e88abb17dc2bb420d8eaa08322adc43f1fe5147e39488af2302216c37e93648a171c9c429885510c22274816936489ef218439493650e061dfa1f8c8dd06a101be640806f20510fbe19482b789ea1b5a0edd41d2201063e3c08250813b169c906406f986e13dc63f83ed190632040378c6b013a318c2d3873f22b102761f683ef19021ca40378935190642ec44d850b1902147c0ed8aad09ee027464190bb113614c4a4982b7091616749c483f110c225bc4b98689016653fc0c79347060a254c4f3822d0496517c63885f50c210fc628f81db25962ab21f7cc8109ee31fc63c855b167e3ebc641809d03b62ab44b7897307de0fc421d938901e110ee1a994d4813b3124640806f18d613dc63f84ff03b625b44b887290b52226c45088a3113a20ac3c088590bb617842d281cd0aba24d4641856f0b560b3c12886d7056e1a5c081847d186e1e6443f8f8d0f2210ec04e455d89ee31fc0378c6b0e8a1dc4346825083b716d42de8c830aba076a2dac5bd190606741f3893883b7076c2da45bd8b6a320480388548b6b01bc63581ef09ee31fc7b085e089ef31c41f684f68abb0f9c4a344f7926a320427b95010ab916ce27d85948b631ce48c045af8b9a4aa227bc06f09ee30dc2d782c318ad05ee343834f02f652ba2d7cc8118e24d8444d85a9a1760fb46414595a6ca10e49be45838d26117a2bbc57722ad15ae8c0874f0e064dd228fc5a50a3d157644d856a8a1713dc3bf41db8a16214a091c1db0245147e64188b71901142ea808c7080df01bc6404509813241b2254c72d226506ae2fa860e80df06ac6418a3100dd06be135826f0d8906ae2dd806e82df1a248c4416d89e21b1a039c46f0a3d01be2c18c8319021cdc0d5816f035e31fc4b6897120e242ec44d88a111322184415881d0f02211c36b86d10d2a1a5c638855b0a1231240a08c570b0e30dc631843926ca54fc23d87090bf617f4037807302da15742d7879d06a211f4254450982de06bc63f85831906320485d88a10f021b5c1949071184e1f0428487310b06320c64090bb113a1ca449a8595115d14268388c272706160c641816f190242ec44d896f12e6315c2d48aad02ca14240a285951272387c28583e28b5341c4613816f035e31fc2c18c83190242ec45087810dae0ca43e045a38ec2456c36a45798e5a53f20d5cc8120e2309cad68583190617ac49a8c7103561cdc5568c5702ca05148c090bb1c42486c2ca889b0e12312443093328a1324d4aba41ab8a1227d20b7c4f50bde32042bc81ab18ae1cc40d78c7f09ea17ac61b84fd189216542c18c831902161c631873f126a46020b6c16f02da46aa2cacaad07be16520d5c4f50b06320c2d18c490bde07a464087370e9e226c44e87b1107e16a43968935028a155c2a085451742149421786890b3a131c0c480990355168e0d785a318fd16a62bc8aac8b4713f461b45838b0632022cad10d1741160e1f690288afb4f443a7456189ca003229dc4471f950abe39585f7227a4d920d7cc81205206bc1f68c83126a1ca485d889d115e2ab41ef8939055e2e820d7c3ed035e320a27cc729145906be0d78c3709f2080463883a1189228ac29d41af8e5230dc27c86850d0e31c46248ba1035e24d4641856b113622742b088610ff62ab49b2870b1456294462b8c1127de0f440c483be8af3080481441af98e21a146248c3709f24dcc63c85f7035e4d922bbd0130c1d15be27b88ae8ad742ec64145618d0e2e842abc3df115d0abe34382af0a77462462b42af89f2012464184f92176226c41f82af1892443c2cd42af855e455c07e8c628a132fcc1a844f989f21444624853b18ae30dc64085bb190628ac63844f98a12155c3768c8109f2226c43085610c9631c461b8c790bee183c21e853b18ad158659f855b876632022abc68d1902169488585bb190514ee28491888a3f17dc31045098b4a16ec2db8c810d0e2e843428c4918e230dc6418c630e7e10e4a9f8e4d22164d6c11988990d1a1c242fb8b3f108e31e42ad864b08a640c2282c43f0a4e05148b744f9a176320c2e0896118c5048609090ec89ef2e841e883df18221db455644f38a56274c93644ef8c224c941c444e389c6374c34c8dd689c71a443498dd089bf37546ee868f1bb5136e0e688b689b3173c0ef859e80e303c42e6859f07ee01c226ad4d9092a03c4269c5cb292513463a3958b073d133e395872d1a5d132e3008605059912ee24793ed0a72058c02c805126b912c62fb8f6b2a6623ba256c6911ede4da224fc67b0cea0c84364445fa66a1b4219cc54b06710b7e16f8f311e65116e29588db0e624c842c385b7299203f4ac081290b0610742be824126a60dcc51b8a0a88b301642a5915502cd0e261b483cf07110c8e0ca88f281070e7c191808288af172429891a2841708dc43087e904150d9621e903685131cbc0a482890e5e50a2144c70d2265) (q (ReplayFast.packedGroup 6 0x2404a8685a512f60e243f3910922e61d9439e868d13710ab613d809f00d6019c2368529055a403c2c285a507560fb445b8982855b027c07280d7055911b613d809f01ca035c4ae82ad82ba3d8a13dc06b00ca0ab413d813b125625442c488d7138a11b44e44951813e008c00b87c102c524ae13d950d2a1d18b62bd889a84f709ec03380650b261e5213dc2ad00ce019413d87950c5a24261d5895084f701ac032827b11af4eb4090427b813e1f0431688d7275a09ea316c09f00d6019c1c7840f0e461c74316858e855b039c04f806900ca279448b8a11053e4eb448487c111e20ab4011801702c52426035806513ca141e9d6859302410ab611680e7122e09ec0a7897b1252489c4ca83b7148610f4495427b80d601947458fcf1f9211c474840e7813e0ecc13b806900ca039c15683a712f6103413d8ee481cf027c1d989e504ee009c00b8a4313da26cc07393a9069e462482c875d142211344848506855b09dc0348065002e009432b82ad145a095a4b9c973072128de0ae89732075268e0ae89a3207527b600b802513da262c12a4a2d813e005c0129059081e0bdc12a4a2594761db250ac68520b1242613b890893ff1cfca0d49ed802e009412b49eb80d2019c7d640e781ce0a0c75c49bf80d601a43468693137344e452749b3813e01a40328017004a3b9483082ac9253027c0348065068e24a24d7c4751d3926ae1f689ea934b0fb404f49a38e46153a4cec15d0aa125ce3918550929716dc9b341bd816606f2494c249053d2406035806900ce15dc7ab47f982ba52aa04fc9010ff2027c07280d700d601a403380650aee28a47f3861b20461d1ca3592270762279450f8a4f08aa163c0ae820511e207b4757817f1fc524063fc809f00d2019c2bb8a290c36408c1d888d580d6019c03289e5143e293c22a8ef302fe40323fcd05b2a35027e04f894b1371027e4b9809f120209ee811865481cf019475c827b04fe3af204fc99d01ca035c0338065134a45e404f80cf040a05744d193ad087a40240bf8eea813f039c8bc824912522694116899d004e027c3fc89a1087a268c0ae88d507be2c344dc49a180ce01947f08e9b131305f475647f9804e039c8bc809f134226744d282491252039406b91d9040a1fe40ae84c1098e268c23e8681135e29444c48ca881cf25cc07380d700d2019414f8361104225cc06b80e706c2268434489aa934326944ce8973136603a406b806b00ce0194013801713421474225843909fa4ce480149aba3124eea480c97301ce035c034806512020d8c772498b8d0e41624c4c2b1131125ce4b989b91fce252a4b9c9730e9626aa4b9c9b90e221d1c4df88810d3228ec4d749718c021acc7ec496f852a1c7c8d1496d83fa51a24b5c72b1ef51fc64b58b9f07be2aa2066c85f10d2476c3ee87f10199259e54b83dd174522b64568f072a2a43ba4a9d08905063b7a4a4c2911bf524de18f86e492571d5489f4911887254fa456c8ad15f63bda485c50d0a2a3d22442c45521e5204e40986d08173037405c41a58062008c8bc888520f5067e7218e3f034a067c7a148e38222103a171c7dd05c5231687390f108de43da147c28f23cd230606f889708011be634886f891671d342c093bd0e46221a195c32b06622ffa44fc72b0e5a363a447d1070aa1221e6d4948091071ceca1148798e4a217629c8537006910a62148aea86373cdc18d8f3b09464042428cb8b165a0cbc5aa45ed8bda15842f5484f909e0f541ee8aca909f306c1ec8aa2909b31b41c48cba90770f4c1e78ab090730ec41d58c28906f346c1d18c84906b1d443aa8cd49063164407d4829875631ca0e9c1d32a51209e15f925e904309241c944bd897a071240bc09512550f1e0ef83c7026903d62399412814703d40514815a0d63d9416a90729027127432e4811a2ba3f7c8d1480fa30a3e846bd404980920d42404d0e9216e196c870480380ca012cac447fd879e2a1211acb45046608d45d3457f8a6215fa3f4cbf517fe3004a958bf88fcb181c24b867c8fbf397c00147db87562e9a3ebc5b90b3d138e08d852089bf138c26f47d58e4614b4297942d20751f4621f83c126651ef626187bd097d1f3e2fb93648f970cdc32447c98e5653da3e3c4ff0dad1f0e39481d123011efe2d285dc8f771acc3d147ada8ea00d430488328f5714044f047a981220bf23d3cf511602050c62e47a58d224c3a3cbc3b10f2d1e7607094750f391e8620a847e8f3f090c12580348f3b1d348cf479baaee08142f64799ab4a05140a18c5a8e1f161c38793208f2f0e8c60a4793874631b23c8c0b1088a434a3c7d57510a61cb421b84fb073a17840d293548f1b442496b478b826a45b40cd4789891e130a3c3c78715620ec454f478787560e8c56c47858a221bd23bec5310b92502c3a282410afd1dee1d88d0885270a4c4f382fc8eeb4cdc2cd476fa6ce15a62b482411c5d1da64c686ea8e1f53242db90c08e171a8c57a46ed875631a2375cd0d074631d2372c71d0e2e1c8c9e246e3944a0f3c1ee8ac28dc3174495f46df87ba0f4c60546dd94922a9c52483d318191b561e7877e8d8b569c66d456182321582361c73112911ac62458de28d5b03e4ab1469f8cfe54d234ec2cf1fdd1a56342957a8cf70d3ca9c46458e921912338c4eb2a3d19ae3af9456856b1a1ca5741bb8376) (ReplayFast.packedGroup 6 0x42f41e98cd720b22b2421f868319c64da442f886710c221cc4228889127a24a466d8ce1265e03f2504c3ed132927ee399836b066d27b621f855b0dfa1bfc498860e92d70fb44b549eb89fe438a4f2c22d13af04ec1c949c9826e4dcc82b8bd51aa61a348a249c5a21a3e7c0de934704363d6c00b910d1f3e391c9a387130e221a14351869f05721bc48ef8770937f22bc2d2889d26e6461467049b98c0253aa4d9c3d1079e2e524d7c3cf222d0b8e1719316922f245c69b49ab874a30c24d2c68901660c0a4d0c7812b221b4a4cac97b19bd260e158886e92f70ec46a7496b99320ec4645495f826e4602171c2e310d1257600b90551e02409a4a8c70d25cd24ce1e681371ffd24ae09d91329253005c9b883bb0d1a0c9c517937e923b0eac61a4917874a0ebc489cc311f2e2d6a487c3cf20b230c2485c3d1079a2ef2484c6010d6619f2482c3cd12d52406221803f888a00fa160c7311475047600b94cf032e123c33f869522ba14544859267058219e2052c017299e06648d1848f0cfe0f2408e8679219a145405284c280c7005c031844526b923f63ab83c9299d23c627892348eaf1a04247803d0cf2180494443b7a346236438f88e6826f0edc3a88d6511e21d441db8d51026e1d441db8d650eae4dbc58648f1987a0edc09b8751074a0f8467448e7891e00f4ab3859e91c334dca1e8d4e91af005c42e952f006923562dd871f0e32166c336827a807f005c22594cf033200fa0a6c47d029921562d187248c8f236c215c42b0b47005c7194507802e16ec98885ed04f512f6ad48d368967005ca22446d828222221dbc3f7026d0e1e00b8245285a181c43c4379892a01c2156c0a7104d0846340911d234504de3aa813719160fb474441378eaa0ec464c4117802e24cc86382bb10b903a6359937081cf110c2a640e5802e0564a3e40d7822e0c541b1409f84e25122035c74f25823f72033c12702ed01968d38176804f0de473f402588e24252011cea5030e3faa00bc09f004e035c011873100ce08043ae801702ba1fe425e8392802f005c04f802700ce080401180e500ca242200bc02700ce027c01187310eba0094073835501d2035c00b851d070e12cca6e806b0bc6151c2cd406b80461cc41564067804a03a404f80e706aa138c0118137081a01960338065019e3a642a5806a826f009404f8027004603942068e9902ba2422011c025013e019c03280230b2610340674023804e027c100806700ca008c00b8e99019e059ca86858e81cb009c04f806700ca04dc07283b702ba08442c78201019d0ede09b8027013e019c03287951d3208042c840e5826e287c012809f01ce0d5453089e5004e0ca407480d700ce0194011801712ba08044f583ed01ca1d740678a6702ce152c39f806b09ea14742d186810d222962035c9a100d6019476288d508de11d46fa4137804a027c073835514c20ca41f68a291202299c2d289bf026d08464f28025013e039c1aa80e900d601942718506804f009c00b802302c203920d0c3ab00dd03960128211013d009e83d89a5204608b40138025013e039c1aa8a611486299ca958a4e804f0394011809f01ce0f840cd8fe70e6a009483d8299045a1034811801701ae009404f80e7068e02d403380650e9e226c4308027076e3a5c7f581a11e810ede032831382fe05f475b40a38626028a13dc5bb0ee1039e012809f01ce41ec2068a2c825f1bec382921a81cf039c2364025804a027c09783b70f8209ec2c943b7804a04bc1db80e501ae17a410343b7881e027a097c12f01ce0edc236c8d7122d0ede1db812f004a027c07480d70f82257429094552b464434a8e43b7825e019c0328023002e05843ca412f804a027c0338065025e103c2f483b712a21e521dbc025025e027c20785e90e660ab63ae93c313e904be012812f04f74e948c4412f92be04bc04f802509ea03a406b827b1486284429089e5213e4d840f493be84f736344af809f09ea03a406b8521213e192c0f485e110aa2274429883f230a1d3c4eb8a3914121bfc34d412f804a04bc9d29058825f039c012812f0e664f3c3ae412f813e1ccc0358065120a103c3ae85e927862292034c68120b1009e470919b11cd0096073809f00d2019413d8025025e0ab448b87c1053e23c411680271252489c1c78a43132a0edc39187550aa210bc89f40278e6201a40338026855b0194398806900ce0ab48bc829f004f009c2bb8550804f009c00b844b27461d72156d17911ad04be012809f01ce008c00b812f122e1f040b083ed20f6408c48e890f1f5e27b4489412f84f6009404f806900ca008c00b87c1054e058482c812f0b0e11b2097c12f013e00943e08017004609ec0b0840f01ca191c2f282ac91ab01ac033806527aa400c4d7900a8c8f408c46a446d8c8e4ac49d8864c825f09ec012809f025e27cc04f80e500460ab61f0819b27dd04be012809f00d601a40328023002e16943e082a702c2103c82c85e5116e04bc09093b120461932097c9ab013d009613d80e700d20194156812f08da14a48bc88d7053e009c00b80250aa23e240b7844a91af0eac47e446d855a019c03285910f2904be156827b13ca257c0338065025e140427d8a61029627ea156c0e700d201941568917053e08b409d846d12ba408c2c888d488db027c03483e1132a0fb45338a2900d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120e00b848285a7005c1694a1f802e4dfa508c01727d1282600b9434862f005c18b42c9802e0b224f5c01724cd272600b91ba8397005c0e549c5802e549a006c017001900de00b803692d7005ca48495f802e3d2a4acc01729fd24ce00b91e48d5f005c357492b802e5252319c0170c65245e00b94b487c7005c1f1490f802e41a2485c01728f5144e00b85128fff005c96347d3802e51d23dfc01728591dbe00b93628c6f005c31b433f802e0cfa388c0171be51c3600b909c8d9f005c3e946c5802e43322d7c01722d503c600b80f0806b005c01a4539802e441a26cc6870c3d133e1ea83d91541102e367840a80e30fdc03844b59ac234a447089eb1a910ef62dd91a286f3005ca294331a48a294213ccce707aa30ea0dfc3d528b906a60ef819b0a721e2a074c5bb258651842cf407180e203a40d48d370d0a416461883a507da3362038c3ed01d206fc25a80e9035206fc038870d12d60cc434284cf026e1c4413c8d410a4e44ccad5875c84f31a1409b8279115e1dfc44e8853230a0de42d78cdb15c21efc495437993a234e46a28bd31a861cec747861f0c962d7a13cd3850d8901c600b86850d464a74247827906f20ef426c82b9067e45c40384711835225ac19881371a9e511c69d470d8b764dcc8ce861b0b1d06fe4b581a901d20cc434284cf138a41640df83bd0e1a1b145eb8d5d18760da4973470d8a621724a92937314164a3a362c6c50b5f04dca2343bd8d0a1a8c2478279063e08a20dfc5bb12be297a0d4c0e912d606a469781bf15be0f4c25a8710837f16bc0df8d330e1a0ef4388cd37026e245a386c3d1121e1a1c5e745af8b5e33621decaf5077a54922d7c3b11a6d12d62e493730c350c76293857883530fb40d441bf802e1a8c33f929d14761c4438985af0ee219d4a78859706b207f40df896d038212d437841a981d225ac267831d0e1a1dbc3ff893d121617249b981a8925746144e441a9826e133c457889d1256133c47081a91ab924ae8c289ed1a45242e09b893d0efe214c457884110b62274499892b0bf2461448593730b4a25649998d210bba2b7249ec3cd07a62b221bcc01701de03740768378925734a449e8d409217348c49e8d3c8efb1a8c82b476f826e353c66f83cd0ede34ec2e493730b62352a3b7c527074a30d41e68137115e0dac938470d863a03a42dd93730a0e186e3a2876f0ef9141e3a3858f0a0d0c764b587ff14122654508861b063a14c450f431d9216133c18e892a8c371c342988af52a4a4cdc30d470d8ffe28444b5890b099e265409b88af108224cc514836b25ce1c349384a29979a24f45e84a1181d21ffc50489950d0e262c3ae87151422287e2e4952511ba4a3a508c4470b120c747304a0981d216ec98889ab802e1d1c1ff904e92bf005c98885bb0a621d1414e904e92b3335c49e8cda9267349449e8d3e8fff111c074896b099e1c2c25e85890ffe244c18e8e61147524aea418137115e24841ce885b0a4e14f411b8c32863b238421f831d074a335a489c73314751ffe6a78cdf1a761cec49944bd8d460b463a3827a81d325ac2678a0901d20b441f68d611a6e04dc67383cd0ffe35243bf88af0eb2214c42087dd097a16942e48d4122ee176c2ee918322ae07a427a8ae7027610bc0e2915d249202646ae8bd705623f4a25ec3cd1a6e352425e8bd71256244c6a0492b8a62115c2cd8d5d08fa0ac45014913879a04dc45491db115e21043bf8805230604eca01891303e22b9a489d40303d245e40df8f09187512f669b83cd026e22a48ed88af108212f46a0940b03120efc386853f0a8210bc48944bd826e34dc45788412306455c09d842f097a49249d981e912b1244e09d83fd111a12f625e91791875223600b80b324924ecc43d91b903851ffe00b8ce7079a27a409b877f100a1d1c13d832707fe144ca7781e91ca2500c9c28bd685a30fb450883ed05a10ef6346891285a30b4450480e912d6133c09b83bd0b921ffc4468917a88e34aa446c5c9026e2c348c0822d0dfe1cec899813b1bca0e4c61947ff879a242c1e98cd919ba336c3448ac90a4e1cec0598ddf0e9d0ef607484cf12d6282419883bd19b21d1c3b8868d026e223448b8bce877b0cc44af86ff0e021cec09b88a9161a44cc8ed822d027637941df83930312502c61942d187da03a44b5833105a233641de85bb0e6a1ce439d827b1a6234ac34686b30a621ffc69943bd8e9e22843c0874704f61a348fe8bcf270a26aa168c96b01d20cc450484cf026e16ec4548893161a46048ed87810dfe1cd4380913304f61a3436983bf077a0c24142818905a248fc2cf891388fa393a198c90b270a42f2074c3ed12d6133c09b80e91a6a347c66c83cd066234b427f88ab081224ea198cd351a6e0f3409b88930f021d1c13d868d0da622341988bcf074a244a074ca0901d2287c4958d2713da3582495c96b079a133c09b88af108224ac69488e11a924d3449e847d2a4a3502495c137099e22bc42d83a5230224ac37e831d0c1d287e66b89ed19cd03a60748d6114230ec467240e9941225ac2678a11143e24ac2dd81371452335c21f81a91ef6338c0748ce0945304dc457885b074a30bc99986fd2301287e2dd896b099e04dc4708ce7120a22bc6ab885b01d24da46ae492b826e0dac5869181045a1bfc495839094234c442dd83cd1216) (ReplayFast.packedGroup 6 0x32aa66dc1df281532ce1d88c6a99530dbc58f82131215328629487330d8627dc1c88603163d14be391852f0a5a12ca640c7550ea632047088ac101363282614c3d107b6304a593ccb314de0f7c5934c1d9c0a2e641eb8c1c95231db434e4a1f943e2afc1ef8bb2943f0f441e98a908be306d42f846bf8b760eec9b886bf143d306e3e08347153b1a2c82c4a8399b62a0c1e88a9c983307bc2f04c1183e239f256ad07724b1264e7df83dd07aa2b5211fc0ad047d25164c98944832f065c0f3859e978b065c2d04bb58d0e30a433d4b2998220f5c1e68bb495a732a460c4aa188ba1bca538cc1b15422b4a535cb2914e20f5c5354a93978a2a4c1eb8ad4978b0f641ef8bc499df33bc1ee83db14d533be53683df1649077e1e381df02d60e3a675d4b3248d3396671824d048a3382671c38d072605644854c8b9916303c1e88b9e99c3242c072838e8d3b435434e94cb1725337e1ec83d7153533761c6838f04c6480266dc3df07a62e42664c7550ea6332266ccc2905fd1dd638c877499af16945274b3f8b4a2cfa666cbd3096d3306990818d16a52016398880498af16940244bc392162abe58f838e95430f7c5e14a898eaa1d4c666488f911e2a241ed8aa092cf259c62b83df155d14fe382853e96530f7c1ec8b28997b0f7c1ed8a9c99670f4c1e88a6a99530f341eb8bb299370c14649d193055109b606d826d2899322e1e783db1765320e35584630c8509d610c827499031d543a98bb698ff16ec13d885d1d3e166a3bac71f0b761dd413d4c798256058a638c0ab0985014e0298057038931ae3aa87531929318e29a8c2c98c317042f74c5f8a72153262bc37d07b6259a118c189046131261a387c081b303ac06c835e986f0eac5a04c3587560ecc59a4be3a9da2f8a619c3ab07623072616c74d29c930a61fd83008ac30ecc5384221aa0e1584110450d8a2a14340784c27a2ce04aa612c3ab1849306e1eb83d9152130665e183d1192130465e283d11925302e1b5923d22ce51ba5fec34b114d2ea61d88d1496eb0e946304b0187662c021dcc3b916ea0f4c1ef8ba897db00cc00f825497bf0eac63e4ab78eaa2ada59ec3ab167913a69f784e917a5134e29884d2845308a433c4bd197a20f6c1e78b2697ab490caae93ee97a714ac9f645cb8a721c920bac5310b9605d25e8cb3107a22c925e7c0d926612cee1d98b3a979b1cc4295872489971cc429c896a863f0c7c2654bbd87fa03c215dc2bb05fd2eee1f983f501e12eae3ad86f48c6f007c31b4ba187ea2e361cf8b8586d605dc093838e963f057c58f4b818e3e15bc2a74b7d8e3e180c5af844b0a991ed63da80f096eb0f641dc4b6f8d0a3a4a5b5c0e522f12d4e31e8b5296bf55fc2a74b59a476103a5a9c44b25612d2638f857329ad2d1691d909e8c831904321860325192cfe23e835095bf14ac56f4b338ea22772517c755145d2cbe91e833502e622ca2f6c5c10bd92cae2db9032963f055c01a4b0187622d4a57ec58f0d6d2bee2dc859b15fe27cc248849519dd1af635f86bd01e12bae1f5817695c30eac62f4adf8e62274c3e64add82aa005a564c22d03792b0e2b98724956f1d4c6604ab58c6252a2556c5a71f21133e2678ac907ba30620dfc1bf1ae10a8e28881bd00220a8c9d94aab8a662822553c203153f0d4c2074a9786da0e341269153244e2a1e0948162950b14e40734a678d2209423c2c6850f09297e2c392b08aff16dc2bf4a2f87a25402516c4970ce928a61588e3693c30ac49f549bf868e54ec82349a18d22268235bc20112b628a4ad644e78d6a1adc07842ed8d6a0bb427387a2844f089c165493d94be26cc6024101813604023bec72b261512f61f6807088170b0c3988a248353164425b407187ee299c0ce893d097a26fc6a78d49026e339c0f6872b081601c439891770b4a4dcc9f7877d0e8e06a24dfc72914ce067449e84bd081604dc1d88cdd03de26fc8bb44bd87ee299c0ce807108161cc43a384bd0a564b0c2dd93730351265611b838892f70d4c1a080f088170fb420548058a5228222f6c5ed0ee11f26abe85a888170fdc20545d18e862844392440b8ba228b449e8a671ca2102c66f8ce716122c32205c137145e25ec39583b1193235240f683ad13c22d9c3e48f97100a22245eb840b23f91746516807107ca26543958a671ca22a146738cdb12c2174444d4a85945e1cac1d88c9903da0eb45b38f9717ae0cbc1064a67945a2b9c1d88ac892e715444b9852f0a5a093c12380348c37172430d45d1826e1742532c33b069203c249ecab7127a322a2e8cac920a6322a0bcc17f02f23a5224ec0dd01da081218dc5d101e1009e18d817f004e3a0c24e84a31d0128b61f68a2c94c33c2c0bf901a94bf0f3c1ed8baa821f1ae408743798a260de21f7c3ef276529662128e2a949f03ec1a84a49854a41241504a43854a3b4c1504a2d945a3942111c71f044528f6150850305491f2e38f87230f9528e673582a8821f287c38680f1021e0712517c3b11ac128b65858070816b02d4260457987ba15e2447c3dd07be2e5200bc017111d205e00b88169167005c4594879802e21e242ec01710b917b600b85ec910f005c44347ad802e1eb22dac0170b691f5600b87d48f3f005c3cf479d802e1e722b7c0170add135600b84d48ac3005c2b04a29802e48c21abc01706ad)) (q (ReplayFast.packedGroup 6 0xe341c9871d0e42012c63c4dc9a0ba05f480d4dbda1ce3c2c45284752af243da6d8c41b27f93686018801f02c5364e23a911f21ed363606d80eb040d35463ae85130d1511c66a9880908e235426bdcd671af60e4c865858f1ada012c5304d7b9ae235ce91d93009ae335b42c78d6714c135b61b58d329ad7137c36090fc9acf41ec5c6c657052219345b0c36b07d62d825b2c36b16c31d2c5c649539fea450419b465b9aa60a0c4a990a70cb64282061c0c30bd2103a4e8cb611d9927364e389d1139a3bf44f74b619d8e11bc76449ff897a2d945b48b5d13fe2d82012c02508ea11cc8484025804a42626b1cedd1e1a196c77d4d3da41e34f26afc17f1ab6400a4c4c9892005356e23a84712015355602c805b0725354e77f8edf0cb63c3a69ac5011a69030e08d80c293b31a2c4ec84c09aa343cc875865b217d352e8e9912f02be0e4a22fc69108bd351e28c92f90a5e15342a7844302ae2b0656084b29a8b478c8f3839291731c8430188b88b2b13f42ca4d43887a0f049b54d3f9b7a07bc5914d3d9aaa358a69dc2b117cd34e627d8d8089c7138c7c5840e9a6b4bf436b4d33871a0e3c02b820e9a6318e41cf4d2f9a7e34cc6af8efd1a8934b68a38f8a8e5b1cb44498865087a183c38489209a571404a914d278a024442692cd5b1abd2fce2fb87d0935717044d545f18a2253ba22dd32114be03f4a6485b708b62fcc2f840e987fe1d1c1fb85bb04f653cc275849901d200c40cd4d2390c221d49b492d9289d347e2958bc1083a1682688d2ad142225aa67ec1bd134a0c549e24cfb8e721cec67d4cdf8916064c01a4cbd897a30f2320c74704de4dcc354864b0c8132ce8cd8d1081f3226c44e886101f132a61b18300860702540488302994308b4a0d4a4b9496308219fce7b067e564c0784c278d223f7260dc7530af50aee019834b0f3e1a1c15d4bc18a56525c9f740d7837a035c4d24bbfa766245c00843ef87de06f25dbcd931ace1f3c6994bad984e058a5c9c3ab17252e861e683d71759174e5df83d119190c6e2808d6a847b174c18d41d587b20f5c54640cb83aa0d5a036c06d1bd901ce347807301950106020823c95831c8c6544a91952221da35fd3110d7d2a563428da08ef31cbc3bc45ed8e8a17b208bd32d022d082e1ed820a8c0b0f4465e409f8c0a027a49bc511284d1b863a286e091f31d4c037489f8e52227a1e2c3c5126d1bde29694308907151c24142eb8ea64c1a07cc72b05d5034e07c80d283a31bdc0e842c98e660b22279c36b24790f8e44b83e2847b0a1411e44d58a6213521bdc73109e5031e1bd80c690431d4c984406391b6018a3eac68311f11b961ed93ca886310c42fd860e8c87057449387d529be306a274c4e907be0f4456044e9976e0f4c54a42499042057ca7a83470dca13a412489e70c851bfe37f8962852732cc7cb829317421db45e38b0b17812e867cb8ba1052632841dc4cb39f2e2e841498cb307722f1c7588bc1975e41ec1168ad3262e508c43386ff108a49cc2a04baf975e2f041e88c8e975f0f5c1e68bae99672e84650c897192b239483d4bcb99ee460c67e4ba185263e5c5d083b90e960dac1379179073e054ca534bc797962f1c1e88c9497970f5c1e68bb6959b2f041ef8acc97430db43a5826f17412b2e5e58acb07be2efa5e5c3d707b22a2a56dccdf15b60f7c5e54bd597aa32541e98ad68f971c6c3e54bd587b20f3456043618d1202acaca42939f2e0d82124c347104209247d2815f09d20a4c8d680b68dcb092490e89e709d353e4124829f232644bc99f80db0dc903b65e9849901da05ac2744aaf86760a82544c723078e4b0a507d13b1159281e8c983048e8703b45ea45cb8e86172a321c24919264cfa1b0c3610c96190c8bc8355213e470c724464386c20dac3a5826f073e078c3218701140e192c20091f504d9190e3a5826f0c961aa49b9864327f619023eac7d5286233924dac7330a524c8431e8157141122e63028aae86c30d8445c83e1151241ec11683ed0e52224c432918109f21bf43088dcc91730dac3a5826f073e078c5c288b906c226d41b583f715121ccc86887292302225437f8845194245e4672813b0a82283a650c36b0e9609bc1cf8173247926d61b5874b04de0e7c0f18361170a1d2c1b5826f073e561c3018173117232841d889b48b9728442e54a2782ae2012460c60325ed1c0607088c086c30d8427c870091730dac3a5826f073e1ccc0b990d11172225c25948b986d61d2c137839f03c647d4a448401117203844724701944e41ec1f0822d0e012fde97d853114111c06668872923022c343808bf7198e4b9c6e44a2786d61d2c137839f03c6289c44b8a07940e450a513c36b0e9609bc1cf81e323ea522420080e11172281e5c288e586d61d2c137839f0e6605cc86887be91730e4c45c829e8f5744bc067436186c209bc1b5874307fe2e321b0c36107ca1ccc1b590d104de1d0c1cf817307ee12f43948d1f230222bc37f88410f550d861f683f7196609bc1b5873321a21d0c1cf81730e52460445786ff10820d843d5d23d06d645e4672838d027608b42a08b0d140d0d8625e826f06d61ccc8688743073e05cc1fe83ed0e522c2c650801901aa0d84897829f045a2c3451389a90f562392650c7bf194134864938ce508861fe268fc7550df61d4c55b874f1396) (q (ReplayFast.packedGroup 6 0x2fb45b0846882a355e4270874b13f5031605180270ff241641108733147641ec45284bd22f203140e7909f06aa0f8c1a182a703ee07f40da86f302a21b2c278859e839f45e409d84bd2a9a3c2c85282830e41031634286b70dd24c7420781fd036a0fa44e494be814745e4051913b004e41ec4c58159039e192c234924d0189028e82c86e7081e1b64399927f131641ec51d80270ff21adc09084bd03fa07dc3b694b722f2075c5c283e90276054c8e081cf1a5e27343df8277052203c405184911ac50e2e296805b0296112a189c4e92846287a0e9c6a11371030e87388a51b263c2a013c71d004e352c6a2835311c5009e38e8027058241ec061871d03a609141898d55012e10745e143138d8e1c720e9d07b1ace030c013871d0e6608b4126838b054e11448bc836b03a6055c04b847283a70a9c12e83ed090e00b404880d501c611a4189851d115a074a243d17902ae0dac39984738a5e168c1cd872488a3030c6b38e490717009c1c5871d018609141268097092e2f0a1c5c0c3051a091412680270e3a45e41f68b6102ae0f849668aeb06d60e7c2bb87191c1e09242168bc286271a0426242d588e63e0a133c6670c91092689d8b688187030c83d4221844240e20e7d22d16c2194a061c71d004e0b04061417f8d064622061c027018643d40eb942f04aa4fc413340c38e3a009c32b917902ae0dac0eb873302fe2fb4aa6825516c218241f08469156a1cd46b6806905aa030c4568137039e3b94593918116cd073ea53840d004505fe87a8027804e41ea069c6d92b5d032624880f080bf17949f74043a006356c124402780861b3438e80c9004e100c399917903ae0dac0ab8989039e15242a5814b24ee50bc225844f0112271413b909f06aa2a9c210841b07c2121c0fd950507d21c9407891890736132428782a70db205fc02f80a301a505fe02f831302fe034e7558edd1d0a3b8c0698ea282ff05fc5b841cf8e3a27d402180c90e3a0e2c84f85e507c2077c9f740d3839e034a1c5c71d0192010c0139179131224dc5f683e101d9010e38e804322f215240ab838b048a27141f08d6e87c709bc5b0438b8e3a009c064804310122e348bc83ed285e55345b094510d82416425c85f327fa5414692901f02fe3c3a021c71d008627d216ac54d0e361c7ca55838b02ae057c116873307da2ad412e82190a72254c9768b8d04aa392445281d393aa278c4f790c313b5022616382cb01b603bc1f14043971a1c7406494ab004e26242f494ab02ae27fc021913b09822a72021c27707da175c456808916c21b0469290f921e643a47c98f0f09461334021892e811309dc201828d101609bc20783e10d8234942f2845101ee43e47c990c921b643fc02f901f01120c2416a81d293ff0fb42eb8bed2a9a2d8482c84690d821a2c456849b1a4a43e487990e91f26429c78784cd00860a0c49745e9971a1c7406494ab02ae17a41f58177004526268e391e88193032483d43c59d660f144c449d993b247a21e2c17d04934f4c74e40c981920f1438e8245049a427c0ec820701aa2f0c124841d0d8f45e4328c3e117a503261e2871d0296009c5f680c904910f1638e83c50b2219446a3864d13ea3c2c6b89451278d19462c8871d078a009c4fa94510caa098c6b893fd26f205dc53043c5878a194472483c505222d82328c28d16c10f16013824900b648b45b042498b2227d438e4027804e41ea0ddc40f03760f1417e40278e3a0b0c38e8b7d0d8e08b412487330ca21d749c2926105e20bdc207919103b2009c5c28a60804f103c38e85e9101219447728b63141e009a404c54b22f1009e207871d295627d4a8286511dca17a401389ff115a4b444044b7d8d8e091c5be834f0d0e40e40ec8d8d228e081c388811906021bc492a947696fb1b1c12782470e3a0924328859113ea51446b893fd0a321a245be4d71897a1b0469ed0fd1a4b34f46924b7d8886380c5e146c78e3a1b1c1278247012e2f0c0188b7c8d8f1c74161824f048e1c7436390590d12113caac8b7d8a720b225b1c9ff16c51dae2218e03163d1b1e3b5824f048e1c74124873320b21a2420781d91ae252ac0ab838b1af615345be86570e3614b429c89532282038431f83ed0d8d35ee38e840f0bca0d42404cd53101211d40bf90169ae3093c123820701aa14e468c4d6d8b2227d23b5c71d05ee462238ec7330ed635b438e45598ab2368a6b6cd730ed71dac4898d7096e340044588ffc81472dc40bf900d203a028c79f4b7182fe3fda579c683208d19f689d8af30cf92da6968867c96bb440c6c08d9b28c636ea002c0050ced2d6e7768f051de90c8619082c48cf319dc33c80970b452d168e183928ed71dac83d405980b211323b5cd7b0ed62d148f3476b8ed635ec3998b6906aa0934153917909e639241cd916718f11dae2c78d7b16ba2d6c3998d6d24fe2da4325824d152e077c3b586850f2a111c0ec8163005200c40968469024212f41f48b71154e17ac2dc80f096e3451c2ea859c8ed735ec54b81df1ada1ccc676879503b2058c8b38c790ed651dca4f820709d61f5a5b4c58f16ba35b466e838b0f292d764c58d7a96b72d6c6b68e8696b735ec84f838b20723372110d3230441274602b926c8e432d745ad8b691dc22d9a189cecf213611cc85140238626008a012c02513a1009e0138b708e3b) (ReplayFast.packedGroup 6 0x17a61ef83d715b1167e0f781ed1a0d160e0978d908ae704bc3e1456788862b022b2c0fb17a5157e4d88bd28a4317dc274451b8c9a2922282c163025a04a4a6744e98e564732233c46723e2282c077822889c719fc317867489c300c4239424988d652c412444b9a62e466c6e8447188e22ffa25ac7330b922bd442e8df7092e19b4485918c894736e42d38daa8943375c9ab8dca89031ac47338034858b0b140024473892e35ba238cd811b362c846e585051b5911466d78d831b9e36742828b22884f1f9494488d6878b1cf42c1437d9c1e221a188c6070cf245043644283891a4a920dac53918f10436722859c820f125417a4101964634fc6c183df0201032626980c90c65034e3aa8cc680a70bf41828683278900e6852827f21b1009e01c80272252014c2074039804e0e4c8e1840f004e4ae41c94027804e00e406983e907d61f044ad836b20f61ccc3ae847305ee04346728aa71b5203c430385bf1aa227ca069c03922f2041c4c58153027641ec11680270e9a2c2c1b581d70e66488c069802b005a035407182550bd2164c9c98a151226146c090845081a7009c3a6810703ae0dac01c8b0b0e66488c83d859301a606d491690a51e16439c1418a15062106d61f4802706d6075c8bc907b0e66427c1aa9513073212d2069c0270e9a041c8bc836b03ae41ec39981b504aa48b44e8821f073e15cc0699058836b00e41b580270e9a1ccc083917919ca427c299938d0369041e013874d00722c2c1b581d70e660df47cb9223078a025c06a80e310f6041c2134451938627544e3940913bd109e32b84a1084d0f160eb836b004e1d3401c8b0b0e6641ec1be9223048e45e40a983ed0822221c868845086fb009c01c8b0b06d6075c83d873306fa00ac12a8091012e1d3491180d501c61484260802d0b26109c09083c50e9a0a44937839e884f27a44e189d513da271a1bec1d706d6009c3a6803916161ccc91183ed22f2054c83d847113a248b49f883e90e3e0e7ca3c857306fa4294a6b8f0b21ce109c14183110d020012238c1d706d6009c3a6803916161ccc91183ed22f2054c83d8ce511ca36a4228cff50c0e109e360859306fa229469e410d8e66256c3e0847306321adc1af811b021a27cca6e855f0ace274483d441199c6091c1278ce0878b128c062437d8e66195c3268aab19c90a366138dc68113161c52f841f16a500e6013803907c20222107cd5f0789077e17b905883771a0c0dd408983be532201cc20f004e45e40eb80391f2e0224991822102960a343294089a0f600e4123820f0d123e5c013874d06d6075c8bc87330112380c169828d1a66020a146c74d089e1382112d08b08a1022683d80391f2e091c1078689004e1d341b581d722f21ccc294883302ae1daca74861d0a9a22e404192cf23f20d4201cc02722f241ec10784b9142a1594013820f0e6600e40348c0a80731594326907b048a09dc1f6802706d6075c8bc820f093620cc0ab861d259e182c2088443084e089404484f509c634b41f084c9081e077c194828d00721b04238859f1aa500e6668840306fa13a401c8481104a1fdc1da872909f224ec6ec461d8d02380c2d14565841e15940a585e906d633722f4d09f0c9609bca89456586d6075c83d80270e66159491682550cae46c45a485cc8b87145408584c086270c4c8c045af82da10aa112c4bf09821a2434089d8841f009c3a6836b03ae45e483d820f0a321ccc2d78ff50b8608942f4949d0b2631e469991348bd3009c107851920f645e40eb85af0b8608943a6844f86d61ccc63c8d331a6108961b5874d0e663fd42948157043a16d49c98095012e113c32b838b044a18ec8d8856d018a241c32d89de8b870dac013874d0e663fd40eb917920f63e5c1228565272652740ab85350c3a164c88a45af83ae45e401385af02c600a427045afa2f2055c1b580271066075c1f081df0c8d167e692818720bd159683d836b22f2009c13783e111ca46c404b8bd31a65121e456848727f914be06a80df1ec5083e013820f06aa0d3c83d917909730dac25c8cdc89c30dac3998593165d12e63a687330a522742215c74914221922107c40f03b2009c10380d5041e164c8bc81d706d60f8441980f702ae10aa107c40f03b2081c06a8d8d004e1ccc83d917903ae0dac3a683e101ee12d410781730732191cac344b58e9a0e7c10c88b305a64e447fa822529310b5616a8f8e894736c422644a18942164c06244738dd211cc4f943f18aca0fc2250c5291339121e2a594fa88eb03bc06e835e88e7170c2df85ae88cb49642728ad488a31804212ced9155600d21f1c4a11fa23f1a1c5c6010d85028e51d947080a748ec5a24027804e014c6b98392804f014c01381592386478c54f912e80a7028c029917906873c2c0c38a612a0a41720dac1b50b410be6785818720b9073e054852082a3146425a405380a6359a062d0e721ee11d478540b99ac234a427f8d4880a7014c051c0271616163a029c053004e028c0ae89a30716153a051c053142a111a029c0a3018a44ec013858f0b22249c0ae8a37084a080434a897329ba014c05c8464818b028c3998a3b004e163c2c88643124e057451b8551040253744b9871b0e3e14b402994a50296416491685ef05f2034c5ed8aa08147028c110907b018a05440e7835507c64b4437941cfaa9a)))) (q (q (ReplayFast.packedGroup 6 0xe4c585815713ad0c4e4dc802720f608b41899179027633443bd85d315a527ce9b692cf01f91dee8c086fd0e7213a43bd4313862641ec12289b906d61ccc49046d9a0b21b6492c43138e8e41ec126824513720dac39989f3062645e40a989ef089220b414784bd0b1e2292189c9f320f626e40138d0b190208b41dc83130dfa1cec39c84e91b3d27ce83d89b906d61ccc14889ef8e8e13448b38ab493d31c0413e49e58cfe19e446b8497178a1a942ea467793d619da4f1c02d089a53a213ec5a304fa00d24e3d09329b6167233cc679012a168c51680349373244c0094427840a033a1e4c3c9084d22ce0ab815f0e6600d420f88b291e70a442c1c28f004511ce0a9858283a3091442e84730f7d004e1b58027002607443a5826f05261804ac341d193c6489c0099143048a04ec11681d116160dac01389c711e606244dc86fd0df61ce439b8a9309d237124dcc9b90e9d271e00989e3244e225c8a18245163e093429c8157027608b401381d11616160c24b87350b421d3c0c489b9913621844e387b18e9e226c3d884f925e62c644dc8d0e93c741ec12280131616009c1dc81d106d61ccc4f18cd113b61cd48c049e3802614ac46d907b049a091458584e1178527661c9815f04fa27620e8c3f70e8e004c585836b0e66074483d824513b714ac5e689db259e4fb24edc8db179a490c8b381ca93b32c7c134851a93af1d1c30d8bcd17a6134413492ce93132c2c2958cdb1392123c9f681a8842f262430841d1a0f609343a3801316160dac66d821703a2055c0d4498990ca2284373874e93071b9c8c045dd8e8e168c392958704d214e20e8c8db1311004e1b580270e66004c13791b10526078c5c2860126d9004e1b58013071a09140e8889716d61fdc19141d1804e17741b5838d045a45e409d81d08b070dac01387330e020e1a0e8c58315a607422c1c5830dfa1bec39c8b2909d1160e3a792f3113621842c145dd8e8e0dac009838d045a45e40ac8153004e141c2ee4921a6da4b3ca9246e7876233ea304d31118fd17762ee889b230a1d3c3bd8b2919921bf427445dd90c224842c1cad323362ca2283c38d004e1ccc00f8cf5070d004e1b5801304de075669991b080cb0dac39984bb091e0e4412283210e3e1c6411591a28027009c032836b0026450c91384f3045a091409d812d025223cca6781d503a313e40e8401380ca009c00944b58bea0c82009c3b9002613e439c8ba880cb0dac01387330e8e12d413791b105261acc0f186010c922b0c03244b587ee0dac39989830a0e4db4981860920f645e41268a870969141e4c180270a0e177224fc4f1093d07462c181d10dcd271e538919b1525004e3a7889b0e5213e43bf89210eaa331c65880130ab6329210bc21711a9260e01383b90e52248444d91850e9e332437e88af0eb2216c3ee907b045a184465f8d091b822fc44c18dbe92431ca4430877f0e061d543a98ab70c2232ac11689d7025d17761dc87290bba46143a786fd0df61cec4578d9f1b0a216c30889e503a117761dc872911362284451877f0f0221643aa86fb138e004c2ee8c9119862ecc2d2892123f9271e394889b0efe1d544e389d9191a32444f68c8e938f1bec3aa89c719852766394889b0efe1d54451885906d62764097813b072208b49788c9f1972304455f49d9994e2aec6088c9c93ab1b444e6c4f51a4523561ff85bb05a20ff474f94f2845755843ab42178e8e0dac39983ff0b760b4498888d529e621e4a0782450455007e2dd931128ce3394019801f11ad004e3a7848f25e603e4116842f22ba4d74009801d00a2085c19045dd99722afc2ee8c90939316ec46a88e6938f328c2ad8cac938b1a048c449b983da06b24d1c1f503da2c3a07dc0fb1999167e2cf897303ea2c3a363c99b1a2517a62f486c7179126766ae86991aad12762f78351093a284a2baca0b06a252742ba924c9313168c5e646c78bd21b1a4b9c59f15b116e61a885b90bc60d5c379496f8a9a2d7c93542c781d60b1c57c4953a712123c24f492f9a2e189c5e443ef87de10bc7e249278b4a2486346896e921732bc1e68cf8853b0a7407844519646300468e81ed08a1241e06288ad1e6a163a472cd1707b22c72471c54f135a1c6ca1b47f996ba18bc871476b8ff21daa16ac2d51d091b2e36586f088cf282c233803309c523161ce871c8623182418848b382be317a2b5c6fb0ad51d0e66282b117e90c462d18311012a19e20c0d5430e860602416cff522824d7a3e1c7c320bd202e2db88d69013225c3fb8ce48ff30f441eb8c968fef065429b84970b411f0e0be901e8ed72ee41e68bc88e93365c6ca86991b391c864e591848c4317dc31090410c211c766cb8d3b195d1b2638d8719085914f6449839d1242219429e466f8c0e09f613e82828ccb036c06e86c886231b042d1866f0cca038418844e38c0e138a2e9cbaf178e50245d085d28243048414d88c48dd31d4490846e7961a36422c1c58323011b1e1ec8a988c77366c3488d9c8c5f18bc31d8d8e8cdb08b433646c39b96373c52b8dc28cdb1cac4579357227e216c4168bb68ccf1cac457885b227e466c9fc46478c5e190e8cd92c91ba10c8634092a5064219d231dc437087a35d2317c439087a35a205cd1030171187637b84e11ade12440c041d594e22b2c4f681d51599160e3a892f30b05) (q (ReplayFast.packedGroup 6 0x371c197800e80d301a400f4113803e3484010c08d004102fe11684e8804341ec1168021002602fc26f86c1004e3e5c1dc864d1cea20d445788a910b6442425c86c2817f007c01091790976007c3408f97004e055c0af8701062227a412289d880430084046c7331cb2007a010cf9700410196665919b1989008600f8021011a115c3bd40218e8e0dac013801f00261ccc83d8245049a023403286b111aa182c2c6802110f1023683d82450e8e0dac00f87331312276a012c64d0b22417200fc01f06da53e48a18025048a0c8c0128809003f007c05f8f97004a41eca5b8245045a45e409d8b0b06d6004c01387330ed633443178447011a27cc2c988c5216902fe7cb802520f608b405f8013161645e400f836b0e8e096c39984490c52009c3b5862f0b2642d43238742817f007c01287330eba0dac3a39179161641ec224868b02b2054c12280bf24b2170436c89ab0db617bc25e802d2476182c48340bf8e8e27bc416828f05221ec445684bc811b111c317858f216a1c743a183c10c85007e01280270e66023400f80bf06d645e483d815902a609141be8cf50b4502fe0468745004a02fc0ac815306d6141a05fc025011a0e3c1c9836f06e2093467885c911ad007e0468025003e45e483d874d02b211ca046c0250026009c04680bf02263e5c8bc907b02b2054c12287010b463394090849709c5048622385190b160924090815082271ccc51d80bf011a157a05fc08d004a009c399801f06d645e483d815902a6091438083c919c9007e00f8024811b2c2c012404389fa0c6a012c1d106da450c91394f9049a010c8a98a8703a200943a6873306da450c1268897048a221c02194f922a64b3c4f99227004e22cc1a88113041223cc1cf404383a20db48a1824d0e66225c1228025110e1d341c38199079619cc919402583a2450c1b694f903da454c1269227150e074414983f5244e009c0338025041220c42c880cf06a22f3c6a5402583da07448a1836d29f2454c0cc82930ae20fcc1fa9227112e1efc685822d0026009c399857528b61ffc2f4802513ea17cc21791c323e616e489f8d75162e353c04d82d4804b0fcc3ff857500ce066411682770a9611743648735073612442cb949f0f6a0d5c07891c301e647cc10780bf011a423c192899d004a010c6af919916b6468426e938e864b4c143958e731c5a156473240bf864a112c4ce80bf1abe11bc76b444b9caa4c12192d08321523b5485c90b3263e42ba0f6c913064a0a4c0e89143049a08b41b694f9244e004c01381ec8793125c1c388d7088e493436441ed82762a1c22883cb0ea20aac0f643258e6628ec0e89143049a225c122885d1786125c2d0922702ae0f22149c3f703a107b644f85e905261fa40f6832f2225083e3338dce83a3083c0e8877b08963e5c10791790276004c0e88531106a009c1dc87f9088e18bc33f861b08ce53242ec816a83a31d341b5873322f2055c0af81d108e10b2e22a8620841f112c0098835004e3e5c1dc820f0b1e111c31791790276368423490dd073a361c6ca84551a6d083e013844b1f2e0ee41b580130e6615d48bc80bd02ae057c5e985651062074423880ed0e6a00cc165878f0e56152c29589c701b603ac192912f02d6019c2ce85a50bc623848b9820f1176233c6ae48e1841e35923c7cd75162e2fd46d18dc30e86353c04d84551ee1074646d81d120f506060c095591add186e3c7861a8ff3004c58487f88c5f18bc47047f9913e1dfc44988bb10ca1b0c3fc919b20c90b16134826b05891e3e104859313464132323c89f097a44f4323461b95b233cc6838cf90f1e339a225c61b08951fe644a8893108a219430987090bee150c6ca47438e86371a2afc013088e12f42c485190ff1112e8bc873308960dac3a38471004e03a4104858d13de2eb40258399019d11c62af80ec88970dac2258913002611c22eec775262221e2238c64d08e1112e39988db0896055c0af85dc889714ac27083912486093422547b18b1e12f42239579114911c62c784bd088e18bc87341ed964207b423846298eaa1d4c66745cf9a3634344978d128b732fec9f98bf486270f641e68ac4852734346898cf317e633e2009cf970025028e2e7949281431f54028825e8027009c00980a10c960a4c3a5826f1f290286009873306d626e418988972286489c8a98245049a04a401a82c70f621d349c681cb07e60284342850d097d02863d8874d0626489c8a1836b1372454c0948897049a091401a8733271a004c05180fd031204ec11683f70e52009c4eb83510b4a16e445b86fb0e72028456d898281471d341f9836b22860914163922722a604a41fb88970e6618a43b687ff0be617bc8fc85bf073e0d5c14880a28f63004c3998e5906260fdc2ef89b906d6450c9139153031204ec116802713c62c2c2dcc49d14e21ec224ec74f1136218430a9423233635da22ec9b129521274148845d0b71278e4dc836b0626450c122832313af0c4c4dc8a968ef71ccc605470f8032278a357c15f150a2c7a189c313142a004a2e9c3ff0d5d0c4e4dc802706262c2c1dc85d30ef61c3c66880270e5213e48c087390142260e68a8d59243e36da3bdc5d30bbe26e4668802706262c2c1dc91808ba70c4c585861b0e660dac4dc89ef004e0c4c58583b90ba6342c1488c811305174e4dc836b0626) (ReplayFast.packedGroup 6 0x6960c680ec82c7058c1ee83db1519058e5cc83df154903a60748aa282bb1cdca9b410f87be0f745ce40e987be0f745cb40d7826a043202ac7d500aa097a062c82b10fd028e29f877e810b001c00783b107662d5a041c28505c9020633f81d280cb1a7c07840078106001c042800701022854032874706d6003c39983ed014645e40a981590ba203140a9836b0e66091c07281cb085221ea062c0b301ae06f44d281c1062a3d742cc80108147001c0408a1500ca1d1c1b5800f0e66031446080a322f2056407285d104e20e7c32b8b48818b0194003874706d645e40a98159004a09c4a5440818106001c040808587da33d2040c065000e02048bc815302b20dac39985d10a6e1042040c007010a0204003806506d61ccc5fb815922f10206003808506d6003c83d917902b20202051c0070e8e006c0a9853504920e4a041c74706d61ccc041938520f6093c12385dc810701941dd83fd07fe001c007808320f6028c04985130d7d028e179916504aa00ac07840838e661d7483d80c50d1616ec9b940658e660194886907b22f2001c0ac81530e8e0dac007922d049214c4a544081a45a1342032c065131645e4003874706d641ec00783fd04ea054ca5481590a620922032c00720f6003c03291790e661d1c1b580270102091c0748cf501ca14dc49080830146019a040c733000e45e40ae874706d611240ac808100cb03a483d80070e8e0dac00787330eba1a2c1278247021e054c0ae806529461342087ccf10eea21e2074c733248a001c8bc815902ba41ec062874706d61ccc22490f5010341ec3a382490a62003c04040c58e8e0dac00787330eba1a0c13180c502b20954916824900560e7ca5485630bd903161ff8cf10b760b4435d810e81870694428402590ba0b22003c3f707da001c4c58204800f0314399836b000e030c138820520f6093c0ea89e722f21d1c0128163089e1724502402584e209cc399836b1182003c41983e5163e18e431580250d1203a2102c0c522f2003ca0c907a83ab1a0c11240c581860dac0ea8007018641ec06282470e660dac460917926062c7a061c00f0186464483d40c3800e1d1c1b59179018641ec1cf8d330a52262c007873313a1030e8bc80070e8e0dac0078733018a41ec02b8247073e193c1f683fd02e634cc41983e50186182c7fa816f01d3478c25e8519090d030e06185a2818b45e4003874706d641ec02b839f1a6614a412440c381aa0d8c738400787ee45e43a3836b001e1ccc003907b00ae030c0b18c791a6600a4096839f0492020c31584d881871d1c1b587330296244c2384007a2f21d1c1b5800f0e66001c062907b00ae058c63c8d33025a18048d88249051e44346d0929501d2163406140c5a2f2001c19a800f294645e4007874706d61ccc062812d024e020a062c74706d652a2012c09101aa32a2003c73306d645e40128637000e057c0ab80c520f6091c2688bc3051e035406f817707da109a062c02522f2057c0ab874706d6003c39985470e4a174406a80df00f605dc1f6820509a218ac0114025a2f2055c3a3836b001e1ccc12280c520f61344041827501d6019a003c52b000e45e40af815706d61ccc46d85d0800f0fb41268209000e003c1ae917902be1d1c32780c504921534406802521b23c2c7f48b50818b003c296854923c60312126c007001e0fb48bc81570e8e0dac39983ff0f3605dc2e291e3066e12f432b93fd0bce008a124c00f0e6649b2003c73306d61d1c8bc85470e4a003c1f6835d02be055c122860113ee172c12d82550cae02440039521125a0ebc4a14245a2f2003c0ab83ff02ee151c3a3836b0e66020a061c4bd0cae030a040c0810ca60912062c655097a229495980c5097902ee30080ba834b0cac68d832b0349091625e85891b79087610e9014810b064c042420f8d761ae407841ed8cfe4bd20e8ca7914ea27b453941a5865a2f220ccc8a310b239f2090c2b11041044e21f8f7a816b00ec1c68247178501a60f88972803f20846cb400f803e009c00793030e01003e64a800e8043057c402401f801e0dac13791b103c62d92009c31315b20f4c64b400f8e66003c44b836d1f2e41ec122824d00d2221c00981a50b462942009c00f20f60914399836d00d23e5c00f8013004e0fdc010938913e6527c3ae868509be173c10489a30c9a417a046c513098501a6046800f1f2e007c3998331003e003c83d824522f23e5c1b68021049a225c42e9153025212cc245859b058e0fdc00984df0d8236840ee85670d5e01a45e794bd016901a62f2864d0f85008683d824d22f2007c4e28504801f02340138013022601a4010907b045a3e5c44f876b106a173c45784a110b612e4007402180d20084399836b20f6091449040658e8a119456a8c61097a193491186e1238622b2010c01f0042004c01381211f2e45e483d815902a608b412289e9142a01920a8c85d091616842cd946d037252f4261406589be01946ee8cd317fe372c6eb866b145101960328bc91a1a34746898c971a2e466c158899127d5019626f800f00ca05446ea8dd10cd638da0a8d19b10be21a488487dd14ae21bc600406589be003c03294850fd254ac1588dd080cb2ee4032934123f90486399802122f21d1c1b5815920f6091403489ef051e0a441fe801f142a044c304858d0685003e6628dc317ea))) (q (ReplayFast.packedGroup 6 0x41ec1e080e900da0f24677841507ba112c1c08a7d03a20f9c02a84ff15022b4453d4415a0f629b41e983e116610f7e83d83c100da117426543c996720f7453b43c181d241ec1a1c4f905bb0fb4972423598860ea45b641998bee216c43190252335063e27c8235161903a61f680e9031e003c1d58c76831f03a400784f9031e31141ee8aec831f03a400784f90fe20d1c0cc806d217622843c0818f05ba31cc5548ea707a60f0403742dd88920f7402a83c8831f03a400784f909c21fc2087c10f07ba0f6c54d410f95660f7c5d340e9875603a41a1800f15660f4c1f08c1681d30d0c0cc827700da100c07483cf07ba0f6c16e8505021e063c5788ab91d4e0154577418f88060f741ed810f079e42ec45188591142207444d882b10c209dc1dc841515ca42ec4518859113244244508781113620ac39b8a671fca4aac73e87c704a223ac0c74415868e42ec4518859113244244508781113620ac39b8277080610744538fe5255639f43e3825111a6063e26d830d2349043e85d88a310b2226488488a10f021cdc007827712ce232c4668a8b255639f43e3825103e6136c03f40e9a176226c1a18199001e1ca4282810f01d2312c2288ea700aa01ba087c5052176228c42c8899221222843c0889b10561cdc1a1800f04ee01b42018729021e0b3c1a384270cb210744538af30dba063c04c8e7d0f8e13fc95586971f1a12bc0818333082a121441187e0821f42ec45188591142207444d882b10c2003c13b810f0772223a282c06d08ba0d0c00784ca86870eac1a144f7846e2c32271c51f087215aa270c2b50cf601b408543438332003c39484f9189e13843aa86fb11f2305c3a7889b113a13dc02a834289c3003c28f8c3c89a32b8c63e4371868e1a0c93a42458f0220bc432843928b24d946c485f50d060dc20ccc3ab001e01b4122838f18d231dc6398c45155207bc0cc90ba871f003c1c784bb98ba27b4627438f8e6e0f8407c4245801e01b43948ae3048a31dc13a875111360e3c22ec67b02160ad2122c3e115c6003c13a872911361174122441d801e12ea170c4f905c22c3207cc7290e9e226c122814108a102de21e902a80db0fb41d5907b016e01b42688b3b09c24b9439b83b301f22d0459a8e4d02fe226c450806f10ea1e042fc841d0865138683d80b7167612f407c44d187da0eac9728751167603e425e872907662c94536862d1c9903e659b83b313da2cd205bc06d086a0fb41d5907b099641ec05b84e109f2313c633873b12c2460407c8439026d0e1e300838684e717dc38340b7a0f602dc0b1c7f109c502de83d84bd016e058c4f684d0816f41ec25e83ab09f21e9c2b98c5c80db0fb405b907b00da132c13944d98e6e136459b44d1875603a2036c0b720f60d5457184d1099601b4271c3ab09c313e463b406d8756177c27c8c3d189e319c2388c7d0872115442f88670bee21ac40f862500da11e205bd3230cf60ad481c81fb04060f841f480f1016e143c00e898f13d63d6a26cc55b1869134657184cd87c20cae07e8a0b0655013e401804f248510d61a38aa707c210d451c829e886b0d1c21a912f15e60bf400e8f5a89970f8417944bd8b0e330225dc9672a621b8a0d5c6b324b104ae224894c81931cc425b89f50b5210bc0d5812a811f2ec4047402d805a032225cc52b09c112ce0078d4488b7161c22d42bb80560aea252c03118c50a060f18b8481eb0a0407a42838c0e0a0a073c52d01cd1286343895c8927252432b448382aa120a124c2490f9912461a78bb489171d5448243b7a65a235a052c0a511fa0eda07ac4cd01e9027639f809c890f0fdc9e444738f9212da238cc4f18fa1f3c65e410f821e0b72232c7bb12121d6cab0418f913622840c7845088bb1ca444d89ed08a110962128c4a88a32a8ca7b8c0688970f741e78a6e853b10bc00b41a587ba0f3c56340a192b62bec14e405580aa0284921410ba072451c085876e830314ac0d28181062511261ee83cf157d10de30084cb0f46124c1f580f0800b1a0c15f8f5915f2139c00244298ab63142213c86100de4da42fc887528b2107461c442593da316220ec69110250936341824c87932c1c58a8a6716250f064538c0e87731f3c1c943af988e10fc62a40bda68a02f492143938e4e13ec21c94590b4e129490b8476871f2e7c2bd8aa8870f236c295896a86634db4298833086fb10dc05142fb91b614ac16885bb05f6166c1fe84eb0e190bee16894ef07fa0bea1b8cfdd26961a34a8c436f876230921b6c947074a31aa192c74f11324424192918109f21d4c7dc893486c70d8c1d788fe86c7253c1d4890286872f6457481370aad0cde729806e81471ca4051889b0e9e1bec7b640a3907e028a198c3970b090cae3a6894b0ad22caa192ca011c6a266c4c94323a3021d3c3a9889b00de20fc1d28ad723de2f2a18dc73b0e722dd467d40ed999a12dc4fa841d01d9035e29580d717990c561d98bd08627069492142f3950618141ee87fc85cf109401a872308c21612172c5d5297a13c437842c78a5226b45af82c685ab36348a392050d950b26990863d0a52161c163c18d185a0582149c3e11eb507960f293ee84eb42ec8c28bde84e713e4972424d89a63d3c08384d512b20ae417f408f811e2e72041c08305cd091655294f7181108164d78c0483a70c3408181cd232d) (q (ReplayFast.packedGroup 6 0x90c12580950ace02ee26e8292816f01dc0358689001e394420e816f186610f405b864b06960c6c1b781bd0e9e17dc1168dea816f003c728864d10721d2c137939526c21a3444d80bb0e9e1bfc0d0406b80ee02dc62480b7001e475403589ed186501ae161800f1ca210e432688390e9609bc27e81bb05b61cdc256806b03421a3434180ba83771d2c00791890d06068413d85f90d1a2a3a05bc077001e0e3c1a383ed07d606ec05b8687047e10ec172912f04890e4e389869e848b003c2c8946702ee059c3ca40b78c9a185c1d584251c9a12ec05b89ed113622844518c31048a2184415881d10b20e4a0ddc2c300ee0e3c1a383eb07da1644007864d0e9609bc25b815500ce52a42bb8d19085e0e9444d88610c2a08b40dd89be874b0eac726438f8b22003c8ea8e51083a27b42858cd718650a461a582a2811b090c14c8f5b268d01de007807707da0a44344838f0e960acc13783e1137e08b40b7858f0e1e0fa41f5808b0a262a9c2f5832301e21d740b684ed0e26124a045c689011a180405d86b50116239a1c7c68907da003c326932307d20fac2868ced0d1a0b0c0b2858f11021e9c166ce210eb90a4603b83ed05220acc1f082cd02090c8e3418e5b09ce02ea082c055045a0412166c00f02fe079e02a822d161a1b8c49c8ea703ce508a07dc59101f50a4602a824300ee0fb432683e10d0e4c8c81c83e907d60b0c1488aa7092203c4166850f00190a460079147240a33b43468881075612ea0f3c73b196d074614889e70cf504161c78b0c811b2c3449c88830a3e1b7c5824077801e1cac728861900ee1d2c325826f0b0a20e40468689020a074416d8337113622843c083230342079c192d36118650c8e34889d483cf1d2c300958706e614b20e8c68907ee0eec1ff83fd07923d6c532929101e104160078e510f0e08242c8841d0a0204140e882db09f2148c2d3846e83a3003c1fb83c9128a0db47bb94472a8d02363c3805523aa08b421c84e32a7e0f741ec873b183d01de007864d0d0e0e9403b84db0d1a023444082da811b1a1c30c874707fa41542f883ff03a21c440d0808d126e11f4217934e80ef0e94007864d06960c6c72887870e9e226c41f81e700ee30cc21e8e3080ef164419280770a8d079e18d8e510e9e226c43085910c321d1c1fe81e701920c8a1d2c00f06de17dc02a822d042d0cde6808e4c864f2f8c7c084c0864b0c6c192432386361d3c44d883f064e560c5068322864f01bc19b83a51e5e33da077c0ef064e3b6a141c2830886123417784c483cf1a8c0f6877103ce14322d0d35700dd0ebe007827511360eac21284bb0b42286c7d783ae87df0c6c619883906de156c3a785f7042e475444d88a1045a21843c083ee8b43316462a8faf18b91666a738aff01e115963cb8c0288470e9421183dd0ae50e3e1c789cf070615940d24597986627b48ea458b812a1ea220ec3b108391616017837504d252a22bdc5f909dd01662268059283d0046993800f27660044244812903f215ea094c0b3249204a40e0457b8e1a299415c93468aeb1fdc337449f893e19d20e9c24304962b743cf419783a61c7c0cb457184021ccc3ae82f7081d15aea3383b689bb02cc340904709ba534a2b3c0e7121d159639b812f2176460490d889b07021c247fd45639d4e068222fc69114aa117c4e688ba89cb1a04077848904521a0424484e5097d1586269938912f5157e34089528ab34d1c33081bc825304a4a6844dd83fa07dc34480b3068e411c9a382b901e2122443d801112664f7c4e04485828216d2128c68522c1074e2478d98832f123c14a88d9032a065c478414180664212081c82b028225047f287c704a239f44ab84dd03a500263aa86d48003250473e87c71fca299c12885ad02060c3419991970fc20004004882311ee12147c644298852310a2a5c52b0141152660683b9180d151e2478ccc86ff0dfc79e453f939642ea29bc9a1034114d613f90c28a5b251427c451f8e6e1d4485d91811142268437145079102249c45b44db8a2244645b7411da632136a01fc03f02391416295890122b913862808c1880ef399c03b44db8d12123c92287150e26166c2d0829503c21a9c4f5850d18e112d6295848f082e35bc217802f096a183a267cced20cd12be2c881610a9d02967e28c7c80ef123c03b871f014912868cd878d10bd0036991898f20721a94101800c819b033498b4415845a512a159c64b0441034e116891080ab41ec02a408986d61d34399808880db1d44069405580da2634036841500aa41ec4274055a0f601b420a805507b21e1a02ac06d082a0acc23784cf00da10544a288770872379c8158a0100aa2832237cc1f07ba2b3a159c06d082a21dc4a2846f149627b450680551402133c27d850b167e0aca237c06d082a25141fb8e350e9a0dcc2678a2b141a1cc40444415a0f6105222ec3b107662d2a228c43d01451056036841523a902de61f8c2f016e31021bfc37f09d1112627c84e3197901c6271807119d1109ea238c1e883b0eac610441589f201b404284e31ca1083e1ff8747041e1dc42e28bbc87cf0ec42b043df855e39421e4c7470d6609bc05d41d18e8e0ffc351929d03a10f06300896a83a30ff4250877081d32f7423788ee80db03a4036907b167501b607483c120f601b41d98b3507ba29ca036c3b307be) (ReplayFast.packedGroup 6 0x75620e836f230a226c43085f727fe4d948ea859111421e0430c885701ce11a4878845503aa20e41a581f9047e159c12181bc83f30824aa3905c83ab17dc280919b0c1e43dc36b822d085e0ca415488b50aa5069e2c68e6f0dce0fbc104878702ca460482e81a71fb5072e398879f14b2072a0d2c4d5005a24aa081c26b155d038e116824304960a7430a40118022262c0714037806e0c0a07ac3e901e10046008885701ea194c0718103207207ec10183e901e2143c355898e81f34b9439b83ab01f104b6a11855b2885042e3a6836b071a34cc8c8839e81eb038c085800701be04b41b5838d048e45e402b873301ea1d2c030831710f1037e06f80e1112e4c8c200412d82160dac1c6917900ae091c5e18b0b0e6618dc07a410b81c60044081885720720fb41f483eb03d24b9439b82c3166e156c85d888111461a3442c898f09ea14342f0823482074c8c1b140f58022194a071c0110cad034e1d98c3680c30dac399874b1a6613cc8d8812d2abd00de015801904ad00460078011006e018436686870c960d2c73c809708060fb455394df07c240e4164816503f60fa4078850f19da003434681d1137e090c14d8f5b19b222043d380ab9cb238646f08e151162385a04bc34b0d0e003c1b785f70e72025c26d868d01560c148c9829f0e9e097431140ab801e0dbc39c85f71ca208b48c48c33087a37ac3a74097801e394473c868723aa025c02a89ab05b628ac8c48c32812f003c1b7873901a63942030c0370022003c326861704de01841a383ed154e1f041f483eb012e1a244df824b053646240b2870f01e2144c2df8463140a10ac34688810f4e1d7470c8de11c2a387c07a8e1a812f0fac1f483470f822a9c1f6800f097a10d42238165045a0fec055809701c62344068851d07c61cdc4f89545138502ae125826f01e216fc2318a0514221e7c21592db09ce3e02030c64d006e00440078e510c3220e4029868900c20d8405582db020614fc61941038e6e18642c3863d01ce1f4c1c580b788be0682055d25907fe1af2030c00f002200dc30c8e5104de08b4121824b0532018416d87372a8a30cc2c393210ace453c0b0808d82e646c2030c68924b20ffc1fb81ab0d7a3d6c9484053801e39448ea805300aa018416d8a2b1866161c294896f1655018630c83e50b8224a42368c3280a7003c72891d5087213f4116861510ca218445088890da21a3492c90bb05b500de0088053068e00dc030808d0cf60ad40de810a811b0fa41f593230a1a192c1f083ed0486092c0a58593094a2efc240406180a600dc1f583e90d0e0f841a3806100aa26fc19f875d07260742030c0370c960044029808d0b2612941f4932307c20fb43cf8061087600b2030c22d20721a1c0079147240a0182046c2c3006d0186676868d110209d4586889b034a2184238403780a60fb41a384030022003c13b82cf0c9a09bc1f0803700c21a2470189bf0486092c04681730f3e14cc230928f08564adc27886b124923e2c5df408d848619341f0826f0e9a46c4511871706ee0232030c5930a320eac21284bb0e6e42ec214889b114222644518d7f0f02442442c852321ae428c08186d1255617842d6830d00c225548db40378022014c326826f07da0d1c3988529018a090c12580b70d12380c05593470ace01ac2b681730856284401b8671090502ae3448e030c9a1cc429480c50496003c05581730f3e05b60b086f6816f014c32680110e6214a4062822d07da003c05b8e5b01a21cdca1189f91222277a068c3ab130d03161f0826f068e26fc14f8683232617347ad82fc816f004402985290c9a092c05b806b02e62844398913680d7092c12185290e62193413783ed0e9a46c451183e906ee1f4c03582e708c2245c249858109061b140fe92a0816f092c29487310c9a02ac0b98a11226d02ae294864d07c209bc8d883770fa6453c30e408d8c9a092c3cf82e708c2124c36286b103fa02ac068406b8c9a092c3cf82e708c2124c96d849702d9014e008800f00a61a240358e51083a30cc2c9843d011a192c1a5836f094a17dc39c91852b06226c0d088610c2608b40de830505fe2ff405882bd0e161202046c00f1ca210f4326883904de14049ca936122fe1a3440c889b0b4a11dc85d845305b63ecc7ec406b80a61cc472c806a80ef536c502406b801e014c344883900d60b6c85d89c50a6e2282035c00f0022014c20e8e511072193430c872b07ee01ac03b8787128a349c22b836c80ef1cc429485cd0d121d347a68cfd03aa1eec24687d280d719341fb801100a6003c30c85290e6208b4125829900d64d1c03b8443063e25aa03bc68903a60a0c046406b928a2c32029c00f0b2e004400787310a5210748ea82c3001e394421c84fb00221d342aa864d1072185c03582db00a60ca43e3888b1122206c42c934908f501ae21c84fb0e6e42ec25693b91136485c062405384de003c72883f700d608b414f919307fa014a035c43909f654fc30a86fd10ce165442c9348802301dc05b8c49016e01ac03b8245052209142c7800f0c3202dc03580770c9a20e40fc8329067607fc16d8337288222840d08781056e00420ffc3ff06f107e6137874b001e30cc72880b3037a08b4a69954503f207fc39b832305b60fdc2ac424582de01aa05bc07700d602cc344800f0b2202dc1a39047268e))))) (q (q (q (ReplayFast.packedGroup 6 0xfac97289591d4e3ebc0d081a70d061d2c176400b80a600dc039800b0d120fb41f080f8801700dc00880530442034c1f692e50ac600dc029800b069a01cc0b280111d5237a4712400b806e01cc59b801100a608840698017081e38e40fd820307da0f841f480f125ca1cdc07c82870a2602dc0b284891d520bb491c8e25061e10bc2ae800a80e700440298221006e034c0bf81a123121a2402a822d07da4c5c972886102b900de0298017002208842018277068e0fb455381030f8200dc344868300aa0fec149822d00e6059404581710f4e1cdca0d91ec81173f0c7de80030d5a1f8c3e291991f6e0a3c1cc81791f3901ce00b8053068e1f0401b86890d060f84008822107da12f40f3403780a60d1c2078011006e392491d8abc806f005c02983470f8200448c4816502060fb4110803705260bfc116875d1c4a022c3d3403780a60d1c0088c9b002e014c1a387c1002246240b283ed044208b40398037011705c4a95830e80e705943d380379c4a3aa200bc05301160d1c05880170d12136416e401780a6022c1a3803700a6022c1a380b100e6004411080d30652005c3a583ed25ca1364a2090bb0166068445082ed0f02256436b81f709ea04a426340b18022014c110808b068e034c8c4868303420fb475392e480e7014c045834701ae02c459b83ed00e64b9206bc68905ee0152058c05301160d1c01b801100a60884045834701a60d3400b83ed25ca02c40e980550ac61d2c30082ed0f2205b2058c01100a60884045834701a60ca400b874b2176510445081a10f021804369868d0f4644ec31f408b80a60044110808b0162034c71c83ed25ca035c26c81bd268e3a9ca0b81410436068495b80350572016c44640d78162014c1f692e50022088406980e301161cc405880531c720fac00b80d70a52041417f83051e9e02b42e682930572139c21b41058a521cc43a594170b9a121412b805b0aa1035e058805307da4b94008822101a60fac00b874b217622844d081a105da17542958351234620c2058c0530116005c0088abd1c9202c406a91d281632af4724804d04de5134046923b0b2225b40ee8dc88117014c058852f07da022c9728b3700e742ec27c889b26c20f8403982048117004400b8abd1c9201340468011002e014c55e822d04420fb41f0826f01621d2c04581048163005c0298011044206c406983ed25ca1cdc05886890d06015465081a0816300440298017036238e439880d70a52074c02a82ff060a02c42e6816d0c020a4a0b6c5290e6251bc0b6896a83a714a439885cd13a6095a06bc01100a6005c0d883ed25ca1cdc11080d30e960f843a788a11342068430083eb01ad06c6724840f07d6237a00bc01100a6088400b8329068e034c0d387390e9e22843c086d30d260b7200bc053002208841f681b101a64b9400b80e38d06158a00bc01701c60044029822103620fb40d380d305fe0c1405682ab25ca1a4c407910b0342169415e856a8363014c00b801102060aa450386830526464c17e40e380a6004411083ed01c60ca41a380d3034e4b9434986d31116227413a40e380a60fb4008822101c6034c0d38faf25c9038e00b80550d120c140088c92802f014c0d88347002e014c12180e30d124d1c088816f0175038e02983ed045a038c3418275093a226c37e8ffa802f014c0d8834700a606c400b840f0397451c6c6868904860f841f582070e224a6408c87891eb5044604a80910601005e0088053044206c4125824307da038c1d7875b0d06103c1f5820701aa044429c82a707360e54392821d0832108400b41b1845a06c40d3c3b31679038e029801104420fb48c483ae81431cc4125822d0c22038c2fa9568812f1d7438a80a080e70ea422540538022215c30c8073034e025c13793ff011a18f41258c331be2290c21e88391cc644340294097834e01cc42b836f27fe025c41c81cb0e4230ca0e5c3e51f5e0b6a0d3c0730e9a186442b8011083a4ffc0d3826f03aa20e4280808d04960a94150804b06521b5c44493611866088c10981ca811b09bc3228a490fa602343cf41cb834e215c00882230e624ffc20e826f00e61d340ea88390a0218648ea8519087243dc87285cd2ab2290c22c81ca834f4ffc1b7918511360c949ff836f083a461444d88610f9e475434488a10f021ce42fb861910ae074c05981ff10720d2c0de822d2846069c30941ff8a02466c52686d683a74ffc1b7841d230a226c43087cf23aa1e1c0e9814b1071074e8c288a310b21382081c26904860a82039c857002201cc13793ff020630cc2c7843d21ce290c12589c124d2180ca6b4103820606ee0b791d4834f0684217828303a5040e0088857034e01cc137822301d208b49ff874b03aa20e40dd89110e6e0b6a074ca43054a2924025855080e7069c1b785f727fe01cc30c885700221a1c1a587850dea1bbc8ea85170ba610e49ad82da80e74ffc1b785f70dce069c30c8857002220e48c2821711362284116886110e21e040818fc50f9e10bc074807323aa0b6c0d0868907fe083c28990b0834f215c008841d034e1d2c13781d5107216449ff8e6d0a0243dc886851883f3211434d41d58c32215c343834b0c3e3e5415082db082a06820d3c41d10ae00441b785f7230a226c430883f0b224ffc9b291d503aa30cc0d3843d06963cbc3098ac903f1) (ReplayFast.packedGroup 6 0x438a0aecc990a022b42097c26f001e04bc14f41558d0a14340aa9477099d0556342850d01e216f43de41458d82146432684df21f202e605c8dbb1a723582097c22d26ae04b4037403da3460a5401e94cf179e078440b4033a7e600cc2dc41298e56224c432919b025a31ea00ac041002a1cac44988650082466c0948be108722f5a020c72b00823dec5fc4129846e1834626936518750496644811ba98a31b2087c74b0e6214ac8c4868b0c021c941b98d6f2276099a081c52b0219038665d8c6d06d20efa06bc4a31bb50346644806f18f6521c09740558d02468c247849e80831cac3dc8f7b18f500ce3148040802b355c21c8d788017002c00a802b012a0064014809101aa038406882550206035c83d88572636059c019895b00aa234498c80031f560d7c72f4103876623ea019c015001600ca068c015001e18641f6800b002a003c30c83e1124613e406840338c3200a400c80d702ce33c401940d791b6005205bc32905c5023e3a88140806700a400c802b04b201541f083ed0901005601980270029021635b874d299215fc1f08240802b002c0198015010a035c1f683b3011d021601983ed020602dc0058084820702dc019801501f31f0435b843b06820fac07880e395f614c42c740b7802a00cc00583b3016e035c677834281af1f041f683e907d64b9408d943f116d02de1d580150066002c1f680a502060f8417984f918ce051460b40a58f8210ec1a0854a802b00cc013803307da0052042c3ab010a132c27c40858f4e31740878572802b0eac01983e1010a42ec44d8015001602945cc93611729029685d889b09f20f440948c08810b00cc1f083ab002a002c6758c170eaa0212047ccef01f1005601983ed0029014e13791b080831ee40374015802a4b94019800b07c20c5427c40158066002c00a83e105e613e400580150066023c1f082f30fb6010406b874d18de2acc65e8c1715be1cac3aa8d2b0b6213446434041874a226c295872b01c62acc60d89c500dd0056047852b0e6200cc00583e100a61d3405b856115be089c020814b002a0eac0378ea7174500560a590bb1136126c29580e300de3a9c43a8fd50a56038c6148c1312ea005461c404180161f6c01983e1001633ac398852b011e014c05b874d044e2b7c2b08f4d09360eac4c28981182e31bc0378cbd05620054444889b04ea09bc571829f190e464c8908501102a421c36b80411ee9005615885f910c21fec43a861126d210c432f8ef1047208bc217847d09ae27d49218351246611fc0aa91f9031206e441282df0786049400a4053811e002c05290bb1132442402983ab17361d8c5ce4053a176226c43087370a563d3439885911a32159c21782690b9a1854029822d1476146a052c00b074a226c3ed88610a56038c2958f4d0e62164468c8567085e1734052408f8066002c1f0815d2176226c45088a310c220ac40e885909f2023c0b683ab172e2e441dc89b282db42ec45188591142207444d882b10c20f6c1e885491279057601983e1001633ac3ed80d70892313a0a2c73b2651050611b812c825f1a6486f411b823603c4287835e825b1cac11d4129a6c224f207cc2e1031d021662e872d197900ce0058033001e0ecc07c8a6b09f2021207cc033010a0dac007873300162c2c1c6917917da04ec072821f07624db485d889b07662d34a108b4e81470e348bc8bed01ca01c610f936c8067002c42b8071006603e40818c3310ee028a081c74d0c7a4c840b0837702e60e7c13782c881f300cc3c3800b10ee01c41d880f91866108c60f8145025e0c7207cc731001621dc42b8b0d09f208b416d80550a562bfc3a383ff15120fdc4e482d125861e2c12086a9035e46c2058d1b1024e52a2019c0331866002c1d880a30d3a0fdc058403380e203e41f282db0e6e297c217932102aa18f400583b11726014c3d68033101503e600583b1172603e461980d7183e258444d93611ca103e61d8800b1726035c60f8961113628bc2b283f705b628c44bb40e390c2082c57b93ae81a71d447bd407180e2034c1d8800b172621dc06b84f9161a0b6c11680552a4a115c23e81a114060ac41fb856481a701c400580d3186627b48ea80a30d3a3d1403940d787b613da069c00b07622e4c038872b01a64ffc27184f9161a475416d8237016e0fdca928c03034211f4158899e81a71a745488c230fee056c0aa87ac816f14a47a694cf0aea064c3d6408b90c2082c9d7813b085e4f644d64071883a002c038887704121e1c1d88b93161a08dc21381ef0b223902038c00b01160fdc34e80711866028e6f780a280e30ec442b808b0e8e16143af852b07ee01c405b91d480e3002c34e8070816f3d342c885668117002c16d87510e6e022c61989ed23024754039869c81170cdc44d82db0ea2002c395852b090e022a058c0b1183a2fa429f81be816313e45868eef09f231742288d4c81171a743bf4073832e2942029c74f1136218421993af00dd00de3258f948017002c013800b000e1c0400580270016003c01b86890d06021483d8247045a45e402b873300e62c2c5e1853900a60f9a039c00b010a1cdc83d822d001e04b422e40538e6e42eca118b0d11362f541ec88611d8232ca01bd0590015005e1238283178500461db8679179e1b12005c01100a6088400b803701a6002c3e0895b07da)) (q (ReplayFast.packedGroup 6 0x3c02482350e5a3942024c02f0092116c3988a3b005e012452f842f001e0f9416d800b106e01a408d81371f8901a6005800f106e012401783e505b61d4431e85290b0e1cc4395826f0782180472880e708c244e48ea868d0345012603483f700d2002c007815b005e0b6c074811b00e603ac822800f05b61a6439f800f009216943b388bd10c628cc72840eb8e624f0407585110a0903ae00782db0ea20052039c069001e0b6c074800b02b603ac005800f106e01cc08d40e98016003c0ad873f06e61cc43a5826f237e1614ac383f500ce1c7c3008551208a10bc07788370c964f047c480e881df1a44183876080d31cc4007800b03ea01a40778e5923aa046c3aa83de81df002c017806901de002c0078837023614ac2dd81db077a0d4472891d508fa13f447640ef801e056c08d80ef001e41140f582db0d3207d43988121024d03be007815b001e1cc451d82db02361cac41b8109034e475427e8e5080d3002c00781f50e6200bc13780690776063c82285f90a560b442dd859d0d1a0d440c481dd08fa46c432e836725fe21f2034c00b001e056c034904501de07ae16d873f0e5620dc34881f283b70bec46a418f84de1d1c1e489710d661a0c89d87cb08c9049e9e0813281d7002c007904505b61b04005800f106e046c34c815b005e14ac07591d515fe3944326846b110903ae34c85f701d501ce00782db0d2617dc084807323a9042629582db234639442d28455096103be325852b138e0c6413640eb801e01ce5478e5080d309bc3a586012b0e1c8c03480eb138d01a6300826f0e965224200909709ce1f94077402f80160424017806907ee00fa034c00b001e00bc0f5403f801e046c0078235031e3942017c1db07ee076c093800b001e042408d872b05b61cf4017821500d2475401f90450d32315c374403f8a52181c01f40698016003c084811b05b61d441ef402f801e0b6c00581090236049c3a881db1ca201a4157801d005e161415d91d50e3601cc25741db824e002c00781090236394400781f50eaa076a0fac797192d07ce3748b3f1c9d076e157814b23a901a60ad811b024a394403491d50872076c3e7406982b6046c72884550b22049408a80e704121e1c234806920a1056e63283a319fd049e084815b024d046e08d8d1282b7002c0078837024a1cac728815b07ee0b6a0adc5010ea2069c7a98d1282370e8c63d411581ce243c222815b0aa50426005872b0e9609bc08d8109041a192c01b81f5190619148f988af10b621040f991bf07e60fd45dd8173169228f41ab81d3022a2eac31a41f38016003c01b90451ca207cc10f8c2b06ca33e210fc72b0f2e0e8c62d8ba512a21a6a106c109001e002c41b820d07ee0b6c3a881250e563944280872d1eee24ec2048cf8841b0424007800b03d708bc7284109823609bc398852903d6192c641810906e646fc1f983f502e628f41ab8d11009a074a084c11b03d6002c007864b006e14a40f9810883eb09bc3258c8307fe4dcc35483fd06ae08f4379811503a5042682285f90ea6049439581090aca30ac5d281f51ea6521c10684f5147e0baa084c5f90ea60e8c64b8bc906d204220f9c64b1be2092c04641eb8236002c00781250e5620dc7288501024e0dcc1fb838b05b647cc3d29044824f003c728800b106e0494007827700161cac28081270aca30ac3aa8f52824f140439583a3136e26ec64b875500124c3c49d8f7710a6550418681f303d6060c0a09196824b1e4c683411b801e002c3958127006e4114092875307ee0b6c11c811a824b049c11c8037001618a400786410e5622a4884821f024908e609385910c96088c3a5858504de238c0d7854d00a652a401a841b1c55046e45491090236087e1d18cf9123e33fa099cba507462f22093c00b001e09bc3a58e510b22087c1b983f7237e52a416d8133024e1d442a7872d046b287467c421f801e3944005821f045f08bc3cb83a30eaa1cb462d422f99f2325c3aa872c843f003c00588370b221d2c2c2826f0e5606bc29c854d0a9e014c10f816080a70ddc0938052843f159c5c0890f0a3202e420d8e6922924c3a0f0c40912e506be00d8b5f0e4652a2066c237019904de42f910914ad034e39581371876322463d843d01a504de0f0843d026e35946a08d570cd6149c0d741e18e5605e43a881e1180106e664481b918f50876430883f0c2a0e142a14217907630541ee8ac48417003c00583e103fe0814159805d801e07fc167827704160f3c4be8c6d18760174642420b99a632ec64c899700b9081662d83cf195d017621e805c83ff07fc5d283d1182907fe1ed83cf177107ee61d8c9917ae2b9c11b814f071107e613e803505ce11842d741e78a02176c92086d082cf1464223858902cd078611b819683ab1cac6268c150eaa044a0e7c43d0065063e21e872b031e073c7bd41d38c9639220e7c751191100de3a5826f006d073603f843d04f106fe64483d51a3906e61398871117e295a0d8d35d09ca073c8ae41af8bee0dfa0d3c7510d264c3a0cbc53d0e061c144988612831f05e47e2870503f2219a0bcc72b073a0e1429e40ff9a260f5463d407f99f20f5462d405d8a0245fc9b093951032214c444954108f6178436b805d01fe101c0e6807e82e31cac44988af10ca21047e28d95206e31ea0b6cd83087e36720b3c62f0172) (q (ReplayFast.packedGroup 6 0x4912032c01d003601a403240a19622383204fc5930c5e111c05c851921c5019600e80310036003c00581650f32027c032804f87d60fa41f0853107da003c0b2874d091e4e24a6780f1048204d41b080ef073e072c027409f87c2003c3cc853102ca019424791a31ade55ac3ab40658b2602e428c8fd680a31cac457839d0fd600f621e81fa806b164c01e401d803600d400e8355147610ec1f583e90e26019200ec00b0062059c00d8031006a003c00e403580621634007816500161e647108a3b006900fe317853a806b00c42c6800f02ca002c3cc8e21248a059a018c01b07c200c400d800b006a00fc02883ed06aa0fa41f5804d0586055202cc18d0ded01461f6803f06aa003c02680510c520052028d0390d0e0b52026c3550e621d2c159864b15c6074c111804d049100fe0a5803f005b0fac21d83e901e20b0c17a88dd005900fe1f6803e80970d5400782b30c962b8c0e986ab013e072201ac0310036002c02c803500960fb401a84df019e18a4395877f1176003c163874d02de15a406993670b4a1d92025c00b07da18a439584df112a216429581a927da11f47278db901ae461c58e403587da033c01a852904de1d2c314873101d60fa41f580a12362288c1ba837703f21114109813b00a2012c193812f0c92118c4bd40a18c521cac3bf8889115e1fac01a852904de1d2c0078173072e039c9eb854d027605848a680510ada028409783270652192406d85f509d2498c369893b0a021a446ae40e7888a201201ac74b0b0a09bc2c880e7035e14e401a80530a9d03ae0078347018a08b4125808d05364d5c097806f02862c72067c3ed001e0c4c68f824101de051202cc00b0062006c1f680cf0062002c00d83ed00b20512070c301060a086c14940d39802376c6ee86271ba9016600d83eb0062002c314872b003622bc42d83ed0e6214ac0698059005a031411693570c2a35f421c8d5c81a709bc07580ca8063271401840a198da2fbc11b884c809f1a0492b822906c20a3c74340378cfe03c44f58783045100c600d8031006e1cc4005872b07da0f8441a80fb0e9a28ec457885b009e003c32680a106e1013e0078014806f14ac398874b04de0f8430085cd097218c41e08d6f13a6125401b829f07d625ea01bc731009d00c600d800b0e6228ec1f6852b01a61a047a680370782173437b803102a1034e1f483ed07c220d439588a923b6038407b873101a503861f583e907c20fb43a5826f0c02561c1b380e101ef10ec26a40e1906a003c08180cb03121a3407083bf19aa2f9465a40ef84de0f1c8d840a989a615849c4826f01ea003c8b181fd0152064c0e294d32aa60a7a065c26f01de1d2c065864881df1c7c51181dd0219032e89d80cb01d103aeab784f109d603a62cd946702ee15da024c00f00924c8431e805302c1037605283e10a56003c0c08aff07d20fac55380f081b730046ed8b231912033466a402f8a5600bc2c8847316be2f3c09187aa819f14ac39883e10296033c3a6856101b633f49a382431eb5036e2b0874d02960f840ce852b0e62100c0078277044e2b7c06d86c109be193486d82a921024324184919324163e4a06dc5610e9a14ac7a6814b07c21cc413785cd053e464c898912f0382071406d81930ade44dc0fc40cf8a561cc42c881150b9a1b0426f80af8c9a43f202cc52b07e227d45af9277083624aa016c74d001e2b7c26983e10e62516c571909f08760fa4078802d0b8e2f0419880f70c1649dc921403f8a5600bc2c88d19149e12dc5af8d1f179e44bc07b80ce807b19347ed401d89ba007201bc681007e00dc01e401d87c219bc00e844d22ba4d740d884e50a2a28ec84f876f07d65334388401d8cde1a04247801d015e0c849ae84c30e3e094402c912d234501560bf87310a56468c02a87190455034e51d8072819713b42ea40738c9a164428c80b921ed00c63008461091a00c2034c43b07d21352024c5870d6e0b2201fc6810abe00dea678193062100c6221842c805f07740f281028037003c005802f009208d400d803107ee07d401b904524b21a34007803e806f08d40d5811b1ca210f47e2848b10ce01a461540318036002c0078049046a00bc16d8037208a00c408d8699007f03f423e8e51087a4d3a018c00b001e00dc0178049046a006c018826f0c96191464194c901fa16dc24c83a101961e1201bc02f0016003c0248235003600c401b803e80d321149d54031801e0b6c3a880310016003c822872b115e216c9b58e508063002c00788370ea23944395843d01fa129c23e91ff23a9006e005800f009208d4017815b00d2006c3a383ff07fa41541ab80f10a2e07b401890448037002c007801b0236056c024823505b601cc8228e510e824dac8208a3280e7002c017800f009208d4034801b05b61d4408d8e51055e034c08e91d480d3002c0078049046a20dc00d811b00d2411434787530e560b5c9f98e4f02264c3c099842f08fa475427a923880d3002c007815b0036046c024802f00d2083c06e8e510b1e1934235931480d3002c007801b106e012416d811b046a056c2938e51087a09cc0dc821d10d9006e005800f0092006c822800b001e08d40ad80318a4e258c728401b8016003c024801b03ea1d54034401b8c021d2c137800b001e08d41b98ab52952006c0188e510b1e113449f40698016) (ReplayFast.packedGroup 6 0x427c0ff821703fa07dc1f482210d0e080411f80f10036074407089bf0166090c0ff868701e21e0c10b81a505ca03a200dc68706aa1e0c4f5869f131e1c7c12894730b350016006800f0016006c7c2883714b601140fa8005208a012c1fb81bf006e09bc8df81e307e6394434885f9151e475405986890a260cf201bc837006e03fa025c00b001e006c0068f8514b601140fa8005208a17e441b812507ee06fc3488e51272a2a3c0dd807e806f1a3c0208381006e30aa002c37307ee38241f9801d000a0d241564045879a0f3c61540418d32128201ec2ab032a0f2a01bc405231e4b5a00ec6070322168c3cf80ad04bd006e006800f0016006c00a83470f820f8410b401b87da100c00782770016006c00e8c6d190a32241da806f0fea208c61d85f90d22140454781e7095a3dcc2d587a0803b00341f6801b00160e041e783e119763354667815d19a5006e007800d07da002c00e8c89190a31b400d83e1042e017461d82050a021cc404e8c650a520f1463d8601018a44dc125806b0119007600683cf00360f8400583ed19aa334c1c0952b19961804137874b1976003c10b86831932082c4df85012b0e092c04e83970fa632d4035864480370034007800b002b0f840ff400d801e002c00d801d002a537c00687990e624f0400d801d002a537c007800b001a1e6402483ed058201141c2800f0f3201340a18b2316362b9c5818b1d0cd61a64165400d8036007400a835507d6537c1f086cd0806003c01b82210d0e2a9c07a850f0f061bc400686c503a203844df919307f60bbc34a919d067202aa01bc01b003a0054007800b007a00dc0378045009500f600a800b003600741f683e1106a537c395803d112a22bc42287eb00a2003c1f080d303f6010421e89a680a3006c00e803d01b9012e62d8d43187501161f594df07da0fa40078ba507c20d5461d804d02aa313421c80d0808308dc5eb8be71a862fea01ec0150036007401bc3e106aa0fac1f48aa7006d005600d801d002a00ce05280f880631fb43f387d923b60ba42849516802b006c00e800f00160054018879902fe0372018c00b0036007400a83eb154e03d426483ed07c220d406081e90bae100c00782770e5600c444a88af0efe22a43db87eb1176476c01e803300de321464483b51562295434887f3035a062c39f884b0ec900f666a8cd3199e2b1437c81ad08fa06243eb4033868e0e24943822d05560bfc3448434806320d4007817f0062316c083804a806320d4018822d025900c634183470e562bcc17f8099055600c47be8ac480631cac765401f8d06007c1c4822d060a0bfc04c82ab03661ebc943401f8fce1fbc8ed87b7250e06cc155809924bd005600d83ed001e002c395801523e60f84454887301b6007c09c814316462b1458e89e11531007e005800f00360fb400a83e1003e47cc39588af0fd6034c01e8032803f006c00e80dd002b002c00d801d07da100c00782770e5600c409d879926421cc41f08835002a22bc3a5826f0c02216c55a87230aa210bc00f877d070a01142fd85fd12fa25e41da8ab10fea04f43bb4015801e1e6409d8835002a10bc0204015906a003c2a880150e361c7c3918681058a561a018c00b00360fb401883e1106a002c007872b115e1fac02880d280972ac418e8c648063002c00d801d07da1cac398804900621d2c13783e10c0220d431888af10b612d4087403180360fb4005800f07c220d402a8014803f1d2c13786012b0e1c8c3988631009216141f0800f0c2a10bc2a8818d0b6a200c14f8353297219f432483eb09cd007600d800b0062007403283ed00a60d541f091f308760fac1f480f10096007c110868703a203844df80b30cd9007e007809f003e073cacd401f8e921c7400f409fa3e60d54007872b115e1fac069872b115e1fac44a8845073a033c21786850a1a16f425f4053803601941f6801d0062003c00580a9068e47cc05083e1013e08b402980af0e5604ec0078197085e039c0a48e0c815f47cc39588a910e622bc42d889510b2362c62d8d9b1b2e18ec0c181470bf24b2432e85e11eee1102029c22d0e5622bc3f5800f025e0a6c02980af0e5622bc3f58895108a003c1ce8f9b085e039c70640af98b60e24657409f868e06f404f40a1803a002c00d806507da47cc39588af10b602a41a38031001e137c0b880af085e003c09d80d72b3a0284073d347016606f443d821b0386092c66f40d798b62c446ca40af8e561dfc45d80af001e05c421f8129045a06f49fb92d71b0502be6ce92d71b2902a600d806507da0074018800f00161cac3b68cd1115221cc05780a901ae052406dc06f190a322460a89e11749035e38e8d9d1b364fac6cb40a987da1db4668872b115e1fac44a8845001e034c8c180a8819f1514706843f124a3e6a029c26f001e014c95b9553054902a604f8545087a02a46a040af89be1b042c980ae80cb00c4007800b00ca1e640b280cf007d034e62d8caf132a2f9a067c00f0f3205942c98e211cb101960058031013e00c4007816500161e6403286890b260b32032c01d0062006c00583e1001e164c314879902ca014438e825b1f750076018801b0016007403283550cfe164c067843b07d6427c4f583e90de2143407892810d9e3ecc34f40cf801e05943cc80cf007f164c01f40cf801e1e640b285931c42)))) (q (q (ReplayFast.packedGroup 6 0x1cc451d8008806f0034005800510ae0024025834f20721a1c11083e907d60b0c62d803703fa03c43c1805300de038405981b7189a4cec4b240538d0e0d3c3c186690ca500de1f583e907c21a1c1a79147040e085c388811901c2263c01b86a103aa31ea025c00d0016001442b804b18b60fb464480150ea21cb461d404b801600140068b43174a08cc00487310096102c0ff8a3b0b41012e002885707c2002c5589407000a2d0c5d282330b42002c60a87551562501c398800516862e941198c6d10ae0fb4644950109d2214c2fb87b318f604c43a588e90a525582006c04b0012001442b800d207208841f5820307d203c4287898f0d56194a006c04b00120e9c0064047816e1f02006c00b000a215c00a8253165a08dc0238b770292014c3e0820106520f84006405396ee05245968237002a094c0b28e130281011e002800b165a08dc398805b14fe011c029405b965a0b041f0805a8097012c1d3800510ae00241f583e920721a1c1f6834f00ba002c5bf8b77171e052477e807d026207f403fc0f10f0618ca025c05d000a215c00583a7165a2ddc0a4804a80bb0024161805c80fb0f845a383cf07d60fa40f48a7f00cb451c0a18711003e038202ec009000a215c00583a70e622cb411b805d14fe102c51d8b47171217e415886e5262e13bc04c885f0276070c8ed823080bb050c025c04b07da2e3a02dcb89019a2d1a025c3db011d002600288570016012c02d86b7001205943cc86571fb50026025800510ae016c35b800b001232145a1805d07da05fc644806f007a31ec3a580652a6e1cfc03f813080cb2184064405d80b6002c004804b000a215c02e83ed191101760058c85000a2d0c5d288570d6e2ac401e8c7b0e961d44395855710b6032202dc00b001232140028b4300ca016c62d93811875016e0058009000a2d0c025805b050a0a2c32b907f23ce3c2a02dc00b001200145a18065190a215c02d83ed191201ac04394a11a69016e004800b000a2d0c5d2823300b500261d3804b000a215c005805d07da2e3c3a880090d6e29fc1ee807d16ee05e421e8b6680fb1adc0bf807c80ff05bc25e407d87c205bc0764009800a002c42b83ed171e1d445c58b7f00fa00245bb407d800a215c1f6804b00fa00140058b7f1716195c5b3850121ee146425b938923c63e2c17c407d800a002c5bf8b8f1716012c5bd85a70cae2d9c87d8501179e44ac87b405d800a002c596823700b7094c02580050cae41fa025c00510ae002c025805b00fa017462d807f0cae01ac21e807501161f041f580e312b1022e0b287991f9a203474a407f8016016c03f805d174a0cb4119800504a6195c0359075063201d406c84750a063b0a03ec05b001601fc002865700d6017403a807d02fe01bc2fc859502de313203ec253174a08cc1968ec300fa41d202ec3a700b7001442b800b168601745bb83ed171e1d445b3805b0e5900360068b4680bb00140058b8b10ae012c398865716ce01741f68ea9171e2e242fc8691151e44345b9405d800a215c005825316862cb411b8053002a0172029c7c1040201f4029904280bb094c5a18b2d046e392c53f81430281014e0c38ec28097012c2c9400980a6017459681490e560f3c0048a2109520e744298525085e10fc5b988110d1226845c4405d846e0f6c144404b80161644025806500d601fc02e8087800a215c1f685290e9a1cc400583a7191201d401e8c7b010e2ac41f08105049a01bc67e85f90b663132043c72b1a560f8460a405d8016012c02e806a80ff0e9c642406b874e30ea02ec00b000a195c025805d00cb0e9c636405d84a60e9c6428ba500ea14041198ec32aaa41f2025c00510ae002c3958b4316ce2e2c48a891916fe140402582cf07da2e3c028805b879e014e1f08b4680a31d448be930f127622ac2d685ab0d2e46da025cb8b16fe2d9c2808b430b22195c1298b2d046e41f4aaa808b1d86214c9a44047838e1f0200ec36b003a45e400d824720f5011683d836b041234cc2c1839e807b1cf4349819911161b4c1428534806f14344c786a513d61c4494c817b056a0af408f805b0b8500c639e873f16f100761b58029003a0e441319191295100a61b5907b22f205640a9922d2951007619a801ba9462864a54400d80620e22002c00b001e001400c802912fe18641f08999001a256c47a81610286006c1a3858b1ce208b42bd8a5c8037024400c80950056024cab9894304b2067c7d5840d0fbd0036007800b000a25fc30c83e113320f3c3aa8a35001a29742fc801b068e02fc2c5401b8bf225fcab9894309de033409d8cf111e900360078619001a0d1c738400d801e18644bf80d5003200acab9894304b2003453183551d7617d4277912f030a37e2006c3cf0eaa2324043872b05121ee4004812d09d2011c429813f030617ec2fe8e7d1eee1dca002c00f00160034002801b1f0a296c0228687069607d400e9045006e1d748c482a3039a01fc8ea84471cae101461583810706502201bc00b001e0034002801b1f0a296c02281f507ee06fc00e904506e608fc02580ff006e00f2025c00f008a07d41b98a5b06963e1411f874b04de46fc32581d3011a0a840f1955100ce031ca54403d8d3205a445d8875007a4f9a01bc5a5022d00761b9834b0d0e209c70482bf014e0fd400e86768037003c1f6835507c2) (q (ReplayFast.packedGroup 6 0x478c7724017800a002400d810b0022005c22d801a802f006c3a6801100120dac002801719ba1ccc99081570a5218f442a401786d61a0c085907b0076005c044401b8012001c3998005001601740108b0b20f645e4116813b003600e49e08e59008a00740418075281200de1d68cf8803b2d545c48b7716e60f5c681401b800a00240108b0b003a1c6483d822d22f2056402e80070e66002c51d807d0046006c20882470095006e3998a3b0c9e0564916835d0035008602e80810042002c0048007000a00dc83d822d131600e603e84df0046020c9fa807b1a3900de0058009000e47cc39980050bd200c483d822d00ae2fb48f1922d27e2396404380830ca63b941ad92970932196a018c64f01860d74035402180ba0024010898b001241ec002822d000e002c03e8023075a3474a958d128043020402e8009000e1ccc002800b20f608b451d807d0042008e5c7952b170d00863998a3b06ba193c02b922d003712cc772401396f60c745bb401180120dac008804720f6093c3998247006245e4169801302a62822009c02100120dac0088023008e1a1c83d824f0e66091c018822522f21d34116805d000a002c6998da10036020c9ab801312be113c2c993bc804300241b58011006200848bc40318012011c83d8247049e45e400882d30e9a08b402e836b000e1ccc002800b006e042c0a9885500622e3c5c38041171100de004804720f6091c127917900220b4c3a6822d000e01741b58733000a002c585815710aa006c018c083262e217c88483ad0d8e347200dc07126ae2e22008c009008e45e483d82470022014c2c6805d049e006c0a9802480370dac1048d3300c23722008c009008e41ec123824f045a45e409d802300ba0dac00380050016006c38d801100c600c401b8075090e20d402d890b075a1f442fb8d12806f0394343800702a100c600580050012001c8bc813b00c6163483d836b049e08b454380311c120f2ca0092ef0ca600e2018c00b0012001c41a801300b500460028009008e41ec123836b22f2006c38d824f045a008c343805d000e002c5858157016a00c4008803700e22794472931710ce21641d68d071a3a33fc3d98ad880e32d541ec8a7e806f00c4116800700e200da008c01123e500de5bf8b55171e29fc5bd9357006e2e22018c007106a004c0188071800e01c203ac3ad19e501c63958070808b011459640478046002402e836b0e66001402380a300ba008c023807500120dac0028cdd0e9a00141bd40878a422e1a023c009000e1ccc002800b008e2c2c83d9179005208b409d874b144a20d43b5805a80c72dfc5c78b771dfa2dea023c009000e0014005872b0bd2021c023883500e1011e0058009000e17a40028087008a08241b59143244e08b4131805719ba04ec916808b25e2214c02385f709d209843a891f30132018c08040878bd22d44043408b8bd2082439581e1010e09fc71d8070810f1cac5bf8b8f16662dea038c3ad1a0e347467f897313b901161d68bc880632d445bf8b8f00622ab45bd402380ba00241b58733000a002c011804520f645e402b807d00e20dac399917902a641ec02b874d082214cc42a822d1616001c868864f0d82137c886841f21d24fdca95816c80e301c412a407d9a360eb45c5404580461d34004805d000a002c03e9179010e011483d805706d6289a043d07b048e45e402b82d30e9a0dac00387330216055c42a816f028901f6011805d00120dac002800b010201f403a826300ae2014279402182ae008203ec35d0186193c045405386d61d2c45c8bcc8047017400480050016008c585907b22f2054c2c6805700fa1044123802500a501f6061835d005243643a5864e8047008c004807d22f201741b5808700dd01160308044810f1d2c8bc836b0e66021c31b80b50089021e3a5917906d601843158bcc804701f402e802280d71b04035407b807a344a011c0050c9e002483d800b0412021c01181df0115008e002864f001241ec127800700160ca4140802324a601ec413866509be1f0a043c209010d022e104859f2095021e002864f001241ec12780070502522403d802281070eb468b407d80ea01f43a5800504c600241b594a9245a015c040d179001101f60028075045a01741ae800b018617a4395864f1cba1d6427488070bee344c58d8db51ba62fe40f8940280eb41ec004406f8e9602c2035c4df21b50176013800880b71cac27488af0e1217dc42085411b29014e585858d000e193c00e87191ad6012e3418497093e15aa023d4a90e9636d458d8dd50f66369a004c0050016002448d83a712fd00de34182bf1a0a230c3b1400d87c220d2004c037001a001442b80090016011c1a7903907da1a1c11083eb0406322407a850f00a6263c037868d0d56542c63d88bf25ad011e01b8005001a215c004804707c2002c0028b43174a08cc1298857182a012c037948705c60ca413f87c102ca1e647d582971f51012e00288570cfe012c3e0834506b2025a025c00b18b600145a18ba50466094c0b287991f62194c3a5808100d6114c21e807526c2206423c4047801600140068b43174a08cc01b885707c23054025805b008e01ba02dc00b001a2ac401b8ba5000a215c00a8b430012012c03794870bf2563c42f886910e61f74331808308fa026404d8c4d0d0a144454a87bc8097) (ReplayFast.packedGroup 6 0x373c5208a4504ee0b3c028400b800a000c00383ed218a31d40b78d8f001a0d1c00581bd045a0a241e783e11989002e00283ed02de363c6e7800d1b961a241a38b1707ba013c6e3857905121a44384822d2a120baa003c00b000a263400180070032002c00283ed07d6006c55383e901e22204287952c8033002c002898d0016001c001800507da0acc81c85df03d2007400d8aad15c1002e0028769000e000c005800518ea1a1c1a587c1207208841f083eb154e2c5c09581e907d233140a1801f03a203844df83fb221e1662005c005000e368c0018db30ed200141f682b32072373ca0281e91559001e00287690016000c00283ed068e2a9c3e083eb07c2006400d802100461d2c1378323218a04ac036877f000e22246ba828d1a9d008e1a38aa70f8210d4207923b07c21934a26839914c2163c0bf818080430014001800b068e1f04344816f02ca4dec2c782cc803b31a41d58db2803320a46e5400b801600143b483ed00360fac00c801d0042220434680ca804336cc6d180b90139007628c85910c9a01cc87b88290086247200cc00500061da41a3859100164d1c0de821b022a02ea005c00b002f00143b4400b8016000c1a382cf02ca16342018277000a4dec01a8fc10c2e09bc7da83eb061609943e287e30666231c07993a680170fb4017400789f250e48c04003800600144c683ed000600144c6800500062cec0058033000e000a00ac3ab18a5001e00281628007000c00280108007001437580050016001c00b8b1718ea01246c7814f17ea005400c835507c200746ba809b06562b8c0b28d0b000500763c2864b0655006600980178d6e161c07c4013800a0fb46e787510092363caba88bb00260f8404294c90ad203ba009c00507da1b0a003c00707c20014662800b29be2c5c6d18bf518ea0fac6a7801d1b861d040098d8f0a4e053c2a08843107a20bc42387791d1a17fc2d28dc7042253cc6ba862f0299004e00380051a9e368c00e8dc308aa0f8400594df162e2fd463a83eb0286004c05e8d750136000c0c6816b00ce11a47c18f3902fa017c7aa401387da00741aa83eb29be27141f48154800f00540028c75000e002c57e8005000e05949bd858f1b46363c711891e800f002c1f68005002a353c8628c7517ea372c0038751112620bc0528b170026050c05e8d7509fa026c00184ab08fa1942009c3e1000a31d48628059000a2fd4662836900264b9c6e340138e62105c02a8445070d004600b8b8280170014005891d001600146a7400b803200144c683ed0032004400c801300160d540108ae316b2074a010c00507c201b46458019004216c46e24021800a0f8464584f9003100260048c44803b09bc325874b06aa2b8c0e9944d0b0a01e412c401b800e31da005c019001600144144019800a36cc0028017000a31d400c800507da285a00cc005170600146e78019142e00146c7875117ea0f6c0058dcb0e5e006c6d1801d15c608b4144401d87c200145fa83db0e5e370c010867f000a363c0a4801c80431d0c6e385ff0d320baa00ec593094a14c41f0806908ce05940ba803f0336533a00dc7511092225200cc00517ea0f6c3978a17001600146e58019003601a40a5802c80370014026874d1b9e0fe41f08b17058e07bc2b493670b4a3e4200cc0051b9e47746d14017874e31d2005c00b002e00143764017801600146d94011800a2cea005c00b0022004e002898c8023002c280801114b600148628d0d17ea0cbc1fb8cc50eaa24ea008c00b000a296c28090c51a1a2fd46e7832f0ea224ea005c3ed000a002c63a8c7707c2322c27c400b8016431400283e1191601b4280800709f222543ac8cc510b220042ed85a51e1238ba005c005218a140400583e1191601b48be94470b4e373a005cbeb1b4a368c1ed84f880130eac6ba40078756373a002c00b000a0024008802b0032225c4cc907b045a09540098e5b14ba001c51a8017137a0f349ab4017845a225c4cc857111ea0f4c9ab400780160014004801120f608b4015801904aa004c72d8a5d262e2184444800714d2246c00b8a6326460eb44de40178d22299c36989fd06521a240884013800a0044015800b14a6002400c907b04aa001c534891b007a037c531401180120dac3998017002600448bc815302b22fda008c013002e00440048007003a006c83d824f22f20dac69980271b421e7454384f30e961ccc227807707960bc43ae401d8026005c008800906d6001466e801b86d626d2009c0170e960024002801320f645e40a981590052091c01240138036002400380050016017400e80210026020c0058037001245e483d822d02764e14a048074802747cc03880128043002400e836b002e45e4399863701690076004836b000a007466e4013802629fa00ec01700120dac002917920f601bc0af922c8037005c3a5800906d61ccc3008ab504e2006c8bc815302b2009200dc00906d6005c3a587330c022ad4138873306d61c940eb81b522f1005e008800906d61ccc00d8027002e2c2c83d917902b204ec00e8021048e27ca010c74d0012001c399800500161cac02280310042020c01b82491cb2149416c807480432d545c78b8717120f5c974401d8012005c83d822d22f205640a980050036009c3a6836b000e1ccc0058a3b10aa01f4327853305a6008c208821906ba))) (q (ReplayFast.packedGroup 3 0x1a1c1a5800ba0720fac0fe83e900fd0026002876900060004343834b000a40e41f08217198a31d458b83eb07d207a40324001800600040048c49002d002600b80070002001402483e10256002c00a800d00120df448e400d800e2a9c1f5938901e9002e003800107c2085c0094001801600144148005001a000c3b483ed003609dc16783e1003a002439b8769080624743a780190826226c45088a3033a20ac3c088590001006609584f8801b00143b483ed00361cdc00681a10d22007448e85010af90036002876907da0014283801a8017005c002800b000631d4862800507c233141e7800507da372c6d98d7509fe) (q (ReplayFast.packedGroup 2 0x291a000c0010006003c0028b0117060eb46864003804e0006000800516760042000c0050002002400194df0ed1000e00080090006001c002876905661332004c0050ed2002400180010d0e0d2c00580068013005c0048003000200141f6903903b2006c10381192a5a2202004c0090002001c00180050ed2) (ReplayFast.packedGroup 1 0x2001400380031351001e1d183ad12d2003c4864003804e001400089690756)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37998 : (runProg 6 (evenMask 217) (s37998,get4 s37998 0) p37998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h52 h54 h64 h76 h91 h94 h95 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7244 u44 44),(R u1 Z3 1)⟩,⟨Z800,Z4562,Z800,Z800⟩,⟨(R u95 Z1603 95),(R Z5312 u124 124),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u121 Z2544 121),Z6031,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3823,(R Z7566 u52 52),(R (R Z191 u76 76) u100 100)⟩,⟨Z976,Z4920,Z976,Z976⟩,⟨Z1894,(R Z5413 u124 124),Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z6725,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4138,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5020,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,Z5624,Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z6873,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4309,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 Z1299 28),(R Z5180 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2239,(R Z5750 u124 124),Z2239,Z2239⟩,⟨Z3335,Z7016,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,Z7293,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z4615 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5345,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R Z6154 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,Z3862,(R Z7621 u52 52),Z270⟩,⟨(R Z1018 u92 92),(R Z4940 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1931,Z5538,Z1931,Z1931⟩,⟨Z2852,Z6759,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z392 1),Z4191,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5054 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),(R Z5656 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4426,Z654,Z654⟩,⟨(R u28 Z1405 28),Z5204,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5803 u114 114),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z7405,(R u1 Z41 1)⟩,⟨Z888,(R (R Z4685 u114 114) u124 124),Z888,Z888⟩,⟨Z1734,Z5364,Z1734,Z1734⟩,⟨Z2661,(R Z6335 u44 44),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),Z3885,Z7673,(R u7 Z304 7)⟩,⟨Z1064,Z4975,Z1064,Z1064⟩,⟨(R Z1972 u110 110),(R Z5573 u114 114),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2872,Z6800,Z2872,Z2872⟩⟩,⟨⟨Z447,(R Z4247 u124 124),Z447,Z447⟩,⟨Z1213,Z5085,Z1213,Z1213⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5678 u100 100) u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z3032 57),(R Z6915 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4467,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1471 u31 31),Z5237,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2433,(R Z5854 u114 114),Z2433,Z2433⟩,⟨Z3498,(R Z7124 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,Z7490,(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z4722 u124 124),Z940,Z940⟩,⟨Z1805,Z5385,Z1805,Z1805⟩,⟨(R Z2743 u54 54),(R Z6614 u44 44),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4098 u114 114),(R Z7806 u52 52),(R u71 Z325 71)⟩,⟨Z1093,(R Z4993 u100 100),Z1093,Z1093⟩,⟨(R u71 Z2010 71),(R Z5593 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2911,Z6833,Z2911,Z2911⟩⟩,⟨⟨(R Z487 u76 76),Z4287,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1232,(R (R Z5132 u100 100) u114 114),Z1232,Z1232⟩,⟨Z2217,(R (R Z5705 u100 100) u124 124),Z2217,Z2217⟩,⟨(R (R Z3233 u31 31) u64 64),Z6952,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4503 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R Z5266 u124 124),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5958,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z7194,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R Z7268 u44 44),(R u1 Z11 1)⟩,⟨(R Z807 u76 76),Z4570,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u28 Z1623 28),Z5330,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2551 121),Z6042,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R Z7576 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z984 28),(R Z4925 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1900,(R Z5417 u124 124),Z1900,Z1900⟩,⟨(R u126 Z2818 126),Z6733,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4166 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5037,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z5638 u114 114),Z2055,Z2055⟩,⟨(R u57 Z2945 57),(R Z6878 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4370,Z599,Z599⟩,⟨Z1313,(R Z5188 u124 124),Z1313,Z1313⟩,⟨(R (R Z2289 u100 100) u124 124),Z5770,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3353,Z7024,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7326,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4654,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5349,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6210,Z2642,Z2642⟩⟩,⟨⟨Z288,Z3873,Z7635,Z288⟩,⟨(R Z1022 u92 92),(R Z4946 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1947 u54 54),(R Z5545 u114 114),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2856,Z6773,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z418 65),Z4202,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5060,Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R (R Z5661 u100 100) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6898,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z666,(R Z4448 u114 114),Z666,Z666⟩,⟨(R u28 Z1409 28),Z5222,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2408,Z5810,Z2408,Z2408⟩,⟨Z3445,Z7082,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7438,(R u65 Z62 65)⟩,⟨Z901,(R Z4691 u114 114),Z901,Z901⟩,⟨(R Z1760 u100 100),Z5369,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,(R Z6394 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z310 7),(R Z3966 u124 124),(R Z7687 u52 52),(R u7 Z310 7)⟩,⟨Z1073,(R Z4979 u100 100),Z1073,Z1073⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨Z2876,Z6811,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z456 12),Z4260,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1220,Z5114,Z1220,Z1220⟩,⟨Z2171,(R (R Z5691 u100 100) u124 124),Z2171,Z2171⟩,⟨(R u121 Z3058 121),Z6925,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4478 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1487 95),(R Z5245 u124 124),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u109 Z2439 109),(R Z5859 u114 114),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z945 91),(R Z4732 u124 124),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1815 u100 100),(R Z5397 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2749,(R Z6675 u44 44),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z329 71),Z4103,(R Z7817 u52 52),(R u71 Z329 71)⟩,⟨(R Z1102 u54 54),(R Z5001 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2018 71),(R Z5597 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2920,Z6858,Z2920,Z2920⟩⟩,⟨⟨Z491,(R Z4292 u114 114),Z491,Z491⟩,⟨(R u57 Z1242 57),(R Z5137 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,(R Z5715 u124 124),Z2222,Z2222⟩,⟨Z3254,Z6958,Z3254,Z3254⟩⟩,⟨⟨Z758,(R (R Z4508 u100 100) u124 124),Z758,Z758⟩,⟨(R u95 (R u91 Z1584 91) 95),Z5276,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨Z2498,Z5974,Z2498,Z2498⟩,⟨Z3564,(R Z7198 u44 44),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z7278,(R u1 Z16 1)⟩,⟨Z811,(R Z4582 u124 124),Z811,Z811⟩,⟨Z1659,Z5336,Z1659,Z1659⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6095 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3831,Z7605,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1000,(R Z4931 u114 114),Z1000,Z1000⟩,⟨(R u109 Z1908 109),(R Z5515 u114 114),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2827,Z6743,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z365 71),Z4176,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5041,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z5643,Z2070,Z2070⟩,⟨(R u121 Z2949 121),Z6884,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z631,Z4403,Z631,Z631⟩,⟨(R Z1339 u94 94),Z5194,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5778 u114 114),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3373,(R Z7029 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7337,(R u65 Z32 65)⟩,⟨Z875,(R Z4666 u124 124),Z875,Z875⟩,⟨Z1715,(R Z5353 u100 100),Z1715,Z1715⟩,⟨Z2646,Z6247,Z2646,Z2646⟩⟩,⟨⟨Z292,Z3877,Z7661,Z292⟩,⟨Z1032,(R Z4950 u124 124),Z1032,Z1032⟩,⟨Z1951,Z5550,Z1951,Z1951⟩,⟨Z2860,Z6787,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z427 65),Z4211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1200,Z5074,Z1200,Z1200⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5667 u100 100),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6903,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z677 u46 46),Z4455,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5228,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2423 u45 45),(R Z5840 u114 114),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3452,(R Z7093 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R Z7470 u44 44),(R u65 Z66 65)⟩,⟨Z911,(R Z4703 u124 124),Z911,Z911⟩,⟨(R (R Z1764 u100 100) u114 114),Z5375,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6470,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z316 7),Z4060,(R Z7719 u44 44),(R u7 Z316 7)⟩,⟨Z1077,Z4984,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5583,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6816 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z465,(R Z4266 u100 100),Z465,Z465⟩,⟨Z1224,Z5120,Z1224,Z1224⟩,⟨(R Z2187 u110 110),(R (R Z5697 u100 100) u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6932,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4488 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1509 62),(R Z5249 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2444,(R Z5864 u124 124),Z2444,Z2444⟩,⟨Z3521,Z7158,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3789,Z7516,(R u12 Z158 12)⟩,⟨(R u91 Z958 91),Z4908,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1822,(R Z5404 u114 114),Z1822,Z1822⟩,⟨Z2761,(R Z6698 u44 44),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),(R Z4114 u124 124),(R (R Z7828 u44 44) u52 52),(R u71 Z333 71)⟩,⟨Z1109,Z5009,Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z5604,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2928 u128 128),Z6863,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z519 u27 27),Z4299,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1271 121),Z5144,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R Z5739 u114 114),Z2226,Z2226⟩,⟨(R (R Z3258 u125 125) u128 128),Z6975,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z774,Z4516,Z774,Z774⟩,⟨(R u95 Z1589 95),(R Z5298 u114 114),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R Z2505 u128 128),Z6002,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3570,Z7207,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R Z7287 u44 44),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4599 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1675 1),(R Z5340 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,Z6126,Z2629,Z2629⟩⟩,⟨⟨Z247,Z3858,Z7613,Z247⟩,⟨Z1009,(R Z4935 u124 124),Z1009,Z1009⟩,⟨Z1920,(R (R Z5530 u100 100) u124 124),Z1920,Z1920⟩,⟨Z2836,Z6749,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z369 71),(R Z4183 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5046 u114 114),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2077 u100 100),Z5649,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4416 u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z5198,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u109 Z2339 109),Z5785,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3384,Z7048,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R Z7384 u44 44),(R u1 Z36 1)⟩,⟨Z883,(R Z4674 u114 114),Z883,Z883⟩,⟨Z1724,(R Z5360 u100 100),Z1724,Z1724⟩,⟨Z2655,Z6294,Z2655,Z2655⟩⟩,⟨⟨Z296,Z3881,Z7666,Z296⟩,⟨Z1053,Z4968,Z1053,Z1053⟩,⟨Z1962,(R Z5566 u114 114),Z1962,Z1962⟩,⟨Z2865,Z6793,Z2865,Z2865⟩⟩,⟨⟨Z436,(R Z4231 u114 114),Z436,Z436⟩,⟨Z1207,Z5081,Z1207,Z1207⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5673 u100 100),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3020 57),Z6910,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,(R Z4462 u124 124),Z683,Z683⟩,⟨Z1455,(R Z5233 u124 124),Z1455,Z1455⟩,⟨(R u109 Z2429 109),(R Z5848 u124 124),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3458,Z7112,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7478,(R u65 Z70 65)⟩,⟨(R Z915 u114 114),(R Z4714 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1788,Z5379,Z1788,Z1788⟩,⟨Z2719,Z6510,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),Z4083,(R (R Z7728 u44 44) u52 52),(R u71 Z320 71)⟩,⟨Z1082,(R Z4989 u124 124),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5588 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2905,Z6823,Z2905,Z2905⟩⟩,⟨⟨Z483,Z4274,Z483,Z483⟩,⟨Z1228,(R Z5127 u100 100),Z1228,Z1228⟩,⟨Z2207,(R Z5701 u100 100),Z2207,Z2207⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6946,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4495 u100 100),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u62 Z1516 62),(R Z5257 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2463,Z5870,Z2463,Z2463⟩,⟨Z3531,(R Z7167 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z179,Z3806,(R Z7555 u52 52),Z179⟩,⟨Z971,(R Z4915 u114 114),Z971,Z971⟩,⟨(R (R Z1842 u44 44) u52 52),Z5408,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2769 u125 125),Z6717,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4123,(R Z7848 u52 52),(R u7 Z337 7)⟩,⟨Z1118,Z5016,Z1118,Z1118⟩,⟨Z2035,(R Z5615 u124 124),Z2035,Z2035⟩,⟨(R u57 Z2935 57),Z6869,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4305 u124 124),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1279 121),Z5160,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R Z5745 u124 124),Z2234,Z2234⟩,⟨Z3321,(R Z6980 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z788,Z4540,Z788,Z788⟩,⟨(R u95 Z1594 95),(R Z5305 u124 124),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u57 Z2512 57),Z6018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z7227,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7265,(R u1 Z4 1)⟩,⟨Z804,Z4563,Z804,Z804⟩,⟨Z1606,Z5327,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6038,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3824,Z7570,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z978 28),Z4921,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1895 u45 45),Z5414,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z2807 126),Z6726,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4140,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R Z5027 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R Z5632 u114 114),Z2052,Z2052⟩,⟨(R u57 Z2942 57),(R Z6874 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4310,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1300 28),(R (R Z5181 u114 114) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2240,(R Z5752 u124 124),Z2240,Z2240⟩,⟨Z3341,(R Z7018 u44 44),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7301,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4650 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5346 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z6155 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z284,Z3863,(R Z7623 u44 44),Z284⟩,⟨Z1019,Z4941,Z1019,Z1019⟩,⟨Z1937,Z5539,Z1937,Z1937⟩,⟨Z2853,(R Z6760 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z398 1),Z4192,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5056 u124 124),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2082 u100 100),(R Z5658 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4430,Z657,Z657⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5205,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5805 u114 114) u124 124),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3415,Z7068,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R Z7409 u52 52),(R u1 Z42 1)⟩,⟨Z891,(R (R Z4686 u114 114) u124 124),Z891,Z891⟩,⟨Z1743,Z5366,Z1743,Z1743⟩,⟨Z2662,(R Z6342 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z306 7),Z3886,(R Z7674 u44 44),(R u7 Z306 7)⟩,⟨Z1067,Z4976,Z1067,Z1067⟩,⟨(R Z1974 u110 110),(R Z5574 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2873,(R Z6804 u52 52),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z452 12),(R Z4248 u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1215,(R Z5086 u124 124),Z1215,Z1215⟩,⟨(R Z2161 u46 46),(R Z5688 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3055 121),Z6918,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4472 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1472,(R Z5241 u114 114),Z1472,Z1472⟩,⟨Z2434,(R (R Z5855 u114 114) u124 124),Z2434,Z2434⟩,⟨Z3500,(R Z7126 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,Z7493,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u27 27),(R Z4724 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,Z5386,Z1808,Z1808⟩,⟨(R Z2744 u54 54),(R Z6622 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4099 u114 114),(R Z7808 u44 44),(R u71 Z326 71)⟩,⟨(R Z1098 u54 54),(R Z4995 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2012 71),(R Z5594 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,(R Z6835 u44 44),Z2914,Z2914⟩⟩,⟨⟨(R Z488 u76 76),(R Z4289 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1233,(R Z5134 u100 100),Z1233,Z1233⟩,⟨Z2219,(R Z5706 u100 100),Z2219,Z2219⟩,⟨(R (R Z3234 u31 31) u64 64),Z6953,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4504 u100 100),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1581 95),(R Z5271 u114 114),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2485,Z5962,Z2485,Z2485⟩,⟨Z3547,Z7195,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7273,(R u1 Z13 1)⟩,⟨Z808,Z4571,Z808,Z808⟩,⟨(R (R Z1630 u31 31) u64 64),Z5331,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2556 u114 114),Z6043,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,Z7582,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z987 28),Z4926,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1902 109),(R Z5509 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2821 u114 114),Z6740,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4167 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5038,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z5639 u114 114),Z2058,Z2058⟩,⟨(R u57 Z2946 57),(R (R Z6879 u44 44) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z602,Z4371,Z602,Z602⟩,⟨Z1322,(R Z5190 u124 124),Z1322,Z1322⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5772 u124 124),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3357,(R Z7025 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7332,(R u65 Z29 65)⟩,⟨Z859,Z4655,Z859,Z859⟩,⟨(R u65 Z1704 65),(R Z5350 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R Z6218 u44 44),Z2643,Z2643⟩⟩,⟨⟨Z289,Z3874,Z7637,Z289⟩,⟨Z1023,Z4947,Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z5547,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2857,(R Z6775 u44 44),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),Z4203,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1193,Z5070,Z1193,Z1193⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5663 u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6899 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z674 u46 46),Z4450,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5223 u100 100),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2409,(R Z5812 u124 124),Z2409,Z2409⟩,⟨Z3446,Z7083,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,(R Z7442 u52 52),(R u65 Z63 65)⟩,⟨Z902,Z4695,Z902,Z902⟩,⟨(R (R Z1761 u100 100) u114 114),Z5370,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2699,(R Z6395 u52 52),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z312 7),Z4053,Z7706,(R u7 Z312 7)⟩,⟨Z1074,Z4980,Z1074,Z1074⟩,⟨(R u7 Z1981 7),(R Z5579 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2877,Z6812,Z2877,Z2877⟩⟩,⟨⟨Z457,Z4262,Z457,Z457⟩,⟨Z1221,Z5116,Z1221,Z1221⟩,⟨Z2177,(R (R Z5693 u100 100) u114 114),Z2177,Z2177⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6926,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4479 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5246,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2440 109),(R (R Z5860 u114 114) u124 124),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3506,(R Z7148 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,Z7507,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z948 91),Z4904,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1816 u100 100),Z5399,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2755,(R Z6682 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z330 71),Z4105,(R Z7821 u52 52),(R u71 Z330 71)⟩,⟨Z1103,Z5005,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2923,(R Z6859 u44 44),Z2923,Z2923⟩⟩,⟨⟨(R Z492 u76 76),Z4295,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5138,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2223,(R Z5732 u114 114),Z2223,Z2223⟩,⟨(R u95 Z3255 95),Z6959,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u12 Z765 12),(R Z4510 u100 100),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z5279 u114 114),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5978,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3566,(R Z7200 u52 52),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,(R Z7279 u44 44),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4583 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5337,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),Z6115,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,Z7606,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1003,Z4932,Z1003,Z1003⟩,⟨Z1909,Z5516,Z1909,Z1909⟩,⟨Z2830,(R Z6744 u44 44),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),Z4178,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5043 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z5645 u124 124),Z2071,Z2071⟩,⟨(R u121 Z2951 121),Z6885,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4407,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5195,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z5779,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3375,(R Z7036 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3679,Z7338,(R u65 Z33 65)⟩,⟨Z877,(R Z4667 u124 124),Z877,Z877⟩,⟨Z1717,(R Z5354 u100 100),Z1717,Z1717⟩,⟨Z2647,Z6270,Z2647,Z2647⟩⟩,⟨⟨Z293,Z3878,Z7662,Z293⟩,⟨Z1044,Z4951,Z1044,Z1044⟩,⟨Z1953,Z5556,Z1953,Z1953⟩,⟨Z2862,Z6788,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z428 65),Z4215,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1203,Z5075,Z1203,Z1203⟩,⟨(R u121 Z2123 121),(R Z5668 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6905,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z678 u46 46),Z4458,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5229 u114 114),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2425 u45 45),(R (R Z5841 u114 114) u124 124),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3454,Z7101,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7474,(R u65 Z67 65)⟩,⟨(R Z912 u114 114),(R Z4704 u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1765,(R Z5376 u114 114),Z1765,Z1765⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6471,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),Z4065,Z7720,(R u7 Z317 7)⟩,⟨Z1078,(R Z4985 u114 114),Z1078,Z1078⟩,⟨(R u7 Z1990 7),(R Z5584 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6818,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,(R Z4267 u100 100),Z472,Z472⟩,⟨Z1225,(R Z5121 u114 114),Z1225,Z1225⟩,⟨(R Z2188 u110 110),(R Z5698 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6934,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4491 u100 100) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1510 62),(R Z5251 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2446,(R Z5866 u124 124),Z2446,Z2446⟩,⟨Z3524,(R Z7159 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3801,Z7517,(R u12 Z159 12)⟩,⟨(R u91 Z961 91),Z4910,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1825,(R Z5405 u114 114),Z1825,Z1825⟩,⟨Z2764,Z6705,Z2764,Z2764⟩⟩,⟨⟨Z334,(R Z4115 u124 124),(R Z7832 u52 52),Z334⟩,⟨Z1112,(R Z5010 u124 124),Z1112,Z1112⟩,⟨Z2024,(R Z5606 u124 124),Z2024,Z2024⟩,⟨(R Z2929 u128 128),(R Z6865 u44 44),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u91 Z535 91),Z4300,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5146 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2230,(R Z5740 u114 114),Z2230,Z2230⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z776 12),(R Z4531 u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u95 (R u91 Z1590 91) 95),(R Z5299 u114 114),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6006,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3581,Z7209,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R (R Z7288 u44 44) u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4603,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5341,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2630,Z6142,Z2630,Z2630⟩⟩,⟨⟨Z267,Z3859,(R Z7614 u44 44),Z267⟩,⟨Z1012,Z4936,Z1012,Z1012⟩,⟨Z1924,(R Z5531 u100 100),Z1924,Z1924⟩,⟨Z2840,Z6756,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z370 71),(R Z4184 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5049 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R Z5650 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,Z4419,Z646,Z646⟩,⟨(R u95 (R u91 Z1385 91) 95),Z5199,(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5786 u124 124),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3385,(R Z7049 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7387,(R u1 Z38 1)⟩,⟨Z884,(R Z4675 u114 114),Z884,Z884⟩,⟨Z1725,(R (R Z5361 u100 100) u124 124),Z1725,Z1725⟩,⟨Z2656,Z6299,Z2656,Z2656⟩⟩,⟨⟨Z297,Z3882,Z7667,Z297⟩,⟨Z1054,Z4969,Z1054,Z1054⟩,⟨Z1966,(R Z5570 u124 124),Z1966,Z1966⟩,⟨Z2866,Z6794,Z2866,Z2866⟩⟩,⟨⟨Z440,Z4235,Z440,Z440⟩,⟨Z1209,(R Z5082 u114 114),Z1209,Z1209⟩,⟨Z2136,(R (R Z5674 u100 100) u114 114),Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z6911,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,(R Z4463 u124 124),Z689,Z689⟩,⟨Z1464,Z5234,Z1464,Z1464⟩,⟨(R u109 Z2430 109),(R Z5850 u124 124),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3489,(R Z7114 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R Z7483 u44 44),(R u65 Z71 65)⟩,⟨(R Z916 u114 114),(R Z4715 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1789,(R Z5380 u124 124),Z1789,Z1789⟩,⟨Z2735,(R Z6518 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4084,(R Z7732 u52 52),(R u71 Z321 71)⟩,⟨Z1084,Z4990,Z1084,Z1084⟩,⟨(R u7 Z1996 7),(R Z5589 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2907,Z6824,Z2907,Z2907⟩⟩,⟨⟨Z484,Z4276,Z484,Z484⟩,⟨Z1229,(R Z5128 u100 100),Z1229,Z1229⟩,⟨(R Z2210 u44 44),(R Z5702 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3204 126),Z6947,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4496 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1518 62),Z5258,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5871 u124 124),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3533,(R (R Z7168 u44 44) u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3808,Z7556,(R Z188 u76 76)⟩,⟨(R u28 Z972 28),Z4917,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5410 u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2770 u125 125),Z6719,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4124,(R (R Z7849 u44 44) u52 52),(R u7 Z338 7)⟩,⟨Z1121,Z5017,Z1121,Z1121⟩,⟨Z2041,Z5620,Z2041,Z2041⟩,⟨(R u57 Z2938 57),(R Z6870 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4306 u124 124),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1280 121),(R Z5163 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z5746,Z2236,Z2236⟩,⟨Z3322,Z6981,Z3322,Z3322⟩⟩,⟨⟨Z794,(R Z4546 u124 124),Z794,Z794⟩,⟨(R u95 Z1595 95),(R Z5308 u124 124),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R u57 Z2515 57),(R Z6022 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,Z7232,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7266,(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R Z4567 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u28 Z1617 28),(R Z5328 u100 100),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u121 Z2548 121),Z6039,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3825,Z7572,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z981 28),Z4923,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1897 u45 45),(R Z5415 u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2812 126),(R Z6727 u44 44),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4142 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),Z5028,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2053,Z5634,Z2053,Z2053⟩,⟨(R u57 Z2943 57),Z6875,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4311,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1302 28),(R Z5182 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2241,Z5756,Z2241,Z2241⟩,⟨Z3351,Z7022,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7308,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4651 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),Z5347,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R Z6162 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z286,Z3866,(R (R Z7628 u44 44) u52 52),Z286⟩,⟨(R Z1020 u92 92),Z4942,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5541,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2854,(R Z6762 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z401 1),Z4199,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1174 71),Z5057,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5659 u100 100),Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z6896,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z663,(R Z4446 u114 114),Z663,Z663⟩,⟨(R u28 Z1407 28),(R Z5206 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2401,(R Z5806 u114 114),Z2401,Z2401⟩,⟨Z3427,Z7076,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7417,(R u1 Z43 1)⟩,⟨Z892,(R (R Z4687 u114 114) u124 124),Z892,Z892⟩,⟨Z1756,(R Z5367 u114 114),Z1756,Z1756⟩,⟨Z2663,Z6370,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z308 7),(R Z3927 u100 100),Z7675,(R u7 Z308 7)⟩,⟨Z1070,(R Z4977 u124 124),Z1070,Z1070⟩,⟨(R Z1975 u110 110),(R (R Z5575 u114 114) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2874,Z6807,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z453 12),Z4251,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1217,Z5087,Z1217,Z1217⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5689 u100 100),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z3056 121),Z6919,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4474 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u95 Z1484 95),Z5242,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2435,(R Z5856 u114 114),Z2435,Z2435⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,Z7495,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u27 27),Z4726,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1813 u100 100),(R Z5388 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2746,Z6649,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z327 71),(R Z4100 u114 114),(R Z7810 u52 52),(R u71 Z327 71)⟩,⟨(R Z1100 u54 54),(R Z4999 u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2013 71),(R Z5595 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2916,(R Z6837 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R Z489 u76 76),(R Z4290 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1234,(R Z5135 u100 100),Z1234,Z1234⟩,⟨Z2220,(R (R Z5707 u100 100) u124 124),Z2220,Z2220⟩,⟨(R (R Z3235 u31 31) u64 64),Z6954,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4506 u100 100) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 Z1582 95),Z5273,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2487,Z5966,Z2487,Z2487⟩,⟨Z3550,Z7196,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R Z7274 u44 44),(R u1 Z14 1)⟩,⟨(R Z809 u76 76),Z4575,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u95 Z1640 95),Z5333,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2570,(R Z6086 u44 44),Z2570,Z2570⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R Z7586 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,Z4927,Z997,Z997⟩,⟨Z1903,Z5510,Z1903,Z1903⟩,⟨Z2825,Z6741,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4168 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5039,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R (R Z5641 u114 114) u124 124),Z2059,Z2059⟩,⟨(R u57 Z2947 57),(R Z6880 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4383,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5191,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5775 u114 114),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,Z7335,(R u65 Z30 65)⟩,⟨Z864,Z4658,Z864,Z864⟩,⟨Z1706,Z5351,Z1706,Z1706⟩,⟨Z2644,Z6229,Z2644,Z2644⟩⟩,⟨⟨Z290,Z3875,(R Z7641 u52 52),Z290⟩,⟨Z1027,Z4948,Z1027,Z1027⟩,⟨(R (R Z1949 u46 46) u54 54),Z5548,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,Z6785,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z422 65),Z4204,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,(R Z5071 u124 124),Z1195,Z1195⟩,⟨(R u121 Z2117 121),(R Z5665 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6900,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z675 u46 46),Z4451,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5224,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2411,(R Z5814 u124 124),Z2411,Z2411⟩,⟨Z3449,Z7084,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R Z7464 u44 44),(R u65 Z64 65)⟩,⟨Z904,Z4699,Z904,Z904⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5371 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6426,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z314 7),Z4055,Z7712,(R u7 Z314 7)⟩,⟨Z1075,Z4981,Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z5581,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z6813,Z2878,Z2878⟩⟩,⟨⟨Z458,Z4263,Z458,Z458⟩,⟨Z1222,Z5117,Z1222,Z1222⟩,⟨(R Z2183 u110 110),(R (R Z5694 u100 100) u114 114),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6929,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4480 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1504 62),(R Z5247 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2441 109),(R Z5861 u114 114),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3517,(R Z7150 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3786,Z7509,Z141⟩,⟨Z950,Z4905,Z950,Z950⟩,⟨Z1817,(R Z5401 u124 124),Z1817,Z1817⟩,⟨Z2757,(R (R Z6694 u44 44) u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),Z4107,(R Z7823 u44 44),(R u71 Z331 71)⟩,⟨Z1106,(R Z5006 u114 114),Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z5601,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2925 u128 128),Z6860,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u12 Z497 12),Z4297,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u121 Z1268 121),Z5141,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z5735,Z2224,Z2224⟩,⟨(R u95 Z3256 95),Z6965,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4511 u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z5295,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5986,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3568,Z7203,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7280,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4584 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5338 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6118,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,Z7607,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1006,Z4933,Z1006,Z1006⟩,⟨(R u109 Z1911 109),Z5517,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2833,(R Z6746 u52 52),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z367 71),(R Z4181 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5044 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z5646,Z2072,Z2072⟩,⟨(R u121 Z2952 121),Z6886,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4414 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5196 u100 100),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R u109 Z2334 109),(R Z5781 u124 124),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3378,Z7038,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7347,(R u65 Z34 65)⟩,⟨Z879,(R Z4668 u124 124),Z879,Z879⟩,⟨Z1720,(R (R Z5357 u100 100) u114 114),Z1720,Z1720⟩,⟨Z2649,Z6271,Z2649,Z2649⟩⟩,⟨⟨Z294,Z3879,(R Z7663 u44 44),Z294⟩,⟨Z1046,Z4966,Z1046,Z1046⟩,⟨Z1954,(R Z5557 u124 124),Z1954,Z1954⟩,⟨Z2863,(R Z6789 u44 44),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z430 65),Z4227,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1205,Z5077,Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R Z5669 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z6906,Z3018,Z3018⟩⟩,⟨⟨Z679,Z4460,Z679,Z679⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5230,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2426,(R Z5845 u124 124),Z2426,Z2426⟩,⟨Z3455,(R Z7103 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R Z7475 u44 44),(R u65 Z68 65)⟩,⟨(R Z913 u114 114),Z4707,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1773,Z5377,Z1773,Z1773⟩,⟨(R (R Z2717 u100 100) u124 124),Z6489,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z318 71),Z4070,(R Z7721 u52 52),(R u71 Z318 71)⟩,⟨Z1079,Z4986,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5586 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6821,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z473,Z4271,Z473,Z473⟩,⟨Z1226,(R Z5125 u124 124),Z1226,Z1226⟩,⟨Z2189,(R Z5699 u100 100),Z2189,Z2189⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6939,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4492 u100 100) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1513 62),(R Z5253 u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2452,(R Z5868 u124 124),Z2452,Z2452⟩,⟨Z3527,Z7160,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3803,(R Z7520 u52 52),(R u12 Z161 12)⟩,⟨Z966,Z4911,Z966,Z966⟩,⟨Z1831,(R (R Z5406 u114 114) u124 124),Z1831,Z1831⟩,⟨(R Z2766 u125 125),(R Z6709 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4116 u124 124),(R Z7833 u44 44),(R u7 Z335 7)⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨Z2030,(R Z5611 u114 114),Z2030,Z2030⟩,⟨(R Z2930 u128 128),Z6866,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u91 Z538 91),Z4301,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5151 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2232,(R (R Z5741 u114 114) u124 124),Z2232,Z2232⟩,⟨Z3318,Z6977,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z777 12),Z4535,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R (R Z5301 u114 114) u124 124),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2507,Z6010,Z2507,Z2507⟩,⟨Z3582,Z7221,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7289 u44 44),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4607,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5342,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6146,Z2632,Z2632⟩⟩,⟨⟨Z268,Z3860,Z7618,Z268⟩,⟨Z1015,Z4938,Z1015,Z1015⟩,⟨Z1925,Z5532,Z1925,Z1925⟩,⟨Z2848,Z6757,Z2848,Z2848⟩⟩,⟨⟨Z386,Z4186,Z386,Z386⟩,⟨(R u71 Z1167 71),(R Z5052 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),(R Z5652 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,(R Z4422 u100 100),Z652,Z652⟩,⟨(R u95 (R u91 Z1386 91) 95),Z5201,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z5788 u124 124),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3386,(R Z7051 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7399,(R u1 Z39 1)⟩,⟨Z885,(R Z4679 u114 114),Z885,Z885⟩,⟨Z1726,(R Z5362 u100 100),Z1726,Z1726⟩,⟨Z2659,Z6318,Z2659,Z2659⟩⟩,⟨⟨Z298,Z3883,Z7668,Z298⟩,⟨Z1056,Z4972,Z1056,Z1056⟩,⟨Z1969,Z5571,Z1969,Z1969⟩,⟨Z2868,Z6795,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z441 12),Z4239,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1210,Z5083,Z1210,Z1210⟩,⟨Z2145,(R Z5675 u100 100),Z2145,Z2145⟩,⟨(R u57 Z3029 57),Z6912,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4464 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1469 u31 31),(R Z5235 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u109 Z2431 109),(R Z5852 u124 124),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3491,(R Z7116 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R (R Z7484 u44 44) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4716 u124 124),Z917,Z917⟩,⟨Z1790,Z5381,Z1790,Z1790⟩,⟨(R Z2740 u54 54),(R Z6527 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),Z4094,(R Z7799 u44 44),(R u71 Z322 71)⟩,⟨Z1087,(R Z4991 u100 100),Z1087,Z1087⟩,⟨(R u7 Z1997 7),(R Z5591 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,(R Z6825 u44 44),Z2908,Z2908⟩⟩,⟨⟨Z485,Z4278,Z485,Z485⟩,⟨Z1230,(R Z5129 u100 100),Z1230,Z1230⟩,⟨(R Z2212 u44 44),(R (R Z5703 u100 100) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6948,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4499 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1519 62),Z5264,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5872 u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3534,Z7173,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3809,(R Z7559 u52 52),(R (R Z189 u76 76) u100 100)⟩,⟨Z973,Z4918,Z973,Z973⟩,⟨Z1871,Z5411,Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z6720,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4126,(R (R Z7851 u44 44) u52 52),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5018,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z5621,Z2042,Z2042⟩,⟨(R u57 Z2939 57),Z6871,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4307 u124 124),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1288,Z5175,Z1288,Z1288⟩,⟨Z2237,(R Z5748 u124 124),Z2237,Z2237⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨Z798,(R Z4548 u124 124),Z798,Z798⟩,⟨(R u95 (R u91 Z1597 91) 95),Z5309,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨(R u57 Z2516 57),Z6029,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,(R Z7234 u44 44),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7267,(R u1 Z7 1)⟩,⟨(R Z806 u76 76),(R Z4568 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u28 Z1618 28),Z5329,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 Z2550 121),Z6041,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z194,Z3826,Z7573,Z194⟩,⟨Z982,Z4924,Z982,Z982⟩,⟨(R u109 Z1899 109),Z5416,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2813 126),Z6731,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4144 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5036 u114 114),Z1129,Z1129⟩,⟨Z2054,(R Z5636 u124 124),Z2054,Z2054⟩,⟨(R u57 Z2944 57),(R Z6876 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4312,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1305,(R Z5185 u124 124),Z1305,Z1305⟩,⟨Z2269,(R Z5759 u124 124),Z2269,Z2269⟩,⟨Z3352,(R Z7023 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,Z7314,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z4652 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z5348,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6174,Z2640,Z2640⟩⟩,⟨⟨Z287,Z3868,(R Z7632 u52 52),Z287⟩,⟨(R Z1021 u92 92),Z4945,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1946 u46 46),Z5544,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2855,Z6767,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5059,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2086 57),(R Z5660 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2965,(R Z6897 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z664,(R Z4447 u114 114),Z664,Z664⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5207,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2407,(R Z5809 u124 124),Z2407,Z2407⟩,⟨Z3443,(R Z7078 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7428,(R u1 Z44 1)⟩,⟨Z895,(R (R Z4688 u114 114) u124 124),Z895,Z895⟩,⟨(R (R Z1759 u100 100) u114 114),Z5368,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2664,(R Z6386 u44 44),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z309 7),Z3955,(R Z7676 u52 52),(R u7 Z309 7)⟩,⟨Z1072,Z4978,Z1072,Z1072⟩,⟨(R Z1976 u110 110),(R Z5576 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2875,Z6810,Z2875,Z2875⟩⟩,⟨⟨(R u12 Z454 12),Z4259,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1219,(R Z5113 u124 124),Z1219,Z1219⟩,⟨Z2166,(R Z5690 u100 100),Z2166,Z2166⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6920,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z705,(R Z4476 u100 100),Z705,Z705⟩,⟨(R u95 Z1485 95),Z5243,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u109 Z2438 109),(R (R Z5858 u114 114) u124 124),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R Z7499 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z943 u27 27),(R Z4730 u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1814 u100 100),Z5389,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2748,(R Z6674 u44 44),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z328 71),Z4102,(R (R Z7813 u44 44) u52 52),(R u71 Z328 71)⟩,⟨(R Z1101 u54 54),(R (R Z5000 u100 100) u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2016 71),(R (R Z5596 u100 100) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2917,Z6857,Z2917,Z2917⟩⟩,⟨⟨(R Z490 u76 76),(R Z4291 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1235,(R (R Z5136 u100 100) u124 124),Z1235,Z1235⟩,⟨Z2221,Z5713,Z2221,Z2221⟩,⟨(R Z3237 u31 31),(R Z6957 u52 52),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4507 u100 100) u124 124),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 Z1583 95),(R Z5275 u124 124),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2489,Z5970,Z2489,Z2489⟩,⟨Z3563,Z7197,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z7275,(R u1 Z15 1)⟩,⟨(R Z810 u76 76),Z4580,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5334 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6094 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,Z7587,(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,Z4930,Z999,Z999⟩,⟨(R u109 Z1905 109),Z5511,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2826,Z6742,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),Z4170,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5040 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5642 u114 114),Z2064,Z2064⟩,⟨(R u57 Z2948 57),(R Z6883 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4399 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5192 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5777 u114 114) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3372,(R Z7027 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7336,(R u65 Z31 65)⟩,⟨Z871,Z4659,Z871,Z871⟩,⟨Z1712,(R Z5352 u100 100),Z1712,Z1712⟩,⟨Z2645,Z6246,Z2645,Z2645⟩⟩,⟨⟨Z291,Z3876,Z7660,Z291⟩,⟨Z1030,Z4949,Z1030,Z1030⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5549 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2859,Z6786,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R Z4207 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5072,Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R (R Z5666 u100 100) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6901,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z676 u46 46),Z4454,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1412 28),Z5225,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2420,(R Z5816 u124 124),Z2420,Z2420⟩,⟨Z3451,Z7089,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7468,(R u65 Z65 65)⟩,⟨Z907,(R Z4702 u124 124),Z907,Z907⟩,⟨(R Z1763 u114 114),Z5372,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6434 u44 44),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z315 7),Z4058,Z7718,(R u7 Z315 7)⟩,⟨Z1076,Z4982,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5582 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,(R Z6814 u44 44),Z2888,Z2888⟩⟩,⟨⟨Z459,Z4264,Z459,Z459⟩,⟨Z1223,Z5118,Z1223,Z1223⟩,⟨(R Z2185 u110 110),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6931,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4487 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1507 62),(R Z5248 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2443 109),(R (R Z5862 u114 114) u124 124),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3519,Z7153,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3787,(R Z7510 u52 52),(R u12 Z156 12)⟩,⟨(R u91 Z952 91),Z4907,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1819,Z5402,Z1819,Z1819⟩,⟨Z2758,(R (R Z6695 u44 44) u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),Z4111,(R Z7825 u52 52),(R u71 Z332 71)⟩,⟨Z1108,Z5008,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5602 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2926 u128 128),(R Z6861 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u12 Z500 12),Z4298,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u121 Z1270 121),(R Z5142 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R Z5736 u124 124),Z2225,Z2225⟩,⟨(R u95 Z3257 95),Z6974,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4512 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u95 Z1588 95),(R Z5296 u124 124),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5998,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3569,Z7204,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7285 u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4587,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5339,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6122,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,Z7612,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1008,Z4934,Z1008,Z1008⟩,⟨(R u109 Z1914 109),(R Z5519 u124 124),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2834,Z6748,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z368 71),(R Z4182 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5045 u114 114) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z5648 u124 124),Z2076,Z2076⟩,⟨(R u121 Z2953 121),Z6887,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4415 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z5197,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u109 Z2336 109),(R Z5784 u124 124),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3382,Z7047,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7377,Z35⟩,⟨Z882,Z4671,Z882,Z882⟩,⟨Z1723,(R Z5359 u100 100),Z1723,Z1723⟩,⟨Z2651,Z6275,Z2651,Z2651⟩⟩,⟨⟨Z295,Z3880,(R Z7665 u52 52),Z295⟩,⟨Z1047,(R Z4967 u100 100),Z1047,Z1047⟩,⟨Z1957,Z5558,Z1957,Z1957⟩,⟨Z2864,(R Z6791 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z431 65),(R Z4230 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1206,Z5078,Z1206,Z1206⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5670 u100 100) u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3019 57),Z6909,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z680,(R Z4461 u124 124),Z680,Z680⟩,⟨Z1447,Z5231,Z1447,Z1447⟩,⟨(R u109 Z2428 109),Z5846,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3456,(R Z7105 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7476,(R u65 Z69 65)⟩,⟨(R Z914 u114 114),Z4711,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1787,Z5378,Z1787,Z1787⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6502,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z319 71),Z4082,(R Z7723 u44 44),(R u71 Z319 71)⟩,⟨Z1081,Z4987,Z1081,Z1081⟩,⟨(R u7 Z1993 7),(R Z5587 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6822,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z476,Z4273,Z476,Z476⟩,⟨Z1227,Z5126,Z1227,Z1227⟩,⟨Z2200,(R (R Z5700 u100 100) u124 124),Z2200,Z2200⟩,⟨(R u62 Z3183 62),Z6940,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4494 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1515 62),(R (R Z5256 u100 100) u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2454,(R Z5869 u124 124),Z2454,Z2454⟩,⟨Z3530,(R Z7163 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z164,Z3805,Z7552,Z164⟩,⟨Z970,Z4914,Z970,Z970⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5407 u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2767 u125 125),Z6713,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4119,(R (R Z7844 u44 44) u52 52),(R u7 Z336 7)⟩,⟨Z1115,(R Z5015 u114 114),Z1115,Z1115⟩,⟨Z2031,Z5613,Z2031,Z2031⟩,⟨(R u57 Z2933 57),(R Z6867 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4303,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5155 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2233,Z5743,Z2233,Z2233⟩,⟨Z3319,Z6979,Z3319,Z3319⟩⟩,⟨⟨Z787,Z4539,Z787,Z787⟩,⟨(R u95 (R u91 Z1592 91) 95),(R Z5302 u114 114),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨(R u57 Z2509 57),(R Z6014 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3583,(R Z7223 u44 44),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R Z7292 u52 52),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4614 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),Z5343,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,Z6150,Z2633,Z2633⟩⟩,⟨⟨Z269,Z3861,(R Z7619 u44 44),Z269⟩,⟨(R Z1017 u92 92),Z4939,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1928,(R Z5536 u114 114),Z1928,Z1928⟩,⟨Z2849,Z6758,Z2849,Z2849⟩⟩,⟨⟨Z387,Z4190,Z387,Z387⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5053,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2080,(R Z5653 u100 100),Z2080,Z2080⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R Z4423 u100 100),Z653,Z653⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5202 u114 114),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z5802 u114 114),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3388,Z7054,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7403,(R u1 Z40 1)⟩,⟨Z887,(R Z4683 u114 114),Z887,Z887⟩,⟨Z1729,Z5363,Z1729,Z1729⟩,⟨Z2660,(R Z6334 u44 44),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),Z3884,(R Z7671 u52 52),(R u7 Z302 7)⟩,⟨Z1058,(R Z4973 u114 114),Z1058,Z1058⟩,⟨(R Z1971 u110 110),(R Z5572 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2869,Z6798,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z443 12),Z4243,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1212,Z5084,Z1212,Z1212⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5676 u100 100),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z3030 57),(R Z6913 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4466,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1470 u31 31),Z5236,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2432,(R Z5853 u114 114),Z2432,Z2432⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R Z7488 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u27 27),Z4719,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1791,(R Z5384 u114 114),Z1791,Z1791⟩,⟨(R Z2741 u54 54),Z6610,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z324 71),Z4096,(R Z7801 u52 52),(R u71 Z324 71)⟩,⟨Z1088,(R Z4992 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R (R Z5592 u100 100) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2910,(R Z6827 u52 52),Z2910,Z2910⟩⟩,⟨⟨Z486,Z4286,Z486,Z486⟩,⟨Z1231,(R Z5131 u100 100),Z1231,Z1231⟩,⟨Z2216,(R Z5704 u100 100),Z2216,Z2216⟩,⟨Z3211,Z6951,Z3211,Z3211⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4500 u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u62 Z1520 62),Z5265,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5907,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3545,Z7182,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3818,(R (R Z7562 u44 44) u52 52),(R Z190 u100 100)⟩,⟨(R u28 Z975 28),(R Z4919 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1893 u45 45),Z5412,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2800 126),Z6723,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4128,(R Z7852 u52 52),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R Z5019 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R Z5623 u124 124),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z6872 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4308 u124 124),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1290 28),(R Z5176 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2238,Z5749,Z2238,Z2238⟩,⟨Z3331,(R Z6990 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z799,Z4550,Z799,Z799⟩,⟨(R u95 (R u91 Z1598 91) 95),(R Z5310 u124 124),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7242,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37998 ok37998)
