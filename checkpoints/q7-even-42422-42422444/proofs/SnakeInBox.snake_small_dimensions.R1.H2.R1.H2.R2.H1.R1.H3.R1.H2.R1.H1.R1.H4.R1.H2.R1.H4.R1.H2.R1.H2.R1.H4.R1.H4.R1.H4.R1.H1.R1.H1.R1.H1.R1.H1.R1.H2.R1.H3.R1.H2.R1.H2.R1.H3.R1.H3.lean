import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s34141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495333895) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 136350985551916) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1130514567211335702) (lf 1613893) (lf 1613893)) (node (lf 16712130743) (lf 972878684648833046) (lf 16712130743) (lf 16712130743))) (node (node (lf 9740205152083120300038) (lf 15033491552) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 127005875298467) (lf 1035937877672394806) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486237360156401674) (lf 1130512370872401982) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 3260687) (lf 8191264183819008819232) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 85767947468828) (lf 1543675923) (lf 1543675923)) (node (lf 105564995960976) (lf 126456722833472) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549304248956297288) (lf 882806691161735176) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3440961) (lf 972885283463430212) (lf 3440961) (lf 3440961))) (node (node (lf 50029725442067) (lf 123151745499176) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559227) (lf 9150612004428334268512) (lf 12953559227) (lf 12953559227)) (node (lf 1603345245797105700) (lf 882806691430170636) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3441021))) (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 918844280247222324) (lf 15100813457) (lf 15100813457)) (node (lf 13490495621) (lf 138000521756704) (lf 13490495621) (lf 13490495621)) (node (lf 1153058410315055288) (lf 7969714100451206758426) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 81000833945388945089052676) (lf 819740897712603164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1342104577679573002) (lf 8412724203990356328502) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130305886871749) (lf 7969624018563054534664) (lf 130305886871749) (lf 130305886871749)) (node (lf 3277083) (lf 972878685588357156) (lf 3277083) (lf 3277083))) (node (node (lf 10182836931262867980292) (lf 864785690750451752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11363716796102272647188) (lf 109957203279944) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765570287955624935450) (lf 1044946173351772168) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195211) (lf 127556503666756) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 94563771777068) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 1130488177992351752) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608413863) (lf 828747003763834900) (lf 128108608413863) (lf 128108608413863)) (lf 85770967367708))) (node (node (node (lf 1409359877) (lf 1116998269764829248) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 136347495645236) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 138000521805862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17249018081) (lf 7969849208440028119066) (lf 17249018081) (lf 17249018081))) (node (node (lf 253963) (lf 10469408796) (lf 253963) (lf 253963)) (node (lf 164929764360204) (lf 7527172404258653405242) (lf 164929764360204) (lf 164929764360204)) (node (lf 1513262256455483408) (lf 8191029983444245594120) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 10256777044239291965446) (lf 15435464744) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669463) (lf 1026932871938129996) (lf 135802102669463) (lf 135802102669463)) (node (lf 123160269275294) (lf 7969660049559096819724) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359067) (lf 8191327254005001420868) (lf 3359067) (lf 3359067))) (node (node (lf 88521223348365) (lf 7379535393577343860780) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421873) (lf 1130491476795719692) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676941) (lf 127555161194516) (lf 15906676941) (lf 15906676941)) (lf 1105960))) (node (node (node (lf 11074183301) (lf 123154362794070) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 1035930181090885686) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 16845832368) (lf 110514274869385) (lf 110514274869385)) (node (lf 3383707) (lf 999895885037682720) (lf 3383707) (lf 3383707))) (node (node (lf 7600842271574581133446) (lf 7527136358968959959068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707655931444491223180) (lf 136351925076026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14497120404) (lf 7969732104954111623176) (lf 14497120404) (lf 14497120404)) (node (lf 3473717) (lf 7453340383171314171946) (lf 3473717) (lf 3473717))) (node (node (lf 12416458901) (lf 105559156588584) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 126458870366294) (lf 1531963) (lf 1531963)) (node (lf 141302345441441) (lf 7010483400919983849484) (lf 141302345441441) (lf 141302345441441)) (lf 3482023)) (node (node (lf 6375596055) (lf 112161729380396) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1130496974890811412) (lf 4765294659) (lf 4765294659)) (node (lf 2056403) (lf 1044923084546768918) (lf 2056403) (lf 2056403)) (lf 1116987273641295883)))) (node (node (node (node (lf 548869) (lf 864791193073483830) (lf 548869) (lf 548869)) (node (lf 10625756967207516225564) (lf 1026920777309929524) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 97926681079912863791333380) (lf 1130494776270176282) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1693419988264583256) (lf 7969849206241004863510) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106507) (lf 15301640203) (lf 106507) (lf 106507)) (node (lf 1035927981061849222) (lf 8412634131997808754742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 1130512371275055172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3195157) (lf 792724804888477732) (lf 3195157) (lf 3195157))) (node (node (lf 10403094675) (lf 10469720092) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1035951072483213376) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 999900281473581064) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 999917876343980120) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 1026943867054456872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 136354743648356) (lf 12953559197) (lf 12953559197)) (node (lf 125909316706469) (lf 127555697999884) (lf 125909316706469) (lf 125909316706469)) (lf 3359103))) (node (node (node (lf 1204359) (lf 12482723847) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 13422362676) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1130514567882424352) (lf 125907840311429) (lf 125907840311429)) (node (lf 25502318684) (lf 828753601236353050) (lf 25502318684) (lf 25502318684))) (node (node (lf 95118293049477) (lf 1026906483658653724) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 125356540198966) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713499443340) (lf 7231790284410349322248) (lf 112713499443340) (lf 112713499443340)) (node (lf 3490077) (lf 7969885242734605287460) (lf 3490077) (lf 3490077))) (node (node (lf 10537312403) (lf 1008900880973791272) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 1026930672914874440) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 5534689831825006821388) (lf 6241869901) (lf 6241869901)) (node (lf 3178833) (lf 127556637884486) (lf 3178833) (lf 3178833))) (node (node (lf 15944730714125) (lf 11543150636) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 1130496974085505032) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076843046387410583718) (lf 6051252713483388846100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10470121500))) (node (node (node (lf 2483134469) (lf 1008916276754251848) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 126459138834484) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1130512369261789222) (lf 1646665) (lf 1646665)) (node (lf 3162371) (lf 8191327230915257237530) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 7527091322972686172188) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8265060181606887161914) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 828747002958528520) (lf 5839151123) (lf 5839151123)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 100615985488019) (lf 864791188308672552) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 8412724216084984234060) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966964382) (lf 792716007184711692) (lf 14966964382) (lf 14966964382)) (node (lf 3539291) (lf 1044953874094030918) (lf 3539291) (lf 3539291))) (node (node (lf 846764701413228684) (lf 8412580083304722071596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691323553) (lf 138000521592844) (lf 106115691323553) (lf 106115691323553)) (node (lf 974947) (lf 7969849205141493235732) (lf 974947) (lf 974947)) (lf 136347495235595))) (node (node (node (lf 73735) (lf 15436144726) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 7527136373262611120182) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 138002266718282) (lf 128107668906181) (lf 128107668906181)) (node (lf 3260681) (lf 999900283084193824) (lf 3260681) (lf 3260681))) (node (node (lf 139277) (lf 7527172387765978988572) (lf 139277) (lf 139277)) (node (lf 11879702699) (lf 1035937878343483456) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 7305658325498614562824) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522871) (lf 107764488994884) (lf 3522871) (lf 3522871))) (node (node (lf 12416458889) (lf 12885426216) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629402) (lf 16643981398) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668512) (lf 792723703766220812) (lf 140752589668512) (lf 140752589668512)) (lf 3375481)) (node (node (lf 12819112095) (lf 1116987273641639980) (lf 12819112095) (lf 12819112095)) (node (lf 5570650179) (lf 1130514567077117972) (lf 5570650179) (lf 5570650179)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691)) (lf 105562176487476)))) (node (node (node (node (lf 286731) (lf 100061329932299) (lf 286731) (lf 286731)) (node (lf 123705863954589) (lf 102260621656116) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495683) (lf 1130507970409906202) (lf 13490495683) (lf 13490495683)) (node (lf 141303956299961) (lf 1044943975268007958) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1155211) (lf 1884171) (lf 1155211) (lf 1155211)) (node (lf 162730472685604) (lf 1008906378532274230) (lf 162730472685604) (lf 162730472685604)) (node (lf 1679437) (lf 138004280197194) (lf 1679437) (lf 1679437)) (node (lf 3211543) (lf 882802294994272292) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 9150611986836148224064) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 8191210127429340741640) (lf 15101272265) (lf 15101272265)) (node (lf 3342661) (lf 891817192172601406) (lf 3342661) (lf 3342661))) (node (node (lf 102815008792731) (lf 15301640232) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 137999045009434) (lf 35738356244535) (lf 35738356244535)) (node (lf 1062977070778040484) (lf 7969885229540465754124) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3506559))) (node (node (node (lf 1335435) (lf 900825487650652224) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 13690830900) (lf 3422871587) (lf 3422871587)) (node (lf 12027664485213765386246) (lf 1130496975964553252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2105581) (lf 8191120065332397817882) (lf 2105581) (lf 2105581))) (node (node (lf 6346382602072256233604) (lf 774704903854850076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 7527136375461634375738) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198023) (lf 5682272789415183171592) (lf 13893198023) (lf 13893198023)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321))) (node (node (lf 10537312389) (lf 1116987273641295912) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 123158724870216) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241755165) (lf 6124985642184786214924) (lf 6241755165) (lf 6241755165)) (node (lf 3342673) (lf 127558248497246) (lf 3342673) (lf 3342673))) (node (node (lf 51129505521677) (lf 7379517379178834346028) (lf 51129505521677) (lf 51129505521677)) (node (lf 864796144030826654) (lf 1130512367248523272) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108608659657) (lf 7969714097152671875092) (lf 128108608659657) (lf 128108608659657)) (lf 105557411561483))) (node (node (node (lf 4630814725) (lf 13422362635) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 16643981364) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 138000521838634) (lf 5973286983) (lf 5973286983)) (node (lf 3227907) (lf 8191093047033168429088) (lf 3227907) (lf 3227907))) (node (node (lf 1433739) (lf 7084387479601361141788) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 12482953274) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 7305631303900850290696) (lf 1728659) (lf 1728659)) (node (lf 3391789) (lf 8191246172719034187814) (lf 3391789) (lf 3391789))) (node (node (lf 12416376981) (lf 1008906378532012072) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 1035953272311808076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 7010456379322219577356) (lf 53332690018337) (lf 53332690018337)) (lf 3408225)) (node (node (lf 2214846491) (lf 900814489514475564) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 1130512367516958732) (lf 141300197695665) (lf 141300197695665)) (node (lf 811059) (lf 7969885233938512265236) (lf 811059) (lf 811059)) (lf 864785690750451723))) (node (node (node (lf 1122439) (lf 125353654517850) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 8412580088802280210486) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874296258756) (lf 16846225584) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 3195149) (lf 8191210140623480274976) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 109961632350236) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 8412634137495366893632) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 7305676339897124077576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473723) (lf 122058140155998) (lf 3473723) (lf 3473723))) (node (node (lf 828750302433935496) (lf 1008918473160097832) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276715) (lf 1117015860944044122) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806307) (lf 7453250294686092181516) (lf 6778806307) (lf 6778806307)) (lf 3473785)) (node (node (lf 14966579355) (lf 1116987273641672748) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1130493676490096662) (lf 14161584323) (lf 14161584323)) (node (lf 958517) (lf 882802294054748182) (lf 958517) (lf 958517)) (lf 9060401204)))) (node (node (node (node (lf 548899) (lf 126456052113462) (lf 548899) (lf 548899)) (node (lf 10805813393) (lf 105559156588596) (lf 10805813393) (lf 10805813393)) (node (lf 15369543875) (lf 1130525562596212762) (lf 15369543875) (lf 15369543875)) (node (lf 141303956054201) (lf 792721505682456602) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1155085) (lf 16643981323) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1008906378532306998) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 5534653800828964536328) (lf 42336231399437) (lf 42336231399437)) (node (lf 3326231) (lf 999895885306118180) (lf 3326231) (lf 3326231))) (node (node (lf 7748434236364146507923) (lf 15436316700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 918844281186779208) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909840411) (lf 7453376393276635529224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260743) (lf 127556101013566) (lf 3260743) (lf 3260743))) (node (node (lf 711654513434574986) (lf 819749693805723692) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341815) (lf 138003608412254) (lf 4228341815) (lf 4228341815)) (node (lf 128108608643271) (lf 792716007721582612) (lf 128108608643271) (lf 128108608643271)) (lf 136348502523915))) (node (node (node (lf 1597603) (lf 1008911876090232843) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 704564) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 1130512369127571492) (lf 113812943986883) (lf 113812943986883)) (node (lf 974943) (lf 891813891624452122) (lf 974943) (lf 974943))) (node (node (lf 7527046286980775231620) (lf 918820090991247388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 8412580091001303466042) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510190665) (lf 828744803935240200) (lf 6510190665) (lf 6510190665)) (node (lf 3227943) (lf 891809494383247398) (lf 3227943) (lf 3227943))) (node (node (lf 47832447049751) (lf 112155286732840) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 112156226535500) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338135) (lf 7010429357724455305228) (lf 6510338135) (lf 6510338135)) (node (lf 3227993) (lf 8191246185913173721150) (lf 3227993) (lf 3227993))) (node (node (lf 88521223397525) (lf 8412535047308448284716) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 138004279656456) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355080093924) (lf 7305658332095684329492) (lf 136355080093924) (lf 136355080093924)) (lf 123154362794024))) (node (node (node (lf 13221568645) (lf 126457528508492) (lf 13221568645) (lf 13221568645)) (node (lf 55528894308389) (lf 837769592020877366) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899512329) (lf 1130514568553513002) (lf 4899512329) (lf 4899512329)) (node (lf 3293443) (lf 101166882226208) (lf 3293443) (lf 3293443))) (node (node (lf 1695879) (lf 8264979100320919928860) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 8412724206189379584058) (lf 103915460010125) (lf 103915460010125)) (node (lf 14497235140) (lf 792723703497785352) (lf 14497235140) (lf 14497235140)) (node (lf 3522861) (lf 972874287944499242) (lf 3522861) (lf 3522861))) (node (node (lf 12416376969) (lf 864793387331960872) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 125351037190230) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288929) (lf 8191048000041778364428) (lf 6510288929) (lf 6510288929)) (lf 3424613)) (node (node (lf 2080595991) (lf 918828887755554860) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1130488178797658132) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2023651) (lf 1044953870738587668) (lf 2023651) (lf 2023651)) (lf 1026915279751708679))) (node (node (node (lf 1122313) (lf 1138778) (lf 1122313) (lf 1122313)) (node (lf 1324087979945549830) (lf 7527172402059630149686) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1663051) (lf 138003206307928) (lf 1663051) (lf 1663051)) (node (lf 3326221) (lf 7969885240535582031904) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 8412634117704157593628) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 1008911876090413120) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 972874285662797832) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309887) (lf 972881984928546878) (lf 3309887) (lf 3309887))) (node (node (lf 972878685320429704) (lf 6040502312) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227824150620029082) (lf 1884250) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007363) (lf 891809492638416908) (lf 15504007363) (lf 15504007363)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 1035953270164324396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 138001058545686) (lf 15235342531) (lf 15235342531)) (node (lf 8121147447) (lf 999895884366594070) (lf 8121147447) (lf 8121147447)) (lf 125351036878859))))) (node (node (node (node (node (lf 90117) (lf 136348502523956) (lf 90117) (lf 90117)) (node (lf 53330676293649) (lf 837769590141796404) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336097181763) (lf 1130525562327777302) (lf 42336097181763) (lf 42336097181763)) (node (lf 16577781943) (lf 999900282413105174) (lf 16577781943) (lf 16577781943))) (node (node (lf 13490069641) (lf 15033171979) (lf 13490069641) (lf 13490069641)) (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486237360089219082) (lf 1130514569895690302) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 3293455) (lf 8191327234213792120864) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 10469687324) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 12885639232) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272265) (lf 891813890416492552) (lf 15101272265) (lf 15101272265)) (node (lf 3473729) (lf 999906881227702340) (lf 3473729) (lf 3473729))) (node (node (lf 50031738724379) (lf 125351037190184) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 15436873824) (lf 12685107373) (lf 12685107373)) (node (lf 13134604253569890156580) (lf 891813890684928012) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473789))) (node (node (node (lf 1335429) (lf 864793387331960843) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 109957203165236) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 138001058627616) (lf 125907571875973) (lf 125907571875973)) (node (lf 1121531562716496056) (lf 792723704705744922) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 81000834017446539126980612) (lf 918820090991149084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 1035951071812124726) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713566560397) (lf 5534689829625983565832) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293467) (lf 999900283352629284) (lf 3293467) (lf 3293467))) (node (node (lf 1243008891726479364) (lf 900814488306286632) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1387172460461588500) (lf 1008916274136924232) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765561280206010400794) (lf 8191327221019652587528) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244363) (lf 909835988728627270) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236565) (lf 94564040212524) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 1130491476527284232) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108013067185963206) (lf 7010456383720266088468) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 1026906486276390940))) (node (node (node (lf 2483101701) (lf 918844280247222279) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 1026943867054456884) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 101166210785318) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17249018049) (lf 8191210137324945391642) (lf 17249018049) (lf 17249018049))) (node (node (lf 1215988393138274310) (lf 1116978477548339228) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 97318390292645) (lf 1035937877940830266) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1044917586049024008) (lf 1728595) (lf 1728595)) (node (lf 3522857) (lf 891813892429758502) (lf 3522857) (lf 3522857))) (node (node (lf 84023517546408279781031942) (lf 426024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 126457528139852) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034212510) (lf 8191020978444014092300) (lf 15034212510) (lf 15034212510)) (node (lf 3391835) (lf 1044953873959813188) (lf 3391835) (lf 3391835))) (node (node (lf 103914654638221) (lf 7527109346167288709164) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 1130493675819008012) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676909) (lf 855785094202769428) (lf 15906676909) (lf 15906676909)) (lf 1138728))) (node (node (node (lf 13221666949) (lf 123151745466379) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 102266795671606) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 138001461411902) (lf 128107668906183) (lf 128107668906183)) (node (lf 3178761) (lf 127555161292832) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 864776896402423836) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 7527172407557188288576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 8191093033839028895752) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522869) (lf 7969849217236121141290) (lf 3522869) (lf 3522869))) (node (node (lf 12416360585) (lf 1008911876090232872) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 15033172054) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668568) (lf 7305631306099873546252) (lf 140752589668568) (lf 140752589668568)) (lf 3359091)) (node (node (lf 6375858207) (lf 94564040491052) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 138000521658388) (lf 5033730115) (lf 5033730115)) (node (lf 2056371) (lf 792723704437309462) (lf 2056371) (lf 2056371)) (lf 100064618266676)))) (node (node (node (node (lf 155655) (lf 864791188308672523) (lf 155655) (lf 155655)) (node (lf 10625756967207516225552) (lf 12214255668) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940559313576148996) (lf 1130496975293464602) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 206716307161204) (lf 8191210135125922136086) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221195) (lf 1117018059967332359) (lf 221195) (lf 221195)) (node (lf 1035927981531652230) (lf 1035940076695683126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263389532298) (lf 1130514570432561222) (lf 113263389532298) (lf 113263389532298)) (node (lf 3227925) (lf 828753601907441700) (lf 3227925) (lf 3227925))) (node (node (lf 12013707411) (lf 1116978477548650524) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (node (lf 1777865) (lf 127555697967112) (lf 1777865) (lf 1777865)) (node (lf 3178821) (lf 127557845778520) (lf 3178821) (lf 3178821))) (node (node (lf 85232590831888008332066826) (lf 126458870366248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 16644882552) (lf 12684992669) (lf 12684992669)) (node (lf 130307766132933) (lf 7453340366678639755276) (lf 130307766132933) (lf 130307766132933)) (lf 3383707))) (node (node (node (lf 1335431) (lf 12482723851) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 112156226453556) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 1130522264463933472) (lf 15369543813) (lf 15369543813)) (node (lf 2105595) (lf 828755800259641370) (lf 2105595) (lf 2105595))) (node (node (lf 112710479093893) (lf 10469310492) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 15436529718) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756131049612) (lf 7305577260705321746440) (lf 129756131049612) (lf 129756131049612)) (node (lf 3522845) (lf 8191246171619522560036) (lf 3522845) (lf 3522845))) (node (node (lf 10537312389) (lf 1026915279751708712) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 126457259704392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 5682263784414951669772) (lf 6241869853) (lf 6241869853)) (node (lf 3211601) (lf 127556906319946) (lf 3211601) (lf 3211601))) (node (node (lf 51129237069845) (lf 1116987273641361452) (lf 51129237069845) (lf 51129237069845)) (node (lf 864796144299327662) (lf 138000521560072) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1108013067185733798) (lf 828750302298767380) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 1116978478555529244))) (node (node (node (lf 4630618117) (lf 1026930675263766600) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 15301640244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1130514568285077542) (lf 4899528773) (lf 4899528773)) (node (lf 3187075) (lf 792723705108398112) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 819740900128636956) (lf 1433745) (lf 1433745)) (node (lf 130303739125925) (lf 8412634134196832010298) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107586627) (lf 7305604282303086018568) (lf 6107586627) (lf 6107586627)) (node (lf 3260715) (lf 127555698212902) (lf 3260715) (lf 3260715))) (node (node (lf 819742003734659206) (lf 918834384642424872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1035951073288519756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8191327257303536304202) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 105564659515436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 138001058463756) (lf 141300197744817) (lf 141300197744817)) (node (lf 974931) (lf 8191210134026410508308) (lf 974931) (lf 974931)) (lf 94561490010123))) (node (node (node (lf 188423) (lf 704523) (lf 188423) (lf 188423)) (node (lf 125355399856260) (lf 864791189785149494) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502109321) (lf 138003206242392) (lf 119310502109321) (lf 119310502109321)) (node (lf 3293449) (lf 127555698163744) (lf 3293449) (lf 3293449))) (node (node (lf 2214731785) (lf 900805693421453340) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 8191102041038283653128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359035) (lf 108864000622662) (lf 3359035) (lf 3359035))) (node (node (lf 14563942537) (lf 1116998268757737512) (lf 14563942537) (lf 14563942537)) (node (lf 1414164371814563866) (lf 1026943867054456922) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140752589619360) (lf 828753600296828940) (lf 140752589619360) (lf 140752589619360)) (lf 3408249)) (node (node (lf 14966595743) (lf 1008900880974168108) (lf 14966595743) (lf 14966595743)) (node (lf 6644392003) (lf 1130525562193559572) (lf 6644392003) (lf 6644392003)) (node (lf 1126035161941164210) (lf 792727002972241942) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 105557411659787)))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 12953329823) (lf 126456319918132) (lf 12953329823) (lf 12953329823)) (node (lf 125907571876035) (lf 1130512368456482842) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905775456441) (lf 8191327228716233981974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269899) (lf 136354877988984) (lf 1269899) (lf 1269899)) (node (lf 1333088032240467976) (lf 1026920777310191670) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5167996997) (lf 999917872384557144) (lf 5167996997) (lf 5167996997)) (node (lf 3227927) (lf 891809494249029668) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 9150593952646429409308) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 15436611648) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 7305793433487435923464) (lf 16711950553) (lf 16711950553)) (node (lf 3162439) (lf 909831590682116158) (lf 3162439) (lf 3162439))) (node (node (lf 102814874558611) (lf 1117018059967332392) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592315) (lf 137999447662624) (lf 4362592315) (lf 4362592315)) (node (lf 1044961022799544484) (lf 8191264172823892541452) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539327))) (node (node (node (lf 1597579) (lf 105562176667712) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 6040502324) (lf 6644097059) (lf 6644097059)) (node (lf 1468213065706651654) (lf 138000521789476) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 2105533) (lf 855780696558911514) (lf 2105533) (lf 2105533))) (node (node (lf 7526974222789667537028) (lf 8264916049926136627228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 864793388808405050) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972619) (lf 6051207670890045292552) (lf 14966972619) (lf 14966972619)) (node (lf 3277089) (lf 101166882275366) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 100059182432296) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 125357748158536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 7305793463174249873470) (lf 3359063) (lf 3359063))) (node (node (lf 51129237020685) (lf 819749695953223724) (lf 51129237020685) (lf 51129237020685)) (node (lf 860289795624386718) (lf 1130514566271811592) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136904835915977) (lf 792723704303091732) (lf 136904835915977) (lf 136904835915977)) (lf 109960223064104))) (node (node (node (lf 9463472261) (lf 13422911560) (lf 9463472261) (lf 9463472261)) (node (lf 24741763391493) (lf 7084387493895012302902) (lf 24741763391493) (lf 24741763391493)) (node (lf 4899528713) (lf 138001058709546) (lf 4899528713) (lf 4899528713)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 7379535384781250838556) (lf 1695883) (lf 1695883)) (node (lf 130304007577765) (lf 1008908577555562554) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564352197) (lf 7969714090555602108424) (lf 14564352197) (lf 14564352197)) (node (lf 3440941) (lf 8191327237512327004198) (lf 3440941) (lf 3440941))) (node (node (lf 10805764233) (lf 1026920777309929512) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 125358016593996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338081) (lf 7305604284502109274124) (lf 6510338081) (lf 6510338081)) (lf 3490145)) (node (node (lf 2214846487) (lf 8412616112101741101100) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 1130514566540247052) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 679987) (lf 8191246162823429537812) (lf 679987) (lf 679987)) (lf 94563771711499))) (node (node (node (lf 1237127) (lf 15436144730) (lf 1237127) (lf 1237127)) (node (lf 10846928731713944436742) (lf 1035933479625818166) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 972888033719779464) (lf 138001461477438) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301))) (node (node (lf 10805715085) (lf 918820091662532636) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 1035940077366771776) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 101166882029576) (lf 1777753) (lf 1777753)) (node (lf 3522875) (lf 15570763952) (lf 3522875) (lf 3522875))) (node (node (lf 972865490509791368) (lf 1026932871938015272) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911276699) (lf 126459138834522) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 8191120057635816423436) (lf 15504023779) (lf 15504023779)) (lf 3506553)) (node (node (lf 12819095703) (lf 8412724198492798189612) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1130494776001740822) (lf 15235326147) (lf 15235326147)) (node (lf 2023543) (lf 891809493309505558) (lf 2023543) (lf 2023543)) (lf 9060433972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255623) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1026926274868150324) (lf 12953329821) (lf 12953329821)) (node (lf 13758963909) (lf 1130493677161185312) (lf 13758963909) (lf 13758963909)) (node (lf 136904835801273) (lf 828750302701420570) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 24740957888517) (lf 16644137080) (lf 24740957888517) (lf 24740957888517)) (node (lf 10994520700901422022666) (lf 1026920777310224438) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6241755205) (lf 792710509358055432) (lf 6241755205) (lf 6241755205)) (node (lf 3162395) (lf 127555161325604) (lf 3162395) (lf 3162395))) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 8265060189303468556360) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 7969885227341442498568) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293511) (lf 891820490707484740) (lf 3293511) (lf 3293511))) (node (node (lf 837756402579759242) (lf 864785690750517292) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341791) (lf 1130480481410842632) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643239) (lf 7305586274501646270484) (lf 128108608643239) (lf 128108608643239)) (lf 85771235426332))) (node (node (node (lf 7158066364012550996100) (lf 126456723202112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 123151745499188) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 1130514568150859812) (lf 127007083520195) (lf 127007083520195)) (node (lf 974911) (lf 909828290133966874) (lf 974911) (lf 974911))) (node (node (lf 139275) (lf 85767947190300) (lf 139275) (lf 139275)) (node (lf 164929764409380) (lf 1035933479894253626) (lf 164929764409380) (lf 164929764409380)) (node (lf 630857) (lf 7010438362724686807048) (lf 630857) (lf 630857)) (node (lf 3260711) (lf 972874287676063782) (lf 3260711) (lf 3260711))) (node (node (lf 10256632915856606773254) (lf 5771788328) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 1008918473160179788) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087639) (lf 7231790286609372577804) (lf 6376087639) (lf 6376087639)) (node (lf 3277145) (lf 7969903271426765963326) (lf 3277145) (lf 3277145))) (node (node (lf 88521223397517) (lf 1035927981396508716) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 1130484879725854732) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108541542600) (lf 882802293920530452) (lf 128108541542600) (lf 128108541542600)) (lf 123151745089547))) (node (node (node (lf 10000375941) (lf 13690830859) (lf 10000375941) (lf 10000375941)) (node (lf 55528088969221) (lf 837769592289312822) (lf 55528088969221) (lf 55528088969221)) (node (lf 5973286921) (lf 1130522265135022122) (lf 5973286921) (lf 5973286921)) (node (lf 3318163) (lf 882802294725836832) (lf 3318163) (lf 3318163))) (node (node (lf 1433759) (lf 8412553052910864777244) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 123157785346106) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497235092) (lf 828752500516749320) (lf 14497235092) (lf 14497235092)) (node (lf 3375413) (lf 855785095679164458) (lf 3375413) (lf 3375413))) (node (node (lf 14563860617) (lf 102260353220648) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 15435776086) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 6051252709085342334988) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457381)) (node (node (lf 4228112411) (lf 918828888023990316) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 1130491477332590612) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023635) (lf 6272586621870053474326) (lf 2023635) (lf 2023635)) (lf 1026915279751708683))) (node (node (node (lf 9740061023700435124228) (lf 136348502523994) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1324087979878400006) (lf 900819986804178998) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 50032947060803) (lf 138003608961118) (lf 50032947060803) (lf 50032947060803)) (node (lf 3162383) (lf 8191246169420499304480) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 1035940074950852636) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 12885606464) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769417) (lf 999895883427069960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 999903582692819006) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320413320) (lf 123151745466408) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9224227824150619963546) (lf 16643981402) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007331) (lf 972874285931233292) (lf 15504007331) (lf 15504007331)) (lf 3375485)) (node (node (lf 1318945) (lf 125355869110316) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1130507970141470742) (lf 14161633475) (lf 14161633475)) (node (lf 974935) (lf 127555161210902) (lf 974935) (lf 974935)) (lf 15436144692))))) (node (node (node (node (node (lf 155653) (lf 136347495333899) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 864791188308672564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 1130491477735243802) (lf 55530505183301) (lf 55530505183301)) (node (lf 136356019617974) (lf 127555698081814) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 900799099506311300) (lf 1117015861950873696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 918834385582129206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455107) (lf 1130525565012131902) (lf 113813212455107) (lf 113813212455107)) (node (lf 3326223) (lf 1044953871543894048) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 1008892084881145884) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1116998268757950528) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 909828288926007304) (lf 16711950553) (lf 16711950553)) (node (lf 3506497) (lf 972886382975057990) (lf 3506497) (lf 3506497))) (node (node (lf 50031738740763) (lf 15435776040) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 136354475212896) (lf 12685107357) (lf 12685107357)) (node (lf 1603345245796859940) (lf 909828289194442764) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506557))) (node (node (node (lf 1597573) (lf 102263641784378) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 1008916274136809524) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369609413) (lf 1130507970812559392) (lf 15369609413) (lf 15369609413)) (node (lf 1153058409375531192) (lf 7969732114849716273178) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 95118293082253) (lf 85767947091996) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 123157516910646) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 5903624711100845686792) (lf 130305886822541) (lf 130305886822541)) (node (lf 3375389) (lf 127555698196516) (lf 3375389) (lf 3375389))) (node (node (lf 10537312403) (lf 918828887084204072) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 13422477384) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 1044953869933281288) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260747) (lf 972886383511928902) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236557) (lf 1008900880973856812) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 1130493675550572552) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108013067185963174) (lf 7305604288900155785236) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 126454307282972))) (node (node (node (lf 4630585349) (lf 109960223178824) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 15033172020) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278150) (lf 138001058676774) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17248821441) (lf 7305793443383040573466) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187979) (lf 6863008536317934354460) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 109963645616186) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 6051225685288554807304) (lf 6107619411) (lf 6107619411)) (node (lf 3162411) (lf 909828290939273254) (lf 3162411) (lf 3162411))) (node (node (lf 12282159251) (lf 136347495333928) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 13690945612) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269275294) (lf 1044916486805815308) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440987) (lf 1044957172494745668) (lf 3440987) (lf 3440987))) (node (node (lf 720662262378037388) (lf 102266124582956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 1130494775330652172) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906480301) (lf 891813891221798932) (lf 15906480301) (lf 15906480301)) (lf 136347495235591))) (node (node (node (lf 13221798021) (lf 123154631229526) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 9150422830154240180278) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 138001864065092) (lf 119310502125705) (lf 119310502125705)) (node (lf 3211529) (lf 855785095008075808) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 8265006121918684200988) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 900825484630753344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 792724803009429512) (lf 52232775720983) (lf 52232775720983)) (node (lf 3359031) (lf 8191210146121038413866) (lf 3359031) (lf 3359031))) (node (node (lf 14563844233) (lf 1026926274868150312) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 15301640278) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958062240) (lf 7969714092754625363980) (lf 123709958062240) (lf 123709958062240)) (lf 3391859)) (node (node (lf 10805829787) (lf 1026915279752052780) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1130507970007253012) (lf 5033746499) (lf 5033746499)) (node (lf 1859795) (lf 8191093041535610290198) (lf 1859795) (lf 1859795)) (lf 100059182432267)))) (node (node (node (node (lf 548871) (lf 900819990092513334) (lf 548871) (lf 548871)) (node (lf 10625756967207516209168) (lf 864793387331960884) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 11953940561512800755716) (lf 138000521707546) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1693419988264583256) (lf 7969885235038023893014) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 112162400469046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112163810721930) (lf 1130525565549002822) (lf 112163810721930) (lf 112163810721930)) (node (lf 3326229) (lf 101166882258980) (lf 3326229) (lf 3326229))) (node (node (lf 14161191059) (lf 8412724189696705167388) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 1035953271506501696) (lf 3959873587) (lf 3959873587)) (node (lf 2040025) (lf 7305766411889671651336) (lf 2040025) (lf 2040025)) (node (lf 3195205) (lf 127558248431710) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897477251082) (lf 15033172008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864795044787617948) (lf 137998105485324) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108474179749) (lf 7969849200743446724620) (lf 128108474179749) (lf 128108474179749)) (lf 3408255))) (node (node (node (lf 1597575) (lf 12483387450) (lf 1597575) (lf 1597575)) (node (lf 6644080675) (lf 1008918473160097844) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 1130525562998865952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056429) (lf 7010528444612839030810) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835717) (lf 774704901304713244) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 136351656640566) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062962225558880396) (lf 7969660047360073564168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178785) (lf 8191327236412815376420) (lf 3178785) (lf 3178785))) (node (node (lf 1286293) (lf 126455380279336) (lf 1286293) (lf 1286293)) (node (lf 11437512784544503578646) (lf 13422510152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321741) (lf 5903624713299868942348) (lf 6510321741) (lf 6510321741)) (node (lf 3244369) (lf 999917876880851032) (lf 3244369) (lf 3244369))) (node (node (lf 18143888187405) (lf 6863008545114027376684) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327646) (lf 138001058430984) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1108012517094375590) (lf 7010483405318030360596) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 94560953106443))) (node (node (node (lf 2483200005) (lf 126457260073032) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1117018059967332404) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1130525563401519142) (lf 48933166964805) (lf 48933166964805)) (node (lf 3195139) (lf 7305649331493499338784) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 8264961085922410414108) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 112162668904506) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 1044919785072312328) (lf 6107586579) (lf 6107586579)) (node (lf 3309867) (lf 8191237165519779430438) (lf 3309867) (lf 3309867))) (node (node (lf 10805764245) (lf 100061329932328) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 123158993305676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338141) (lf 6272586616372495335436) (lf 6510338141) (lf 6510338141)) (node (lf 3342687) (lf 1044953874362466378) (lf 3342687) (lf 3342687))) (node (node (lf 846764701413179532) (lf 9150449846254446313516) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171377) (lf 1130507969470382092) (lf 106115557171377) (lf 106115557171377)) (node (lf 974899) (lf 7305793440084505690132) (lf 974899) (lf 974899)) (lf 819749693805658123))) (node (node (node (lf 319495) (lf 136348502523990) (lf 319495) (lf 319495)) (node (lf 125355869642884) (lf 864791190053584950) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595131529) (lf 122057602801758) (lf 128106595131529) (lf 128106595131529)) (node (lf 3326217) (lf 7305766425083811184672) (lf 3326217) (lf 3326217))) (node (node (lf 139273) (lf 8265042150715703230492) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 918839883140268096) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 1044926382142177288) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391803) (lf 111063023878218) (lf 3391803) (lf 3391803))) (node (node (lf 14564139169) (lf 13422362664) (lf 14564139169) (lf 14564139169)) (node (lf 1414162721943142426) (lf 126458870366298) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 828755799320117260) (lf 1859683) (lf 1859683)) (lf 3424633)) (node (node (lf 10671579287) (lf 1026915279752085548) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1130488178931875862) (lf 13356277955) (lf 13356277955)) (node (lf 991349) (lf 101166882144278) (lf 991349) (lf 991349)) (lf 109960223064116)))) (node (node (node (node (lf 286739) (lf 1008906378532012043) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 12482723892) (lf 15100813471) (lf 15100813471)) (node (lf 13758931139) (lf 1130514567479771162) (lf 13758931139) (lf 13758931139)) (node (lf 141303956185305) (lf 6051252716781923729434) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1400971) (lf 16643981319) (lf 1400971) (lf 1400971)) (node (lf 162730472685576) (lf 12214517814) (lf 162730472685576) (lf 162730472685576)) (node (lf 6241755211) (lf 1130525566756962392) (lf 6241755211) (lf 6241755211)) (node (lf 3277079) (lf 909823892758544420) (lf 3277079) (lf 3277079))) (node (node (lf 12013756563) (lf 125354795368476) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 136352327729216) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 7969876220142187741192) (lf 16711885001) (lf 16711885001)) (node (lf 3211591) (lf 972881985465417790) (lf 3211591) (lf 3211591))) (node (node (lf 102815008776339) (lf 1884200) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592311) (lf 137999716098084) (lf 4362592311) (lf 4362592311)) (node (lf 1062975421309026468) (lf 8191327223218675843084) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 100064618266635))) (node (node (node (lf 1335443) (lf 105558888153099) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 123151745466420) (lf 3422904355) (lf 3422904355)) (node (lf 1468220762355195910) (lf 138001058660388) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1941693) (lf 891809493577941018) (lf 1941693) (lf 1941693))) (node (node (lf 7527046280383705464964) (lf 8412490002516081475612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 864793389076840506) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 6272568599774962565128) (lf 14966972615) (lf 14966972615)) (node (lf 3162407) (lf 855780697364217894) (lf 3162407) (lf 3162407))) (node (node (lf 47830836371475) (lf 105557411659816) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957911) (lf 15436677192) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 792714907673067532) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490135) (lf 7969876249829001691198) (lf 3490135) (lf 3490135))) (node (node (lf 10477894764999764770828) (lf 819749696221659180) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 1130522262853320712) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 7305649324896429572116) (lf 136904835899593) (lf 136904835899593)) (lf 112159246352424))) (node (node (node (lf 10000343173) (lf 1117002667811340360) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 7379535399074901999670) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 1130507971483648042) (lf 48933166964745) (lf 48933166964745)) (node (lf 3260675) (lf 7305658338692754096160) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 7527109337371195686940) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 1026922976333479994) (lf 103915728511117) (lf 103915728511117)) (node (lf 14161584277) (lf 8191075019440519381000) (lf 14161584277) (lf 14161584277)) (node (lf 3457325) (lf 1044957170481479718) (lf 3457325) (lf 3457325))) (node (node (lf 12416458903) (lf 126456051449896) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 15436709964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321753) (lf 7453178237092054122508) (lf 6510321753) (lf 6510321753)) (lf 3514795)) (node (node (lf 4228128799) (lf 1035937877001306156) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 1130525561656688652) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13651122103079349665842) (lf 1044943975133790228) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94567328858156))) (node (node (node (lf 1368199) (lf 737287) (lf 1368199) (lf 1368199)) (node (lf 1324080283297005574) (lf 105565330604086) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1044953874296258696) (lf 138001998348358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 3260685) (lf 7969876233336327274528) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 918820091930968092) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 855780695350951944) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244351) (lf 891817191635730494) (lf 3244351) (lf 3244351))) (node (node (lf 972878685320429716) (lf 126457528025128) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911211163) (lf 15301640282) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 101166882062348) (lf 15369789635) (lf 15369789635)) (lf 3539321)) (node (node (lf 14966579351) (lf 1035951071141036076) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1130496975025029142) (lf 13624729795) (lf 13624729795)) (node (lf 991351) (lf 909823891819020310) (lf 991351) (lf 991351)) (lf 6040223755)))) (node (node (node (node (lf 1106053) (lf 12214255627) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 12885426228) (lf 15100813469) (lf 15100813469)) (node (lf 125907840344261) (lf 1130494776672829472) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153058410315186392) (lf 7010483408616565243930) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 42334217805837) (lf 774704900767809564) (lf 42334217805837) (lf 42334217805837)) (node (lf 1342096881098178570) (lf 126456051744822) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 5167947789) (lf 828739306377019400) (lf 5167947789) (lf 5167947789)) (node (lf 3195163) (lf 855785095276511268) (lf 3195163) (lf 3195163))) (node (node (lf 29139004465171) (lf 94561490010152) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 1035940077903642696) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765570287955625001034) (lf 8191246156226359771144) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3342663) (lf 909834889216999492) (lf 3342663) (lf 3342663))) (node (node (lf 837755303000948874) (lf 900814488306352172) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228309023) (lf 1130484879457419272) (lf 4228309023) (lf 4228309023)) (node (lf 135805324288199) (lf 8191029990041315360788) (lf 135805324288199) (lf 135805324288199)) (lf 85770967089180))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 125351037190196) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1130525563267301412) (lf 127007486189767) (lf 127007486189767)) (node (lf 778303) (lf 999900282681540634) (lf 778303) (lf 778303))) (node (node (lf 139271) (lf 1008892084880834588) (lf 139271) (lf 139271)) (node (lf 164929764409356) (lf 105565599039546) (lf 164929764409356) (lf 164929764409356)) (node (lf 794701) (lf 7305586267904576503816) (lf 794701) (lf 794701)) (node (lf 3309863) (lf 127555161341990) (lf 3309863) (lf 3309863))) (node (node (lf 10256777031044682629126) (lf 123151745187880) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 13690912844) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756520478) (lf 7305577262904345001996) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3293529) (lf 8191327250706466537534) (lf 3293529) (lf 3293529))) (node (node (lf 103914654638235) (lf 100067101294636) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028256) (lf 1130485979237498892) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355080093896) (lf 891809493175287828) (lf 136355080093896) (lf 136355080093896)) (lf 125351036780551))) (node (node (node (lf 11074117765) (lf 1117004866834595916) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338053) (lf 8264979114614571089974) (lf 29140078338053) (lf 29140078338053)) (node (lf 119310502125765) (lf 1130525563669954602) (lf 119310502125765) (lf 119310502125765)) (node (lf 3449251) (lf 891809493980594208) (lf 3449251) (lf 3449251))) (node (node (lf 1695903) (lf 102265050841116) (lf 1695903) (lf 1695903)) (node (lf 6936768500368374268044) (lf 125356808634426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118761350267028) (lf 7305649318299359805448) (lf 118761350267028) (lf 118761350267028)) (node (lf 3391797) (lf 909828291207708714) (lf 3391797) (lf 3391797))) (node (node (lf 14564139159) (lf 102260621656104) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 737366) (lf 16711688377) (lf 16711688377)) (node (lf 123710025179297) (lf 792721504742932492) (lf 123710025179297) (lf 123710025179297)) (lf 3539301)) (node (node (lf 6375596059) (lf 8265060173910305767468) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 1130493676355878932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023603) (lf 792721505414021142) (lf 2023603) (lf 2023603)) (lf 11543085067))) (node (node (node (lf 9740205138888510980100) (lf 1026943869403299936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 8265042165009354391606) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175256454401242972170) (lf 16846225592) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 3211535) (lf 1044943975939096608) (lf 3211535) (lf 3211535))) (node (node (lf 792721505079361672) (lf 112160655638556) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318457409680) (lf 1008911876090445888) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549291054346977352) (lf 127555161096200) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3375425) (lf 127556100948030) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 125351037157416) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1035953273653985376) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 999895883695505420) (lf 1876069) (lf 1876069)) (lf 3391869)) (node (node (lf 53328528793629) (lf 9150611975841031946284) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 1130511268676403222) (lf 15235375299) (lf 15235375299)) (node (lf 974903) (lf 855785094336987158) (lf 974903) (lf 974903)) (lf 425991))))) (node (node (node (node (node (lf 286725) (lf 837769590141796363) (lf 286725) (lf 286725)) (node (lf 10625756950164884652048) (lf 100061598367796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953832472922519257092) (lf 1130493676758532122) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2039929) (lf 7305766419586253045782) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 126459139121252) (lf 1138699) (lf 1138699)) (node (lf 1035923583015338118) (lf 8265060179407863906358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 138004280098878) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3178773) (lf 1044957170078826528) (lf 3178773) (lf 3178773))) (node (node (lf 10134659219) (lf 1026906483659063324) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8412724209487914467392) (lf 3691421747) (lf 3691421747)) (node (lf 1843417) (lf 972878683709308936) (lf 1843417) (lf 1843417)) (node (lf 3522881) (lf 999907980739330118) (lf 3522881) (lf 3522881))) (node (node (lf 50031738707987) (lf 737320) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 15436906596) (lf 12953559213) (lf 12953559213)) (node (lf 130307497681093) (lf 999900281742016524) (lf 130307497681093) (lf 130307497681093)) (lf 3539325))) (node (node (node (lf 1138823) (lf 102260353220619) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 126457259556916) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 1130512368859136032) (lf 13758931077) (lf 13758931077)) (node (lf 2056379) (lf 6272640667264605274138) (lf 2056379) (lf 2056379))) (node (node (lf 112710479126669) (lf 1008892084880736284) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 1035953270835413046) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756131049668) (lf 828743704423596040) (lf 129756131049668) (lf 129756131049668)) (node (lf 3440925) (lf 8191210142822503530532) (lf 3440925) (lf 3440925))) (node (node (lf 1220755) (lf 94564040146984) (lf 1220755) (lf 1220755)) (node (lf 34638307680279) (lf 1008916274136957000) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321755) (lf 1044957168468213768) (lf 6510321755) (lf 6510321755)) (node (lf 3293515) (lf 999907981276201030) (lf 3293515) (lf 3293515))) (node (node (lf 51129505521691) (lf 1026915279751774252) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911309471) (lf 1130494775062216712) (lf 105015911309471) (lf 105015911309471)) (node (lf 1044962122311188646) (lf 7969687075554907602964) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 10469212171))) (node (node (node (lf 1409392645) (lf 109960223211592) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 1117015860944044084) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 1130507971215212582) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303889002688) (lf 7969885237237047148570) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187975) (lf 7084369465202851627036) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 918836584605384762) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839151171) (lf 792718205939564552) (lf 5839151171) (lf 5839151171)) (node (lf 3195179) (lf 972878685722574886) (lf 3195179) (lf 3195179))) (node (node (lf 12282224791) (lf 837769590141796392) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 1117004865827717196) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269275294) (lf 6272568601973985820684) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490139) (lf 8191327255104513048646) (lf 3490139) (lf 3490139))) (node (node (lf 846764701413228692) (lf 8265006130714777223212) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744825) (lf 1130496974353940492) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307430383788) (lf 127555698065428) (lf 130307430383788) (lf 130307430383788)) (lf 136348502523944))) (node (node (node (lf 1105927) (lf 125353386082390) (lf 1105927) (lf 1105927)) (node (lf 125355869642914) (lf 7379562420672666271798) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 138001998282822) (lf 128106595147913) (lf 128106595147913)) (node (lf 3227913) (lf 891813892027105312) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 8412616123096857378880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 828753600028393480) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408183) (lf 104465954111550) (lf 3408183) (lf 3408183))) (node (node (lf 14564139157) (lf 126456722620456) (lf 14564139157) (lf 14564139157)) (node (lf 1414164371814629418) (lf 1884246) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564909216) (lf 8191075021639542636556) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3252619)) (node (node (lf 10805829783) (lf 11543429164) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 1130512368053829652) (lf 6644359235) (lf 6644359235)) (node (lf 1859763) (lf 792724803948953622) (lf 1859763) (lf 1859763)) (lf 102263641554996)))) (node (node (node (node (lf 155659) (lf 100064618528822) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 900822184887795764) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342723) (lf 138001058578458) (lf 112713432342723) (lf 112713432342723)) (node (lf 206716307144792) (lf 8191246163922941165590) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 614411) (lf 1117018059967332363) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 100061598629942) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263322349706) (lf 1130525565817438282) (lf 113263322349706) (lf 113263322349706)) (node (lf 3162391) (lf 855780697230000164) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 1035951070067294236) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 125357211287616) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930377) (lf 7969849198544423469064) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227973) (lf 882809992917844030) (lf 3227973) (lf 3227973))) (node (node (lf 85232590957989897410068490) (lf 126459138834472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 137998776573974) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040516) (lf 8191210129628363997196) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3441023))) (node (node (node (lf 1204363) (lf 1116994971229945914) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1026932871938015284) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1130494776941264932) (lf 1630279) (lf 1630279)) (node (lf 2056381) (lf 7969759136447480545306) (lf 2056381) (lf 2056381))) (node (node (lf 112711552966797) (lf 7527046286976412385308) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654346) (lf 7379562422871689527354) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129756131000460) (lf 8191020976244990836744) (lf 129756131000460) (lf 129756131000460)) (node (lf 3211553) (lf 1044957170347261988) (lf 3211553) (lf 3211553))) (node (node (lf 1220741) (lf 11543085096) (lf 1220741) (lf 1220741)) (node (lf 11437512780695877238806) (lf 1035951073020084296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 6051198665889813790732) (lf 6510321693) (lf 6510321693)) (node (lf 3260753) (lf 127557845844056) (lf 3260753) (lf 3260753))) (node (node (lf 51129505521685) (lf 7084369473998944649260) (lf 51129505521685) (lf 51129505521685)) (node (lf 864796144299262110) (lf 1130507969201946632) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136904835916005) (lf 7305631310497920057364) (lf 136904835916005) (lf 136904835916005)) (lf 9328558120))) (node (node (node (lf 4630683653) (lf 13422878792) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902627) (lf 1884212) (lf 29139809902627) (lf 29139809902627)) (node (lf 40136939708425) (lf 138004279902246) (lf 40136939708425) (lf 40136939708425)) (node (lf 3219847) (lf 7453223284083444187168) (lf 3219847) (lf 3219847))) (node (node (lf 1302667) (lf 100066027552796) (lf 1302667) (lf 1302667)) (node (lf 103915728511141) (lf 1008908577555529786) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 828750301493461000) (lf 1728707) (lf 1728707)) (node (lf 3375405) (lf 7969885243834116915238) (lf 3375405) (lf 3375405))) (node (node (lf 10134659209) (lf 100061598367784) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 9150593979034708475980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338137) (lf 828747003226963980) (lf 6510338137) (lf 6510338137)) (node (lf 3375457) (lf 1044957173836922968) (lf 3375457) (lf 3375457))) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1130511268005314572) (lf 106115288670369) (lf 106115288670369)) (node (lf 811091) (lf 7453376399873705295892) (lf 811091) (lf 811091)) (lf 837764092583575563))) (node (node (node (lf 581639) (lf 123154362794074) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 8265006136212335362102) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 138003608895582) (lf 128107668906121) (lf 128107668906121)) (node (lf 3178765) (lf 7969849211738563002400) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 1035937875927564316) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 8265060184905422045248) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 792727002032717832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440955) (lf 118759605272664) (lf 3440955) (lf 3440955))) (node (node (lf 14564139145) (lf 112156226453544) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559963) (lf 15033172058) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778806339) (lf 7010528436916257636364) (lf 6778806339) (lf 6778806339)) (lf 3449251)) (node (node (lf 12819095707) (lf 11543461932) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1130491477466808342) (lf 13624713411) (lf 13624713411)) (node (lf 958565) (lf 855780696290476054) (lf 958565) (lf 958565)) (lf 109960491499572)))) (node (node (node (node (lf 548883) (lf 1026920779659116598) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 900825483422728244) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311491) (lf 1130522264061280282) (lf 125907840311491) (lf 125907840311491)) (node (lf 141303956185273) (lf 6272613645666841002010) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1663115) (lf 16644104312) (lf 1663115) (lf 1663115)) (node (lf 162730472669192) (lf 1116992771199778870) (lf 162730472669192) (lf 162730472669192)) (node (lf 5167996941) (lf 5460866824533992112136) (lf 5167996941) (lf 5167996941)) (node (lf 3293463) (lf 972874287541846052) (lf 3293463) (lf 3293463))) (node (node (lf 14161240211) (lf 9150611967044938924060) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 918844280918343752) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 1044942874816839688) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227975) (lf 999903583229689918) (lf 3227975) (lf 3227975))) (node (node (lf 6862900449933387776138) (lf 16643981352) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592287) (lf 138001460928574) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070777794724) (lf 1044953870201716748) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 123154362793995))) (node (node (node (lf 1597587) (lf 1008911878707740736) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 125351037157428) (lf 6644129827) (lf 6644129827)) (node (lf 1468220762288046086) (lf 1130507971080994852) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 140754267504828) (lf 972874286870757402) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 8265006138411358617658) (lf 24741897609229) (lf 24741897609229)) (node (lf 122059683872966) (lf 792716006916276232) (lf 122059683872966) (lf 122059683872966)) (node (lf 3211559) (lf 882802295128490022) (lf 3211559) (lf 3211559))) (node (node (lf 47832446984211) (lf 109955995041832) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 136352864600136) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338139) (lf 828743704692031500) (lf 6510338139) (lf 6510338139)) (node (lf 3178841) (lf 7969885257028256448574) (lf 3178841) (lf 3178841))) (node (node (lf 10478164982626875817996) (lf 8264961094718503436332) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 21475369022) (lf 1130525561388253192) (lf 21475369022) (lf 21475369022)) (node (lf 1117020816129425608) (lf 828753600833699860) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060401192))) (node (node (node (lf 11074084997) (lf 112159246434380) (lf 11074084997) (lf 11074084997)) (node (lf 29139809902597) (lf 7527109351664846848054) (lf 29139809902597) (lf 29139809902597)) (node (lf 5973286981) (lf 1130512369530224682) (lf 5973286981) (lf 5973286981)) (node (lf 3285391) (lf 7305676353091263610912) (lf 3285391) (lf 3285391))) (node (node (lf 1433735) (lf 837755298638151708) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 12482986042) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564237461) (lf 1044923083607244808) (lf 14564237461) (lf 14564237461)) (node (lf 3506477) (lf 909823893161197610) (lf 3506477) (lf 3506477))) (node (node (lf 14563942551) (lf 12214255656) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 136353133035596) (lf 12953526455) (lf 12953526455)) (node (lf 6510321697) (lf 7969687071156861091852) (lf 6510321697) (lf 6510321697)) (lf 3391845)) (node (node (lf 6375612447) (lf 109962706092076) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 1130485979774369812) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056439) (lf 8191327227616722354196) (lf 2056439) (lf 2056439)) (lf 1008900880973791243))) (node (node (node (lf 1630343) (lf 737291) (lf 1630343) (lf 1630343)) (node (lf 10846928731713944436742) (lf 9150449851752004452406) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044953874296242312) (lf 138002266783818) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 3293453) (lf 8191237162221244547104) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 8265060165114212745244) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 105559156768832) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 891809492369981448) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277119) (lf 909831590145245246) (lf 3277119) (lf 3277119))) (node (node (lf 972878684649324680) (lf 13690830888) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227824150620029098) (lf 1117018059967332442) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 882802293383659532) (lf 15369789603) (lf 15369789603)) (lf 3187075)) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 138000521674774) (lf 14161600707) (lf 14161600707)) (node (lf 8121147479) (lf 972874286602321942) (lf 8121147479) (lf 8121147479)) (lf 125351036878855)))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 1116998268757737524) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369576645) (lf 1130496975696117792) (lf 15369576645) (lf 15369576645)) (node (lf 1153058410315186360) (lf 7305631313796454940698) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 80999653353768227677749252) (lf 85765396955164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1342104577746755594) (lf 12214550582) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 6241755149) (lf 7305541231908302716936) (lf 6241755149) (lf 6241755149)) (node (lf 3244315) (lf 891813892295540772) (lf 3244315) (lf 3244315))) (node (node (lf 29139004465157) (lf 819749693805658152) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461703188) (lf 112163608428616) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765570287955625000986) (lf 1044943974328483848) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162443) (lf 972885284000301124) (lf 3162443) (lf 3162443))) (node (node (lf 837756402512576650) (lf 918828887084269612) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11732417495893935570974) (lf 1130485978969063432) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 135805324288167) (lf 6051225691885624573972) (lf 135805324288167) (lf 135805324288167)) (lf 819740903148535836))) (node (node (node (lf 872488965) (lf 12885426187) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 737332) (lf 15235063971) (lf 15235063971)) (node (lf 927851487757353094) (lf 1130496976098770982) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 210014640521278) (lf 127555698114586) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 253969) (lf 1026906483658752028) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 9150449853951027707962) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 794697) (lf 7969669054559328321544) (lf 794697) (lf 794697)) (node (lf 3408169) (lf 855785095410728998) (lf 3408169) (lf 3408169))) (node (node (lf 10256777044238822162438) (lf 125351036878888) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 1008918473160212556) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034212558) (lf 7453151215494289850380) (lf 15034212558) (lf 15034212558)) (node (lf 3342681) (lf 7969885260326791331908) (lf 3342681) (lf 3342681))) (node (node (lf 86322065875085) (lf 7084387488397454164012) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475368992) (lf 1130488178260787212) (lf 21475368992) (lf 21475368992)) (node (lf 136355080077512) (lf 972874286468104212) (lf 136355080077512) (lf 136355080077512)) (lf 15436144680))) (node (node (node (lf 13221601413) (lf 9060434006) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 8412553067204515938358) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 138004279935018) (lf 128106595147973) (lf 128106595147973)) (node (lf 3547567) (lf 972874287273410592) (lf 3547567) (lf 3547567))) (node (node (lf 1695919) (lf 7379562406379015110684) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 15436562490) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14094467220) (lf 7453223270889304653832) (lf 14094467220) (lf 14094467220)) (node (lf 3424565) (lf 999900283755282474) (lf 3424565) (lf 3424565))) (node (node (lf 10805747849) (lf 12482723880) (lf 10805747849) (lf 10805747849)) (node (lf 136352328261814) (lf 1026943867054456918) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345490593) (lf 828750301761896460) (lf 141302345490593) (lf 141302345490593)) (lf 3285391)) (node (node (lf 4228112407) (lf 8412634126500250615852) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1130494775867523092) (lf 1597507) (lf 1597507)) (node (lf 2056419) (lf 7305631311597431685142) (lf 2056419) (lf 2056419)) (lf 1116987273641295879))) (node (node (node (lf 79791760605864921497911300) (lf 126458870685792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 8412616117599299239990) (lf 127005338427555) (lf 127005338427555)) (node (lf 1486229663507824650) (lf 1130511271360757822) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3244303) (lf 7969903254934091546656) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 9150503880653881835548) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 1026926274868363328) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1549304248486510664) (lf 855785093397463048) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3408193) (lf 891820490170613828) (lf 3408193) (lf 3408193))) (node (node (lf 32437539397651) (lf 704552) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227823600260169882) (lf 125359358771296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1603345245797105732) (lf 855785093665898508) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3416479)) (node (node (lf 53328528777233) (lf 15436447788) (lf 53328528777233) (lf 53328528777233)) (node (lf 8338874188302428700867) (lf 1130512368188047382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712130791) (lf 891813891356016662) (lf 16712130791) (lf 16712130791)) (lf 425995))))))
set_option maxRecDepth 524288 in
private def p34141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x300a85ac0f1210142ce0849018a16308e41324ffb8192033c7fd4bbfa16242cc5dd81a3177d42ce0d681a517b142c65ed8c0503522f02857c627215d42b62f890aca15f0ecc1ab83aea15b0c2484b5093a1262fb40e88beea15704ec082810117b142a603690a78d02030a852c29d2147030c81686c68d8b1ddc36250a198b23e9c62b509f845e09ea84ec7670d71426e09d8bf4a0d31d9c33340878c4e021c045808d181230fc0f79068a13301ac061905f0285425e18e8fbf06d142563c586eaa127074c0ec8c04a037189c2f185d703d2406c1a883b2a1231de43384f6d8baa18a47b68762a11f198431f508d8bda19847e9508b80ba02c2844c7790d8d417682e86b8a10f087c1ee506f80da41ba842c1d1034a030c05090838cf61ddc33750818122014c058507f8c4e2b7a82dc62f02a61ad60a781c68cb718bc02980550395192e35a86bd0c96196c331871b20b5194e329907d8cfe030a83dc0c30cf619fc32586530cc61c5c82dd05b00fd41e61f09077818610cc33f90758ece1c5a839c06d00de3122838c227056541be1178274a0db0f942758436a0d7189c045808d181a3144834cfe505e200d4159500183a2074c606900117ed419e1f28519090541960499000a0a7041432b500b80f6001409d47258e4a318481b900b05e601d43178627066e406c1d98285019e03740fb81ef007208e40e4848f184230345e48c3318a231bc63481a50a320adc458472585e601d4392823920a5418e82f80c28caf195c06150618ece1a4a82fc69320bb1d9c33f46578cae1a0282dc00908654166045808d1815415e04881c11ff541563bb868e8e4b1c94179807520a70a1419b8c6084b703bc610425384a6096c12b89a6a0a301ac327504f80d6010c075904d80f63ffe0618fef9ffe198a392c62f0c5a0bcc048904b05be008c01c8fef019203740e781f7016a02c424784910342314401a9019011a41346068c6f18d2041428c84810e4a062a7f7c62f0c5a0bcc048904b05be18ac31383af07660cdc7f783dd043602c2826c2f30c4e41341d9833706922fe2826c1f317ed3fbe317862b0c4e03240798feea097189c12082b2a09309645af50478c4e0f0c822c3370755410e236846f09b1195e32b8695027541061da83250755404680886b4a07f076409d50238376408a81ec5b104d540ee3bb86b4a0731de434e50378c5e18b431382e305ce02541789032a06b0b9c819c23b056540c62598548a05f1ddc389502d8ef219f2815c1e90c4e0bb41e483ae8e4b1a843af8724a0531ab41034ff18c5e18ac3138ff0a04f0814812c0c31ffe1ab2811c6272043024c0cd501f8c5e18ac31383ab07660bb41ee501d8bc6175c039807506a23fe280dc62703d20f141d7464f820a030c33d867d0cfe192c32786530d5a1a743498207031614d409e501983de3f9280bc6950ebe1aea80ac13b00f6404e34790118eee198a807c6af201b1de4344500b8c4e09b604a826c9f13025c7c450098cb61af2803c6bd0186196c34150018c4e4002136c2f1055d099e133802304d940160499000a00708bc1395001821e067a7ffc7770cf53ff607780c29ff7016c0584ff98c4e035406b83b29fef189c06480cb07653fd611c82849fe714cc2b44ff1819603e47f7c3dd075d3fb603b83ed08853fae012803904c919863c486610ef71dec3144fe98bc23f9e20f84d89fcb189c7f1c093033d3f8625a8548875b0d6c31043ab875a036c1d546e981ba0eba32fc65f0dd13f7e1b486eb0cc21da43054fbf9f7e1baa7eec243048a17aa7edc5091fb316cc30e4fd7814e12ba7eac11b02e53f4e2fa863e9fa31dac7e7c77f0db93f3620d84d88cbb1db432e8701076d3f2e300864306b218827e4c6610df93f1e2fe863e8dcb1e2c3724fc584323f0e09681c68dbf1b7c1dc865d0e013f063c48fbf8f161b6a7dec31f1f1f18a47c786de8e831d043c586a49f771e2c3a04fb9843e15aa399c78b0e653ede313837906f60c5415646a78d4e3ed63b786de9f670bbc1564fb18b8210942534faf8a0a190430e44cd899a101c00d870b0eee19227d6c23d04763e8a7d5c3791f46025411d82f105593ea625a8f86890f0fd42434fa7812e12c41fa848e9f4b1904312437d8c4e0e0c1be4fa38c4e0df27d0c0c9019a15027cfc4b51f3b07d42a04f9b870e18da68fc4511a3d3e6603b843e80030024002800108a2139c218813d1f2f1c642cec75f0d29166622085990b3a17aa7cac0d301b200ea7c9c5ef0b0a3e4631487591f1f1dbc3c0423f847a08fc2f54f8d80ee12c421f4f8b812e2edc7c4c4b3091d374e03b861d0bfe111a6cecdd71b3a139c6e94f8783d615027c2c5ff0c453e0e06380d504493e0628786249eff0c047bec0db04493dee2df85bb0bfe188431585ea9ef301c407c80849eef01c423680849eeb03ec1e78300890f025c25884868a872ecc28c8bb68a7f150c06e853e9ee718a41db877d0efe1bfa7b8c38b0c6d3dbe1c486369edb1e2c3bd4f6b84820aaa7b4c5ed0c1616047b3c76b0eaf1dfc3ab4f658c521b543b087829ec717847b0c5c50c6d3d7e293851e9ebb1e2c3c44f5b8c820d6c7acc5130c413d5e08b81989eab17b42fc860c9ea7133c268803a851b0904177828c9ea3149c29a84c50a3929ee7a88a7b09f62a427a8c4f709f229f2304c5ed0c11) (ReplayFast.packedGroup 6 0x19640f88fe501fe024c313819b0342250c1e283270f12207c12b83991036433c0ea813b0d1e1ddc3568209103b152c29f465992860f141938789103e095c1cc90650c5e433c86b862b071e07ec1eb85e10cb22fac5cc90c521c2425a32cca9f0a762a5212bc399153e41940fd82570cb207c481b8c028cb318ac31790cf21ae0e3c0fd90ef07b1095e54f881d10364194049862b0c5e433c86b838f07b2189c5f88a0b049e095c12889bd20d6066c7f281cd015e00dc07f82c5151a12345fa8c01053a11ec366801b0e961962835d06520d543ee16882fca1f30bac14250f78c1643d6314876b0efe1df2871c4250b29304e3708b938ec21b0240fc3c5064e0e643c48327078a433c86b86271036207454f881f07362e4c871821b0426088c0cd8aa517b214dc0208c190a8a12d460980ed21cf114c7f7c0c31fde01f2871d0e3078a207c54f90cf21ae189c5d081e50336087c55285370a7e2eda871c7890bc205ac26d4b938f120f1486790d7071e18bc31583d7180a2e4c5ed906517de43145d185e121c305bc26d50c5820218bc1e290cf21ae18ac1c783d7064e0e6c40e881b0f12250c03c813b06ba05cc34a8a0b155a13cc3af83090bea1834365876b0efe1b74376831d06da093c128829c8f13189c3c48093021204b40ce5097976e2a7c81bc537212e2a9254ac3991529407e272855116c51e261e290cf21ae046c607835d17220c9c3c48a0b155a0c2480f831e8f130c9c1cc83c4864f0f1486790d7071e0c9c3c48bed206e4306317862b02a242ee0a683d6a06f1e2481b50b78a0e136a84bc62b0ad11e268328327078a1e240848fe520d707c4568c63d18051e261939065171e189c53185fd0bc2136c3c4906b15c11e263138ad70a0a2b4429f90b6864f189c53185fd105a0f1486790d7071e0c9c3c4835d142a2b842f8906b8c4e2b5c2f084db09e6141c568860d15b6131429d876b0e863d7a3c4c62f0c56189c60790e107ad0c9e31383c5105a433c86b838f0c5e18ac1938ae106ba303c86283d6864f0f143138a63064e17b43c4901f8dc61c243ba8fde8f13046c313831f14291bae1758ff4878b0f1480f8c110dd6178426d862718e62b5c3c48adb0a6e14fc64247898c4e28542f885130f120d7a375c62715ae04247f281f10dd6321280fc3c50c4e407c81b81ef07660bb46308627078a28541d585f10f13189c56b835d0f122b8281bc62715ae178426d850721822b6a80fd0b3181e303453ac62707860eaa3c4cfdf0ed21e2c3c48fd30dd714ec56843c5878a1bac12690ad14151bae80f862721760f14375903703de0ecc1788a750786250c317862d05be282c4de85f10612094484b503794ea0f0c60646eb878a282c1e2830906d21bac379878b0e121da43c9906b206e2ab2835c5f11fbd40de2eb862b0c42144c54a90cd1549407e63983c514162e5c85d83c514ea0c241b486eb0f161da47ef835d15593f7e2fa860a878b42ec313830d21ce09341e283ab172e425c50e43c5a1ce0f146398fdf181e07a48159019204600d4010903704c93f7e80f81ef181d0f1687389430c4e438c1e283c31fbe0ecc06880df05e20bcc6208271181a419480c8035004203fc13282b51842310403690f5200341ac8008c5117560a7407590a2a1eb3104036816f17ee41ac8008c5118d60a7436487670d2604f4272854918dd3f7e87181ef03ee30642fe8fdea1c7439c2fe8c1118c60f3c87781f1190a3f7e1ae8fdf21c543be0498627033e066c3178035004204248778264a1e7154427285330ace2d8a877c2d1039943a63c687438efe1d0a873c5fd061a250c87490e70be20da437586f30f161c2436d8793063a096487790e30c7d43be7e385df0c5a43bc8768b7921e314ec5b350ef96ea14ec5b250ed8b5e1642873d0eb1f8e439c3c650eb947e14ec51c50e98bfa17b4305876b21cf1dfc37690bc9fbf17b41868fdea17742ec1868fc8a1c72dec29d8b68a1b70a7409d90610d9142ee50583091f91250e31390bb12be250c4b4839303f60ee486d86fe928742ec4a190e318220f1460750e3a1761f0c31390e183ca086c0cd4943928604cc313895f0bc6175c1c7839912ae437e1ab834e92ff1dbc3b646838d06030a4a1c943217643840aa862712be0c242f890e321c20c7c08d90bb0bc2136c4bf83cf17ed25fe279862712be261c4b4839321be25fa872d02b206d438e87190e0a18314fc86050e38c4e257c18486db0f161bac1b4839312d242f41ab8956a177189c4af862f0c5642ec1c78393073225a44ab835707ad43865fc9065181d437e2fd84c50a7613c431f87350eaa1e4285dc62712be261c4bf85fb0a7618fc3c6877f0dda42ea86dc77f0dda436a86ec5f106120c7a86dc6272176257a868c2b318a9433e1da862721a2433a86bc62721ad436631389c50726272a86bd0d1157943566048c110bc6175c3138bed06aa0ca48688a62a1a70f0c60750d187320e4c53a4fc986d20edc7e486eaa19f0e5453150cd8bf614e431f50cb86120c72863c0930c4e431a864c1ef0765431e15882af006a036c7f250c583ca04240cf50c3879e408c5e482b71865430629b8c18a0cb07b483250bf8126189c08481bf033942f6186839906d1415e0799056a1770da41848942a1731e2c3c48fd29fe3032407b8ff08a87150c5d050b78a76)) (q (ReplayFast.packedGroup 6 0xeac1948c11026607e429980eb00d201f40218a9521c9445634e87790d5e444e40e8206a2230ed4313910f064a0eac1ca8c46a21f0ed4886510b807e442a886d0ff0192036c8708301181943860e780eb00d24382885c1a5013d43860458fe50d2a1d7c34081cf01852a5606d90d5152a30f461881f721c230da884c0050cad41c686a8c409feb036c06a8ff4a02b113c219500b876a0c02801c0db019e189c801827320e2307a335c0690cd61d2c35e8273002a001c80a466b80d219ac34b900aa0bb417413c51078c4e0e4c52d51058342081a881c63d18b9440660f90ab183543ee06480db01d6039460d90fb178143fe0be819aa1fb0ad417c50f3a1aa2ef2872cc6306522fda864c62705da4322870c10503b202341b1832903123f94830869ea1bf433c55e502d8036030c816864ca0671d2c3664c338c4e30cc6288095206542ae11d90aa8e1f1d9c38750db84760b8a38ec6fb0e3943661e18300a1ab024431382c5055d420e84180c2a18f0174164823b04c9430e628836318c54116313904484af025412b50c1864e0efa85fc0f505f12f2e0d081a50d1e2f2a855c627012a0b0c158502380d203948114bdd807e01045ee8bbb0d1e2f8a811c09f00fa400683486729fcb041409d4fdf86c60a6a7e9c527098a14d428f46dd81f61b724a1c6270dd91db603a86ea8ddb07bc17683ae8dbb41942f185d72056207c1aa46c181b640da306c08d05350c6e860878883371964104894306361bb43b686dd20ca178c2eb87890ee21d84360819b03de3f4c1aa419b8cb2183410480790dda1db415a9065012601a431785e30bae189c0cd8fe521de04240e682c91fbe0d546208c2118a208bc8004fdf8dda250c104865906361db436e87890ee21d843608fd384de0a423b6d065012618bc2f185d70c5a079481190e50eda0d3a3c4c5ed1fbd18363768659012618340f28fe5204600d47e9460d86362e5432c90650dda024c104894300f218bc2f185d70c5a1b7485585f50f120d54137825705ca42fc0b984f30c1a43063b887610d820a423c4c62f0c5a07bc85782f105da0b7a376c31b0cb2082403c87890dda42ac1ab90c103de42bc1768c32a18341942f185d706aa30cc84dc0930c5e189c17582f9019203d40cd8a159fca04240e646ed8cb2419418d8789012608242f185d70c4e07940cd821b043228541aa86ed186528568158c328f131964104878904ca41942f185d7006a08e480c83548f13024c31786270042018402e819d033e07940e6476d86aa095c17180fb079e207a376c2eb05f10c6e37685ed0cb2082403c86271fbe1db43b787010f120c6c8558357142a28745f0c393076d1e264a186ed0bda3f7c3b6876f0e02093432c9065012608240fd81e517c23f9481180351fa6431c3c48251077e287486183cf18a11e2632c8093049a07948118fe5006a3f4c313820920ca2f844d489c50f120d5c4e546ed9286093432c90650126082431386dd03f607947f29023006a2f8437682511fa62714500878906b2272a7e9c62f0c5a189c17382e505d20aca376c2090c4e294450a90eb06b228741df83930dfe1c1c3bf87090dda1e4c1b485cd0c7d2f862f185d7069e40ac63046dd8cb2082403c86dd21560d6c52846dd8412196403c90ab06b60d5c3138b150f122b8218dc94304a20934104865900f242ac1ab85f120ca024c31785e30bae18b43138fdf0dba1db4184831b0ede2af44e28701076e0e3c1aa825721820b9485f8be08dbb250c2f882090cb201e48558fdf0eda1dbc380876b0efe1bb436e8251049e09341ab806920ca024c19285e30bae189c18f8fd301d643541db838f03aa0e4c86c835510564304061867f0ece1a4c12b8bf50202426a12bc62704ad4306316862f21814356313883f157a0db41b4829d03aa428a869c779218b19f40614fd38cb2419410483250c4e2fbc1df8101107e2af41b68fd321b5430614c82df05ca03d440f50b3823613cc0b950aba0ca178c2eb817121660d3a7e9c1e103be3f4c1b490978f1a422e3bf86eca0d701a407581d3040a04ec83086b0a0971d7c365503781920c0232cc65918192f66315881a972318ac87946599722434c5c882090bc6175c86f8b910cb243045ec4c1781f60c025c8cb910cb22f640b38c0e9723305c5c8501f87da10fa60bcc170c56189c81582ed180a0ebc0f981f717da30642b3901e972319645ec82090bc6175c6088b91103e0d340a890d49f931b34603c74b0ced2e4660b862b0c4e03ec602856b0ab22b6c1c98b0a952b03d416882f8903715ac29f46598412303c1ab881b02aa196486a8c0d01f6207e17583009037303c1048c051036075484983391821206e606862f0236071c607820906ae206c5df868f180e03d40488325152a2e4419e82eb17da412c17c806b2156302c82c82b50d2a08ac40f4b918412303c1ab894318124354147815917412a56606862f0236071c607820906ae206c5df868f180e03d4192833706720bb46048bed05f201b411490ab056a0b1434a8c0b20b2207e3af86cb0539206e31388c111ce23743c4c30907263f22347c09101ea0b448454659a05630321e2c2230ad50c9e4bf870084af090417782b284130c9c1e283990c5e207c0fd878904122f645c883c5219e435c315838f07ae178426d815d02de2fb48628ba08413) (ReplayFast.packedGroup 6 0x622610d0ff010e095c60581cf00d207d45fa8fe521ca0e441024c078cfe1d9c38b83df00d24052602c32505092fce8868c8503d230b25f1d04717f12f7e834872c94a7021c5298bc98e4a318a5c7c237046a3db252cc36300320a82529d0ff010e095c82c81cf00d2030c33f87670d2643fc606808704ae31441b181cf00d218bc3168a53184218f463781f517ee041409d90e5064a06840d181a517c62f247fa82df1ff5294e0f587138c7a31ba37ac06920f51b2e0f591028ceb021c12b8c5521fe4164115829c842f32140fa8bfa834f19ec061408781da021c0f9821721fe069c6268c8518321b2c62e83630d96317411790ff1832022c33a46cba1fe306404581cf01b6033c03486270566089c11d8c3d0c9f0a3c88d41a781da021c0f986cb034e1bd432780db14a61c4c1478c3294a707cc31e90d08e27073c034808b22351bd604381f321fe18f460841a78d9643fc0d38c0c8d97066c076808703ce073c034808b018619ec3bb8663034e1b2c60e902722011b2e07681cf00d2022c06181a70cf61ddc337808703e618f404580db019e189c62a82af21aa0ad48858bcc84e718f462a41a781da033c06e808703e6079c0e780690116030c33e87790d3a1c840d3848f07be3e9c33f87670e2e09cc61386bd88a610ca139c08703ce033c06e81f3039e01a404580c30cfa1de434e8721034e122c2488fa70cf61ddc394863d1902154c22984c0834f022c0e7862704e618f45cb8c830a322b5c24183650c72069a139c627184a30a41b1851915ad021e04390ff039e036c06780690c4e2fb45f9808b04e61af45fa82b304762fc4147911b01ca43cc5fb46bd810e085c60190ff17da022c5c781cf01b601a431386bd1802146456b86390c7a0d945fd901b17de03ac061867d0ef21a743908483034f005c1f483eb1eda069c0c546bd81ba033c0348fa70916123c5ff849107be0fbc5fe8045089e10cc38987770e16101a10bc08703ea2fcc10b8bf721fe2fb40fb8bfb051e2fc48558bf506c609cc04581eb17de03ac33ac1cf00d209e685182a0842f021c0fa8bf304e601a410b827484e7036c0678627044e08bc1598bf4842f07d404381eb17de03ac87f8bed0116073c0349006810f073c06d80690bc6175c09980870cea441c86c838f06520d548548c0504e6039410b81eb0d96400c5e086b921aa1d9c60f86f517bd085e194838f026643fc0fc8a53020a0ca40348279039e1af43a58697028614e429d8a6d042e2a62139c32921523014045838f026643fc0e78069180e07e45298a590452401c1394c07839e0ca48548c05011601a40f590072005294e1c790ff0c4e07e463d8c6f079e29b46038a528d9730141c7862f0c5607ac1ec86ca980b43fc60250a9a1fe42a4602c63d180942a61478329039e022c88a8c2121f644041b1839f0dee1d7c8545115851e0ca40f58a59222a31ec1e78c6e94b3036c52c8363186644741e78a6d030614dc463821114dd447662990ab186929663138a5914b5436604390d9184a31cc63183cf2239436606d8133010e406c06480db18464364610510d83d607dc6125107a20e0ed404381330192036c88e901b2219447606480db0602318a88dc0c30cfe1d9c35c82748ecb1dfc3b285d4a233321480d8c2ca20f0ed433a8087026643fc2f185d7071e0d548838c050d964452603c08b01b6033c034862706c6060c62e82b3055e435411382b517aa09cc072803f013e301c35e51178726251a88ac0c901b60c0463746cb81160ca40e780c901b601a40f58fe50d2a1d7c35d86cb20060a3c610910105f244461178363221f0ad414d510d86023082602cc1903d63012883c329220e0e4c52cc6270a762962870c39514b141c61ca910694db189c536839915692a561e78c448ceb021c60e81eb189a036c099901b0c9f18f46234087952a19d43279071010e0c9453a8c44810f2a5433a864f010e43fc60480eb039e01a482950718cea2a54620864f81d643fc0e780690c9e41c4359875f0d02303404580c2a0e3193c0fb80eb039e082c2a98c6e8ccf0ad47fd464fa0e20c940fb80eb039e29d463d864f186a409c33387670d62154c105464fa1fe303c04580eb039e01a45e5864ea0e343fc8708c0d181e0f0c886502780d20a3c021807a8ceb19d4870819a97bf0d8c1cf467583f604cc87f81f90bc6175c1aa8a9501d601a48138c09188e19d45e2907103422f7c623862f0c560f6486b50718cea2f1487f8c0901d6073c06d90e506c641c461f4675a1fe30240458a9501d6073c06d80cf0c4e069410290e50d660d8c3af8c3f0cea0abc15a803f013d2f7e04581cf01b643543478c3f185e0d8c11590e503462f7c7fd82b521460a6a872c105011644540c45027a1fe03ac0e780690652304404590e50342409a872c32921a204cc80f90e4952b04cc31383b5221e0c941d5911106522a5480f90d121cb445c01f8043179a30dc34790e4a22f43fc6088105011607ec09981f901d6037406a80cf00d218ac03e86630eee192400d83df091e14fc641856b07c60f9463f8c8108ba10fa868c0db019e189c113822f21a12a56313832507560ca407581cf0342445c10386b10ece199c54a901f8892037406a845308b2320480f8c7ea22f07ec87f8627064a0eac099881d03f12a5631781fb21fe07240d08627064a))) (q (q (ReplayFast.packedGroup 6 0x1a74363872117a63e9c5f98105031e0d8c641901f09062ff6004807c97e72fec6008a5909052f4e640836317a52b465f281f515a12fc68238c5297cb021c529817f042e43fc12b9059039e01a40618be5208e2fc47d390ff010e095c82c81cf00d2030c33e87790e4219ec3bb8663042e2fcc2418c7697e7037406a806907be002421f844900f92fc60bf8c7497cb19f43bc87210d3a41640e78be5031a062c00b868506c632047d3848319052f9606480cf03421a145f88c81184a3e9c0d181a519062f945e6805b090212440594bf18c4e2fae1b18ad68d0b440c62a46758d0a030a10bc17f21fe021c12b9059039e01a433a81e703d207ac333821706c6030c33e87790d3a1b1c5e08fa717d22fac082818897d72e3c5ccc63d191d2e3e29583630a32146c1508b990c762e3a5f4cc030a3230025e0c63d191919d65e0867521fe021c12b9059039e01a4061867d0ef21a743638be7179e19d45e08be70cf61ddc35681f7039e0d8c8898c2497cf19fc3b386930cf61ddc35681f7010e095c62a8c21183d2f76224843e97af1d9c3284bc18cea07d40c181a102fe294c87f808704ae41640e780c9019e01a4061867b0cfa19fc3bb87790ece198c35686c70e421a4c5688bd31f4e2f5c8868c2914b211fc14f8491013a0ad405b8bc097af060c0d081f503ee294c87f808704ae41640e78069034606945eb8fe5064a14fc2a5820b21fe021c12b905900d20a848678007203e01f25ebcbd7177a1a3c8834bd38342309c0d181a517ce2f443478ffb220230e2568d0ff010e095c82c81cf00d2030c33f87670d2605fc06d80d518ae2fd47f283250516168462f4675a1fe021c12b9059039e01a4313867503f2030c33d867f0eee1d9c356869315a22f4c6018bdd18592f4e568808704ae43fc33a9059039e14645e98fa7185241446004bd382fe43fc043825720b2073c613905117fd2b4687f808704ae41640bf81cf00d2085c061867d0ef21b1c0d0818315a2060c0d090ff010e095c82c817f039e01a410b8675018619fc3b386930cfa1de4363851917d63e9c61481a3034a2fa45e98ff51ff52fae0c081cf17fe14ec87d4675810e05fc12b821721fe41640e7806903e6199c1b180c30cea19f43bc869d0d8e2f3e0c48015054119d60d0808704ae05fc10b81f30cce0d8c87f9059039e01a4061867d0ef21b1c33a8ad1985a068c0d28beb17aa3fec15a829e8ceb18f4333cc81190a3e9c28c8c82842f428428c8c5c82ff066c3138ad102fe2b5c568817f042e199c0e78675179e07dc88690e517f52f3e87f808704ae41640e78069179e030a5f1c10517e92f3e33a8ad1179d19d656881810ce92b4610b866703f607a45f98ad117f613ac641851916b905fe0bf90ff010e095c82c81cf00d22fc406182170cce294c87f808704ae41640e7867d0ef21a740c5810517c62fea5f8c17f21fe021c12b9059039e01a40618667039e19ec3bb86ad179e444c8864bcf8cfe1d9c349867b0eee1ab410b8a53010e43fc0e780690c4e07e48238c23179e2f7610290411fc92f3e10b80dd019e300c28c8c01091e301c1f78bfc842f199c87f808704ae41640e78069026607cc10b80c30cfa1de43908ad120ce320a568d0ff010e095c82c81cf00d2199c06180dd019e1bde2478c0707de31fa0bfc667030605fc33a81fb03ce07a45f986cb97f613ac5ae46758cea07dc33a81f314a6021c82390ff04ae41640e78069018619fc3b3869317f243ec2758c7a8ceb06843338a5321fe021c12b9059039e01a461281a3034a030c5f28bcd0cfa1a3c7fd8779186e0ad436386748ccf294c87f808704ae41640e780db01aa01a41c780c30cfa1de434e86c70336199c0f381eb15a22f3c365818922060054081810505362f5c15a86f720ae2fc415b8bbc8d97021c12b83630d952b4682c8bdd031e04145684bdd86c6440a5e7c1a121fe021c12b9059039e01a4061819b0cce07ac0f3867d0ef21b1c34e818322062f3c5ee8c331feb0ad48014c3381ba0324067862d016202dc012805f091e129a5eec63d18652f3e0e7808721fe095c82c80690186066c33381eb22063fd433e87790d8e0374067862d17ba42a486c9003056a3fec5e7907b0955400e87f808704ae416414f4bdd807e439a37bc5e30bae1bac7ba834e8ccf43fc043825720b2073c03480c30cfe1d9c349867b0eee1ab433386f72036307a37bc66721fe021c12b9059039e01a4061867d0ef21b1c34e8a530192036c1b18189002a0a6c15a82fc8ccf199c87f808704ae41640e78069018619f43bc869d0dee0d8c0c7801708a6400a37bc1a121fe021c12b9059039e01a4061867b0eee198c5298c1f08a606945e3868f1862010c03e4667834243fc043825720b2073c03480c30d021d7c37b867d0ef21b1c5298183201643cc873800700862f746188bc30cce0a6a873d0ff010e095c82c81cf00d2439a883cbf5177a2fc47fd91018456443a87dc069027943ce0d28c1f183608ac15b829aa1b3037406480cf091602cc5e9851917a942a6043825721fe41640e7806300b63fd45e7507b87de123a805c087039e032406d80d50472402a80dcc212205402e142832520160e7a803c0c901b60bf2801d0ff010e095c82c81cf00d241da7fac069018619fc3b38717089e0f842194c3398062fac5ea81050352) (ReplayFast.packedGroup 6 0x30e40c6c363031a063a61ccfa70cfa1de4390817f011630e235ccc0302fe022c03480d301be1ae46428b97190207747d38c83018619ec33e87770ef219bc34e87210906002400b83e907d6063c6448c5506ca120431cc639092a3db2644c627179e0abc5e682b5092e028a63fcfa7190605fc04580690c5a0f7c004801707c601fc0c58c7f051e06846438c3708be1634032868f095610b235ccc0302fe022c03481db018619f43bc872117823e9c35c8c7589062e6261cc63d191e317423e8bcf092e2f5235cc06902fe022c0ed80c30cfa1de434e8c390cfe1d9c35c80170032063c1cc827a987318f46264bfd8cf61ddc3318bfc97a30334069808b0922124c24b8c8917a22f3c02f8c57222202d252cc08b00d2002452c807f18ae0a3c8558c38980f301c0614c21987e2f3c5e24c078cfe1d9c38b867b0eee198c2298ff497fb01a45fe4c03885e05fc5ffc5df0bae16b45bc4bf3979a2f3c62a4bf1818619ec33f87770ece198c38b8c749793114c0348bc882ff03b40bf42178186417c09e417f842e021c0bf8548979301f40048430972b05f431381d121263094327c3490765123e07a86528303025c247417f842e12d40c08c67010e037c313817f042e12d4610818182fe06045e482170c9e06060bf821709662e540c08c83208e31da0c0cbf10302033406f808b0d7a1c5417e8779056a1b1c14f4bf1972a085c25980df02fe021c3138183030e2fc464183b3075e40ac1928349076a30a48358c0097e3022c034818508f52e565ca82170bae12d42ef8bfe972b05fc10b81810966037c045808700d2189c0c280c30cfe1d9c38b86b917e608bc35e827b180e320a0c0c17f03022e5412b872518a92e5610b81810c9f12cc25a85df0bae16b4327818520fd06060bf818104ae2fc462a4181842e12d42ef85d70b5a060483f46718c5a026424b84ab0c4e2b320c0c17f042e037c04580870c4e06140c18b950ce206045e78c55075e0f0c6294181842e12cc0c08bc6972b085c259818118b119c601f8497014219c43bc872b202905fe076817e971b0ca4531465380ea0bac07042358d3a1b1c390823482ff085c043903102fd18ee22c84c08a37025c24783ef005a122c31682eb180603820bfd00303b6085c045808700d2030c33e87790d3a1b1c390817f046a407a14dc1db0116194a0bfc217010e1524801808b03b601a4061867d0ef21a743638721046a19fc3b3871706c6114c0bf829b056a31a411bc0cd01be0bf211ac36303b6022c313851b0a2e296423f82a1105a0a7c2488015045608dc11a82b50c7606240d0809d1eda2e345ca805d017130ce1b18c32a0370d8c83f501588a620742605003842e400c0439030a007076c10b808b010e01a4061867f0ece1c5c80a8257200540560ed82172016060480a901aa03f3f84645501b842e021c7f08c66a02b076c327cc690116193a5e1c0df0a91193e034847b818619fc3b387170d79060604a808b00d2030c10b80870c4e0ba48558bcf055e0acc15a822703023f84645867d0ef2193433d87770cde022c0348c3917a2010c23d4181811601a4061867d0ef2193433d87770cde2f0c021864f18962f141f281808c9f01a43274bc38cfa1de4326867b0eee19bc045806918762f0c1f2803f0303060404f500b8116076c03480c30cfe1d9c38b80872007316435e8fe118ad2e3e194866a8ca704141949098842f085c5c78c5f0ca6321262fc0ed0116076c7d38c5f00d2030c33d87770cc619fc3b38717191a3fd60348c7597fa10ca62fcfa708a632325c7c0ed171d30ce2ef85d717ff189c5e9c5ad15bd2f3e17490d4971f085c6478b8f190a085c329cc6f010e189c1768653075d2e3e10b808b00d2076c061867d0ef21a743638bd304ae31741b18b8f179d2f4e10b808b03b601a4061867d0ef21b1c6268bd318ba0d8c11782a097a7085c04581db00d2030c63780950cfa1de4326867b0eee19bc10b808b00d2189c17490d5055e0acc5ea82b5044e00fc23dcbe5013e11ec0c0c1810035085e0768bd317fe18f404b80df091e0fbc1ef8fa703ba022c03480c30cfe1d9c38b8c3305da085c6334c3380d2199c80a8c7e97ff03b45e98fa703ba022c03480c30cf619fc3bb87670e5230cc633871717fd30ce04581dd0c7a01a4061867f0ece1c5c33d87770e522f4c7d380870c4e2ffc610cc81075e0f0c63a4bf3810e189c6238bf3075d301e19283b2980703d42574bff80d2114c04b853b0a6e10c426083df092212325f9c3c318892f9e83f818312312f9601f80a297a714645e9863d19060bb46344bd38a322f4a5f1c0cd06012f4e04386270c7a320c1d78c77078631a235ec06907ca1af2529c0690d79194e1e18c7a842f01a432980690e2e10cc2278c64831b001403e417f80d20064219408781da066c0bf90ff010e095c82c81cf00d2085c52981e703d207ac061867d0ef21a74363872117a6062c0c68be297a72b447d3868517e604140c7836306ca2e5c6428c83090612041f483eb0a6218e47b64ad197fe315c640810506c6063a529c21721fe021c12b9059039e01a45f281f703ea294c568818d21a61a720c6c18b031a04141b18bfa95a3021c87f825720b2073c0348be70185294e568808702fe2f940fb81f5042e294c87f825720b2073c03480c30cf619f43bb87790cc6)) (q (ReplayFast.packedGroup 6 0x22c31785e30bae18ac0f381f517d230cc34290ab02b20d341eb83650a3230f46168bcf17aa125c0748049210905fe0bf8c1114da3f8431c4a6d82fe302460885e30bbe175c2d68a6d06aa2fe45f64a6d82fe021c5d08159181d05fe313817f012a0ba4159808714da2ebc5e58bd39832321a5e5c17f053229b45f990ab186e0124623806d1906022c313809505d20acc1138c8107ca2f2c5fd810503b2006c32687790cfa03a40614bcb810e2f2c5d74a6d8116189c0bf809505d20acc0158023055e0ad45e790ab0bc6175c0ed8a6d1fc22f4c07c8bcb01c20d546018c191922308e5ee8aab0652313a60cc0f90056008c602c4670109300e07c843d01092f4e043894317652f2e0bf80950c4e0ba45e582b29287021c5d3806d128529b60ed808b02fe178c2ef85d70b5a29b41aa8bd318962ff66008bf986522aaa5e9cbcf012a42ac1748627055e0ad404581db17a6175c2ef85ad20e60a645558beb184230bc24b80e900923114842816918392fae1948bbd073219c25e9d07317a529b62eb90730c4e05fc04a82e9056600d401582af056a2f3c85585e314da2f4a5f4c0870c7a2eda5ebcc8d187a2f541f28049092e03a4051801b17ae19ca5eec62d0956189c5f48bbd092e2b1c1cc8a8497a7021c4a18bb2979700d401585e30bae29b60ac834d0295250e0438ba51736012424b80e911a3420c051417f8bbe175c313817f0cb219ec7f085ad17fe061456f417fa0b2021c0bf865914da23445e58baf18e605a44a185490ccf10bc3334943896a250a5e5cbcb0c7a3f846474bcb86c6178c2eb83550c4e2f045e98ad7178215245e54bd3896a1a765e5863d0d392f2e28c8be9065231325e0c36314c5234632c808711a22ebc6418bff0a323214639816f02d22f62468ca6d18661962462c8c5072a2342531c62714c52e360438627174e2e345cf4a6d8bc6175c0bf835518aa30fc5fa83290e4a3f8488147258bbe175c2d68aaa82ff05fc39286588ccf199c21fcc85184a18ac2b4843e8e4b1c940a98a6c972f056463b4a6d8bae177c82c817f0e4a250c7f085ad0c4e2ffc56f818320b624624a1c9430c5615a45368c85189a30b434e806d01de2e56869823494db146431e843f1849250e5cc8c828e4b021c2ef85d70c4e2ebc1b18ad70a863f845e946cb81de3092139c08701de2e8a0bfc0871752054c82c817f183e316461f806d1ffa30fc0368087175219fc3b3871704e61b2c1f2843308a2056c62d47218a3231ea37bc21b07b91a4e4a190c907860d420cdc069018601a433f87670d26301409d4087810e066a31cc63d1831146e817866288f701a4047847a810f03b404344838e121c1c1df43e98a22158a1b2d07114d906367d385ac82ff1524342408786ca0634633808b010e01a40bf80c303ba3f84637417f8cfa1de43908fa718d205fc045848309020f8c25d8c6518e2117c5964365831a05fc60182570e4a189c8618ad6831b0634175808707d20d940ed8b952056152433d436586ca063404382eb0c4e0ecc1a48325208e18e21b2c3e9031a021c28d83650dee32147f08c808def095c0bf80870a921a763138beb18b90d960458069031a146c061867d0ef21c8412b817f0c4e18f45cb8c5519023e9c1b28c828a370fa40c6817f0116021c034869d018619f43bc87210dee1ae428d8c828def19f43bc8721010e15240bf808b18be1ae4647469d87d205fc0458069018619f43bc87210c7a1ae464180970ded0fa60c682eb010e189c1f4838f20560ecc8238b95064a0d2431cc08b00d2030c33f87670d263f945fc43eb96de14e45ae43e98d3a0fa40ed867b096a32021f4c69d031a095c0bf808b00d2189c061867d0ef21c845e08b9718aa32047d384b5190632141b2c48315ae12041f483eb06ca18e25e0c18d04ae1a740bf86270c7a2fac365cc5d096a315a34ec18d010e1a740ed81d917822fea34ec17f011601a406186cb0cfa1de4390869d190a12cc35c8c828d3b06340458069018619fc3b387170cfa1de434e86cb02fe2f2c1b1818f17a3005c5294bcb84ae3174259867f0ece1c5c12b86bd18b11b2e0c6817f010e18f43658bc198e601d419e90f9006a052a33dc1db03ba321221fc55316dd06360c6808705da189c1d783c3205610fc0e88c22887f063431382ed010e0ebc1e18c45010e0634176862707660c941d783c3076a40ac0458069018610fc33d828f0eee308c61a86ad1796081221fd05d018506360c6843f010e15240bf808b096a12cc6408c8307ca1af4241871514b31de4390418d887e021c0c685488deb025417480e08917025c245418d83b610fc0bf808b00d212d425980c30cfa1de4390818d1892312c35cc3e50905063604581db00d2030c33e87790e421b1c25984b502fe06342298c8b17a212020c6c08b03b601a4061867d0ef21c84363867b0eee198c25a84b302fe06346458bd114b211f20c6c08b03b601a4061867d0ef21a7433d87770cc605fc0c6808b03b601a4061867f0ece1c5c80590ab0dea1af41478c3a887f05fc045806918061ae421f8c85188e32040ee80771f4e320c061867b0cfa1ddc3bc86630d3a1c8424183df17ba31fa21fc6b918062f047d3808b03b601a4061867d0ef21c840bf8bfd18ea112403b83df087d2ff633e87790d3a19ec3bb866303b605fc045806917fa) (q (ReplayFast.packedGroup 6 0xd4480e902b0c5e07e406181f305da03e404880e100a640ac31785e30bbe1784168814f010a092c0e38145007602cc21c840f07fd18e6333825b8186189c17683c3206e0eba0cfc0871746196431781c917360694484417f8eee1a6a061c17f018605f42f185d720ca0d3c10440c3818618e40618c63018631a4061862b0c5e0f640bf827902c605bc33d806b03be067c0f8867d17b630ac616810109ca096a33ec62b0ace189c6358c6f09ca154457c8393159d067e0bf80c30cf6077c03580930c4e067c07f867d0d0a096e09e86950ebe1a0412d4685985613945ec8c2c8cfb19ec0618c6b17222f64637467b818605fc8328bf684b7023c12d4365820204ea061c36500ea05fc83280930bc6175c31380c303ca067c01a90f9069e0f3c36e40c386ca05fc0618c7302fa021c5d780f905d619c410440c386ca0bac12b807502fe419431785e30bae18ac31680c307ae0d3c84d86eb046b0b9407a8300818705fc11a836505d6030c07c867081870d940bf808701862eca338c3570601030e0438257175241945cf806b174607540478273018619f43bc864d010e41945cf806b011e024c313863d176e07c47f0819f21de2ec407f8109174a0f945ce822b009a006a333c08717590d960bf90650bc6175c1aa823582fa08220bfc65902fe31cc0bf86c7046905fe1b282350bc6175c338817f02d2054c1a7868482ff08d4338817f0ccd19c613c817f846a05fc2f185d706ca19c40a98169069e1a140bf82350ce205a463b817f00ea08d412b83650ce2178c2eb862f0cf618b436682e500a6054c07d8169069e43e411382eb05160214048821b042602cc3298491087a1a8a366c0fb05d60bf2338c0fb05d619c4180467b82d219ea351c23502d2076c0bf825720b2088c10d853f21020ad47ef86cd0e961a8c393872115a20f9423e46cb83ce038233dc0750bc6175c3758153069d19c604383cf17590d960bf8235010e095c5d4816918a508d61b2823518c510fe11c826886cb05fc11a827904ae31441b183650e2610fc32dc0c9019a152221fc62b0e2601d454a43658c4e0154029865b177e237213cc087175508d611a817f010e2ebc1b28278846b09e411a808717660d940bf423584f205fc12b9059046a0d9607c82eb0c5e18ac180881b07ad08d60ed8257010e189c5d4836315ae20a411a87790cfa09cc061427984f2320c6428519087d09e60bf825704f231641b18c8f185218ac31385690aa62b4c29d8ace84f305fc1758be901f20c0433d825720b218bc31583d706ca18f461680ef0c5615a431386710c7a31741b1822b105209e2338c627186230f460d83630a3219c21b2c07506ae1baa0bfc17f06ca3032363c08702d22eba1b2c36502fe318a35ac07100ae02121b2c17f06ca18e463046858c4e0d8c86f467f896a16b231cc08702d22eaa1b2c17f18d20d94315862f02fe0f6431c81f50bc6175c1aa90cf21ad18e6315862f02fe0f64043863917550d960bf8c6902fe1a14315862f07b2076c0458087175631041b28c6f0d6a014c078854900da021c5d58071096a319c12d83e50cfe1d9c38b8085089210ca35acbc30d3b0254317862d0c4e40d415743658bc6175c1b246858c5618bc0bf83d90c4e310462890c310522b5c55e8395046a1de435b909e8ccf18bc315816907a918e62f185d718de0d9628c863906ca05641aa46398c5e178c2eb862b069a0f541b2425b84b6030a0fcc6b5210105fe32c817f01b6033c04386270c721a145d781f918aa2f4c15941f982fe1a1431c8c470cce175c0fc910d03d643440368087175e022c0e780dd0192035406785df0c5a1b2c061867d0ef21b1c14e82b50d3a014c05a8c05094e16941f6846108811a76641862f0c5a2f3425581c9092e069447e41f9810e2ebc0fc816918e5199e0f381f50ccd1a1631c817f01b6033c04385e30bae189c3428bb318961a741aa8c0106522f0462c82b31832324234ec685010e2e5c5d946858c4e05fc06d80cf0d0a0acc01c82af056a2f3c85585d70c72022c0e780dd01aa177c2f0894318321694220846508c21362342c17f0d3a178c2eb8adf06aa18e453681eb019203542ef85d70d0a014c60285a520362aaa34ec5e30bae2b7c1aa863902fe073c06d80cf0c4e1a748558bcf055e0acc15a808b0bbe175c4a18c190b4a308a34ed10306c61a745314adf82fe07d40f380c901b618bc3158be902b20f5c180481b82de206a555c1eb01920354043862b1752014c54ac53f010a1c96288856a8d0b18bc316862709560724392836314c62a541948c1d0d0a2f1254ac62717de1a145de4725983e30fc5e38bf5092e069419488c88d0b069424b88d48ce3154c569463982fe18e464185d7010e2ebc2ef85ad0c5e189c5ff8adf0a32060c642891918e607ac0b181c68c73175c0bf85df0b5a178c31c8c4b0ce20d545fe467183ea2e6231cc17f0bae177c2d690730116073c2f186270c720d5434281eb0ce202645e78725152a308460e836301de2e5456b4a95865241fc1b18bf494db021c5d48363171919c62eb85df0b5a18bc31684ab039229b45e28c1d092e19c40d28399119129b65f58aaa8d0b178c2eb863906aa05fc2ef85ad20e6022c06d80cf0c4e30cc0fc868521562f3c15782b317ba0ad4113810517ae2aac28c8beb152a0d9231cc17f20e6) (ReplayFast.packedGroup 6 0x316e2f8876298b30c1c371831c98af07ec2b34c558ed61e22292c53b0a49314e1c9836a98a3022404682bc989f107c27046ef8dde3ed486e4c4d8a6e1482625c7730c11312617883ae988f1c343954c418ed6182261dcc3b063d30fe09884de987b15dc2ba803a985714bc6154c3b8b9a182261cc5d90b2930de19383b8986b04b426d4c33870618da618c5031fcd30be1c0863686db0c241b64c2da1ea1822615c08b011208040db4c299fa61d144bf8608984b023c0d34c2380420992610c3ed08ba3e6260fc05f01653076030826a983707640ee81db1c1530668488714982310cc28d807e981f01142278c0d8866302628d807c824301340904c0580a602ca601c1ed021e065a600c5110ac92ffe07c8bfd80b23dda5fdc1df065204ea53ac22f14e9028e074804b093a028a5fcc05708de02121fcc3f907ee17aa5fbc2ed01f60f2417c4bf58452409c8088276824309440904bf381f62f725f7c07303e603825f6c3cd0c6d2fae01f8459093a01f45f4d00101412f661d783b1070a2f625f3c5270ca91b2e03986ca97cb0bb460b4bdd87920c025edc3b117b30c3c7d14bd787862f56176830097a715642604bcf87c210c2083c10702952f3610380a10d5f42443574bcb896a103a5e2c3ed178712d47cc436786120d9a5e0c49d01412efe0d48122977b0c745dccfcf176f1bfc1db4bb58ab2081a5d9c45f1f312ec609e8bafa02e09ea5d6c13d0037167400d4bab8e8e14725d4c0cb01920eba16cc2db05b218da5d3c3ed1f312e9601c842c9747116c0404ba18e1a12442044b9f82462e7609e8b9ba0aa1a1a0a1c4eb02852e660d39028972f2aac1034b9583ee15025c8c3ed081d2e36015826495f30fb422042e187c210ca16ec2e10c6a0b7256fc72909812b467c88582840b0814555c78b0d612a562c6826694eb027c7e4829c91a319cc3c5c68b02450fce314870707710fc61f983f10bd50f4e02e82db094a02d21a9c1a902060f4a1a5c34b0bba0d4a0cdc07503351e1e04488d08f0b01b488d478381ce4212266c4cb0999166603b85988c9701bc325477f83a6413a3bec08d1fbd18ee076863a8d73023c35c477980de427a3bbc08920451dbe3138faa8ecf03ec7bf436583a60d923b0c07718091d7e0e990fa8eb702245f2475988b6347a03fc06900fd01ee034807a80fb01a403e408180d202022c1c5ef0b050626045818881470224051429d811a0a720c5c08b0315063e045818e886701bc219409f8112027a23fc08f08fd10c60378430886f01bc21b443580de10d213bc06d04ed09ee036827a84eb01b413a414380d6050a09ec06b027904fe035813e828301ac0a0413b80d604ea23ec08f08f9120604784808143022405043218be20c8218fc5f1063d0c8e2f88322863b17c418e42a1811a0a82305c5ed0c15183e2f6860e853f023414f45858bde16122bfc5ef0afd16062f785808eab1dbc3ac47398efe1df2368c77f0da119463b386508e3f1d9c39c468b8ece1a2a0d3c777034d19263bb86488e131ddc38f47078e121c1a379c7090de51b8e38486e28db31c2436c46c38e121b0a355c7090d551d4e3aa87528e8f1d543a347358eaa1cd2354c7550d511d363b0875a8bab1e2c2ea46fb8df61d3239fc6fb0e7d1cc637d87308e231bec388473b8ebe1cea359c75f0d6519363bc864c8e1b1de438646298f0e18a23c0c7850c511df63be86288ec71e0c31446558f0218a22eac7630ba9006e32a801a8ca3194400d464d8c9a006a324c649003529b6082806b207d298e03a90f8928717c486548298bfe3f6a40dc0951f651d2e0328f768173024405c40b5812202d2142c0750509122604b8488891b025c246428980ea0a22143c075050d0a2e03a828a8567025415942ab812a0aaa156c09505590abe04a82ae8e4f02547b542b1812a0ac21bcc62706f1110603b8440829701cc0a540b3812202ca058c091016102de04880b6810b01c4042437f8c4e0dfa1bdc62706f50dde31383768e43024c7ab4199812606620cbc093032d0676049819c888701dc221444580ee11120cfc479033d1c5e1fa8f8c8e27015c7bc428d80ea0a3237cc08717691bae0438bb28dbb021c5d846d5810e2ea2366c087174d1b1e0438ba48d47021c5d146a1810e2e7a34dc08717351a560438ba08d27021c5d74689810e2ee2342c6650ef21a2409146818b8218da33ec7610da919ee2e282de87a702340ed836307a6062232cc645070e3d8231cc5c5094d150e0ed806d06523f92223c58d0859103e03b844687d707ac2a443d387a60a821edc55d1f0d0f4e82586a084b71d2c37c41f987b618cc1e9419f8186178c2eb819f20ca1a4a0cfc1f9033e096c0618a750cce014c7fc8ff716f2177c2eb85a5180a16b212dc65901860bb431381f904b5067e32c80c305da189c0fc83b303ee07cc53a902b071e18bc31581c9033e150c4848bbf081e05942b383ea8a87030c31383b303ee1c820cfc0870a86067a207d119034a2f521ffc53913c5096e1d981f714ea1c820fcc0c320560e3c31785e30bae18ac12d83510c7207e45e781c9029e2efc0ad86210cb2242448d85190a2e42320fcc6390186175c2f1825b06a207cc81585df03f20ffc7f085ad0cb218bc0e4814f177e2f9c48443ffa056196431781c9029e2efc390890883f303e406185d70bc6))))) (q (q (q (ReplayFast.packedGroup 6 0xdc44428233098d1ee62e6831e8bab12fc1b885d5110908ce11985d589f22182119c4d70f7201dc038802b1a3613248a782330ba91ee603b807519d23b3a2eac45b1d51132622d8f48898f12fc224807700ea01c4016801d0baa36e4655887f1baa1324263842d0b1a1ee2263c4bf0baa01dc0388cab1baa371422d8dd10c361324442879708b203b443f80751b72019c2128861098e21f23dcc2331b6913262ea87b8898f17dc304876b0ed21d5c399901d09de160c26384c9008608a464690268f7301dc0388cab08b6141c6e845d588a632ba119c28f0f7108c611982310ba932be0388ca7195e32940b68cad88a232b2657c07100e607ec0b9850700e244c465751578e3241d42ce907d001e04f28aac5730b21454e2df85bd0ae616528a8c0d7018e16fc2e182fc8f07022c3c1514f8b1a30722d5cfcf0645169e2d585d90b4d45362c682d104d1387e0d690c29aa7354c70f81a91ac5354e0d681a31aa5452e2e280af095d45263b591479f9e0c728a2c2591285424e849860ea2871d5c89ec25f0b09430e46880a099ab1edc6814cc380e2342a608c019000e3042654c54719a931ce039807119850dc6286837090ff01dc43f845308b2373243fc07700e232ac2258ca89093149c84747b788a6116478d47b58c020d648614371a2620dc403b807500e200740158d231da63d1c22987b5051e3ab47a7887f04d51ed603b80710f6a1ee21b8c07700e20dc43dc87b709ea1ed63d98473083612f43da437180ee01cc1b8864306ba44c43108f271c0617fc89e43719092180406b80d500ea01cc038835b02f20d2c1a88f83075e0dc4639484980ee01c400e802b109211d42da85b304d61fec4438259018e035c180807700e63a4c6f1913d89ce21a25dec3071779212606b80c700ee01c4424845108b60c0467b4849a27a20c43f68849101a212c2ac830704b20c748a0cfcf227f1bfc1df513d80ee01c443f8759109a17fc890487f8b5e44f425f887e981f0f846074ce980ee01d4038845108b633a289ec5af0b6a213289dc28f19f144e6838831ca26f0f8420351358cca44ce3868406998301dc03980711a4633042738d1ca263036406a85469867189c619512f876a4492896c3951f8e0edc895c7070f2531ae1c58c6aa2533f3c18f51278202085a892c0d7018e0c02891c28f1d19448603b80750ae616a25e4c6690e322f2288fc64b04e944762f285e90495446e08a810b038d446615982ad061e44561c18378a2270f842268430a22308a413a510f804a00b401980391ea61372391c70f0e4544362d08e80a2170bbc16382fc8c9f0bcc32751078946440e1f78488a2033f7414250ff816243ee1c28636831f14640c750f980d6078434150f787fa17aa879c113029543be078808498df0e0463747418e8206da617c627185d3e6e3228f9aa1d31384267842ca1cf18042dd861ca1cb14247e650df8ba20c8286cd0d90e9a16042e485d10c163f4419050d98dc21dc419085cd0c15435e0f48f56a13f15cc84f50d58c6212ba869c5270a6e1472868c38b0b8a02bc17144138826108c01d50cf872a0ee2865c05f0171416e2f8905aa19317fc861c6430c3d42e632190ab8a1a1882854c0910126086c0e250a18e6613c284fc5b10b1d426e12a85849eef00c41424dab9eee156a6d0cdab1b42069469b50938ed63f3c86e5085863e420e37187750c1142062fa904ea0ff170c31b507b8122025417182dd0b86368a839c50309b141c63a686e0a0d71dac3055067860e0c7a831c091012604b40e5504b87120244049904aa0bf0c1c32f831ca0bb36a40d28d2ea0b73e3c4a150598ed63f3c4a150518bf2413e2f690f68767034406780970766030a825c21f0391411e08d81caa06314b432a4e1d8ec61d342bf4dc985c6034406283009b47007c018826a9ac335846d1432d8bf20cb26d6cdc9035236326b0d0311b5a06a46b04da39b46387281ac2d305f9197e3719034865b0cb4304865f0ee941061848fbca07f0244049821d039140de06880c505f940d63ba860a9b47368c0d68d50a063068c0d28d389acb06a46b2502985de0904143502385d63a0280fc05f016940762e485cf09dd406e12382490bd54056319862b062a402e2f582491f453a0611c82869cef03ec1e782f89ceb39d42a785591ced39d67a085531ce939fe7408f4b0aa639fa740c54f0ab23a02801c0f5058a02d2800c1ef06ea065a7fec0fb03d203827fcc0fb1fef07ac0704fe585d20bf27efc2e9058608ec1554fdb9cce3bac78881e905da0f241d44fc9a1721da27b3c5851ece182a7d9c497092634ea604cc0908613eae874851e9f1b1cfc3364f7f807e125c0504f7983b204140c4400d81d2125c050866f0d8a1c2423f8481001a0064612818505413dde3a987809ed7013c0914f57812a0bc40704d1f85e60a12648c101020a34aa647c1151fc532363268664842f01ac10b4c8b8b1a09aa644c0650075321e2bc8c858c0617aa641c5950b82170c05c4c8181be03341438023010931fe0f6810f029531ee0e99063028131de0f7837505e20ea263ac38f05320dda639c3af06e62f62181c0f501690bee18180cb05f531c67da870098df0e84187837698d702bc0e64c698ab61d4c3c84c678212065a632c41b09c1318e2f2858e98c30bc41d84c5f86ba188262ec5d10b05) (ReplayFast.packedGroup 6 0xf241a58cff0652203a1dec55f064e01c47a4807500e634242ae84bf06e222141de8813079b0d2c1c79082877b0dc4442807100e632e403a8ce70652420a1cfc55f064e01c405f8f49046601cc65c810100ea339c5fd81bd1a12157425f837121062212193c453017d08160398176837b07840bfc4eb027902fe03b80bf079a1edc03b83cd1e5201dc1e680bf00ea3b0c00e802b01da05fc331902719163a7a0bfc3cd017e08cc03980771bfe04042248205080603b4193855d1e4e07841de838f0ac207ec03886dd018e007482a817f02760c947758fdb07920d841cf8637037a0e141c18e3901623de40d48d82864f0f3403b8eeb079a02fc119807300ee37fc080820501da0c9c79381e1077a035c0638bdc877b01cc03b8dff00ea3b0c033834b1e220ca43ca8656864f0f3403b820500e637fc20184f300ea3b0c2998371097e2214193838f06520d2c409432780ee3bac0fd8f11079220dc1de83270c1d100e1198073079a01c408d8176879b081405f807705f245640b68204873f035c063802d003a0bfc2e285c308590be61e7912484b7077c5c741c3838618da102c0bf046601dc1028e671cba096c76782d7177d096e03b80731bbe040403a8e550082358c072825b05f219cc04f82b5079a3934342902685f3096c03b80731bbe0404020878a84b701dc6b180e500e6377c08080751caa010406b80d5018e00a40d08d53032e0d842238e6d03be0ca45fd8b8f0d2e0a3c12d8e4d073e0ed417c82b50586100c72b4447805203540cb836101ae031c03b83c32002395c87e840380ea01dc72a822f01ca02242248067005a007430686c9206641a43288677204e1d6c7268491080639f42238e72840b01dc03984a5040a2e740e98df2973b02fc11980eb008212fc10386b10d1601dc0398df30202048a102c55f089208cc05f84a508b62e74080912f04092e7603b80710dba01cc7068b9d1c210816075804103a608125cec61b1b69129611981a1017e11645ce84a4977f01dc03886dd17d92e7606a8029033112960d181a100ee01c436e80c7003a354c71c8e45016612945f68e34971b141c2b5473589de1cd4625455f8466046c039807102e10f4e1478e92879b00745c640bf80e201dc0398cbd0466340c1e680bf19a2074c080813d20c21ac407784bf040e06840d68c9f00e201dc063801d01620f4c67882c519ed0f4e077807100ee01cc65e81d30202023410b418f835a039c05040bf80ee01c405f816d1a3502fe038807700e613cc08d80d5005202fc64f818f199606640dd8172831f01c403b8073197a046c05f8c9f09e6040436e80d9018e00740ec813d0d2240e41e980b3016217145ce87a110be13840c19107104a34641c1818f0c6e34742af8f86973b01c403990b287a701c403b8073197a04040ec813d0d22403481c80bf193e13cc08d80d90342048c0c5804f009a344c66e91071a32146468e8173018e0f4c03880770dba036406a81c30c6e157c2a040bf80e201dc0398cbd020202fc66581d9173a1a7a05fc04700e201dc0398cbd0202035c06a80290332068409186870d164154339813d017e074c04f8cd1056a39dc67b43cd80e201dc0398cbd079a346c2728db91a391a7e0238bbe86df048c345869e837b035401481bd06de065a6dcc0d901aa15221e6c50707992f360d68bcc9b37176c26d4ca7808e039c70f487f8b1e21be2f284de879b01c403b8d0300e632f41e68d1b02da334443f85530a7621ba43fc07700e2036406a85411a390f3627284f509f20dc44424233994e08cc03b8071079a323468143cd84660f3443f4ca788b2329a1e6c1670799329e03b823308a63c6c1e681671b9932962b9858e8df71dc4307453d8a7a1bec34c4233879a135c6cd8ca7046601cc038850702da114c651915b194936d68a88beda24a0f461e88bec9b37329c1e6823322ba01dc0388cab1baa186c0398d9b03c203b403a8db90892019c6e7907d20d216fc2c690271b69373e06c80770112023c69e91071b9d457626b83cca29f0e140cc4dc58dc60c8a653c3cd00ee01c426b8ca708a63712656c5f70c110f361198071079a3d24656914f19f2114403b80710a6601cc68d8cbd0a9e13948988860a29f114c22d80771e0944c60b0856499d3182c7e8831e879b0f34656c077195a114c22d8dd0995b01dc0388cad19550f366748f49079a4492674cce91e9301dc7a48453229d33a61198ce907a24492674cce90a6618dc0b08567224a44c4229845100e601c46698cbf22b7154c2758860a263112403b913109920d748a8513180ee01cc0388cd11a36156465e84e510c108ce898845304654076117878490fb097c19184c7a0e21612119c4c7046621f4898915b08b601dc80e8f2497eb0a3c5fa515b8c8a114c03b912522b3116c782514f88b63c92898c87d0466131c03b80711e9244c480e8645224a33da898cf4908a240740388645224a33e2841cfc90f1140760b0856a9e9301dc0388d0308a2341a767c0d7018e0bf2674c0d900ea01c40168181195f067c375487d8a0e08ca2ead08321b908ce2ea84c709ae08cc229807110fa32362258d0090fb17540b384c68bab08cc22980d901aa01c42ea85471a4508ce64684c710fa08cc03b81670f6d3236263887d00ee01c40b38d0290fb036406a80770baa15047a34233897e)) (q (ReplayFast.packedGroup 6 0xab245ed1d7117a14ac51d51d78a4e14bc45d51d59542149c54d51d3a3a62bbc2948afca3a7149c2968aeca3a3174c86948518ba621428e7c8e30a4e23928bec2810b5945ee1c2917b22f944a61c284d909be13cc08d81bf0c123e8c3b58305225147362f68c2c8f7317b432a8fb509b2137c279811b0f72464a428cfb50eaa0c844288582a397046c83351c98bb217cc8718609049a41b28e3c251131121462008850a38b0c3c1d28376a387142c26d4b49969214b429788f8a38314b429788e0a37f14c44534b49969214c448647958c061e528ded1bd145a14c445e51bd8a5a14bc45c48bf945e14c445f51bb80ca018426f4c598be231628dcc3951ee546de313830f0c0217aa7bccf79055946d61ab8ca88cbb197430551b3872a2ef28d8c2591779248612f82591241462e8c58608a35f086c0e64f798aee3de28d6c6e3235931061df84f303f615923b2c3070eca31025afc53b16bd46b62e6831ca04b2a3457a8b45204a2cf28d5c25113052f6e0cc8bdb06f546a61878c6f074218041ac875b06994636187860306a13d568c68f54a293097c18391490c1143ee31390faa34f07ec1df51a58446159a8d1c25f23430c1c18e50f787f643da6e2cdc50c51316662c8628a33f0e0418783a106f1467605f880ca3370174059519984020fca8cbc39507e5465683883208dbf0e5436f51938be230b28c8d1490f112f6e0cc8bdaa31f07940f4837a9f233e442c0518d860e45228c5c76b0e863d428c4c5ff0b59461e0668180a30b437418f830714bd460e1008e82a3032dbc27b8b5ca2ff41b4304517d812e3d4c26c84db07de04a401d517b812e0fbc26b803b0326072a8bccfd10c1d45de2fd853b211d45d606e83b0a2e714e45ac4c3f884e30fa8b8c5ed0bde29328b7c4fb09f22d8a8b6c0bf10a920c605f8830a2d702fc4275169a2a6165a6e7c5f71b9d459e17482b2a2cb00d401b82b301be0602897c0db01ba44ba8b1c2f122c307bc1d7436d82fa0db28afc11b063d0cae1c7832aa2bb0c1c190515b871e18fa8acc6410c6d430686086089f7f083c07043679f7e0d9a820c5f12081454686e8fd10f114536124823b0b2144be159911f8072060287fc41d213d43d61a790ef83da043c0cc50b9872a282a859d1490c1d1b7e36f9066a16316bc2b990ae994b16bc6524ccf8c36333a857c5ff0b4542b67da8322a0db16ac3b550258a7644b25b0c53b16c1404e5c2853716f540067ae8c149ffb14ec78b4fdb86463ed43a24fc9804a09aa5cecb9d02f13e2e1b68fbf12853e067e486089ef308ec2ca4f498b5a16942d98f989d9f143c2b14eb9883a165273ec065095d39de8668a389ce710a4736c2630b29395e0f280e098ab1ce462a4c7b80d631ea72ac357069539361c990ac8fdb02fc3f64e4585d20c02353c6a70645388612082ef0565387e0f282249c23174c18f4dd5a1ea183a6e7c4f7185936d631390fe864f039c1934bc981da2f2223dc0ed08f51a7e081869e978303a45e04dad85da3ff2292c4c50a4931362938c4c97d703a45f54d6580de41b23bbc03f0eed30161218c0484d3019413446c983e21b226b1c1f103310e7e07a839e831f011c0c74ced86ba42e2327c1f30c9d30561ca8fc686cb01ac1b2476181f21d82043c0871f15302e3208f8084af022c0478c151f4e023460582570bbe175c6764d578c4e067401b902101ba06040f780c29a3307c440d46518b361942678c05321dd1c9e17787268767189c1d94ced8b5a22423eec4b5184114863ff85210fb9214608d84de8a4314cc2f8808b011e1dec7dd852110ed1f763ff87dd110618c442885628fbb12f43ee48518fba140c25d885099b708e414247dd8fba170442d4cc39eca0af23eec88919861f742e2885a99870234044825f057e1b6465ec5f10c5132a6187834c993b09642c04c738c6213642ed862098970bac1454c47806a00841354c0586660a225f6c23905112f762f48350979b404c03e4bbf80ae42c25cec10702f52e3e608911e910b08bc13d48619b5a3902201c4031aca388241bc6030ae6168a3acc0f90601132626487591a49132622984c89037045c7f14277845209da409c0f1180909a6161858d047609a23cbc0e90f0d1e562f583f10f1715ec01d447d87c6124c23e475b8482206a1e9c3d31d711b2625985448cef19dc36488ad04b222d2364c25104aa22fa33bc89d1152097c44f46518bb2177c2f28fdd0ac30bac143439f858a0be602f80b08467101c62384c0817f0be405f845300e208cc03986a1073e1124639861b1b6a32da223c1bb01650c9e0238bcc84670e7c17c83270abe111c224807500e208cc676861b1b6a3392119c2f90a0e08ca276c65d0c1d08ce11984bf05f20e7c0b68327017e01c406c80d510c213ac6544233817e12fc43084eb09da08cc17c84f3097e0dc444286090eea1c1c3cb810100ce03bc0e990250cae082c19483b68abf00b406c8180894b07340cc444781ae035485780c285f302fc22982f8880706b40d18d5685f302fc22882f8877b1c044bf878885f308cc08d807300e205cc0388cf905f20e7e05f823300e2007401583270896330c6808cf3073e011c0268c9d229a336a1cfc071064e08cc0398cb91e9202fc1de84eb19e60e7c348900d0abe01c40398cb9020201d467380d5018e048c0d08507044a) (q (ReplayFast.packedGroup 6 0x13cc0df8a45241229441e3c5ed1ba9029e8f2864723ca17041c2812d0436138426f81cd038e17942f480a721c6163c5fc8f6d18fe05c486383c706ed3db61ab8f6ca41314b42938a2aa40f0de41bd809524014816049809506f527c64f88fd313d1480e2a785591ce139be73785531e79480618a83170075457e10c81cd01e205ca829c57704953ef62f88fbc9e0714b42938a8497570edc58547b985d20ab23b7c5f70bf22a422a2c06b20a506fe0df8f030a8906fe0df854524022eaa0dfc7b90a8a06fc7d8876ea27316bc311476f8a6e149c2f8877b1f7618a4371838522be3d7c0be84bf097a2c7c5ab8b550ede409632188288edf2d5c5aa85730b5e164c812830f0edd1ee62a292010f7217c48fb9139165a47ee096850b09c11ee629b85270be20e14314877b211a1b8c7dd838f0f7146be09691ae8f73149c3dc915f0bd247ec7af5201837e3ec28afc4c30ba6457a8fec53915ed47ee0be8378a3e3176c269861ca3d716bc5b651b5874246d28d4c25106393db68cf8c6f074206ec7bc82e903f115160df8b6f0a8a2e142f8838516c614ec2fd84c523d62c2c8d48643154a47941838b4d0a521dec8478f6d1f760e3c2b6851f170605f42d785ff0b4a1d6c1bd51eb96c617ec29d8fb1169a14a43bd8f5d182a423c8ec8aa48a8b17c47d88b4d0a5231520dfc385012e06fc25986c90a8a3ede06d81f71f6d43fe2e090fea3cb170487d51d9871e40528e8c11b2109457e8af84dea3932a642948a86a02b18041878385202946061c286d30e020edc1df838f03f60ddc0e6829901320af28bdc50d23e10eee1c286d30e020aec160829901320ddc0e6838f03f60eea823c259125d0c862f886550ec63ed433e8321057e026482351438a2a3e1289cc4fb1ba944a612891a0a1a717e48c9501586ee1d6c8f54f03884a107c25e84bf163d384612f855f8bea43621fec52f0a5a23f20dfc479037e0ff48fb855f175712f45a2455f8be244a426284bd16790ff62f8901516dd06fe5d5841b0946109c20083fd037e11e42af8e11097e2cb2708c5270be244a432a85cf098a1d545b289e704be160a2afc4010abe3e9c313809716de27dc5bf825f1f2644f4295875d12221b8c8bd8035062a46845528b8322fa1e525d5c3fd037e2eac70884df09b23c0c2868b7a9e07046c23c8f0321ca17c423c8527225213147ebc4bf16493c0e29385f114022e2412f86550ef63ed47dd91d10641384623c85db099e060406f80cd1c222dec4f78b7516ba097c29c8ced05fe099c74c4e11898617c42939128975717c423c8b6f16c638445d5852b122138468f283fd170a2dbc7d385db099e06045b180df019a14ec67682ff1e063c1c2258b831e1a16cc59841bf837e10946dac3ef091906fe7d384791fae06fc8fb8db516f642c45bc4db58be21dec7dd8f510c2a42c45b34615897a2d5a0dfcfd70b8244e48a181bf09be046c2f8877b1f7619547da84791c22434a0dfc5c10abe3e9c04b85db0bca133c2ca858f03020334257805d01623d4c6da838504723eb42d681bf09c218545c551438b82149c89ccb7b194a2de27ebc5f108f22dbc5c28fd7202b2d342948b63175713143c0853b17553f5e2e08ca517050ff62f88fd707fa405420083ef091a106c89c8527187e19543aa85f5239a44f427d8b32a27327bc5ba8b2d09f6450c30750159fae0ff480a87b9202a17c423c84c3225246046ea51298f021d1c86950158a4e27bc5ba825f16ba17dc86c448584be2ef21fecfd7090a0ff48944c3f897e275a1fec5c1084a0e0489c84df09b2046c2799015084a137c2e0855f0bce15dc1fe91d70302042406e8c3f033144e62e084250702157c7d3809708f2130c2ed85e50bd2133c2ca81810ede03740be8721095e47640df8f5309c208e427985ad0c1e1dac5bc87430a4e148a242cfd7090a44a624691f707f60fbc3dc5015a02a1652242c5c1084a12140c083fb07fa137c26c8595023613cc80ac24d23f1121621285c1095e1214066855f012e44a426f84d90236016c27991c91b6a02c409481bf202a00ea894c4250b8212bc06686070bca47ec2ca4fd79fae42ca86cc7891ed21dac2e89146a16727dc5bf825f21b2046c8948401216544a612f8f67227a173489c50b389c213cc5b190b30bee17447b44fd796de17c47eb9129091612345a680df00720fec1f78529055a19546378fb5154a0c1c2fc831f185a046c27984dca25317048948181007200941fe826521c544a62e085f5084a037c0668f79095e31bc55291fd0bca137c89491ff80b602c28fec3070b82438c8c8c24d23213f5e5b78fd7091a2d341fd83ef0a521ee27ebc4250b822dbc30384af23fa06041fd83fd0f72165429591fb1fae24428fec5c10c0e03348fd90e30ae62e0a8fdc05d0c8e36d28fcd06d0c1d47de2968527168947d61c7865ca3e714bc2938908a3e304b42705143a2861daa8f7c4f709f62c928b9c53722e547b62968527168147ae1ad8ca8a3d30e5486651e784be09644944b4fa3ce14a42938b4ea3cf2dc42968b46a1bf3ed486f51e5825a137a8f1c4a309c14786301857b0bd5477e12f82591261244e8ef8b710a56244a8efc5270a5e242a8eeca2d0a5228ea8edc75b06ed45f62f285db22f947660558427095d30fe04b8c3f00760fbc25781bf09bd475e7d1837905e2) (ReplayFast.packedGroup 6 0xd9e4a1839306cd2c66184830714b9283682c87888b0714a48bb448580e603541d7834a877728141cc8a0c842312fc25e8b18832306442798fb9032213cc0538fc3042217d480a858321b108460c884f3090a0c3c1dd80a7061e190410850e7877e07ec2b55047896a11d2242c19109e6029c2428fc3208e43664eb84f913cd411e0c884f3090a029c7e185f50b06405651484f914711216242819109e6029c1c2862722b2087417f44c7898e0c720c8c0a70322141c7dcc0a7135319147dc4191832217a48ed8c34832306448ed89a9025a1384200860f0ed61d5c2c2913d208d26a60c88a1d1352183c4bf812d23013f0e20d8fcd09c2133c7e18631095e129c0e08f890ac93f0e2b5856303823e24254458384be4362124c5db09b10646124830f0322476c1ddc38514022dec5288b1516d2097c2fd853b1f86097c191831d02361744270858307753f0e37086db0cfa3d7415d8c750c7d0bfe318856a8493476c0c8835f04923f0c2a480df019a0bfc7774249814e09242b2500b899e3b3e20a84d8849308740534191a472029c32091db032208462b580a7070a189c8ac85c7202a0e9c32086010c420cdc124900b0c82179410890e71fc24622124c563014d0846320841b1d9e13847f0815f08e506460538641070a189c8ac91db0b8e08442b181910a92037c25a83b10ad60ddc0dc875b055a136c2708249083647c48c485baa3b7141c0534485955a2c541ca84849f6f032c06483b0890b28045288aad090a2c52108c0a7070a31847db82110ad1476610e856aa3ab0bb41d851938bee1972859c6030b4942868968fd98a66158a7e1c38503223eda6e7d2290ef52a5e2fd85fd152d317e2ff86410a1e3f625d5c6410a1e15aa190c6410a26317a15fc4052135029e19080a716fe0c8415f80a71712373c5d5852716e9373e27b8b649757029c1908b65014e0afc1908b890bee464c52545cb8bda373a190c2bf06420c1418785cb148a2e144fb8aa504be0c7437187750bf2182a2e5c3210bd2172c594c4f31869172e190830f1756172c7e1852716513f0e1908bab0b960c3c18285ef0c521b8c18e825f2141172e5d583210bd20afc5008b7b0a4e172a5d5c5ef057e29445d58a3e86433f0c19090b2a29314a45a650b3857e2e1405390b2a11f046c7de4fc58bca16923c5c5790f153f0e1908a4493e3105426f4321870a0c844f885271f8a3f0c27b853713ce17d42f7825f211e19543c0838f1f6a1d1c1bc831d02fa174c28f50a1a1a626f2805c4db0372402a7e2c3211f8613dc51c4fc393e20c842f78baa9f0317d47c04bab8a4e375237dc6fb0b012ca62fa89ef22922a7a4f8c9ef147e097c2af832093d342843b448518aae0efa2e5c5ef04be19543aa8fb506460c7408d85d11652137a190cbab0a4e0afc2f7838514a219543bd8fbb0a6e172c14c832102fa27c47af825f0986173c42843218bde1ce43c6838506f20e3c8bb863f13d217341904fc188021382614c4f71851160e20087550b052eae15f8b7a967b10048fd46fb8e9a1bea3b2c5f90ec90afe59e82bf014e2dfa59ecb3d057e27dc5228b0b16de097c5b185fb0a763f045529015071e18fc3c9870717553eae262853b0a3d32a618791db195139de2fd84c50a763eac31f4c6992e214a44c042bf967a0afa62ccc690c7d2cf667685db246d0afe05382bf167a47b4587917323aa1ce43c68b65182a39dc8664b3d857e48bc59e8c588b9714dc29383771f460e3c0be908f0b963d7a59ec5370a4e17bc39c878d182a12f459e8a8d23b2433262cc2bf23ee27bc2f787390f1a28fc12f8c591f85198639c913e857f198415f817d1f8a029c5b285271fa61d1c3c091d58be2292a7e2c0a716e939de1c790151551198615f817d0cc239da594c4010b05198659483ff13de19844f34b298bde3f14293853716513f160538a3f04be04b48bd9237080217a491a4fc396ba43341c79015153d39de2f78e770a4e2c0a73bce7716062ca63bd8fbb1ebe130c91b46619fa61d1c3c88c15219a0e3c80a89bc857f0afc05389fb014e0afc8b98a4b0be22c3c59486611f86423c1ca8aa896530e142f8830f06b640547d183a5053204b4919850d1f8a0bfc0e580991986149c5ac8b2909ea3bba7e1d12d23a919862fd85fd15250afe1c286611f860c3c7d18299025a45ec91981cb0802026415f8c3e8643097c1904fc3a4720e14630820f1f850ffe29b83fe9f8330547e091a08cc317bc91d9015071e198291dd23b2172287291dc5ef0cc148e62f49237825a47f628684da9cef14dc8fe4661947e39dc2938660a017189c80591d6857f097c89e82bf0db21d7291acb7513de16143aa83baa467106c8fd523187f2103a917c4bd15e930a62fb8c28a45b12cc245522ba01a1c52914cfbb0a3d489e02f81caa44b0d6c31152238eb6488619b8376a43f05843104c619f4631841bc521d8a762cea90dc4b3091148661838fbca42f18c42cb52158ae6164a909c1c7039603cc05a4c858ae63212616c6290dc60c742e68c2c885317040558429095d3ede0678fb6a423024404b84aa804f024c01392069e9f3a142a98f4e837f48041bb40a7837e029c20f8425241f2914906c4bd097e2882905c12d1f8a407c0e550c78252137a053d17b014d318e26c863118c53db629c85371465029e09680a709c2)))) (q (q (ReplayFast.packedGroup 6 0x6c2f685f500ce183c3b48f5d040614e48668f471da6384c6ce929b09d204040ef813b04622eba101c01b00ce00b406c80d50a8e4a4c05f807700e63d1c7098dd71f0210d408081df03131c642ce813c80cf006c2f6888109ee217c2938c548037220406c80d50a8e006c033853906e245b4401807700e601c400e802b08e6107c44687c704d6096475584e71bc9006e01680d901aa151c00d8067831221b200dc88100ee01d4039807100ce14e42fd837119823d1c7698e131b3a324c3cc804109d204040b981fb10f6149c2ad87510e9e1d0c7ae82311ea23f4c86683e50036150a0c4d29306e100b6016929306e206243f8886d0406203c2fa811b079b197c833420380ea01cc1019083071e0d54187882507260d5c419420380ea01cc1e64189a526036406a854703120dc444b4189840633042fd88810236035403b807500e600a427b8f471da6384c27489e9031206840cc8e4914da1a5c804917f04ef0a3c13b41898bf6220427b80751da601cc70980771e8e13a44f4820302360354014812d033239240ec810514da1a4481c85d50311080e2fd8371110201d440187f309ee131476989e90fc6080c096879c84071fcc44080d5005206840cc8e4903061f9c8cf8f8323061fa2016c5db0f2248dc0168f8311021e441b8820309e601cc03881790c2602fc94792908f23080c016888110ba13dc419802d0f223e0c440820310ba13dc279807300e21fc43d081730402046c36f88690c06203a3c8c2030bb62ca23a9d12b2485080e016820310120dc48b6850b01b203542a3837111021e7c2ed807500e63b4c70992970f221d4c9418c350f5520261018ecd10da17fc434479f910221041b885391065080e94982028ee714b439c4203910200b467587730c0620ec2f986090406180c1928f81072e21cc30487690e66131461484f10a8b022c2a247738be618243b48f5d10121dcc60a87e28ee722042f986090ee61d4c4049283017e00b42ed88310f3e2032418c8090be61824800876884071dd43838203077d1e7e03980710a1630d47c1879f02e60c1c8e84809805a17cc2ed807300e21fa44048831060e142c61a8f831faa4212675c02d19d617cc30487691eba20cc60a880e99d7180c4344847870a0de2016ce0f25264a5406c80d50a8e176c063807300e2019c0168029003a423c42384490a163f347098d23186a122405981991e963654724808f007e039460dc1d91fdd211e06c80d50a8e22042f9807500e601c405f86091f02211c3b58769071e131461487430e66395460d8f5109e213bc406832908f633aa847d08f0a16211605f8844a11f21a4301880f25363e02707ce0f252a220427b84f310be149c4348603101e0c1c8478d9aa53701d40398ed30652384a94cd08b1da1395603a80731ca9472e0c18fd2a38704b48e14ed5a3961372768c30906d13b3629c88809c1f4a5444087f109ee036406a85470a723b3403a80771da201cc7078f811e4e0ca41ab87e29d9b22043f8853901b203542a3929509ee01d494c8ed31daa01d40388ceb0fda11a476680ed181d4a662f987fb0c061f8c4f484e900e6384c28587ec93d33e0419489e919594a5e2f9863f065220843018892a5274a4c4405295910221741b892938a7214dc42f52918a722112947c07700e211d242ec0bf10aa176c440850b1f9a12f442e528d80ea01cc2f385d906a140562b9807700ea4052945c07700ea16cc2d352898b8621bc2ca5275883e427a739c5c51ce5438e2e090e2a2e3170c93a51578be245c280cc62720313d6e3008f5a8caf01ac32b43c58c8a0f12604c06b22ad1d7e22c804500f900165e484530b3a1d7c00b8005181145068a090dca50f17bc39c52858a52195261bcc370c15469628391a4a5070804297855aa5030b9c17282f5056549fe29b8fc6895b024404b84aca4fb3cb42758f2497b305141a84027870a024c04a80cf01a22f64013520981e202d28eed20923b949ee2ba84190b1d40ae81580c2a4f3179c2ec834ea4ef0e2410f81cca4eb15dc1308590a29b4534159527383ca3f8a938c3131fc549be29f84b6a4db3afc1478cfea4d700ec0c99206a4d307a46304c578a66315c1dc5267810a05ca92bc30924ad499621284ae98e3094463852638832133c26f5261a4c22b4c2948ac8a4c3149c2968ac6a4bf18f474e525d812602547d1525b8c66073292ac09724a93b6676c8d7b056e3a5a92cc395072626b292bc39306d1285631b8a1503910aae17482aa9783012c5e04c23806a308a92ac3ef0075494e246857507de1652928c1010279493e17882b2a03300e401a8fe320320374926c1810185492e1fd8488a493141c27052478bca1652922c2f3050d490e1c983b898e30edc6388942a4833c5491fc63d1e5904660c9811902ae071a53bc603157e17aa532ca6514ed445e1c98a5492b3010403e494992b2445c4a4523d84a20a4291dc251128548e608985ea957f0c4455f448580ea035c242523583ea05e255fc313007525661ca839912b129de55f839914ed48be1c9863f212e0daa914cf53007604a426d420f839a072c1078fe2a3b702bc25551818bd20d32870c39321c145de10e8564a24714e429b8978a1b33acc8918cf294cb0e541c98a648217042c08685ea952f17d454b50158b5e17fc2d44fbf84323efa7dcc1e9075d) (ReplayFast.packedGroup 6 0x137a966c4eb08691dfe31e92cc8ab70c941778d33011a036c14282391a5e008c0e780c91a6e156c04292b102de112469e8d4109ce03bc94b455b8efe325a122cd45192e03ac0e780db00d22eec2ad832519b60a14177828b1a5e09141218d330b42167c2f58d3d256e303c8348d3b1a9a11542698d408ab7351464b80eb01ba2eec69b8c7b1a7a16842ad4c7b839e31ec2758d4303e234ac64892cf8116195a63dcc0918f6004c21b52cd83e2350a965c2c305f94b261928284826b04d469e85a11a8904d6011808508920904699808d050208e41798035026a10d496492c51a514b269578d2d03a603bc6044135806a4b14694813509d607dc6a152c7848234cc04682391a520bcc2758d4303ee196c09acd2f1a52139c6a084eb1a86089c018802b01c212cc69f81350c9b4a8464b413587ca01bc02186bd08f61c5409a864ca58b07cc0a552c389ce04ec6a081d302da34b2338c0f905d619c469b4c8b8472322a365c0fb0d954b061a38f530bd54afe1758d34a473077c0358329002241f484c8bb1a13a005413d4011801e00445d843498692052c0889238a023404403f52bd88ce16846408440a57701c407c80e0a57334b4192806900f2038c0bd833d06ae0ce46988d3903aa069c5fa808d1a5e34cc16182faa56f023483e4fb382ba34da644c28f1a6e0cf46984bf387e23222252c4a51a6a03bc1f28bff1f662fcc0e98d2902b635043f481890e592fce5ff8fb3254603bc037808f0fd2069c39444a588a24a8a13fc27f0486090411c82dd07060ddc5f9824304820df401a838309494ad61e18d36a567052c69452b1a562008c04284671a894ac607c8d34a55f05a469b52ad867a34da1fdc4b307f54aae19b8d36a5531184941501d811a4072953c325254b34cc63b8d2aa5473504950c16f1a6d2e3e2298b8ea53f0e140e652599a6e454e0aa8d2d03a231fc6954da182b234da377c6ef1da1357e2d885c322a502961c580a50399319e26d8c3518cd345622584531a292ae62ac854f1ca129ce6af8da094c329845388399157129861ca839314bd26fe5398395072629824d7d259135e0e644df4ab794de0e6455b529387064a4a391c4930e454a760e984e702814a6e0808656a53340a481182e4a52f085c6049295802e10c2949c37d03de0dda88bc2150ac929761c9839514b925961ca9116926b24d44908964a5230d6c1a5528f81f24a0e02c80849b4f0e4c7b944038806369a904c0910126324a901c503189d36c66d88c14a333024404a86310c660b9282ec5c51ee136a629791989ac30e546b04d9fa0ba367a6adcd5b1c2a06a46d44e4d8b863e6a1b3c9431f9e1bfc1b38e4d06c60eda6d2c5c12421354e04a8093061e0df2677cd531b49326e6778c9b056e33626b2c1a5040d062683a8432820b076408284eb031235928fbc30105b947ce2848c64a0db09648368788863300e401b831895a717042c7486f884a21bc87148d991b22b4c29788d691b314ac29388d8a39f473c297852b15f9479e10d812d18d547463138ad6a38f14b429888d8a29347dc8a48b6e9cdb170c2158e6ca3070b9407a80b2a30315dc13090e2a2ff47cc488852b16dd45e6212914aa28f14bc39c4c5d98ba451a876c101027d417e2fc905ea19f24f452182551349427e8f391c713e54126824897aa11f174418e451ba05e1cda1b8c51b06e11c2e385840aa10b40bc385503981da1d7a800c0f108e9080e02782029fdf180c1aa4fd584b228327e8cecb1c0a0ca478c4f8387220eda1fdc3fb03013dde08d90dd09e645e21a1c5eb0b5a3f741a14f4b854e0df25d2c02317490d0e179834305093b3612c855e9d571704212858e9cdf09bc2d24e558b86164270dc42509b11e5655f87949c2733f475e828f1d35383e01c80310056008c1c281be972f04040e98b968e470f8c23f87230811379602992089baf49341f780c29b57018c26c4d5f9bae36ac6af45978b82165a6ebc1ad1abd2aee2ed918094e72aec1cc8a729a3f08e41a48d1e9bab075407786749b6344ac8674da59b4a34f26d3cd411b4e06946d84da59b5e06946d24d5f9abe068c6a74dab8352386a4dcc993128a097c498499984a2095452646af8d5e282412889b88d5f096412a8998841b039c0d6818f0d5e08326abcf7701c13536021807c99d700cc2164c1d820a04f211fc23f1839330632d80e099270e240e44bd389f217dc3048fd123512ed66ab8694975f2fbc0bc49e989ce13f244bc3e50865220601f807c8acf1914283817b0ace05cc26d835710f707d48794873861a0da2434c08d0116353242fd19522791c4676183291e2119e6388867890bb015c13582650b86163a427c6410ad521060778bb49077480c73748338ae643b2177c24105de0a12418c0f9103d209625883f5081d202624f82c08fe7194481185948fd311445e947e787de486a3e3c06b00da0cba109c52f1b5507e610983a303f11eae1ab821b03f11e7e29587388f3b17b42988c548f3317b42988dd48f2314647144751854a029a3a7c1e5032d197e7ee82888ab73014207923100720cfc144454383c2139492844e989ce444a1b8c3e5086108c60878d62828707840a1420387c2113420340d9a5321bfa016c5f70ba9006e00d80bf0059019e20f85c3213d00b6285884e803700b406c80d50a8e220403b807500e6)) (q (ReplayFast.packedGroup 6 0x4aac1424bcd82fe2f345f2c1db1a52022c0ec80ff0cad04560ed8d29022a2f946988d37065234e4192801517f634d4603c3c307612fee1768d3497cb04545e6c325006a4afc1424115822a12d46a181db1a5207840bf80ff096234fc04786568b3301f4003c00704f5045669a81db1a5201ac08a82eb05da0ba46988d391a66077c046834702fe41f21b1d017110904560ed8d2901fe00dc014802f002a2eec07092bb01c603ec64b8d2d03a604ec32b859d0116000c3348d2b00fa045408b84490b3235121a3d09d1109076e1b18bcd1a6a0bac698806d021e34ac0ed808b218a368469b8c9701d60d1a1b1c10f1a562f3469a82ed1a720ba4699836305d634c411790890541076e5e680df021e34ac014802f03a2076c6968d391b5a34d25e6c02f005200545f280e1179a34e469a8d3706720f0c7db4bf1867234da5f2c0cd179a34e469a92b506012f360bf810f1a56076c1c78bcd1a6201b40888035179e34cc1178be50efa34dc15a8159192e40741478c231a5d2f9604590a2979f0acc88a82ac979b4ab401a8284976744543ad837e92f7078c8a983391a711d861138039004615ec4bd83250c060a042d28d310ec209ec64b903b0cc605fc3af90271a7634bc2c6845f174a3e6438b80df019a40d4255497b806a00540a54863862245f48f0465183be01ac0bf865107e2198c834905502761dfe007907c87e305fc5dd875f1a760fc403e844908a634f46a285a1088519460ef806b02fe000c884464d80da34cc0468663034e34dc1cdcd3903be34a40ea834782aa34b2122c55303f614cc69e8d4508de35042b284e310c609120c4cd3b1a7a0f840378097089205fc00a84b3068e34b41cd807101f24aec37a82ed1a6634e40ea8189256d0e6e69e8d3b192e05fc60743479a7a34ec0bf92af181e325a1a1c0eb00f90a7e14f81e303ae34e469692b517c90a7e046806f02fe301a122c17f00de4abc5ff8d2d1a76075c225907880ff0bac17e82b5060219442178bbb096634fc35e871521122964122859f00fe34cc35c847b053e0d841cd81851a7234ac68c834280ff12cc69f86bd0e3a19b4229838702fe0b0c1778241058e34bc9408043074201fc69c8c891a52077c23d4245a0520a1c69982270539073e604843082932f0c6a280250ec234d200ac149192e005422480c91a6e05bc6a0928308ae34ea0a4c015029234f406e845b08b20d1c6a0413588ca1c5a00ac1cf0efe34b400a8d3903e607bc0fb8d291922350c2a981351a821394122813c826b25ec326401582fe25ec64b8bb30efe34b409a8d3100da073c85386b3002a34a40fa8d430aa6082c06480db076a0c0469a4015826a34c4036817f1766073c83e909d065209ec00a8656976705fc0a48d3d026a34c406e808f011634fc69583f503da07bc0f88d291a72350c91c84e51f3211946a0497b82fe04d4698897b0116000c0078d2b03da07bc6948d39179a2fea4bdcd4502fe052469e81351a6201b40e780dd20fa41a43af8d3b05370fb45d9417f81da03bc0bf41498536325c22981351a6201b40a48d2903ce34b407781ed1a56022c0e78bf08ab741d47fa429b829234a414d815b0ab5256e2258bce8ab7052469481e71a5a07d46a185531a82159422884e316450a6e0a48d2903da34ac04581cf026a34c403681e71a5a03bc83e907503ea350c224855b1a82138c21a4149826a34c40e7829b1a5a03bc0a484eb1a8607dc0f88d391a56324419492ce8ab711bc6a24149853634b40778005192e0524951429b826a34c495781e503d607a464b8d2b1a8634e407684eb0535052609a8d3109ce052469692af03ca07a464b8d2b1a7203b414d414989ce11442ac8149048b1a6439f84fc829304d4698929d029209121a3cc211a7509161948d3882ff34b49578c968293073c0f981ef03ee34a4648817f1a8504d62ad8135192e4ab412241358292156c0f38d2d01d607b469581f31a7204d406480db00f6198c36292d9255a156a0a4c55b01b603540678bbb008601146978d3b04720a1c1428603068e05245f9455b8ab64b54694455ba542156a3bfc1e91a7207ac31e8d428ab709149578bbb02ea0ccc19f855b07f21dfa2add2af02ea35046948d2d026a34f4273855b1a86154488b897a8ab709141998337026a036c0f8855b048244622adc1f11a5634e4699837f06c6256a122c13505de036c1428243256234f41228d291a6e05bc6a084e7255e34b42ad894c848b34cc0f981ed03ea056c69c8d2b06fe350c6a0836309c6256a09ac1351a5236841224135826a31ec12252bd8d321c7421a413581b60a1401c8245026a1dfe95e8d44826b34f406d828500460324122808508920a2c0e781351a7234dc0b78d4109ce10d438c859d027a1dfc6484c7ba5ae35142d08d3d064a4abc69680ef18f54b5e06480db050e0a2c0118039064a02146a292af1a5a11bc5fe92bd1a8234ec69e929d1f2e13a2122c1cf01b6325c96b8e8120520a2c6978d33064a32240468d29048a34b407681e51922195a96bcd45192e01a40e780c901b616842cf8d3d25aa34a40f981ed03ce34e46958d2d011603ac60790c51a76422496b92d9850a0bbc1138d330efa0ad417e8d34a5af03540678bbb050232241a3814917e634ba96ac0c901b634d41808d371a6a0f3c1228d2ca5a73e5c0a052d187ee) (q (ReplayFast.packedGroup 6 0x1fc07180cb0292325c142828b1a6a351407d85a11a5a34f49638004805334d4014803d002a34a403f80e30292325c07d8d2d03a619ac69b832507860204046808b2549020600a8d2900fe03ec69681d301c603340a48c9700d2069c8268663008a02045d181431a7500a601e80151a5201fc07180cd0292325c034828f1a6a35146978d3701f60f0c69681d30052069c83e866320ea1d7c0cd8d3b0012294c14d8d3c80530054694807f01f634b40e9808d01164a9c014419b80fe038c0668149192e1d7c03e8d3b08b6050e2298d41184234f201ec0151a5201fc0718149192e01a469c81df1a6a050c698832917ea351401e8d2e828734d40a18d390292325c3b68d2f008601fc0cd80151a52077c071806914c60bbc6a282431a66167c95b906907e109a60658284828709a40a18d3084eb157463d427184722fca0a1c1490286325a134c325002a34a469c81df00fe038c0a48c9700d22fd46978d451a6a00f6014907d1762195a014c07f002a34a40718149192e02340078d33027609a42ce8d3b0cd21d7a00acd35005200540a5803d17e234e201ec03d1a7a00a400a814b064a09c4698807f01c6052464b8bf51a5e03ec69681d500d2303c69d8d4504d209fc699427180520054956814a807b3ecc69a8149192e350422d8029002a052c03f80e3019a031c0628bbb01f605ec1a08335257248c41fc86630ec200ec01e807c82ff112438b407f8292325c69a8d4500fe05fc69885a1033505fe69a82751a6605fc0a48c9700d20a7c046907d213a22143419033045e09c417682a1073234e214fcd371a6a2f5c1cd4271811a1a0c819827084eb052464b8275051e0cfa13ac17f1a6a01fc03b80151a6e0a7c37a8275096a12c46978d431a7e08a4047911120120b843c2429f9a6e05fc69a807f00ee052464b8069002a34cc046906f213a402414f87c301c212d43418d4305c325ec87c8d28853f34cc046817f0292325c03482ed073641f213ac2e11a6901fe03f8d3d002a09d469f829f1a661bd41a380731a52052464b847b03a6077c1d4429f9a7a052464b82751a7e1af438d9009096e156c6988885053e11ec19292591a51156e25b82991a7a052464b82751a7e1af438a8a5900fe005403a82eb1aae194c63780930d7234ac23d8185105912de13a8d3f1a7a12dc40f8d30896f052464b86bd0e2a4224117847b1a6e0e6c14e82ed21f909d669e8149192e05fc03f80690052005404b86531a6209d41a38d33060234dc1768d3907364adc84e8779064a0ca49594347802a449437a427580fe005404b86531a6209d469e429f8292325c0bf80691a6e0f0c69c839b065209fe1a392b684eb052464b845302fe01a413a828f1a5e34dc1e783c31a5a34e40ea82e11a6619342ad92b684eb052464b817f171d065e177876d05c901fe06f807f05fa037c0a48c9700d200a400a82b504ea18d418082c705a634cc697808d04560a3c6988d371eea0f0c69681cd1a7203ac0ea81430d06312c531903304fe1df40cb427581be0c045dd84b680ff34f40a48c9702fe114c3258c1101be2eec13a8d3100fe34fc2598d43053e34cc8858301096f0f4469b407f9a7a052464b845302fe304432582751a62351423c807f096d0ea61d48d388ca309dc0219010894b3f7414343a9879234b219fcd351a5e0b8617492ca84e30bf415a829c829305246a2424583a61144273824500264a5a0a4c1491a69091622882708313119c2d08c810889052669b814917fe4abc69684671a7a09142528d43031234fa0a4cbff1a763684694816f1a820b8427384e51a7a05246a142e19a82115c9578d2d0ab205fc6d08d2903a62c8c2b281491a7a0f840e74197832e34aa138c1d309ce073a0edc44b05c1066e62581439a6e0c9419e8337067e0ccc69486511a7104560eb8c248053050c6a1867102fe00a408a8d3d03b634a407f802f002a34d40cd8d2d03a6001464b92bb096634fc0478216833719c469a802903b634a40cd8d3102fe2f92014c17f022a34f40ed8d2909ce35040a18d4301fe00a40e981391a5a4abc2ae8c9718f634fc1f28a530e3216749618d368053302469c8bfb0052076c694819b1a62301c69b8325181234e45e68d2b00d600548629089191209c469a83c318ee0ea469983610c1a0ad417d4c89833634c45e68d2b203a1e14699822906ea34bc7ef8d349813076c694819b1a620ca4603c67103b634a407f86570053050c6a18029005e00540478d3f09663302338c1430ce2350a0cdc1431a86066c338c0df002a15220cdc19b192e00d414286711a69066e0ed8d2902fe03fc01a8c070336077c69c8035181131ee2598f86980f045469e84530286350c01b8015011e000c69f807d09661224336854109221cc41b1c54b0981050e01a81431a620d8c17992c9028634c41b181db1a52078408a8d3d09d62f3469580ff02fe42640468d3306ea38821b1c63d1a71050e0ed8d2906c60ca40a18d3886c7045469e81db1a52078427580ff02fe004484c41439a6a050c00a8325180e34da0a1c1151a7a076c69480ff05d20bb46998d3906520d8c0a14be5a47234e469b83c3182d2f3669a8c7b179a34c40ed8d2905da34e4194817f17c931ee0bf8d3503b634a45e68d3117ca34dc1948d3918f600546034c7b83b634a40ec808b01fe0c940bf86569813) (ReplayFast.packedGroup 6 0x38de61684dc9bd7037c06d85409acb01c40a78d648e1708e471b828701a22fb40418bf91a86015c0388f570e1635960a2910f00751c2e71b805704723d5c135857d248a40a42b081891a8611247ba8d651be637bc6cc8deb1be203bc0ea804f011a0f840d3870a9eeb38dc11c85611bda05a46ee4f65809e102a7abc2391c6e15840a781631bd938de02b8e369ea308741a04f499a8608e479fc05704d615cc42e4e37847240f26f0c5c5095d36d60e9813a9b5b139c7884da1847220dc1354d6580d601bc6f94d459dd6139c6f64d4380ae08e420f826a9a830ad45df4d3f80ae09aa69ec017081534ee2b581eb0ac534e602e826a95bf14b48df437f848a38da196c32d06fd0456077811515bd28d629d8a349a6f41643044d3583ae07846f04d338a9e3d3a134c2690109304e60982969a63138c2728e069a5f09642634d2d8be616b2695d1451f9e1bfc5f04d299c36179487140d982fa03622e9c50b18c90cd631a833486d3422c3a183690ba63d7a68ac5f919d1344e07b86b499d7007c6754cc18b624552648c0e91921036606c83b8995b0d7c0ba4c97877a0ee2463c60706bd231646283930732231a648c4970f0d30ee1dc86ff0e023f3c4bf8c3a94070e541c98a0295932b2429788d490e70e444394c898402490a3afc5e70ebd32060d19242822304449624c7b8732433262ac3991f8d1cd662a850b0a1a141c2798c7b0e6a3f5c5b14735885e17dc262873498f72cdc63bc4bf17091cd629d873498ab142c5968507189f12fc5b74c41930214e44bc4c2f897e12ec59f4c2d824e04bc01d4795828a1e52527c1d1149d09160778244984b074c0a045678446159a0c8c57d032130762818fc2971f142c5c74c118c8a46921b7c35b06dd123e048848e87cf039444041f989c6444a019c35703f1009e0198026838307041f3447b837211ea434c08910d130260f69004980f0e149354bfb870e4a025f8c5f118592f762ff8f48878b141c1e24027803e009a5ebc31123c12f361f692d096432c8429c8b268a7b14f49284bb18e2e12aa528c0f3183d111e0798446949f039c6b24a4b85d63fe2522c1d9183928fe02f83ef094610b21e5c1ef1ead0f061e083cb0c6d28e62ed8bdc8317062c2288d148317062c22b845b1a25062e0c58f3e946314143208562945304c4094878a943b170420e84a694170bcc145481f8a16313a190ca31147e28e45058321148a2874527881f0c6249d250ec321148a294450e8a4b0f1a12fc5d88a28973f2f340534a0b8a1a2e7c5058624973f2e7c51485b3149d0eb628683ac979b171487d4a0b94a228741ad8a0a947f0c845228527147d29465e68a31946229425e6c35d173e28a45eb8a4e946328e42fb8321148a13dc51f8527179a28c4304876b0e863d4423c8fb11495282e875912d14152f9623b8b9108e92f5e2d990c8979b0c8425e8a4497771c740ed4bb1864229148668a4f21722e8e1ad87c2973f0c8425f8a44971f04bc21084dc903f12fc51443978502092a190c39714a20c847ad8a0a86432e3c1cb8a51103e14cc190912d1439292e9438a4a971f0e5c52885ff149d2d6e10e8b298a0a213a567c5fb07262f84895863e94d714147ad8107a1e6041c26d4a6388221362460c507186920b629581831b9d1ff62f68738872f17b462a8789103e14cc84187750e0e1ff43ff88c1143a0e5c1df80ef034e1ab4077854b220a20b2460c64511822e324bdc57321c5230610f882d918214ac51f481f903e190452885f50c8a287430587750e0e310440f8645143a190452885f5218207ec2838564903f141c2b147c78b8a30ca3e1c5b322851ed62d787b48f0b075c0ea8f808efb02742988f6505811de604690a48ecb0bcc1bb47618c0233b23afc34f06a20bcc25247338b1616ea35ecde502e11ae639c8559227d1a0e12c866a8cf3012c2038679014119ae2f887630c521d34371866a8ce3097c3ab8fcf0cd7423c2c0465389ee32b2326c3932199192e0e681c5070a206a324c1d3040d131e18484c68be70fe47cc40b781e602da2eac645185d167e2a8851b89c610c428d84fc8ab721048078f6a8a2b072402d81c689e3018402e81ca89df03140678224896f04240cc447b82120fc60f2819887cf03cc1ecc05b01650f0e8708a6a875330f42c9439b8be23dca1b7c5150c02188a1a3c5310c510d061c581c6867f14c432a4335895e12ac1f78180865b453c1bb430d812e12cc7fb42e18c6218d41ea42a196b614e45b6427f87020f5a138c30f24e108b62ed85e9069d062e68a84591a3504e603a8270826f170c2ca402d948a09fc1838b630bb617740168385034217b42f98b290c1e1dac3b48fcf0e861b9439987c716de131429d876509e23e042778137071e0f9c18e831f06f208b4026812302fa1a1c292808f0c9100b613f85f30bb600b456781391652183c3b58fcf128628d209cc1a1146a30d41cc830d09e63e0419685d503c201340808b9e805b2b6c13f81a10bb60c341cc8c3509e6183c1968f810ed604e409b853b1f9e422c51d802d1da2250c0c5804d06dd0a7e1c581931f460b240e2429b9f1e44a2142c395076d09fe3018aa484871714053419b8c62129a0a4c5c523b5050e2f385d9069902062518db480ff0e241ec403d81de069a014c0f5058a3f9200ac03d005234c495580151a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81406a807704d6096c1ad80d7018e01d403883010b72384a03bd16b00ee01c4285841f08e5096e8b580d50c06096c2d8912084b7081406a825b06b620f4194888d0cba17dc43343298f82081406a825b06b620f4194880304b20edc37f87a18eae3f3c8478c9c865320f43e0825b1d9a464c3f8425b80ea0354301807700e60e3c7f785e70b59035606a80bf04b6215440687ed017e007401583290f4209aa194c0bf0f6620f406b80c706020ca412c884b0f434054426432980ea01cc6f18bbd06523a22388c85d1c15035606a820506be2eac00d46df860e345206ac2050dbe1c44102816101aa031c112816d18ca480c3d28859110e1efc29886830ff51c4603980710a1604b40b9821d00351b7e945835e890b0e2c05785c505cd0ee62758df684b7231c102c25b22d60354063807300e2142c1028179025a089212dc83d090a17b48b5807500e601c4288817903f6087412d86df069628e41c78fcd0f420ee442b8707068d1b7e12d87f100e201cc8b5851102f208140fd811b107a1b7c407425b84b601c4039916b0a2205e40fd883d090a01d440c87e306960e3c64b425b890a17dc038807322d614440bc81fb040a046c03b88211b721c4412d927c8e2301dc0398dff1c02138c701425b907a07ec417807300ea0d2c8b5807700e21c442738d031d8611cc20f80ed102e41b412d482f80ee01cc61d8dad1bf9208641e838f186d12168b5848500e601c4285820502f2046c0fd886d090a200c41e881922822084449882e9817075c103489380ea01cc8c68892903320f406b80d5064a0e541d888188e23206403b80750e220ca42738ec6903301cc6058dfd09ce3c52242c07500e6206451c928d236e1212605c07700ea01cc60c4819981620648ce4bf98bfe188240ccbf90b662064605c83d01ae03541d880c706020e547734bf99816035c06a83b1017e2fe260cc7111c0d2fe65fc880c9817302c00d4bf980ea01cc7e84bbf90ba38225ddc063244d2b0660191b518fd08160388204947712fc25e8ac0946b3a3430d8e9690ff1704212887e8f0f16d420f850918c618721d6c60107591c2e2da92170b6a18742ec85928d3303dc0b5928309c1195e2ed85091fcd166e2bb82390b2110fe02a808486ff427c867426984d2367a138c8130c7242d2049c0931cad09a66ad81ad0346352a0e7cf6d146a28ea0c4cd89035a39aa051c5591d0d012e2308fec8027015c11c8013010a032c0668e81009606245d38f3e809708e402b801304d202140658e8101c6033406487131a2633c46d08c8b0096166c05181cf1be210fc6a441cf88a20c9412284e7039e10d483a872d04e213cc2a585411ace10fc73a42718982396c24e8d5c8147004c67887131af2015c009808501963a0411c82691b42012c2cd87131916344c0518ddf04e215641bf459b89e6015c009823904d2021464580c51ac90dfe6f98eff029e12741938dbc84e3028c009871304e207546f98d1f1de909c602b8013010a032c7408071018a08e41348da10b36180c6898ddf184e4b02051c0130e26344c72e801300ae0214071823904d20c94389869903a601ac04481a70cde36f402b8013047209a404280cb1d0236846458163177e0ad40518f1a809709c4025816302ca3c92025c271002633c40258d9102de360a025c27106fe015c0098085047209a419280e31a2602240258daf0202195c0f0865b1cf5012e138837f00d6015c009823904d202140658e811b42322c19280e303a61a646e6849d009635043c3469983a6022494d427180ae004c11c8269010a032c7408da119160dfc02b8013010a08e413480e30e26344c6788270887f076c20487150afa424421f82b5014509c602b827102ca397c6bd8f0103a602242b0c44b1ead09c6192826b0afa158400a8d5d1aee09c41b245618112102472d8dbb03a64a6a1bfc057002602140658e81047209a46d087131a2633c42b0837f1bba35246fb816504d636642c681ad1be22f0460c81da88131274025844b07c2076c84284088ac30dfc706816f1bfd0dfe009871302b2056c777427197761a620a0c4e7257a0502009cf490472015c009903d2489073e0f084eb25a64b32009cf490472015c009903d2051004e7a48057047240f47a481890e1638640f08bf91eea057c6a18449047215845f68287064a036c13881cf09d6004c0a080ef0d32397c7fb8e5a839f38d40f0854506fd004e94b8013039d3556044808f1aa93986259924a84e30424138832d1fc538667a48057047240f470c4e3581de397209ed2bd027938667ba8bf90e163d240c48239050e037c06d856102be39842a4856486ff38d41bf8e189cc3151c7838f09048a39827a4cbf902c61c2c0998d4304723d245f692451f1d04562a981149fef1c740fc4d879cd2361c0d28e3c9eeb05945fcc70b0266350c11c8f7517da0a1c92280cb1fee2fe40b78f8e9fef350c2704ff587060dda7efc50309c13f5e7a984de9f8f3be42738ef49eaf0f847ab4fc389ce13947834f758472015c81e8f4890bb217427584e51e6d217679c84e71e791c2e6a182390e163dd479f823900ae01c45f68287028a09ac0688c3d10b93dd63858d4304723dd45f692451f86058c7c74fc38e163dd45f68239248a350c7c7816f10ba3ece2f284dc9f1f49e442e4f758e163d227abc06f20ed) (ReplayFast.packedGroup 6 0x3d4e8bf90509e9317e4305876b1f9e245479fce3711553c761908b0f0bf2182c3b58fcf1c6e25a278dc5f90c1621644bf85ed1e0e24448284f0791fa4a144844b0b8a16107c7d9859490b317e4585860b0ed61dd47e787071e0e21641904f079da619747838ed3a2924142585ced3161619747698b0b1e0f181c6564ed3897a3b4c57a4f0190de10948c08ef584c6006a769d233097e2baa10cccf119cd029610c80a49d9f14c429488e29d0f14b48274b1b96d614ac4864b17962e13ec27c8b3a962f2c5c27b8b1a943b170428890ff083a28742578825216a11ca741c6070b793a066788bff05cd39ee45c8529117532b60968cad1c91396e096838324ba396c41e4e759b4a460464b8e1a9cbf20942394e5d8706396e18a82a71f464a4c25b465d8cba395e31988549c9308741c581cd015231ac460850721d132b610e8511195a31fc0e386330ad5197610e812d0a0e207c0e384e118fe10ac8af926686571e942f48ad3054e09bc1958ff48723392432e9129072139267c1895e9c8b264489489fa9c6f09648d04e35849a046c4374e19890a01c42b34e0b85ca459c1734129826204a440b4149a2961fec0a4499b8a5e0f1a490c921126a09544cd4db9a37a1ce2227c44f1a153556296905095a71e94153911c93e336e447a419588860fdc26c402f805e06523f4c0ef0fd100160758004803b15ec00e43498aea2b4a1a2c08b1aa904461a28110862f133c4f8429f8bde19520f9c1f30691030618b829e80230304008403d83ae00f2328c28f0ca1319e40d8c66837f48140df4e09955238444de439187222712703c52b1455380e2ed88569c0302b403184ae9bff244447e4df789aa17aa6efc5270a5e241a6eec911121214a447e49118a5614c45a243fd87fa24442988b4c952717b432a904f0eaa17242fb85f90afe2a4a084c21f24ee0424649482f8dea0dda2d4cc3523f620bc2ed84610b51373628189a89b7b04b41a04dbb8f4a470a6d7c6310c660b7a181c2d106051316262853b105922966d788a5114536e629388f6914b14a44524daf8a6214ac4b74dad915214c44b94dab8f4a298e28584db0a16298c41e4b5fa2e62d7a6d0c9432342297a0cac383006e00840df87c1054a06540704b618bca431c40b42a1854214dc5b04d9f9b3e14bc2988a8695bf2b7c4b8852f1145367e464852d119924461fe891082330e2c08c4d998a5214b45b6459b8b360b7a4e8c0f305c5273e4e7852913a1365632d85689b0b14c42958a8495b32b642968aca9abb05f404c8c928b1316246ae4ad3882e2b4a143d029050d018602e806103990ea60948131075135e620c8d789b0719147b74d778f4a35da6c0c5930bca13626bdc0cb183d0a1e14382eb05bd35e62b9842b1a8135de41e90b69acf365472481a51d05359620f91fa828b051440b4d5d89a617aa2cdd19b05c50d462f385d906a20d3c2cd924481fb033406e8224817302e407e4d5b871246ba252c22d09492d7e5af8b6a9aaf47bc5984d4b835239226a4c75b2369350e02f81cc9a831e9440c4d2d884211dc02a84e0874b0e941d380e09a3f0d341a883a517dd345664b84db09b2105441e4c97899e1e9441e842709c115e62bd8578905f179441784da8af317942bc883d09b5322e16f8d3905c5318e6d584da987b04240ce4bd9861e0e8487a919e84ff0e8413f431386262f6261dc1fb02f530de7088320985b2c7c29888f0984f2cc42968b1e98333b344b64c078a562b92591c39924fe14dc0c183690f192c8659085370a762c8a5f9c38b015e07225dec64510a9212629b88489777141c5254abf8a6e36c253bc223171928a60c1852b1451096e12d80af111901fe322821f00fd28a63bd9095217925964b28a2914cd292e10e81cd038e33c46048172945325941cc8aae926f406c1584355a1de0d523a0c52f209d148e3a0852291d7149c47549238f4a136a474c8e90a6214bc58d48e991da14b447448c781963df2449c1a90eed223626d84d1041d219e433849709263602433cf1d093a361242ec867126d096e26d84e109a2133c216885d00be096a443cfe3192521b658e852916552166833811b10b1219e12f892290bb2eec2164859a34e31aa2b3c38b0acd08d611a82de86330c642f948578bca17a469648558a0e4762426c5f7209d006e00d8fd68127006c049484b803638da422c01b149520f600d8c2c8f2b006c3ca482f803628a21e5c01b07950ea600d83a8861b006c186478b80361e2a410c01b17e5206600d8a76902f006c61e41bf803606fa407c01b1aad203600d8c069007006c7df47fb803649523f8c01b24511fb600d8abe8fc7006c90047c18036481a209c01b08251efe00d90d68deb006c37a47b380363fe2070c01b01c100ee00d803a8f4b006c7a9472584020efa32ec5f90cb9159e2e280af05c90f3605c90cb00b6137a194c5bd0b21096e93981cc81af006c048803b1ea63b3a039c603081d01c607d8e44803b0a04859401b80e200741ae807100e6006a063c11b19d102fe3228389210d01c606b916d01ae211406b85f70036007403880c70ace0d5c08d80bf0fda0f3440642059d5a348c1478ed281af006c00e80d58c8a088c39240738a2601ca063c50700e700740398071044605e203bc28f1bcd01d67d785051b3500ae2e18f70803b096c3df802b003a)) (q (ReplayFast.packedGroup 6 0xff41e34b4d8b22177c31b4887910e17642de8e5486530e041d08ca905c2176419442b38b7a45a48b882b286a30d442c8488798de0a9c2e1838107420c3c14383548213087c0848886950f381c47943d196860a8484643c187820f441a6484b86ae0e423b9c251141915d63b98938872315d4425865d07224202488c5c30712189c488452d8a5a4202488cf712332244420c842b02320a9c16f83c1037d04663f187f10f4a00ec26b811891ef23dc296852713b5212e4258ed294f745248274911826e04a494448f793d64a144ee48e98b8615dc40b80a917f522be20f89b6909719742bacee30aea367c84045758bf222bc474841f0aea13cc305876b1f9e0c8442585f90c161dac7e7912915da413a457cee311ee255a425c1370bca3b522bac8e9083e0cac45783870b8604dc2f285750aee2e3c78e884a915f3b8c48885f90c121dac47b8fcf115e3cea4dbc5b124292446307876b1f9e255c1908f491379212e285884a91ef17e456f904e91d33b8c42c8a7b10b23b8c2f685f90c161dac48888f709f623a439c48f78bf2182c3b585ed167e23da488cee31c0e414242ccee3122226dc42c8a86936f3b8c4db8b4d097e3d4a5a6c9111dc62d32488cee31eaa35ec4884f55936e3b8c25d8f5391d2434a4dbd20d136d35ee25c8d7a936f3b8c7a98a2c915f3d244db88af078d26de45989b713ba14c48694f538976483451248af9b3e17e44574f4984a244a46cf8bf09e7746f41e34ee3878a0caa479c8f309f230b274ec97f0bda4a1459684f916b92cfe59f8738982314cc6084dffa39a30b425d8dfe9af723a41e341e782f605dc0f3814a82eb4a0c07b817484fb40a413e823486ab0d5488a42b397f635ec1594e418c6e073410e86469b1b40a491045938b7a164a564d26d1d3914f60f0853c90c3471c564400d9b1a3b8c79d8e4110c20032107c4f1041e01747544f43818a021426488528497092c2f54f39812a024406280d123ed3c7604a8e4898d348443d2424b84961e9205bc0b70ad5266e0b4856a858f0b1c03f43d387a633da4b7d293033113c6278921286070174181490b92de31a247fc99b121614a447f499b8a6214ac5a34471904a11c2457c99b239a14b4457496f8a4e14b44b74f1b8f4a42da6efd0b7240617941944b1b9bbe2c6a783d04717c92b462f78ad09e0712fc25d88f690cb13e427d88649cbf17246eb4ab79cbe129a52eca5d156d3bd67d18ebb096d0ab606d82ad1d753b3e1bb83b11d770ddc0f78fa299c7136c2ed8fc49943338c6504ab183ce041a534d2351739295e52b8399072a2ac252bca57072629a21fcc3f91f2a48c2754c20f016a03247f14ab381be45d21e1c3c3073243845594e7b9a22114c79c4e49a3060b7a722c6410c412cfe295852f167d375e2f78f90996718b40618dd7196528a65148aac8d2b07440e9869520ca1a826c8c2eb2201349604e82c09a4314646904d179a4a115c22d8d1692e312fc25d89709a4b3d0c22c8d2488f711ec2b54ce388b6114c6c84c8d991a338a514cb8912362b845148b7a99c333846734a298bde28a25fcc64317f138d661784bf2439337e29f8cde9c133c8424e8d8899c73c942298d0699c3114c7614cdf96423cb266bcebb22763a5a662cce108a63aa215bce8b1ad60adc7584cb3895e122a082ccb3198a337466f810519c53356020803f00291ede3db8cd4991b116c2288d028f6f1edc6464cd3812e12a2667c6bf052d2d8666b8ccf19a52ce66d2842516c123ce59c852b11e537266e4886e9b33407c32dc65b0ac92d0e6cc8b430a4e2d2a58bcb171c0f14b4294853112092c5e58b89f1133614ac59f4dc99b4a10942e09263095e017400d9181016203340c08fb0995b39ec2988e0695db2bb4298852911612bb6457852b13b5235646a85310a52235a46acac70a562352470cecf15da14ac47048db959614c446d4c81825a39223d1c7a30a5621c261fc52b0a5223da487c90f0a562db253ed25719024372195c32b14fa233c2f6878912fe19542958a9e952714bc8404a7d94fa19741958a7d0c0e32b4704832094fb0cac53e8a8d154a48cc25f8a8294fb0cac25e8aa491933614464852911952336466852f0a4e232a53ccda510de438c093812f102d2336466852b1531272e77a928892d32a1c488c4bb14f9216625f8a7887233c0c8e4432b90b217e4190860b060e33a43b5811b1f9e4684126886f20a217e4305897f065621642f6865d12223c1a195ca9306560c842fc860b0ed63f3c3ba87070722272c894896895270cac19085f90c161dac7e791a1049a0c1c674811b10b2029c828886f07f921662fc885906560c841838ce9023630fc6e48e35122a141c2708a9316e938d618385f919d2046c70888b70a0e13844f78a93880214ac5494dc99b9217e4305876b1f9e25fc72285ed1c2206444f0928513dd30fe19588590642372418385f919d2046c30587750e0e3b4c0538c3f122a1c945bf4c3f9c2227dc2e98c3e9b9317e4305876b1f9e1dd4383839090b3216458748738c160a7e4bf829e90b30cac61b89ca8dcb02540488dc886573c6c190832b060e17e473a84f319d238d47aa432b90b23c6c78e85f90c161da4372876b21160c841838ce90236417c1268f491ea6141c85b84e10802109c1958a930a5606ac4398ad6865717a41c1925d0655) (q (ReplayFast.packedGroup 6 0x1ada0a2c7890ed617b418983a30f121dac3ab85f504aa0afc7b4856d028a0e4214fc29f0f110e8e3c483a90ed50cee5de833a8723181c51385bf0c0639bc18d433b85661e2419d876a86631e244bf85ed133e0cc481889a4828b142c0a24331977a00cc48e43299a9231ba159c19f00560ca41c8802b0f121dac7e786d10bea2ef415983a304a248ec827833115b10e8e517852d14850e46015819f06521e243b58fcf0da217d48278dad117e094491d88db066331bc14c82ba8653277c194839113be140c4d483308653277c25d89d2833f0f1401585ed033e0e8c3c4876b065224a44928d55123d0e8e01583c5033e17b43c4876b0eae0e8c708909b08020f045169147117247ec90643c18bea067c3c4876b0eae426c2008e11057e3a1c51291fb075346f494343a380560f140cf83a31d9a267a1d1c02b078a067c2fa8e8706fe157c4d2419f85661e243b58fcf0746067c4ef43a38f121dac7e785f51d0e0dfc52191a115410e4629689f286a341c489e433b995a4a1a198c79d11690ca670883138aea24f2170cadf21010ace4c4852d12e50a1e8408ecd2379067e51791291511050e0b184e080673b3484088ad0a62267a015c607072200cc14382b30ae604dc2e18cc11e720b849298e5502860e2c74082f70c8e00ac06186670dd641140cf827885ef04b45dd42e18ae604dc20c8e6d0c4e221c1d142b3850e22bc159908105ee05c427982e1025a21543198a4a85ef13cc18982e1025a0bdc2704313814e2a1a17bc4f305c20e1417a42e191e617d474e860a85670a1c2b9860f0ed625fc7e782f7078e0c4c2ca86310566141c42a84e111aa0b846564313872200cc143857305ee0f1c307876b1f9e25fc17d842b08320acc28383130c5631e44cd86f88627141c1d483971a82024406780d31db215248bb8aec85ef0e4401982870ae6183c3ba87070c06189c1878c85099e0f1c17b85950c6218d418980a7162d0c4e28384e1025a04bc23d88e10bea47d43e042f78c4e37dc26982f7070a029c17ac21d05e90bde17d8c2d11c22bb465683bf097636fc74b81af04a2228a17acd9903990b8608d909285bf033442b42b38bda0f1c93091dd11ee48ec4854287850e17d453d42878286181c10e812d1182141c27082871b32170c6ef42878c96496c69d427d84fa0a1a136c12b1a85050e2f6826d0bea182c3b5904f1c0e050a136c26d09e600cc2fa860b0eea1c1c16f841f20e617942ca904f0c620aca16fc26d0bea0b7c479904e85bf4204616853109f2240a136c60f0ed609b41fe87fc84db00cc30787750e0e09b420f850320e617942fa85950c624734159d0e711c109b62fa8dfe82e345bc6ab4143967e27c205fc0df0dd100ce0198d65017d04a62f2812909bd02fe01988af00660e4405f83a1078a0d5c0b885c30bea050c83541718a163fa420f8b0b0b2a04bc09385e70bb215dc0b883f9029e11ca0b8c5e50bbe1d7a05fc03307222e3c279841f1b0226dc1ab80bf02e218c440f84d9045a18d485d4171862616520a1c5ed0e7246f44308adf0ee62bb2084cc6f233e40a419840bf85c2491c26c4033817e13cc1c88607006604241c481430b8645a4488842b08320bd404882c50fe200d428a4143817e13cc0b8810980660e4430381090b860e1c17b9169183e4a0c19d82f5253216f41d08e5506ae050a084c0bf04da00cc32280bf09e60e4481b82370ac615ac42283c9079e0d2c55d814d09b500ce05f84f3072204241598911006604b410d8c6706810ace05f84f302e30e440a2c357025a086c6ad8de502f504261c886070212170c1c382df05ce0acc8aa80950ae624dc6af4109872202fc27983c50c0e05c41ab81090c6a18bc0a2916884db2a1c8404109872202fc27983c50c0e05c41ab8351071e09b41e88573072e0ca408484d9099e20f427041098ae609b41cb81091af23fc49414351872202fc27983c50c0e05c41ab82e107aa45a43158145885610640a2857307520e5c6a0832990ca214a0a2d1690b7a3fb42c883511e8605120b8c03306ae189c187919f06521c8464240bf971e02fc1c886070782170c17b891122d24a0c0b8451591d200ec72a83970b790bd62e1916905ee4a0c17a82e5067616f48a6417186ae04b410d8dbd181205c21e0cb8f078a0e44053838906ae04b410d81c7039a302435e43a3872e35e219dc5c3070e0b9404a8573026e180c7368419110e1fb47109253195e0f02198d0ef06950c4e3f98142817f0e4419d8603171e0e2405f85c305be24447108357006604b410d83131fc60d0205fcb8f0712181c42580bf22d218c437b40bf87220cec5c780bf014e0e24096821b215207346f281098ae609e46bc83a9072d02fe1c486030ae602fc10f904b00fe0cc41d083a3066e09b40848de50b0e18b41258c851036145249bcc1f00be10644438e210c0603342d6cf990b59221e31382a71a81164e3228d948b0f191413c8636872f0c441cb43a98c061d6c157893701be215a19dc3910c0e2e3c1c4833b0b860b7c48883570b7a388472a9171249e050a19dc84b171e181c1c8833b014e16f41d4863122d20d441c48c0924150ea65c7838910961bda19dc3890c8a02fc825807f06620e8419d833704da16f45a685870b2617941d484de8b0f18b4215858704950ace2e1838705be221c1594b8f878a) (ReplayFast.packedGroup 6 0x231c2f984c903160cb410a8617090618dc25082af020a0f048918b5f04b2073a0f9c1e5027214342f485e10bb60d6c1d682ad0c660c4c44680fd0be632320f2c1390a1a034400f84d10bd217942f085db03ca0d6c1d687c30c660c4c05281f302ed0ab617d853f16423bc20f9cca9014e07cc07e857b0559079609c850d003e133c26885e90bca0cd41c188a303ca06640d084ef01be3b3c1538d150b4622cc33f45a38bca176c21e85b30b4519fe286813906260ad429f87510cfe12ec71a47518a7e2c8467d87771af913be4018bdd0ea21d9219ac1390a1a133c2f485e5014e03f44638bdd0eb63b3c319882909c20cd409c850d01a207ec189848385f614fc20084ef09061bf65af867e89071bf40e7897104b216147c9875d0906474a37ec2fb0a7e19fe67d845b1e1113be59084ef07d729fc6d88ae683cf1434268831303cd0cb60b4826706fe0856662845b08a23372082c267101e041464d86af123d04e600f80d1249228c429985db0a1a19043108faf1386100410e82150ed213447ad815518be07ec2f485e50bc20fac7f0867f11662acc09c82ef05ba0cb41e089ad0dfa16a450284c714e11bf692183930dfe1bf44e28f5d0d5e18fc2fd894c935b0b744d68a55101e326a1e0c2dd1b6216a44738abd16062c3c29583c0938b1d5c7e785851b422822407c45b08a632847238e0d1ba21a7c5cd8a6c89df17bc0a385850eba1d5438383bf15c64a1457240d1803e14342ed85e50b5e169426885e90bc218742708631027220ca00fc5e90bc2176c069801f067617cc858401f81a6034406780c50bc2176c00f8c5f0c8214143108e0306b6203a00fc01f006213bc831917b0c6a18cc4148c6919d5270e07b8bfc937b1c1c37186f314f926de1318261007526a666a807c933f14e4567499d91723c1249ac06f011e41f22d4c5a9126a286c12889c8928f18cc31882fb0d821bd4172485d814e0aba0a3c14710b924f66828d090a32332249bc4f7231524be2e08eb892530eac06146818c8a1a0218cc3191f3124962f88dc4924304b472b821d0399244609692489217140c63248f7a1c600aa479c50d246e176c31148e98936103246dc4930c750dce1b98c8e919f415481784eb252a06f245fcf0911733f0c6fc84e31be501de1e984e71bc601dc65b48b59f8e37ba388cd310e210b4e16982fa90e721cc2f9457b807215ec5ee48b381be2f8a349c627075626fc34948af85de312c16e48a3a4d24452156c2ad0332475a26ec7a509b922763008e4490ff2e9c7924597884a165a30fc5af0c3d21ce25a856890cb0a9c82948578aee1fcc8394845908a392242ac2a7072d214e2bb812d1395212e172884580e20b9a416c5091f95106626c84191079207e78188ec8ffb170c131842b22d115de2e1857704c216523f9c5e51cda1e923f8c9d10b351e1e2838d770f4a106426c4773825a109492447698e4212dc85b475f904a3fb425346f78a562dda1a4c3490aee3aaa1a4c349107a21fa375ca7900551ba62f8893e8d7b170450a46b78b723a6a34cc2fb0d310bd69198e5705e91a662df8e9a8caf42d455b43c18bde0f046eb4109874204243018bd88b0f48cc5a741758c823d620a3c25904aa2672052c3ad0a1a180431185bb0af218cc315863119da47f427085e909a2133c0ba81470cae008c1408ba5069a161c1d7888717b6029418090d08caf13442f487a51042017c02c82e705ca01c40bd44a586420964190825f125d0d2e30084a5069518e637086db0cfa42541608d5d1da1179e87b848c8b9f06ec1714131a0161fc4213813109c116b672b903e8a8b097c2f785448b5315f4490417582ea05da2c8c2a71c1d07c60f8854888e311c431c40a5825a02922c3c0df0b590bd628191fb025a0bd2055c0ab1cf915d69198c808adf148c19545458caa437c6eb45238356148c8f385450c8a21540d545458356148c0c887890ed61da47ae83210ce227dc4e289e718f626f2296c5d70c6d148e019824d0a2b157c190447b80723f221fdc26700650fa62858c9714c506ae0d5832a8413106c1f4850320e63f7c2b583fb20ae12a20d5c7890ed63f3c19085150356082471b90810a5e2632104ca93154906ae190851508f60e1c1d487890ed63f3c32290810a562a7c83381ab04123d8228ac8cf06421e243b58fcf1e7d11ee23d90810a56134e61b89ee88f70c8470888b687f30fe4293852b11650fe64f5852f11610f463b587751f9e422c3838a7c879f108427043c18b9e20b21d4cddd21010e8e2f688730b9238721cbc57b072d0e462938c3e8677195c3c343318a1616a212dc38b04b5035e295852280b7016c06b431b83b21512189c15f0d310b1e2998d32857f13dc4d04287860e0c244a34033878a0a1c190803300560afc10d8dbd02fa0b1c170cecd12ed0b1e3c4876b0e86452425e8b631f562dba15fcb7f056712f45a94287878a0a1c2fa802b1692413a13fc64521f60e841638c6e833f0d5c13f41459cbe413a019c2b3033e0514708803305c224944ee8fd51386467c0be82be85c300cc7088ecd0a5a24a2143c28705c10afe4ed8c2913b100ce5de8e11057e00cc49242bf9c220afc3ce889c857f38440194145833e1e243b88b930ed61d5c2fa82b3064a00ac198833b028a24e412a909b1ed215bc2b8831b052e09ec22c80452266)))) (q (q (ReplayFast.packedGroup 6 0x2c942368eca8013135c76383ed0012339c230814f1bd21a5434e8b24801300246b585e306c7135c763845b07ce19b439880e506c606d2004c4d71d8e04b407183d909461244762869b19ce03b422d863b0e5a1cac8348a5900fa002423f469b80c6038c23080848c7704b407183d909ae3b1c0da854b01da116c30f443f825a06d42a5843f20722f7c31d461f89221302050c0e507ce02843348ec90d66302a2d1c4611789069e1f380e517d10286077803f07ce199484880a11efe12440d3449d88be3b2a001c0ef000510fe0718491093a10be1ec8d6a836b046c26b8ec7085e168c761869b1bd21a7421f8ce701da187c1f686a1025a05e451288ed03f61a5427e87370e7641543348a4507ce353435381b48d2b139434a46a18b463b0c30f83ed09ae3b1c217854f0d2b2f0c764461f887e339c26b8ec7085e168c7618ec10c3e40e4336873111b61a5221fc42f01c610fa34ec0e308ae116c7608ce700c6021234dc4d71d8e1a6c22d814f19cd1a6e26b8ec7085e168c7618f9f1d92153c09687171d8a3b2459390ef0f21168e26b8ec708a210bc59284e30a7e3b22217c4d71d8e3b2c34d8ec10b463b0c239862f085d168e2338ce7207219b4398861f11b63b1424384910c7510be26b869b1d823b2c2248ec7085e3b0c2338ce7207219a439d861f09f910be34d8ec10892135c763842f12b611cc38c873b09fa15642d1469b9d96112426b8ec701c6106c26a841108da117c6738ec30cfe35ac8e183d88cff0f9c33687310cfe138c2738ec91bd2053472987e9092e486c762467f87ce19a439d837109fa3b142a7921b1d91187e2ac854f1ca63ea476444d78a16135c248861e89af135c760867f02ca339c02290390cca1c3489b84071d860f8c34ac7171d8919fe22c816519cd187e26b8ec10c3e3b0c0b2871719ce3b1433cc459008a193e81c849307c644d230fc4d71d82038c22583e1025a05941ec8ce71ad6011481c849d22691746809856f16bd0dc622a837107cd168e0af8e528b2b055c6f441a5893a19e207ac49122050016273800481c7174406280cd01ea032c0718e530f663aca071c59519ce00fc07a85a30686199484881a51d82187c07141a58b2a339c01f85a30686199484880c9093a2f040c781a48c5f139c0a78de88c3f124424b81a78fce3b12071c0e30192063c0d280a081eb3b2407a85530c5d03d676481a71d8603d46b5861f0c5f394c07d8eb28c3f022403785a301c6033401e87290982124424b848b1d89177e2488486834f069c2e8cd6b01eb03d4759400380d21cb43949069007a000c03e41a79d92168c07180890ba237a403581e1034e177a2f1c491092e121c76245d1819a032c06285d11ca61b2c75945d181123b242f1803d00d217422f1c5a301c6177e33187290982127424b8ec11d8a1c5c230888119cd168e06684490b463b1c22b84511d822e9c76141a5834a36da2d1c5a3019a177c6108ec08bbf11642e8c59519cd168e670859581f23aca2bdc15b1bd106960d081a5096e38a220ecd631c51105e2f7877a84e709443b582730ee90db60e5829906d90f0612c91b285930bec74d42738da23f3c38382c123520c8c1df830b194d021e37f8850810317fc30e40498bbe39cc8bc85c3009239542c7841d01021a3c6788278810318bc3448085251e032c34e82e28093170c04080490b1a0b2425740498c4e020471091790c5e178c2ef85d70bc212442e182b50782107420b8e81176a1b1c366806d04e60b9c34d8caf0092021c0ee879684e70b1413c40818bbe39cc317862722f2170c15a857b05ca320c33d808117fe40ac0618caf0daa1b1c13985950c9e08ac350806b0ef1158607785608b2b1a54351457ba2f215ec34785e104f2410c678457b8b1a170c25744ef871e06fa06cc0d902362ee486e40d9815e0e2c63581cb03f603621b4c53703060da2263d12904a21b8433e82c08907094415d43eb81d62e621e0c5950c5a17aa1b7ca650ade298203bc07719ad0cd63888bbe865b3aa40ce4313862626e218ecbd90f5600a46ad42dda3be0b72189c2dd1332477c4d542dd932626644fe425b8bda096a156c5ff2271096e31491ad209d0856871824d1419079e2ff861e83cb15cc2d785ff0b4a336c06f8f99216104e63a9864c820b093401940d184b20aec3698fb50eaa46a42e88c9c814b3edc5ea401f8a1a079409c80d1003e07ec05288290b6647cc318863309c20dbc446840108421d9c6d583fd020a211411d87f0820b14fc10a85ef0c521b8c08281cf0d06252414383f30b520c72082c5ef0ec61d341d58105135e426c4a4410584ce3a9c1f985a8814b04e429f84d103ca49cc28680d1003e07ec26785e90bca17842ed810504b603f446385f31f7202940f3815502d20ab45af8a611cf60faa156c0fd0ece0ad4156824d05ba0bbc5ee42ad8ece14fc15681cf1642062c3358401098e2362156c8c71f723a6468982ad1cf6372c6888d8f1126390a156c965118a29741e184f51b3a352c65040a586b602920f9c4531351041609c853f03ca034413381f307560854082814712ca2c84753421587560bec29f8b5f14c23bea082c1f303ce05a406882670a1a0bec09c853f03ca07ec082863509c2120c5d88215094a1bf2082c15502d2099c17d853f09a249cc28681fb0bd217842ed888d01fa) (ReplayFast.packedGroup 6 0x7c406b800f1d82112c01b8e5301de1244764855309821cb400190750176339a05ec0d7001e3b0422580371ca603bc24880091b6e12cc76480bd03ae154c10384c10342068c3948e29119e43bc6f440d7806e394c0078ec101de035c25884b31d863b2405e81d70aa6081c0d08813181e339a06bd22d006e394c07780e31d92075c2a980bd040e06840598025091102f60078ec100161ac4834903919ce02f409a8ec2817b003c76086b120d240e467390751d9202ee0a6895a80cb003c760844908961c5c7614037817a002c2ca800b00ca003c760803719ce40e4331905520d203b403481bd1d9215743648e290116076483e4065801236dc0808594806f05ac005400f801600246db800f1ad60f64761806501d206b4729816b19ce33844d4866302ae37a446782751d91003e07184a300be02cc0048db7001e339c02081a100160f64761845301da01f43318665205e40345e88122801f017c071800b08d60212005c0e51ad603d40058ec10946121a005c0bb0342035c0058e29001e3b240ee80091b6e040c7638f6b0d0e41542a18de90ab600da05dc0e51ad602ec06b40f581ca35ac06b8053001e3b2476380091b6e038c76184e301ea02cc24884a31d82256c842820281eb003c7648ec71d86138c06b80091b6e002c714810303420d8c76084d70bc5035e0078ec908f203d201bc1531ca5003e00480e51ad6478c730800909b5002e0058ec9001e068401b400f9d8e03946b5800b1d9212cc8838ec1001236dc0078de902023dac343902f09d202f67d38ec2801f03946b5800b1d9208c40dd8e530966441c7608ec7001e12447c48457001236dc02783df07ea101c76180738e1e1cb43f4400f801648b4764400b81ca35ac76384790a9e01cc05e81bb1ca6075c09e80ef040e1ac438f800b1d82128c26b80ff0911002e077854f03ae081c358868b0d5a00246db8f6b0016003c01e40bd81ca35ac23c80f5017700248f1881280e703946b5847901ea014c763854f012e00246db80e30342204c24884a31d82013c22b80bb09821cb483a90610e1e1c7c0fc8543080e10342808ec31bd20f7c0d584b1180601cc3f68d1e81773b1c0728d6b034211e407a881309463b0422b80091b6e013c24890b50a9e05f405e80bb01de394c7598153058a1a3c6f48eb11d161394115853d099a035a07acce701da03d209ec55107be0fbc1fa8ec11d86113428d40e581ca0adc72940e5801236dc0728e2903520192072c47907ce03947648ce71d8e05fc761845500ca0684118813c82ff11e41f380e51d92339c004817f1c5201940d0823102ed05fe0048db7035205fc20e43e79f4e0f9a21fc0e325510f9e7638ec308a20f9a217c5431f2e07e21f3cec31d8e00246db8065034206a47148153027b37a40048db7027a3b2401bcd63006e3e2209ec4e70202078409e42b7801236dc0f9c1ad00c9039667380e501e9078e25a83f5030103d67638ec5001236dc673804108b6153c03e86630cd219b4817873b0e62130424880ff01ea3b040fc84871d8503fe2a78ec509623b0c27184fc81eb3b1c2a78ce708b600246db804100fa19b439880f5098102865d28f1a80cb3acc221842f087e0ad4032844919c20fb411b8f9880cb110c21f82b519ce10bc15b8065001236dc0f9800b01fe03a402381a707ce124424b90691d8a0fbc3fd921b04763b2475880a11ca62fdc75f81e3256d110e21782b701c61d2c76542b79d960adc21780e317f90ade75982b7087f339c0048db703e604046f481031c5210bc04c87770892338422d83ed1d8e110c7cc8c7f02ae180c11b88b315820e2c0e641f3801236dc02381f31d8e10fc26b856519ce1a141f342b7856a02640718eb31fca0ada2b2c42f01c64aa421781f31d8e10fc26b80091b6e011c76185650922048c346873f0fce3b24271854f09f9159607480091b6e011c86144d788a205fc761443f81d200246db80471d8a125c86141f381d200246db8047087e339c0f98ec511a23dfa0f9c43f19ce10bc07480091b6e011c04c83d91d861a140f9443f81d200246db816b1ca6056c6f4843f1d8a135c0238b9689af152c2a98ec90d9238a425e806b001236dc0238782887f125c653442f801236dc0238ec117d62f0467386730d1610fc22b8ec7085e048a21fcec1001206946db442f801236dc080857a834b2f04339868b01d23dac00b81a4883b00246db80470bbe069a1ecc45d0e2d02860048db7035a154c050436383f248ac7b5415f9bd204040de414d89c613ac2bd8ec6821b40e45ef88da801306d426b810d1d8600246f4814d0aca07d47f0400982660434761800909ae06d4622815f06c6339c26c85db0bd2159425a85f308ce3b2a1b1c4d700f205e20afc0091d82057c21f8ce6821b002476084d71d8e04b40da854b089a136408683631bd2139c4f4873720aa233c522841d1d910d8e0da800909ae3b04763844d025a152c071814d21de394c714814f19ce0114075807d0cca19a438686b3226e293c248842e8013002426b812d01c60f641f7900b1d8a307c6b5849706c618bc67343d99d86135c7638451025a06d42a580e30c5e339c076863b0e5a41a438f8ecb07ce35342808d6b1d16181c1ec858d083616fa31dc0ed09ae3b1c22881b50a9618ec2608d6b092219fa317cec309ae3b1c228862f0bc7)) (q (ReplayFast.packedGroup 6 0x3c2c0b3815d02de37046fd8cfd06ca03ac83086b1078e06bc2ab8648801f112430787750e0e0efc27681d50ee22e4c3b586d1078e155c01b8c51001e01b43fb923d0f79003e077800e806f03bc3ec87db001f19d45cc87310f321302005c26705f61a642858e96800f099c189869922ae002c0278007006e003c3358944801f152c224866b143e2004402800e806f26ac3418930800f0bec746835f064a112403289ab126227343f087df0f421afc37f829705220efc1db80eb03aa41f401b909d000d019617d8e8d06be0c94224806512d6287c338806f0d7e40ec14b866301da40e44ac887c80cb152c22480650f8a25143e486710dfe0efc1db81d501de37545cc87310a621302032c5111d2e152c192844900ca14ac280873d20122904037c67101a21afc442829080cb152c037867101a21afc14b808d00d20192037c2f51185019633886bf0dfe0a5c1df83b701da07545cc404f84ce0c4c34c800b0a9611248ab89fd1326223c4458b11001e1bdc17a8916801f18a47b987070d861b641df8297058203b40ea83eb013600da005c26706261a64224915700ca18a4007804f0e0e1b0c36c86e313fa29344c98b81077e0a5c1608323097a080400540658b0e244a027c31322ae18a47c9866b001e1c1c36186d9128a26ac52383bf052e0b041008bea807b19ac190400f92d6287c3418b10801701040d3400990324402001c2c701463d3a000c00b0002000c24e8ec08007002c22480091b6e003c67380410006193c762400b80063b140058ec1001e339c81c810d0cc6152c384853f08fa14dc764400b801e339c000800b1ca60fb47cc80df096a3b2401e8ec708b6153c027821b182e3aca01ec00107da00f47cc800b1ca6055c00084b51d9237a403780651d6501be0f0800f19ce03b403480031d8a023c0048db71d624adc83490c512b2296429d84bb0901019600084b51d9237a40f0800f19ce03b403480031d8a023c7ff8001096a3b246f481e1001e339c07680091b6e01040348959097608dc01482b50f2e35aa01ec001001e339c592845b0e6a3b1a007c001087e003c00484e0801f002c0b58e5280033b0c01e8ec70002002c729815319ce11540018ec5001236dc020800e809f002c72980031d8a00246db804101da043403e8ec10cda1cc42608491092e29446b5403d8016394c0ab80019d86002c7298de9007a0004273816b1d8d000676180031d8a0f94000843700063b141f2871514b211fa01ecce719c200246db804100063b14761800f81da01f4331902f112d00066f48491001236dc08080031d8a3b0c1f2806f0016394c04780e3092e124c6b58ec100be407c2238e2903b2003c0768ce71d6605ac16282d11d8e3ac474584e7000208ac5d6400f83b23b0c0018ec5001e418449a400f83b200246db80031d8a3b0c037800b1ca6023c92884e71d8e05ac6738ce10082306a005c0091b6e038c00581d7056e03bc2a98d6b009e3b0401e8491183e068410386b120c2003c761806502bd003e005855301de0adc6b5804f1d82038c01e8491183e068402f80b5001e02440fd80091b6e0fb4216834100e637a45cb8041043101ce604810f0fc604644db8864807b0adc6b5800f007a01a410c403d8016154c07780031d8a075c04780091b6e045401e907d17321ab483081a1034606bc1058e2901763b0c0328ce11bd201cc89340bb856e35ac0278ec101c6017c058800b001236dc62183ed21de37a42a18ec7184203747598f7320420e7c16a84ee80cb3b0c05d8ce108a2019205dc0031d8a0f94834907501de00246db843100e62564673404f801e0adc6b5800b0aa6000c762810d0431003e005855301de000c76280091b6e11240078ec1009e0f8c2498232801f003c24e8ec2801f112415b8d6b0016154c07781d700063b1407183e501ae3b040078ec709c610c438c90750d661cb405d884081af000c76283e50016154c0778493021a1304673872d00e641d421840bd89320c9a039c14d001501960ad8ec68017002c15b8d6a806f01a405e400b80163b2401b80651d7e07540018ec5011e00246db807319ce01a402080eb017b3ffc1a1407380e63b040328ebf00163b1c76485a31d8601bc0ea80031d8a023c07180ef0ab237545cc87310177068430f8c1e80e7002c0048fc080cb002c76380031d8a00246db80e3056e03bc2ac8d6b00ca339c020810d08b60d0c76086630cda017c36287311d66187c05a900306060ad47588e8b04560a72032c2b71ad6002c7638ec900063b140048db700ca3b0c05d8ec1092601cc05e40bb9d9611b405d40bd8926080a05dc2b701750196071809103ee12d407082ed1d6500de763844908ae11447608bc51d85002e764800b006e019415b8ce1017733c46b540659d92002c76180031d8a0f940048db700ca339c02080eb18190196032803701c64a0a032c53f1d82000c76280091b6e152c0778493021a1304673872b0e5e4244359818f1ad609c40d0815b0c9237a201bc53f001e3b040018ec50a960434673846f1d95003e2348eca8017002c2318eca801712d47cc83f700121f7426f4003801236dc01b8e53000607cc6b5400381ae00dc72980bb1d92154c0078ec301de124400580650e2e1304232800319cd02ee00781e31d85003e01b8e53001e3b0405d8e29011607442b040bb817a) (q (ReplayFast.packedGroup 6 0x17ec0dd863f0c9a295c5d18af2837714bc3c68793250e1c1c6448af0835b14bc25f8a2112da1a0c59941a7836206840dd81a7097e2b8a0d3c1ad06c21ed40d341bb867606c20d9c52f0b9506c629781b123961d144bf865316ad06c62e58b46835b12fc58e41a791fa069c5918a8c834f14e42a583fd150a2b1c62a878d0f1e4a1c4bf81a70422194c19d8b46834f23e45a08a8916462b2a0c7c72109b505fe694802a82f71d5c12c8c5c82f318c4425925a82bf2fb4457415d883e215a0abcda51e0105366d28348828b07bc1b941419aa6221a09fce5705ed04f62f08e0282770ccc6c641398aee272a09ac005043a244449085070ee63662099c21f074231bc13f807f0f720aa42c982fc82430d5c7974115840214bc330410f8c8629da086c2010271040e2f8865504a242b207fc5f10f0103d607a825f058217c407f8323035a06cc33040ff8dc63f3c31486ff03620efa07ac25f0be21b4c36c867d1f6a1c0c19183bf035e18a2077c41b0a06082486a91ff20ae196a075c3a5105d03a6609894281cb094460991a881c709648ca858481c333cc30d8cfc81af096414b87a10d7d02ee12c8671199d02d6313838522b2029a040c5af0101028e3148707077e07ec427409b861e0d5204bc7890ed63f3c1918cad210101ee92f8ea280e70aa48e2406f8d5e24cc48f825f12a501b633b806b86fe08042d4406586263a92028ceab084a3694094404f9b9210942e08507025e402c73a8043895e02c48c384a6808317dc49b84791f6100de1c580af06da159a00bc24d1065002e2f8829a800f117c7f6400585f6099c01b8041000e00147088e8d06be0c9434c84491d361adc00585851d223d9c3ae845f08da17dc3618e9319b224ec21a80ed05221c6c38e90090cda1662005ce11001615c47b485810bee1d7436186d912760a4411782ba80173a341af83251d36005c2e485f70b021d74361800b0085005e746835f064a3a6c3058771002e002c5c98043852e24ea020c037000a001c13382fb0082010c74686b71d360d7c192804f0df63a5c2e4857102de3d9c0058cd8809f3b3415f89a48087099c0038005006e157c34c82f5115a268c29581448083157c48e4037894a001200cc93b04aa268200bc60b0ed61d5c7468e9b0b0a3da41af8571064a002c66c816f08ce056474b800f9d26139c6f1400b81da303c81c8e930cc6168481d827b1d110016003915704ce0bec005800f0b7e001400b835f064a0064725816102aa05a46d98de319b200dc2fb84f709ce182c749877508be1c1c1df8fdf160d00de020844921da167433480ed00f9006600380050b520ef41df401784ce0bec7468e590b520efc37f87011f9e25fc30585cd0bee005c08d831f146d005e1338e8d09e6005c1bf85d323da1ce200bc21d00c9001600785bf089216e4005800704ce0bec01b804f00860d7c0288cd9000a0d0c3318665205e40ec38680171bc60cf40a88e891b6609ec00c8f651d22117c5298e92802f11241a186650e1a198c82a8db5253a005c749845f08163a42002c04500823a446d9845f02a23a4c0028de280a30144129892b04ba24fa028c449008607ec279805102e60cf419c806d01d60d0c32886691d6a1acc0ea84f300d501b62798ce519ea08a40ea827b0d761acc035c8410342019663283a880a303bc224804302a209e40288cb703a6050467b81fb087a15641bf831b180207c4663405182a211241a186510cc6199483490550e1a014403580650b42379c75b8c2511d22132035d29d181e37c2032c3430cca1c3433190551dfe37cc69e8db480a34154224806902a2117c0288df303a61dfc6da4051a0aa40bc44b929d1bea025c1f788631079010e13c81fb09e6099c746817902f633cc02180eb068619443318001205e168477584350866225c2718c0f07be3bb47788ee9012e04bc53484d50f29013e0fd84f304ce0c942fc835f0c163a340bd8cf30eea16a408d8069008603ac1a187070dbe41a41db87f903aa41f201bc00f0b7e112413382fb08da119c01b8e8d1dd23bac028840903b60f846ba87151742379201bc00f0b7e11b400584f30285003e005800704ce0bec74d8ef30b520d7c192803700ca003c0358dfb00da058c0278dc080db099c779806b1bf63a6c12981fb09e633f47098173050201b409683a90f463452036c0eb064a116c03e866320aa2134612406b867a0564709404f84a607ec2799157026604041b281730d221a5c03c900d201201ac036860b009e1dc44d38b93049e09ec14a406d8bee18a47b986c301de48e414a400f864a3bcc1338e9b09e624ac49f825d001e33f40b181591b8237ec08083650d2240344be85f7209e01ae0d78122801f07ec1928ef300f203ac007807b02e637ec331811b03a64154612813b0bee0c2c674406585f63bcc1af832504ce3a6c2d48007077e398c380816102aa05a44bf8dc11bf633f4305804d020217dc09f859d0cd20194076807a80cb0bec7798e6302aa37ec1af800704ce3a6c2d4832502d233f41df870112fe182c2fb81611b82040409f8697201209dc75e83371dfa077c830806b13ca09443fc80ed20f9013e09081af209d00de1338e9b131e292412889f8801f0c9419e8bf51d79002e17d800b1de63bbc28585be8017001c30787750e0e002c2d483bf05f60d7c192800f0b7e) (ReplayFast.packedGroup 6 0x14bc045808f015630ac35286ab1f76313465e87f4815708f441f401180222262031c089011a330a008c23d16b6018c05380ab0c020044031808f011a05141c7835b1dba1c9c1a6824705563bb20a2c08b011e05141ad8e3a828b023c04681450dda458c76b4145811e0d6c78940ab8022018c0478089011a0eac0558145100e0e547708d8b1dee0ba485f414580c602ac045808d18a61bcc3c98145102a193440841458116023462986f30f261bc433e8c510fae47a43e940ab8116208c41c880b217a1bcc3c98c7b1069004604580ab0a6600440a28823101642f484b8c54828b018c0558533002205140bc824e828b022c04682530f9d0046055853300c6051400881c2828b018c3e8882301160234121401180c6004439380ab0966072c37f8145076d072e044808d0da20af20a2c38f1f3a4a42008c0630116023400887d10486208a008c0ab0d92022c0468011028a0eac40383951c590516045808d06b638aa008c5330116023491783930bfa17ec71683ab03ee0ebc1798e2b1c4e0ce40088dda8157023405581450396208c12a83ab100e0e54772425586b63b7a0e5c063028a02340e1808b039617ec91782438fd63e2c12887b0839720d40318145038605e61c981788387022c04687d10f9e48bc2fd87d2828b018c0a287d70a721f4a0a2c14515b614e44134145828a05e6045808d06d61bc433e80890579051603182770a720512055c26d00c602ac42e82b101be447a055c063011602240468e31038605e4717854f0155070e031814510d2095c045808d0aa6153470b8521038505e6045808d0c3238aa0a2c08b01120234055c83915b609543eb4063828a09d405583450112023c0468d7100c605e46c58ba9079505e604780ab011209d429f827a828b018c13a80ab0a7e022404780df068a45846c5808f011209ea055c0ab04ea21a4044808d178e018c0bc86ed0756051486886010bcd05e60448275011a14fc6b9863d1add02ae03180ab189209b429f82750116022412e8d58815744bc031c27504e2018c13f80dd03020fbc8a5406384ea09c41c5806317e6072c045808902c2353a031c27104ea018c1ba90d104f24752031c591032609d4138838b173e090c8a581490156018c0bc427f848612aa13dc63d1b2509e6044808d06b635b213bc8350726209a13ac0af04e3220c25e885a84db44bc8b28fe284bb18f46a84255857a1b3c84a8c5284a71f342fe922e849f208c8968806847b08c444c42338a12038a118c50d01c508be2be8607000907660ec83208457189c4944219a1b60b9a108cf4d092e365a105c03b0fc63d2a0f9c1f3007508268dd826a840f3d1422c8d2684071644053405989c2016449141f9847234e20f9c23d047625bc7d641f1978612d45e585b31ba507be16d81c2836b0d448d14171851a30145058ff4803305c400c8a3682e309640b840e589923fb468b40e386ba190c31085db09b206d41e2832103de190c3128bf91f9603942da8267080207cc0f889f9137624b418380e283e310040fc895503e2263a0fcc40104a207e443e8aa683f30c1c7de85551d4103960da83c50642190c3128bf91f963fb42dd858d03f22a8c4c58b2f01ca27d20fcc6430c4a2fe42dd87330c862fe419081ef0c42175c2ed8fcb097e2a0c1838fbd097a07e2072c30704a2039474f84551d4107e62978f6f1c3623ea0f9caa316fa27d40f8c30704be217a0dac643070e18842eb907f17f22654321862517f218842eb83871ec207cc7e581f108020f142ed84db0a7e0a845a181b5049a3e4c5c341b5836a3a8c1478d0883e72ffc4e183dc83e3282c62583d483df190c310811b1b35078e65f8d2309d6346a0efc5ef0dd1025e126809683bb39d43b98043a016372421285c1025e010a050c0a1210105c612889e482130d5c08440a183be14a40508171038f0b841904171814213cc0b881dd0afa087472b88c1025a15d40e381911a3245da050c17103ba028460e8773166613e45b240a183ba05c427981e3122208744908e570b5a2304096826d0f4a02840bf82611b31078e0ee8d6503be14a45a941df83be0c840f0cecd130d077e279817103ba077c488821d124216b446084cf09a22dd40bf89b71b31077e0ee8171183a1dcc59984f916b107760ef81ab02e213cc0ee84f903c237743d488f12016345448580ef0622046c72d832122a223720f0c4f909e614ac6ee8b2d2016242c7e680ef023617a472d832122a22b5a0efc1711bba077427c81df0a56013c48a41df965a2dd443c815d14390776481852b16b905c68bf8171246645220ecd0dd15b5074e8bf83c683a3032494141bd8c522b44371908e835b250c56d41a7897a043608681a703662e240d88b7a821b06b40d385ff19da04345878b03036317bc26241ad836219340d6878c836306cc5c581a70a7206b43c68c55036106ee341896c836306c42f784c516021d8454e41b1961a1d8455341ad834e14bc3a1928723962dca0d3c1ad0676069c0d690ff03662e2a0d6c4bf034e06b41c9839903662bac5418b370f6a2cd20d6c52f0a7217ec866878d1f9e422c1b481ad18b212fc5118ed1034643720d6d0cd0f1a0da47e784f514f209344a18a22834f06b408681a6835b06c42978539035a06ec0de8c550f1a4a1c8128b50837b40944168a8a837706b40d883610a72))))) (q (q (q (ReplayFast.packedGroup 6 0x94c12688330385005e1298231002e2baa0e1c1c31665005e54182530642079c05d823d1f9e08dc8d08017166508f61ca8bb6846f2a0c11e832083cf094c1188b2515022cbc5748539225906ee11882528157189c05541478a5e23aa05dc321046e2bac31a862d01762ccc2e0863120fe051c4e7896d04a618c412891b3075a2a0a0a3c25301762ccc31885c10be218a41238707150625b46d383bf076e07ec1c781bb028e2c741ad81e68377094c30086350c6218b483f89c106b632a20a3c5f10c6a19547da87630cfa09448d4848302b60b0449283050532026408d8377039a234a05dc23715d606ec4eb825f06ce03d40a381bb017623c40c88ac4817703d442181350ce225b437f80bb077e0edc0eac1d50021051e4b686830376051c2be8267046e0bec24f8495093635a474a8a3f1d2106ee2e28255184e06ea12ac57d0b8a06ec6408c2c846f094c0718505046e170c59985c512da0c846138682846f25b43188253046e2ccc59a835d03cd08de190823704a6096412a8a8313ae19c48d184c70d7e1b8459a809905221d341378c9d0b0a15b420091890e2e12a212ac57d0b8d027604e84c6846f08dc2e28255163e12f45984255821e094a11bc25306b218c411b81e7166908de129835901c618d43188b3304ce051c592825507aa0f5c11b83db00f509561c786310bf60c844eb86710f1a3a3431f90cd17ee14cc2b48b3084a70c8459b825318322cca129cb3706422cd406380091505093e0638320848f17c48dc40518b7a0142121cc7112d908f67e78e3712d90196133806484670b440194217883612a2108c0090b79083619a8b66835b07a48ea41a59f9e250c6dc413f835a0c82049c383118e03f4049822511460e9c1bc41358ce2021c09a40c7860e17e482f824d0056031c437413584be19aa058c5af0bfe3eba033c25120b5000e0508e851bb2000c108820d1b2d01760d2818a8013180c033805d056a0ca430380090b8202c43c4876b1f9e0c842b988f7049a0c8c08d8dc90013002403385730c0623dc126805d056a0ca41908789027e04d4053413f84b630b445288e1097609ca02ec0670c4e15cc301830f0bd601746a9808d0fe5017603385730c0623dc12683210652017409f8217026b181c09a421795da096a09fc05d00ce0c842b988f7049a096c05383fc80bb002403386270ae6180c18785eb11ee170421283290c0e0172058d0fb026a191a02ec6270c0612bc02e826505020b7c0588135014d02361308854809301247264067864215cc3c4876b1f9e23dc126808d0646046c6e487890ed63f3c033408d801202348bc857311ee0c843c4876b1f9e09344a1813e841f33c4344858d10a504fe09f801c811b02346d2857311ee02347f58c23085200ec14086030ae606347d8408d8142002419087890ed63f3c2b988f7049a250c5f8813f24c1002619085730f121dac7e790ff001235940468067849a250c46a825a801349d431a857300ce00242d88603061e488c2d241f7975232ca0ebc2b51846093412d87890ed63f3c191811b1bba04cc1c4820e82271704932401180220faa085c011205901160088216803b28ec56d4009808a16c42b986030b4a20dc00e8283087643fc243810b08ba1184004410b8b623cac87f85730b1e3c84318849303ce2d5a004c5730b62169463e8f8508ee108c44d80090826044c0858176808b15cc04685b121fe11242be86030b4a20dc009843d0876342c0508f2f08ba3c8424480450e463caa0e5c0c52505070e12c896c835f3c842278f288187109c3d240bf817e030a0d2c1670f6d062604c929e82f31fcc20c84da82d716e411985ba82b7094469241458a6e14ec54840e18406203205ec0e119f102ae1c29158804b00ac2148b3911ed008601080f91de500860088cf11b12021494180551e42371c0a28f3100423ca40128f2f02b605ac7028d351cd6040427580e7042d00961f0844d085e167c70281531cd500860a28f31010a0154010928319e200940bc8dc71e5e362405581531c0a150c348900d0d3e0fc471f40ab9e42371c7978d891cd6075c2a88327017a12442438f2a804b021402a8dc725060094678816b031202ac7cc4179810a00940d28f98828b33c4042802100aa05146e38d89034206240d481eb033238fa0a2c085004a05e40a28f991e5105e625a8178834b06849418cf1015605e67948145a5063c8404280551b8e33c46c4844b034902ae7908d8909623cac70483e3178219bc384847e812b0bc404a87bf175d023e5b28c2916fd0236497802a811718049124089815e49da01bc11b006d004600880890c1617d400840898ed61d0c04540638fe63212008c0ab011e018c3e58011011e018c04487d718561aa43828724811322643208063011e3d6c28987cd0f5a018c04788992366096444880810fb5018e0088063011207ec10087bb16522262044c1cb227d018e03182510ffd018e00880630112023415c867d0e06051414287e4828b004444c8089011a0af436b86a9185605140bc8063064105e61288320828b3d6c3dd40638be2022404682bd0cfa1c0c1df86d31f6a0c8c0d78062811f0514441801102f2022e045808f10ee149443541799f7605e443b88890a56105a0bcc7490de62264320823d011602342e1883f18a630cc415401180221e9a0a2c0110f4e) (ReplayFast.packedGroup 6 0x420a06cc08b0f121dac7e780890642148c8a88a5f01af04148ae4089843e19141c385c50f8e022482e80af17e6380480c826b1c15022e04580ab810e14ac840408b8a462452043c08704620362043cb03064203640458b5b0156021c06b83c11881035e896808781b2021c055808b06b6035c06c835b1eb6036429f850d130225e46208f2d130a13d43e1801681af06cc06b86ff077e143409680791875021e06c808b16b602ac4a78259010e2a62055c08b01b245ec05581ab02760cec212865d031d06ae04580d916b606ac5af912c831f30bc00b413b81562a6a08bc259010d02ae0c781cf16ea02ac06c813b01b20d6c4f5853f13c60ffc27a8116839f063c0d582b50116260c1288367014e2b520d5cc4f002e0cec06c418f9eb60362099c0a724c1036606c8b7b011606843c487710eea2e4c3838133031e45e4015824d160621d45a28987077e12f41db81d5052d063e1908b7b03c22dd2099c0d9000a04cc5bd87890ed63f3c190894316f6036419587890eea1c1c3b586d101162c0c4f78ad7076e0aec1c2830f18e904ce5bd8133011503664c38b7b01b217d4045818f002e134c19082591ece1004202914b1689063e1908b7b01b217d40458259167a3d9a06ccb7501b22dec0458321141a04ce126802481b30c845ba8b7b0f121dac7e781330116063c06c85c1130e27bc015912903ae2a7a0c7c08b014e2b5a099cb7b011645e4015824d064228342e1808b015603668e88d828157022c8bc8b45097a2dba04dc133014d022e04580ab16f5022e0458f5b01b2232c28986410642253c04d8d850d062a6c0408a9c8137022c7ad80d9129e026c46585130c820c8454e8081153634ac07a8a5b0f8e26d20bfc3950db63f3c7ae86ff18ae305206cc09b0116144c32090a081570ea406c80ab0afa181c00280d901561e243b58321036605fc4b0878907a224220bfc0ab011606ac3c4876b064219c40c785071a2a0c440bf81b312b9063e3ea85c5242102ae190808b0bea02ac48386eb049a182c3b58fcf0646046c9019249002e109425d88f48157063c05541bb8a62096a0c7c3a90116141c0ee40ab81b2181c00280ab10e2022c28383a91a2a0c443c4877501b22bfc0bf89bd15a905fe68a80350046402c72d82a704164a4c0c740ab81b202ac0d58a9a82af05fc7bb886e81172dbc0ab80d901162ad447181a715ed055e5b7808b02ae22ec50881a71465055e0458b6f022a235c4cf8900822b17c408a408b96de24240458157013614bc123415781b228640e7912c8117022c54f413b8676005a045c08b1211045e2868f2c8117022c04dc0d91605022e0458b6e80c70234031408b864217c40ab808b037627bc6d4838f16f60c3c7fa82a7222a43bc2e18d530706189c300809b069e04ec4198c85194a045c41041bb8a5e06ec4f68683124d06ee100852f0be20c3c1f9838f222a43bc5bd860106b60d3a045c32101b217c40f3808b239e0ff429780f516d617042128ca516d9022e06c85f103ce06ec045823715fa2bfc2da823d897e005a11bc11523d62daa0f3cb05022a2dc20ddc0d90d0603d44b041578f1225fc06c86070bda191c0dd81e7046e055c32a91cf07f203d458d423781b2181c3c4876b0c8e06ec11b928716e908de3e383fc83cf22ec4838e1107521f1c45841c3870641fa0ddc7890eea1c1c06c81bb11c62414428908083772a4c2be8b6d00122daa06cc0d904622dec3c4876b06422de4004898716ea06ce12c87a082af268c61b8a3c828f29e41d440ef91fe244c2e285d481d712ec00b40d984622dec07780eb01b217d41d48da5084a46043f984d909e64732087c26304c2170c7cd83b30f0d03be07580d901de32b406388c881df055c024811b117a1b7c46640eb81b203ac12785f511961d0454c40eb81b2025c0758016812f480c28180bb0236025c0bf40eb81b203ac50389b501de17042ea8a8f14b60c245e9894e81df12ec54240eb81b2031c07584bb145503ae2e085d51466284427c839918223e0206cc1ab147a2a6c06c89ed2356417a06cc387147a241c36f811b07522d640d98b6b0c8a3d8c85b40bb81de242a058d1a10dc60d1a055c3250655028e22b801784a6005c08780170176094c05881470146237c0558aae8147028c1908253002e1904282896d010203640758b32816302c40a3c0a3064225b406c836715d502c6058801704a63d6c19080a312da036455791b314a902c64b680b10642028c00b825301b2051c8d08f5b14cd051e0588fb5180e0c842f886548163094c00b8f5b0161036605d8253049a09644198b328163028c1298321002e190405d80b1166630cc06c8395236225b206cc0f5136102c600b80b104a5028e574801704a60c8405d80a301562b0c1c9814713aa0e6c12980bb002e02ac56180d910d9051e1c982430641028e47780a30a562caa051c253002e141419085f1014503ae3d086ff21cd005e1298017075a2c945988017028e094c29c86330376285c3f7835b0a1a337c29f8ef1133e22cc3608a0f061e156407580fb1cd1051e0a38253038608c45744147802e094c0a3862b0759051e0a381c315d5051e598825312da079c59980bb0c863dbc0a3868283cf094c0f3801683872cd400b82530386079e2d7808b8a1a022a0e1c1c312da2cc459980878f42021c34141c38176)) (q (ReplayFast.packedGroup 6 0x2c41958121064204a4143808b005a031c019408ba322022a058c32b0036040c0b2810f011224fc01680b0821f0124087803282070cac00d8bbd02050486195801b028204840d08bbd025e2622090c1410656006c08186270cb200cc090810f016300cc126801b0bda254c45480b112e50506195814102ca059c094c1290111059e1c086270d0200cc0b380c70f3a227a063c24d02ce031c0dd88a082cf24e4063894a82cb006c08141418656006c0a081038642040c4c44141864205046e68088828319148f28033049a417c4ab4121803624fc3d78120825f0cac0978bbd131904be3cd88a7024305740014103818e254200dc5ed00361e244bf9285010d02b629480868037071c00d840102060e8a00dc12f02d617142b7801b095e02bc0b7401b825e452c097816b070615bc6a983210f121dac2e2801b049a16ac08d831709be12bc26880ad03e5006e09785c502d6189c1c1856f061e354c016857d0c0e0b9c33d80ad054e1e9400d84d902ca20f400b8c8702ce1d7c0c541038ade05ac09783831aa60c843c4876b0eae17142af824d02061214173867b015a0a9c3d2812109b2141c8bf41218706171417380ad0cf6121420084150afe15b40a081211231040e190856f0abe0934766812f02d6354c3c487750e0e1dac3ab810302de100420a84270afe15b40c681411329063618783831aa6189c637837d1fea3aec1c78721076e2064589416f8b8a0c3c1c184af058a05ba081c567054e452c20a8102831716dc0d7416f9dea0df475d872109bd05ae14f83210f121dac7e7816b12860964845812f006e021c29588aa82d70c840b58514803712b400d416b84b2257a09dc8dd17c2239a09ccda31e7104be117852306ae1294117857d0c0e099c75285bf025300b41fd41278ce20c82090c52b010d02ee05d826719b102ee678816302b205a41338d691b66378c05d8e4a823339dc5b44103884e046206cc383238a08d2060c5c307060c3c13082a720a631bc13e40639aa60c3c3138062817704046534085831611cc00b405d8422053202dc00300a3002402840379286437412680368083005c016c02d0082142487285db23e6190490f8baa805b010420d917b0082142407190e5099e17a48f9833b005a106c0428c730f86016c72d805c80b7046c61e82a100b614fc04380bb06420eac29f80c112923c5a060c3ab1e2e3a8c12c8a608177093449283ab1e2e38f446281831425021602091f30a12106c0b18477008247cc0b1850902360cec016841b0b66016c55b85c506420196492921900dd016e0438527121d01060329233005a174c08d80410b821714090891317120c842a28a008083174c08d806500b600b4042832100822c643b78ce880830c840168065010a15bc20d85d3094e11e402d850b09b2130c08d80870a4e01042e8851d0e8a3ed48c24041810a021c29383210ba602ec08d802d018e01044d9810312990216190808524660194489841b0ba602ec25384790a161364261811b010e0b740608fdb0a3903060329012810b48cc04240bb883612b41f4857700ca48cc02d802d024228a2032d2330836140c4858065018215dc05d40c18836016c281854b005a112406a83ab06be0dbc7878f150656140439b873b205e19a40ed90391e2233fc2338f1880b748cc20d80c10a06242c05d90731bc23974268805a818300b406085c101b204862b780a116360f1a06cd013122600b454b80c10b8218d4043841b0a16174c09784d92016455c26187810ef61d1c7ae851f02fa456c3e040c1810e106c06089132026021428584d90986129c23c851d0e8e455c3c040c1805a17d42b785ed014218244bf808516361952042c50b008501867288e150a32393a016c50b083647ec021802d04ce13642f285db0ba601840328281072e063410b819b23fe3fec41480cb0e4200148cf82ae80cb402c093883d00b6334a030c02d0a16106c8fd804300ba18c41d680050b720d5c03280a102410176285841b23f6195c257402d8a16106c8fd804309b2402c2e985c5005a129c55b818102c6053c06f80dd045a174c20d850b08e2402c26c85e91cb605ac1d7402d8836142c2e284ad1a2a13642f285db05020634253400380c23b8c045805d0e26015c016808906560ed467882651a2602141c3907b019a3e84060816302de372426e848b0b1a000a060c0570f4a00842c6817902ca137a030cee30116017402b802d011200e404280cd03023ec41fe9080808739d4021405d811201840168dc9084a005c7d8871700b901860508859005b02240458061014203641958607021e17d413087fd0712093410d812d1ab648249318923027226dc10780c122361624302802d241e34dc51d406186560e2406c808b0112197410d812d014e01842788c230659036604480170ee63694212812922f2029c06c8321042a2b6a06cc4fb078e035e293808681170224015897b1d06165a044c32b078a148c30380890642005c13385bf16be14fc25f909f1d5d022611e80890116148c2f6890d0f121dac3cf8086811702248f380330a46181c10d847b070e005c6ad80610a7e2d7c67885bf085a081a044c08b01120c843c4876b1f9e036409d811b0a46035c554413b8c4e022410f8645070e073416c803281b3022c044821f0c8a0e1c06c811b039a08cc03f838f1fe6) (q (ReplayFast.packedGroup 6 0x44b4567804500c60092001c011000600dc033804f015e021c49083210082149c019404f810e0c8402780030a5600ca01bc003064202b4019c68300b9004601b804f0066019c00883210be2022c3be4037806e00cc0338321005617c42c18086806f00cc033800b00920e540228393004a0c3c1c780870a520e141bc817d064203fc01587471f5500ce0058049006e00cc02780970262023c1c78393072a009402283850322016c7078073000618c42128f78811f025c0168017097e0104047800b009200441db81270dfd025e01680170a0e12fc0204033806601042838033008200440058049064203d4047c1dd000500ce00580330091022e128805c8007000c5c4408980062e2a03fc00309fd01a6001850080cf000c5ab404f8006246a024c003162901160018aac8083000c5c240378006226a015c00316d100960018ae08017000c0058025170a00dc48d804100562b84043889b02ba2da40d88b88804b000c01280378642000c043800b177a2e14293802b15c217c432a86291f6a1bcc01b86148083000c0158ae1064217c40438041123613145b44025923600ac0128ae08083000c00b8bbd18ed00ae0018041177a2e140158b57008a12e400b40458016010410d8dbd0082064c001800b0082226c6ad80a91b76000c043800b00822ef45c285271136008c01c820304160e3c0be8118805700ac020c00300820f145c2404180060c8448d80410be2002c022817d0bfa021c1c3889b0a6e21241c78379062a01240d1821309e6345430a404980060c84024800a808b000c190800b01de010418380451f7901260779219008101161e280030642246c2f8800b01de047408f8041010e0ad444a8b85008a17f4314877b0d563eec0db8849189a0e74648404580060c1c2fe85f1010e22545c2901303fa07fc8a386290ef61b9c3718fbb23423f4c7af84cb02160114114832e8083000c5568003074231bc1ab8b8b0c060c72015d1e7001500960d38b688017000c1908a01004a2e2412f800b15c2265c3418d2f01d2126c22c804116ad0096001802b004a087c0058ae106420c245008049071e265c128863923510126001802b004a087c322838900162b841908309140201fc803899704a246a4370867d0582026464986bd16ae12ec00b881b186100ae015800301ae2e12015c00306422804005802b15c10096001804912360c840058ae11402316c33e802516ae056c4cb40258006246c24880430a0e0092024c003123614c4489804f16ad002e0018049170a0e043138a01064217c402e825100ce1a045ab877d1236026c55680ad0015019e00183211402017412885f11712019c48d80d103661df414c86bf16ae31bc14b802d155a005c22c81b480cf000c0248b850c8a189c6c1805b0b8d0176001899680b7000c0c891e517110126001838100920e841ab8ca90c062e2a024c32100062ab44cb80030a96029c489800b140100ce08a83208057019c4cb402580062e140868b688023000c5004009897a00b45a8400585de0a245058e0e800700140018009010e00140198025049a004401587890ed63f3c09f897f0bda2f9a015c0330056000a019c0030066042448c87890ed63f3c0088005028e0934549813e8007004405081d3000a3594001402b8066004400280a718de0e848bc87ab058600aa019c60700220cac00286470066012402e85c3005609343c4876b0bda069439c8c3310c101262e186070c8e1e243b58fcf12fe17b48bc80870056093487d8be7027d00ce190800500224204019802b049a283409983fc80670cac02e80048037033431381f6802317d4008801b1bba413a00dc00500360174195401b84460124008801b0066021c3c4876b1f9e17b43cf80688093006c00880050c8a067c04b80028037001400d80490056093400883211bba096a00dc011000a006c19587890eea1c1c4bf85ed00b604ec19f805d1599016e3c4876b1f9e001404583208037001400d802b04c60cac03180c11aa61e1a008c0050066016c0448017177a06842a580a10056093400884bb15e900463c487750e0e1dc45c983bf052e1e140084089800a02245de85c307161b940ae4089800a016c015824d0112023c6e6832b00121e243b586d10bea2d54404904e811f022400280d5065600244ff408980b60014015824d0066022400b84bb13c1022600b87890ee22e4c3b58fcf0da212ec14b832108b648ec8fc82c1159a046c10e818880b7016c0024069916e0c8491d88dc802301a4008401b805a01740014005803600140558914800b00140448bbd0162467c0be80870036023a058c0b1000a006c1908add0f121dac8458fcf141a00dc08240b1806600145de87890ed63f3c05380b100360c8491d89fa811300145de801b01122dfc01682b2800b181c0028321018e0cac3c4876b21163f3c01b80b10206036462381931c322fca081c607018e171431380af0716390206cc5c502363804191824d01b20a9c0a440c78f1225fc00d85ed010e4a145a940b180362b72019c033097a02c401689768163005c25f803280b7181c016805a80a300b411e4033806602c4028805d805a181c02e405187520144058c01b13210146019800900a21e244bf85ed010e4a144ba40518066181c01680508117250c1268157005500ce19580b10066263432e81288067) (ReplayFast.packedGroup 6 0x12611e881e8057100c0398cee803b000c07980d9019200e407880f900f2008c00e8ba50922012431886350b8a128404584db039a176c390816704ce08a405087c1071e029c19082690be200aa053c6770175028606680c90a82083c05580e281170074024863100061354045816301ea059a045c0490c62000c0b181b68093033401c8003003a2e9407881810955007600180f301b20324078803509b213842ed811b02c6059c0eb863321aa483c021801d1fc60c240e483911f79010e07c80f10432078405a80d1029e090451c4003800600e40188023009204bc0798043016a0bfc1014043804600c40458049000600e4097823101e6010c05c408b811616ec0f3404983ce022c2dd8003040e01240118031006a205c00180cd0072022c22080c903e6021c2a4818104ea029c39080a084eb06bc2b142318116079c0018031004616ec0c58049040e04c20f3c08b0021078601c802300621f8c06480cb006a07f4118885d0331000e045801101e60364001808b0b761094066803908820212001c003010e00d406680390116110404280c91fc6150488180a182ba0282001c0c9019a00e4045844101e600d40f0814b0a8e08fc13985530005078607980d88117022c1408039019a00c401a80230f16079a045c0cd00723e640f080f30192021426a808a815708cc111856b0a9214ec6b3805b046d000e055805d00ce000a0f0c031006a008c3c581a5019a00e4103924d1fba079a0efc2130cee358403740f3807203347cc80f301ee00d4018802300221e2c0ef40f381ee0214079858d1a52088407b80cd1f0e09cc0f0808684e709cc68e80731a4509ce02e80671e8d078629d853701d703ac59d40f38b7603dc04280f30036032c01a8031004606943c5827117ae44040f0427189aa007a08ac11519ad08fe0cd8237041908062c6823e837708040dd8f072261043e25a80b1881e2e4405840e3821e038a04ec10f059101b6087809c804b043c0364003804a000a11ac10f046902ae0558002806f043c01b40af815e000a015c10f0055006e087801a8273043c09c426d96b6000a05ac0b50005024e0878092817b02f400141f183e2000a040c081000508ae087822a84cb2ca40014263821e4752035c10f00d509860878946803f000c087801e83cb0794001425f821e0b4a12ec10f1165096e087894884af043c3604041821e010212ac2ad0005094e087869284a323cc001424f913a000a126c34b0005091e0878f388487043c3724239821e2aca11bc10f14b908ce08783c28463043c767422f821e295a07ec10f01f901c6087807080eb01d4001422d946a000a114c3ad0005089638580028447043c462421fa162000a10eca6b0005086e0878a60842f043c4df4215821e1d62109c10f0b5108460878830841f043c5d44207821e3eda100cc5f000507fe8f8800283fb043c63041f7821e47020f9d1b70005079e5ee800283c3462400141dfa15e000a0eec10f1c3d076e8ac800283af31cc00141d5821e305a0e9c8290005073e7d28002838f3e1400141bd821e0e320ddc50f000506de3128002836b187400141b18c2e000a0d7c641000506b630980028357184400141a78c02000a0d2c5ff0005068e2848002833f043c584419b821e0eaa0cac10f0449064e08783008323043c1d8418f8b5e000a0c6c5b30005062e08782fa8313043c4b341758b6a000a0b7c61b000505ae311800282cf188400141658c32000a052c10f014905761ad800282b72ff40668ba682af0cec0014149821e2bea0a3c10f14060eea0a0c10f1566152203fc07d1f1a01fa013cb8704b20c82002c10f000616ec0138005246e45ec21587330b1a2b4c05a413b82c20362099c10f00060e0c3138f6109b613842f484cf09a22e94216805900be007c0e6817301a231fc96282a5179d04c601c812f8fc60a9c7fa41298a1a000a093c505000504868bd8002823f3fb40ca40c18182298a08eca31000504660ba8002822b01cc1e9410f8462000a086c63d1de1042e65c8d030213139c5b340e385f600ca00cc00304ce038c17d83d319ae01dc00c8e951ad20dc466c41058bde17c40ef8077146d040e08184870109040e00180e304ce0bec74a8cd90cf23a4207fd0f1225a2a8a04ec9c7064223944b18aef013a29ba07ac5d90bba3dea077c00301c626fc41d40e982c60042030c061009e39fc75685191c490396001861d0bfe004206cc84f0005035e2fd863f0a76021a06ac21900b103462f48ebb0e423e8a063cdeb0619030628584cf0f4a20f41e740bf8022163404240b1899e1362057c2310c5617fc85586270bc216cc30d84d909b6058c0578717017e2e9a057c61b0df216cc03986dc81572d840398cd08153322c11c8dae814324f40338f271c721464791406d8b520dfc037806d157d026e039809980ba340a04bc01d2082483a047c9251c46145c74a408d9a4e3484666408b820e05ca044c5ef037901f6224807c80ff112403f4069889201a200bc44b002d01ce228801680cf114c00b406388b2005a02ec45b002d016e27a8016809f07ec55c4049811a0302022c3c9035901061c188a2806f0eac0198a5d078614d445f40339dee38cc28c8efa80570dfc2d48da90ced0096733861b1cf10046072801680170c843778ada80070224043800b002200ac29d80030092)))) (q (q (ReplayFast.packedGroup 6 0xf40c4919712a50086000812909b61344270815d18fe0fc439081d102e5005e01681290131004e0008129186a021c29385e90986152c0ae818b0a7e004c00b853718da373c7b9817d071e211c11940178a4e14d47848c6d0d71004e2a58129010e14fc0c581490a6a0524784805b02ae099c1098e98801f3a64116887b03e2003a000c129000100261c181fc800f18cc31882ef01520bac3b682348003000400381a5038e06340b3818b0155001e0048001000e062c0104007835e059c2ed84d9039e06bc004800713862e32004c0090026073c0ba8017035e3f62013cdb112a9004e00481570026005e000826703163a34037912d042500260d3824f02d6005c004845f016212d4270809300aa2e0a004c001034e05ac0ba824f031600240098ef1034e059c315824f1bd6151c5ca81f50499004e0008267002e062c2a7837f1d19002612780010316002423c80a08013093c9374001802600040d3816b004e05d4021824f005200245be40298002009c021824f0052028c01680ad169500a63418320802700040d3802702ce18c43198243002600a41c7834d06220302014c0270086093c0c489411316028c1cd4027834e059c12780290041007601592830039000601780270026019c0008047132a085c564404780ce011c12b8027173a0754000802f04be0b3c02b804a808f0004017806701750006017800118fe01e41c1920506f20c54060402f800231fc0138239040e04440cd809506f90006013807900ce004c0008239014a26547778047081e35145b3400180ce000401780b0808f3bcc86c817508f500be000802700f2034c06680dd04ba10e40178053173a05dc0dc81250256082c128807900ce209422f914b0382025a017c4b50239000603380470002043400080670136009c017853e80a706545ce402f8706199c0d781670bba3fd40ed8013059643644ca40018026019c03c809b0002009c12b825d00a61bd47fa85dd02ce06bc00b8547021626540b5828f02ea01ec168802e80a7095c07d8b9c805f097412b86f51fea17a42ee831502ce0824130402780f2019c029825704ba03e413186f5004e00bc048809b1fea177418a816702d609840ba8d3e8123014c03c825d00ce2e4423380908137085c023cdfd1e22042478a402f804e014c07c825d04ae1bd4131801300020ad40a78c7f02a6052c0e28a73005e088c76d8e651b8635fc073804714e9009e02980f904ba095c37a8263042a019c16a82d700ae009c63f837b00972d9c10b8ffd010d009e029825704ba085416a82d700ae03e437a826300ce009c5ff804b02d6006c2ee8ff4804f01e402982d1044a014c168806704ae098c10a82d505ae015c03d80271329015e6f581af0a5a046202ac5590a9e39a2029c07900a611b402b824700ce004c26c84e100aa2b4c0cd80ba80a7015c03c81b70c6218cc17380f100a600b412880b280af01e40168057036e18cc83d80790106026c11d80c0813706dc319863104a2166a048c24902d5015e02b807902ea11b413580910c6218cc10c80f1005a0484059409790ce066c1178ee6812301e4236824902cd01e60338091012e00840e785bb0b8601e4132409781161c4c9478167036e176409b85ba8123001c033c1a5038e06340b380b5005309740458067012e2e9c04d4013802600a417780a70122069412a816703f236ba048c0130052029c04882891416008c09880bb842e3b9a014c0130052029e12b825d091d00a60098029034e059c319863102d6093c05380a88053069c0b5824f205200a40c68020802702ec0d3824f02ce05ac00b86310c66004c814818d0b420084108809a80270b94171801305d6408c886818d013502ee177815f034a09540b386310c66065c05440b9931606244a0898f026a24b2045c25d011502d60d281c7031a059c055c1af0041029e0ba80208147155400b40a1802e3bac0508eed1de212cc7d080c70a8e39640fa82451bd9028677580210086005c2718b66808706340e34021802e010c03980210142056c77540a1802e028c7744099818a000c68a4007800e0042021c043002f3bbc00b81c7031a06940b3825d00ce022e07c871319e20982033c06710fe025a00bc0171e5a3e846f581931ddd005e777825d002e022c5b3809902ea2f9204cc0990a6614e4190819f16fa06cc91f8bb681173bbc299821505da490200bc25d088a3c9400b808b1e5e2ffc78f40998a72262a003c09700ce001c04c8f24812f025c051805d1a01025e78f80631a0d019e03980671a0d024e09680fc8117022c683806300ce3c7c57c8f248117028c02e80731a022be46814045805609cc29d82328083066c10382390f7e011402085cf0125006e0cd801a80f303dc0d781cf02ce270c35a8c388093282c5d9404380ba33ca015c02b00ba01cc686403180ce3c12015cd0f00ce3cda00ec01d1e6e005c79a401d814601cc79940038006021a00dc2170419000e015812d0056046c0668039000603c400e8113004600c401a881701e6036406485411f32006c0cc814f0722058c12a920f009217c4021807903e618a43718d8720ce051203cc0cb041e0934077823e8087000c078801d022600ac0b180f301b2046c1c885db09aa059c0eb86330086025a015c00301e2007408980cd01e6036406480391f32136c32587210056) (ReplayFast.packedGroup 6 0x1e347e7813f03b201345558840803f14ec721400b84ca001c0be8c7f00160cd408d8bcd09c2136c0ff881b08be03747cc400b9076002a003c005004a007c003801b801a005c2704007804a18c43198243018200e401181570042001c0138047035e007c017802d014a095c09781070a8e169c00d402d804a18c431982430182008c0ab8021000e009c0168047035e007c10c9001016636f429f847518fe0cc401f8b66805f009431886330486030401c8023005a008400f80cd01ba08e412e812f0432319c6de80b2804f009401680210c66011c318801f006202c406980cd01ba08e412e84391a5a0014060802f006a08640978027183e3f8c0068dbc806318cc318803104860012018c005004a055c01080470062007c0194027804a011c00f8476804b00843198047006218c400f80050486009c01280338af2001c2d240278c6218cc0028243008e007c0088001011633c406a4025808e18c40ab915524f6079200ac1d3001e04a4040856b047a41248d9400d801e107c2088421002e136c26880210092013c00281390076003411d82a3054e0904038803d16ce085c4ca8efd08be01da006c411005a005c26d85db0842107c246804f0042003c0068631036a117c00a819b004a07ac2a4825d042e22d45b34025804200140278087005a003c08e80251896057c2238036804b136c2ed8021001e013c08e823f033618c40028139009217a42f285e10496097c16c8217004e3be419a80ed19aa01fa00ac4db0c6218d400284d1027200ec11382b5009e012401085e1001e0d84029918f037e2b4c0688263028207bc0d0801516ce22e40f1400d882200b400b808709b6176c002842109a2107c09c848d009e012401085e90bca1784007805d00ae00943198383071606d40cd8a51033a117c0768cd500fa19a439d8217001a01fc034881d06690096246813903b618dc17180410fe214fc0708047088e009401982330a6a3c3202ecc4b04ba092c5f282cf008e18da02bc411005a005c04384db000a108424680490bc2015c2238a511ea23dc429f80470119015e208801709b6176c002842109a2107c09c803b044e013c0248021001e08643198383071606d40cd874f08be246402b805d017a066c273823319e9017665a8cbb196232641a98ca280af32ac64f81a9199500560768cd500fa198c33286c52122403404f8015024604043068d46800303a4000405582da0002029c171000101460a88000809f0554000404b82c60002024c1690001011e0d88000808706b4000403183560002014c16f0001007e0b28000802f0584000400f800205840008029031a063c00b801f174a33ac0b784db001e248a00fc001005205bc0b084e0802f00040ae8001005202bc0b7818d031e06c40b08005002e136c27087c71ec204e400f80c308020b5416c82cd223a09bc2d0819b003a096c0a3821b04b205ec35f829300ba00c201fc99d117e22e41dc4029800205b4014403d83d20642014c1a5036a00143198631048600a48b88178805300840d281b5000a001c000816119c5009e687854f1a21009611b803280430574000401386320112007c05f003d00160008129004e00142708163010900160008027001e00940d8812902ba062c54a80290b16087c002826d1336099412981610c6e42dc01081bd0bd2012408a8994800b021c0008029004a0574013821f001e004c094853f007a00140cd823f02b2011201ec0010026009454a802914f20574013821f01fe01b2014c001001e00940d88013025205742dd802900de084c1bf826d02fe0c84833811b216e15ac11082f904e100a60128a95004e003c094818b1d2e01cc74940278002003c0128013025205740c5811f031e099c0138bc5174e04741bf82391d3218f47474027800200940078129023e063c133815d0e2e08ac2d081b1035a004c0c584d9024213842f48087027a046c0b0887301ba0c841bf8721011d003e01280130252055c016818d0032003c22f810f023a0dfc0814019800204a42368142801f00040098019031604a40ab826706fe3a5c034873b0cd23a4c66c802d004a06c40ae808501da10445e4807d09c600fc0078d6923860f3200cc001005a055c012818d036204a40ae826d016e34ec06c8563043a07ec0b08533216e152473080df051600640138188804b0004014802500ea058c0dd40258052055c0098024805f00040948461028500a60438001025200a409d80748053004c0c5853f004a0534786853b01d50096133837f0139004e028801302ae08f2009c025002600042a5812902ba0c842f880290236021c270852717ce100439c8fb50dfe00bc33b806b077e084a017c0891b4100960098051047a055c012811b064200a6000854b02ba01940fb8b49022e2b7a012c00100a208f40ab80130a9604a427084db219617a4014802f01ba440c012803d03ba05540f4801f17662e4400c80b8807b000406e80db019e04a4043826702ba05cc0f68bef03ea077c03040258002152c009823d02521384043815704ce05740c5816908da14fc0128e63009e3c2a017c0010252136c26885e90bb613840ae8107033206540b9846d036a18cc0fe4029800204a426d823d09c2004c02890cb010e149c0ab82670a9605740c580cb019203340418107220605cc0fd801f17220a2c00c8105004a)) (q (ReplayFast.packedGroup 4 0xc5409882a704164a4c9628199025a04840068172801f002c2dd800f04ca08f4014800b004216ec00281390002001c099812d02361f1c190896907fa4862005c0010c4e001c0e18004800704a4025805909c2000c941400180420004007800b0a96066c0948049002e021c270853f001a047c022400180162074000800703a6002c0cd8217034620ea000c129000e00440da85db034a000426d40118016152c0cd80110a7e20ea008c087001608cc008854b0a7e14d400a80132506031400180588027002c119805b0a6a152c29f8011002a3254021819b02e6041c06e8012802b002c119805b192a010c028804b09aa080412d82050cbe36442d0803e8023002c2a5819b09c2021c025853f107608cc02d85351a46018c7a0400b801608dc132800b046e049c00d800f001608dc093811f156208cc00385631a7600442a480df03aa012412d85bb051602fc03b4011801e049c008804b00e9002e0cd801d002a002c007812700490056132800b801605245488321000e00545b3401d8016001c0e98b668017066c003800b001e007c0938563021e0884024801d001a021200fc00b033604a40078ab1003e0034012c11f009200aa00fc00f09c2024c29f80b10669002e1328adb033614fc09480870016007c0c18185030e14ec06b8f3d1ce2) (q (ReplayFast.packedGroup 2 0xc003812901c9000600680030002001c0d181b509b2318c26d81a708222f9406980dd0472038425b80030346001c0da81a701ba177400080090009003e0068055002e136a006c003000e176c005c1290369000e014800b0032012c00181cb09c1002e014800b0042000400780050272030401180350072) (ReplayFast.packedGroup 1 0xe000c00081a500150006000800f04c9000600680010252012c26d40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34141 : (runProg 6 (evenMask 217) (s34141,get4 s34141 0) p34141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h55 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u39 := (R u55 (R u40 (R u7 Z1987 7) 40) 55)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u54 := (R u56 (R u55 (R u40 Z2881 40) 55) 56)
  have u52 := (R u56 (R u55 (R u40 Z2884 40) 55) 56)
  have u24 := (R u56 (R u55 (R u40 Z2888 40) 55) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4305 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,(R (R Z5308 u53 53) u117 117),Z774,Z774⟩,⟨Z1712,Z6212,Z1712,Z1712⟩,⟨(R u121 Z3048 121),(R Z7253 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4658 u53 53) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z958,(R Z5449 u51 51),Z958,Z958⟩,⟨(R (R Z1895 u39 39) u53 53),Z6576,(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,⟨Z3386,Z7476,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5021 u107 107) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5627 u51 51) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6840 u28 28),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3616,(R Z7708 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z606,(R (R Z5165 u84 84) u109 109),Z606,Z606⟩,⟨(R u126 Z1530 126),Z5841,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6993 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z802 76),(R Z5352 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u106 Z1753 106),(R Z6308 u24 24),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z3120 u122 122),Z7303,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z269,(R Z4906 u84 84),Z269,Z269⟩,⟨(R (R Z1049 u23 23) u53 53),Z5488,(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z1956,Z6727,Z1956,Z1956⟩,⟨Z3446,(R Z7527 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z461 u12 12),(R Z5060 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1312 u28 28),(R (R Z5672 u107 107) u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2319 u61 61),(R Z6872 u52 52),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3663,(R (R Z7746 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨Z652,(R (R Z5199 u90 90) u107 107),Z652,Z652⟩,⟨Z1580,Z5968,Z1580,Z1580⟩,⟨Z2649,(R Z7058 u28 28),Z2649,Z2649⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5395 u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z6408 u24 24),Z1814,Z1814⟩,⟨(R u126 Z3302 126),Z7366,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4948 u53 53) u90 90) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5521,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z6761,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5083 u51 51) u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1377,(R Z5726 u109 109),Z1377,Z1377⟩,⟨(R (R Z2449 u107 107) u109 109),Z6897,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3733,Z7812,Z3733,Z3733⟩⟩,⟨⟨Z689,Z5223,Z689,Z689⟩,⟨Z1634,Z6044,Z1634,Z1634⟩,⟨(R u126 Z2815 126),(R (R Z7126 u24 24) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4174 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4594 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,(R Z5426 u51 51),Z897,Z897⟩,⟨Z1848,(R (R Z6496 u24 24) u28 28),Z1848,Z1848⟩,⟨Z3341,(R Z7441 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z333 71),Z4980,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1125,(R (R Z5582 u53 53) u117 117),Z1125,Z1125⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6802,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3568,Z7654,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5119 u84 84) u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,(R (R Z5797 u51 51) u107 107),Z1447,Z1447⟩,⟨Z2499,Z6937,Z2499,Z2499⟩,Z3830⟩,⟨⟨(R u7 Z723 7),(R (R Z5264 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6124,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2959 121),(R Z7200 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z781 u12 12),(R Z5321 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1735,Z6244,Z1735,Z1735⟩,⟨(R (R Z3092 u52 52) u64 64),Z7261,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4679 u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z967 u84 84),Z5458,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u117 117),Z6604,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3413,(R Z7490 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5032 u53 53) u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5633 u51 51),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2282 106),(R Z6845 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3620,(R Z7727 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z620,(R Z5172 u84 84),Z620,Z620⟩,⟨(R u126 Z1542 126),(R (R Z5858 u53 53) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2596,(R (R Z6999 u28 28) u52 52),Z2596,Z2596⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4405 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z6328,Z1757,Z1757⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z7322 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z290,(R Z4915 u84 84),Z290,Z290⟩,⟨Z1060,(R (R Z5495 u53 53) u117 117),Z1060,Z1060⟩,⟨(R (R Z1972 u104 104) u110 110),Z6740,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3456,Z7548,Z3456,Z3456⟩⟩,⟨⟨(R u106 Z473 106),(R Z5066 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1358,(R Z5681 u109 109),Z1358,Z1358⟩,⟨(R u62 Z2356 62),Z6884,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3689,(R (R Z7752 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨Z657,(R (R (R Z5204 u53 53) u90 90) u117 117),Z657,Z657⟩,⟨Z1600,Z5984,Z1600,Z1600⟩,⟨Z2663,Z7068,Z2663,Z2663⟩,(R (R Z4108 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4486,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z5403 u51 51) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6424,Z1818,Z1818⟩,⟨Z3317,Z7392,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z320 71),Z4955,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5535,Z1108,Z1108⟩,⟨(R u57 Z2099 57),(R Z6769 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z531,(R Z5089 u84 84),Z531,Z531⟩,⟨Z1384,Z5732,Z1384,Z1384⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6906 u24 24),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3741,(R Z7828 u52 52),Z3741,Z3741⟩⟩,⟨⟨(R Z702 u110 110),Z5241,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1640,(R Z6060 u24 24),Z1640,Z1640⟩,⟨(R u57 Z2939 57),Z7141,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4602 u51 51) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),Z5432,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1858,(R Z6512 u24 24),Z1858,Z1858⟩,⟨Z3355,(R Z7450 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4991,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1158 71),(R Z5593 u51 51),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,Z6811,Z2204,Z2204⟩,⟨Z3579,(R (R Z7689 u24 24) u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5812 u53 53) u107 107) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6948 u24 24),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3858⟩,⟨⟨(R u71 Z739 71),(R Z5283 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1677 1),Z6148,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4335 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z788,(R (R Z5332 u90 90) u109 109),Z788,Z788⟩,⟨(R u106 Z1740 106),Z6260,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z3104,(R Z7276 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4695 u51 51) u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5474 u107 107),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1924,(R Z6668 u52 52),Z1924,Z1924⟩,⟨Z3424,(R Z7514 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5038 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5641,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),Z6853,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3641,(R Z7734 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z628,(R (R (R Z5179 u53 53) u84 84) u117 117),Z628,Z628⟩,⟨Z1554,Z5890,Z1554,Z1554⟩,⟨(R Z2608 u122 122),Z7018,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5369 u53 53) u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u39 39),Z6356,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u126 Z3201 126),Z7340,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z294,(R Z4929 u109 109),Z294,Z294⟩,⟨(R Z1074 u117 117),Z5510,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2016 71),Z6748,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u106 Z484 106),(R Z5071 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1368,(R (R Z5689 u53 53) u117 117),Z1368,Z1368⟩,⟨(R u62 Z2368 62),Z6888,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3696,(R (R Z7766 u28 28) u52 52),Z3696,Z3696⟩⟩,⟨⟨Z667,Z5210,Z667,Z667⟩,⟨(R Z1604 u127 127),Z6004,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2695,Z7078,Z2695,Z2695⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4499 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,(R (R (R Z5413 u53 53) u90 90) u117 117),Z875,Z875⟩,⟨(R u40 Z1823 40),(R Z6452 u24 24),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z3321,Z7408,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z325 71),Z4966,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R (R Z5555 u53 53) u107 107) u117 117),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6786,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3528,Z7615,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z575 76),(R Z5095 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,(R Z5738 u51 51),Z1391,Z1391⟩,⟨Z2461,Z6923,Z2461,Z2461⟩,Z3759⟩,⟨⟨(R u7 Z707 7),(R Z5250 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z6076,Z1650,Z1650⟩,⟨(R u57 Z2946 57),Z7154,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4628 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z5437,Z919,Z919⟩,⟨(R Z1865 u104 104),(R (R Z6528 u24 24) u52 52),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3373,Z7458,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4998 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5602,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z6822,Z2212,Z2212⟩,⟨Z3594,(R (R Z7694 u24 24) u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z593 76),(R Z5141 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1484,(R Z5821 u109 109),Z1484,Z1484⟩,⟨(R u57 Z2516 57),Z6976,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3862⟩,⟨⟨(R u71 Z746 71),(R Z5290 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z6180,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7240 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4350 u51 51),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z795 76),(R (R Z5344 u90 90) u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 Z1746 106),Z6284,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3116,(R Z7296 u24 24),Z3116,Z3116⟩⟩,⟨⟨Z247,(R (R Z4715 u53 53) u117 117),Z247,Z247⟩,⟨Z1023,(R Z5481 u109 109),Z1023,Z1023⟩,⟨Z1931,Z6714,Z1931,Z1931⟩,⟨Z3430,(R Z7519 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z436,(R (R (R Z5047 u51 51) u53 53) u117 117),Z436,Z436⟩,⟨(R Z1282 u90 90),(R Z5655 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2310,Z6863,Z2310,Z2310⟩,⟨Z3647,(R (R Z7739 u28 28) u52 52),Z3647,Z3647⟩⟩,⟨⟨(R Z647 u109 109),(R Z5193 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u63 Z1566 63),Z5942,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2642,(R Z7042 u24 24),Z2642,Z2642⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,Z6376,Z1792,Z1792⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z7355 u28 28),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z298,(R Z4941 u90 90),Z298,Z298⟩,⟨(R (R Z1097 u24 24) u30 30),Z5515,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u40 Z2041 40),(R Z6754 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3501,(R Z7581 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z512,(R (R Z5077 u84 84) u90 90),Z512,Z512⟩,⟨Z1373,(R (R Z5717 u107 107) u109 109),Z1373,Z1373⟩,⟨(R u63 Z2407 63),Z6892,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3727,Z7779,Z3727,Z3727⟩⟩,⟨⟨Z679,Z5216,Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6024 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7100,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4534 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z879,(R Z5422 u107 107),Z879,Z879⟩,⟨(R u40 Z1831 40),Z6472,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z3325,(R (R Z7434 u24 24) u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z329 71),Z4972,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,Z5566,Z1119,Z1119⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6795 u24 24),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3534,(R Z7639 u24 24),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z580 76),(R Z5102 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1427,(R (R Z5790 u107 107) u109 109),Z1427,Z1427⟩,⟨(R u40 Z2472 40),Z6929,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3778⟩,⟨⟨(R u7 Z716 7),(R Z5259 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,Z6108,Z1656,Z1656⟩,⟨(R u121 Z2955 121),(R Z7168 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4229⟩⟩,⟨⟨⟨Z141,(R (R (R Z4636 u53 53) u109 109) u117 117),Z141,Z141⟩,⟨(R (R Z942 u23 23) u51 51),Z5443,(R (R Z942 u23 23) u51 51),(R (R Z942 u23 23) u51 51)⟩,⟨Z1871,(R Z6556 u28 28),Z1871,Z1871⟩,⟨Z3380,Z7470,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),Z5006,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5618 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,(R Z6835 u24 24),Z2250,Z2250⟩,⟨Z3611,(R Z7701 u24 24),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1496,(R (R (R (R Z5828 u51 51) u53 53) u109 109) u117 117),Z1496,Z1496⟩,⟨(R u121 Z2547 121),(R Z6985 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3868⟩,⟨⟨Z754,(R Z5298 u51 51),Z754,Z754⟩,⟨(R u65 Z1701 65),(R Z6196 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3022 57),(R Z7245 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,(R Z5313 u90 90),Z778,Z778⟩,⟨Z1713,Z6224,Z1713,Z1713⟩,⟨(R u121 Z3059 121),(R Z7254 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4659 u53 53) u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z961,(R (R Z5450 u53 53) u117 117),Z961,Z961⟩,⟨(R (R Z1897 u39 39) u53 53),Z6580,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨Z3388,Z7483,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5628 u53 53) u109 109) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u106 Z2279 106),(R Z6841 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3617,(R Z7709 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z609,(R (R Z5166 u84 84) u109 109),Z609,Z609⟩,⟨(R u126 Z1535 126),(R (R (R Z5843 u51 51) u53 53) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2585 u54 54),(R Z6994 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4371,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z803 76),(R (R Z5355 u90 90) u109 109),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1754,(R Z6312 u28 28),Z1754,Z1754⟩,⟨(R Z3121 u122 122),(R Z7309 u24 24),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z270,(R Z4910 u84 84),Z270,Z270⟩,⟨Z1050,(R Z5489 u51 51),Z1050,Z1050⟩,⟨Z1957,Z6731,Z1957,Z1957⟩,⟨Z3447,(R Z7528 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5061 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5673 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2320 u61 61),Z6878,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3665,(R Z7748 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z653,(R (R Z5200 u90 90) u109 109),Z653,Z653⟩,⟨Z1585,Z5972,Z1585,Z1585⟩,⟨(R Z2660 u119 119),Z7059,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4469,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z5397 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R Z6409 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z3303 126),Z7367,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R Z4950 u90 90),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨Z1103,(R Z5527 u51 51),Z1103,Z1103⟩,⟨Z2083,(R Z6762 u52 52),Z2083,Z2083⟩,⟨Z3515,(R Z7590 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z519,(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117),Z519,Z519⟩,⟨Z1378,(R (R Z5727 u51 51) u109 109),Z1378,Z1378⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6898,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3735,(R Z7813 u52 52),Z3735,Z3735⟩⟩,⟨⟨Z692,Z5224,Z692,Z692⟩,⟨Z1637,Z6048,Z1637,Z1637⟩,⟨(R u126 Z2816 126),(R Z7128 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4595 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R (R Z5427 u53 53) u117 117),Z909,Z909⟩,⟨Z1852,(R Z6500 u24 24),Z1852,Z1852⟩,⟨Z3351,(R (R Z7442 u24 24) u52 52),Z3351,Z3351⟩⟩,⟨⟨Z334,(R Z4983 u109 109),Z334,Z334⟩,⟨Z1126,Z5587,Z1126,Z1126⟩,⟨Z2194,Z6803,Z2194,Z2194⟩,⟨Z3570,Z7656,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z586 76),(R Z5120 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1461,Z1461⟩,⟨(R (R Z2501 u104 104) u110 110),Z6939,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3833⟩,⟨⟨(R u7 Z725 7),(R (R Z5277 u107 107) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z6128 u24 24),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2960 121),(R Z7204 u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z783 u12 12),(R (R (R Z5323 u53 53) u90 90) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1736 u42 42),Z6248,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7262,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4685,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z968 u84 84),(R Z5459 u51 51),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6632,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3415,(R Z7491 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z421 65),(R Z5034 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R (R Z5634 u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z6846 u28 28) u52 52),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3632,(R (R Z7728 u24 24) u52 52),Z3632,Z3632⟩⟩,⟨⟨Z621,(R (R Z5173 u51 51) u84 84),Z621,Z621⟩,⟨(R u126 Z1546 126),(R (R (R Z5864 u51 51) u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2598,Z7003,Z2598,Z2598⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4407 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z5365 u90 90) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1758 106),Z6336,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z3195 126),(R Z7333 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z291,(R (R (R Z4917 u53 53) u84 84) u117 117),Z291,Z291⟩,⟨Z1070,(R (R (R Z5499 u51 51) u53 53) u117 117),Z1070,Z1070⟩,⟨(R (R Z1974 u104 104) u110 110),Z6741,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3458,Z7549,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z477 76),(R Z5067 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),(R (R Z5682 u51 51) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),Z6885,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3690,(R (R Z7757 u28 28) u52 52),Z3690,Z3690⟩⟩,⟨⟨Z659,(R Z5206 u90 90),Z659,Z659⟩,⟨(R Z1601 u127 127),(R Z5988 u24 24),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2664 u119 119),(R Z7072 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R (R (R Z5404 u53 53) u90 90) u117 117),Z859,Z859⟩,⟨(R u40 Z1819 40),Z6428,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z3318,(R Z7400 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),(R Z4958 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1109,Z5536,Z1109,Z1109⟩,⟨(R u57 Z2100 57),Z6772,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3522,(R (R Z7595 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨(R Z545 u107 107),(R Z5091 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R Z5733 u51 51),Z1388,Z1388⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,⟨Z3756,Z7837,Z3756,Z3756⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5243 u53 53) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1641,(R Z6064 u28 28),Z1641,Z1641⟩,⟨(R u57 Z2940 57),Z7142,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5434 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1859,(R Z6520 u24 24),Z1859,Z1859⟩,⟨Z3357,(R (R Z7451 u28 28) u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z339 7),(R Z4994 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z5594 u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6815,Z2207,Z2207⟩,⟨Z3589,(R (R Z7690 u24 24) u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z590 76),(R Z5125 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5817 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6961 u28 28),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3859⟩,⟨⟨(R u71 Z740 71),(R Z5285 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1678 1),Z6160,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7227 u24 24),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z790 76),(R (R Z5335 u51 51) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1741,Z6268,Z1741,Z1741⟩,⟨Z3106,Z7287,Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4702 u51 51),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5475 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u40 Z1925 40),Z6689,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3425,(R Z7515 u24 24),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),Z5040,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5643 u51 51) u53 53) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z6856,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3642,(R Z7735 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z631,(R Z5181 u84 84),Z631,Z631⟩,⟨(R u63 Z1557 63),Z5894,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2610 u122 122),Z7024,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4434 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1788 u39 39) u51 51),(R Z6360 u24 24),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,⟨(R u126 Z3203 126),(R Z7344 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z295,Z4930,Z295,Z295⟩,⟨(R Z1075 u117 117),(R Z5512 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2018 71),Z6750,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3472,(R (R Z7578 u24 24) u28 28),Z3472,Z3472⟩⟩,⟨⟨Z493,(R (R Z5073 u84 84) u90 90),Z493,Z493⟩,⟨Z1369,(R (R Z5694 u53 53) u117 117),Z1369,Z1369⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,⟨Z3716,Z7769,Z3716,Z3716⟩⟩,⟨⟨Z670,(R Z5213 u107 107),Z670,Z670⟩,⟨(R Z1605 u127 127),Z6008,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2700,(R Z7084 u24 24),Z2700,Z2700⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4500 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z876,Z5418,Z876,Z876⟩,⟨(R u40 Z1825 40),(R Z6456 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z3322,(R Z7413 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),Z4967,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1115,(R Z5559 u109 109),Z1115,Z1115⟩,⟨(R u106 Z2164 106),Z6789,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3530,Z7627,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z577 76),(R Z5096 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,(R (R Z5739 u53 53) u117 117),Z1392,Z1392⟩,⟨(R u40 Z2463 40),Z6925,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3762⟩,⟨⟨(R u7 Z710 7),Z5252,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,Z6080,Z1653,Z1653⟩,⟨(R u57 Z2947 57),Z7155,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4630 u51 51) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u23 23),(R Z5438 u51 51),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1866 u104 104),(R Z6536 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z362 71),(R Z5003 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5603 u51 51),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R (R Z6829 u24 24) u28 28),Z2242,Z2242⟩,⟨Z3596,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z594 76),(R Z5142 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1485,(R (R Z5823 u51 51) u109 109),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z6979,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3863⟩,⟨⟨(R u71 Z748 71),Z5292,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z6184,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3018,(R Z7241 u24 24),Z3018,Z3018⟩,(R (R Z4282 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4353 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z796 76),(R Z5346 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 Z1749 106),Z6296,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z3117,(R Z7297 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z264,(R (R Z4716 u53 53) u117 117),Z264,Z264⟩,⟨(R Z1044 u23 23),(R Z5482 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u40 Z1935 40),(R Z6720 u24 24),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z3441,(R (R Z7520 u24 24) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z440,(R (R Z5052 u53 53) u117 117),Z440,Z440⟩,⟨Z1296,Z5656,Z1296,Z1296⟩,⟨Z2313,Z6865,Z2313,Z2313⟩,⟨Z3649,(R Z7741 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z649 u109 109),(R Z5195 u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u63 Z1569 63),Z5956,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2643,Z7046,Z2643,Z2643⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4450 u51 51),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z5390 u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z6380,Z1794,Z1794⟩,⟨(R u63 (R u55 Z3229 55) 63),(R Z7356 u28 28),(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4944 u90 90) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5516 u51 51),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6755,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3503,(R Z7584 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,(R Z5718 u107 107),Z1374,Z1374⟩,⟨(R u63 Z2413 63),Z6893,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3729,Z7783,Z3729,Z3729⟩⟩,⟨⟨Z680,(R Z5217 u51 51),Z680,Z680⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z6032,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7120 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4539 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z880,(R Z5423 u109 109),Z880,Z880⟩,⟨(R u40 Z1836 40),Z6480,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z3326,(R Z7436 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z330 71),Z4973,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,(R (R Z5568 u53 53) u117 117),Z1121,Z1121⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6796 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3563,(R Z7643 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5106 u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5791 u51 51) u107 107) u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2477 u64 64),Z6932,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3780⟩,⟨⟨(R u7 Z719 7),(R Z5260 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,Z6112,Z1657,Z1657⟩,⟨(R u121 Z2956 121),Z7176,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4231⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4642 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z943 u23 23) u51 51),(R Z5445 u107 107),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨Z1876,(R Z6560 u28 28),Z1876,Z1876⟩,⟨Z3382,Z7471,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R Z5007 u51 51),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5621 u53 53) u107 107) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2259,(R Z6836 u24 24),Z2259,Z2259⟩,⟨Z3613,(R Z7702 u24 24),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5158 u84 84) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1497,(R (R (R Z5833 u53 53) u109 109) u117 117),Z1497,Z1497⟩,⟨(R u121 Z2548 121),(R Z6988 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3873⟩,⟨⟨Z758,(R (R Z5299 u53 53) u117 117),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6200,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7246 u24 24) u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4294 u51 51) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4307 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R Z5314 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,Z6236,Z1724,Z1724⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7255 u28 28) u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4666,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),(R Z5456 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1898,Z6592,Z1898,Z1898⟩,⟨Z3390,(R Z7484 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R Z5029 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5630 u109 109),Z1235,Z1235⟩,⟨(R u106 Z2280 106),(R Z6842 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3618,(R Z7714 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z615,(R (R (R Z5167 u51 51) u84 84) u109 109),Z615,Z615⟩,⟨(R u126 Z1536 126),(R (R Z5848 u53 53) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6995 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4386 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z5356 u90 90),Z808,Z808⟩,⟨(R u106 Z1755 106),Z6316,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z3123 u122 122),Z7316,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z287,(R (R Z4913 u84 84) u109 109),Z287,Z287⟩,⟨Z1051,(R (R Z5490 u53 53) u117 117),Z1051,Z1051⟩,⟨Z1969,Z6733,Z1969,Z1969⟩,⟨Z3451,(R (R Z7529 u28 28) u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z467 76),(R Z5062 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1341,(R (R (R Z5676 u53 53) u107 107) u117 117),Z1341,Z1341⟩,⟨(R Z2321 u61 61),(R Z6879 u52 52),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3666,(R Z7750 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z654,(R Z5201 u90 90),Z654,Z654⟩,⟨Z1590,Z5976,Z1590,Z1590⟩,⟨(R Z2661 u119 119),Z7061,(R Z2661 u119 119),(R Z2661 u119 119)⟩,(R Z4102 u51 51)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4478 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),(R Z6412 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z3306 126),Z7370,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4952,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5528 u53 53) u117 117),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6765,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3517,(R Z7591 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5086 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,(R (R (R Z5728 u53 53) u109 109) u117 117),Z1379,Z1379⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6899 u52 52),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3737,(R Z7815 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5231 u53 53) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1638,Z6052,Z1638,Z1638⟩,⟨(R u126 Z2818 126),(R Z7130 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4181 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4596 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5429,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,(R Z6504 u24 24),Z1853,Z1853⟩,⟨Z3352,(R Z7444 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),Z4984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,(R Z5590 u109 109),Z1127,Z1127⟩,⟨Z2196,(R Z6807 u24 24),Z2196,Z2196⟩,⟨Z3572,Z7657,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z587 76),(R Z5121 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1464,Z1464⟩,⟨(R (R Z2502 u104 104) u110 110),Z6942,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3835⟩,⟨⟨(R u71 Z733 71),(R Z5279 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z6136,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2961 121),Z7212,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4322,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z784 u12 12),(R Z5327 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1738 u42 42),(R Z6252 u24 24),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7274,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,(R (R Z5460 u53 53) u117 117),Z969,Z969⟩,⟨(R (R Z1922 u109 109) u117 117),Z6644,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3420,(R (R Z7512 u24 24) u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z422 65),Z5036,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5638 u51 51),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6849,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3633,(R (R Z7730 u24 24) u52 52),Z3633,Z3633⟩⟩,⟨⟨Z623,(R (R (R Z5174 u53 53) u84 84) u117 117),Z623,Z623⟩,⟨(R Z1547 u90 90),Z5878,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2602,Z7005,Z2602,Z2602⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4408 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z821 1),(R Z5366 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,Z6340,Z1761,Z1761⟩,⟨(R u126 Z3197 126),Z7334,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z292,(R Z4921 u90 90),Z292,Z292⟩,⟨(R Z1072 u117 117),(R (R Z5504 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u110 110),Z6744,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3469,Z7561,Z3469,Z3469⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5068 u51 51) u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1364 u28 28),(R (R (R Z5683 u53 53) u109 109) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2362 62),Z6886,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3691,(R Z7763 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z663,Z5208,Z663,Z663⟩,⟨(R Z1602 u127 127),(R Z5992 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2665 u119 119),Z7073,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4494 u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R Z5406 u90 90),Z864,Z864⟩,⟨Z1820,Z6440,Z1820,Z1820⟩,⟨Z3319,Z7404,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),Z4959,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,(R (R Z5538 u53 53) u117 117),Z1110,Z1110⟩,⟨(R u57 Z2102 57),(R Z6777 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3524,Z7609,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5093 u84 84) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,(R (R Z5734 u53 53) u117 117),Z1389,Z1389⟩,⟨(R u40 Z2456 40),Z6920,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3757,(R Z7838 u52 52),Z3757,Z3757⟩⟩,⟨⟨(R Z704 u110 110),Z5245,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1643,Z6068,Z1643,Z1643⟩,⟨(R u57 Z2941 57),Z7145,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5435 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1860,(R Z6521 u24 24),Z1860,Z1860⟩,⟨Z3359,Z7454,Z3359,Z3359⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4995,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1163 71),(R Z5600 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R Z6816 u52 52),Z2209,Z2209⟩,⟨Z3591,(R (R Z7691 u24 24) u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5134 u53 53) u84 84) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5818 u51 51) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z6972 u28 28),Z2507,Z2507⟩,Z3860⟩,⟨⟨(R u71 Z742 71),(R Z5286 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z6172,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7238 u24 24) u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4343,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1743 106),Z6272,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z3114,Z7293,Z3114,Z3114⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4713 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z5477 u53 53) u107 107) u117 117),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u40 Z1926 40),Z6692,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z3427,(R Z7516 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5043 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5648 u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2288 76),Z6859,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3644,(R Z7737 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z637,(R (R (R (R Z5183 u51 51) u53 53) u84 84) u117 117),Z637,Z637⟩,⟨(R u63 Z1560 63),Z5898,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2611 u122 122),Z7031,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4435 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R (R Z5383 u90 90) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1790 u39 39) u51 51),(R Z6364 u28 28),(R (R Z1790 u39 39) u51 51),(R (R Z1790 u39 39) u51 51)⟩,⟨(R u126 Z3208 126),(R Z7346 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z296,Z4931,Z296,Z296⟩,⟨Z1076,(R Z5513 u109 109),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z6752,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3498,(R Z7579 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z506,(R (R Z5075 u84 84) u90 90),Z506,Z506⟩,⟨Z1370,(R (R (R Z5698 u51 51) u53 53) u117 117),Z1370,Z1370⟩,⟨Z2402,(R Z6890 u24 24),Z2402,Z2402⟩,⟨Z3722,Z7772,Z3722,Z3722⟩⟩,⟨⟨(R Z673 u30 30),(R Z5214 u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨Z2706,Z7088,Z2706,Z2706⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z877,Z5419,Z877,Z877⟩,⟨Z1827,Z6460,Z1827,Z1827⟩,⟨Z3323,Z7416,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),Z4968,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,(R Z5560 u109 109),Z1116,Z1116⟩,⟨(R u106 Z2171 106),Z6790,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3531,(R Z7630 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5097 u51 51) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,(R (R (R Z5743 u51 51) u53 53) u117 117),Z1393,Z1393⟩,⟨(R u40 Z2465 40),Z6926,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3763⟩,⟨⟨(R u7 Z713 7),(R Z5253 u51 51),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,Z6092,Z1654,Z1654⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7156 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4633 u53 53) u109 109) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z940 u23 23) u51 51),(R (R Z5439 u53 53) u117 117),(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨(R Z1869 u104 104),(R Z6544 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z3376,Z7464,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R Z5004 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5604 u53 53) u117 117),Z1210,Z1210⟩,⟨Z2247,(R Z6830 u24 24),Z2247,Z2247⟩,⟨Z3609,(R Z7698 u24 24),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5143 u51 51) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1487,(R (R (R Z5824 u53 53) u109 109) u117 117),Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R (R Z6982 u24 24) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3864⟩,⟨⟨(R u71 Z749 71),(R Z5293 u51 51),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z6188,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7242 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4355 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1750,Z6300,Z1750,Z1750⟩,⟨(R Z3118 u122 122),Z7298,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z267,(R Z4904 u84 84),Z267,Z267⟩,⟨(R (R Z1046 u23 23) u53 53),(R (R Z5483 u51 51) u109 109),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u40 Z1937 40),(R Z6721 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3443,(R Z7522 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z446,(R (R Z5057 u84 84) u90 90),Z446,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5658 u51 51),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2316 u61 61),Z6866,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3651,(R Z7742 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z650 u109 109),(R Z5196 u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u63 Z1572 63),Z5960,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2647,Z7050,Z2647,Z2647⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4454 u53 53) u117 117),Z35,Z35⟩,⟨(R u65 Z845 65),(R (R Z5391 u90 90) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6392,Z1797,Z1797⟩,⟨(R u63 (R u55 Z3231 55) 63),(R Z7359 u28 28),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4945 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5517 u53 53) u117 117),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6757,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3505,(R (R Z7586 u24 24) u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5081 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,(R (R (R Z5721 u53 53) u107 107) u117 117),Z1375,Z1375⟩,⟨(R Z2423 u39 39),Z6894,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3730,Z7791,Z3730,Z3730⟩⟩,⟨⟨Z681,(R (R Z5218 u53 53) u117 117),Z681,Z681⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z6036,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7121 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z881,Z5424,Z881,Z881⟩,⟨Z1846,Z6484,Z1846,Z1846⟩,⟨Z3333,(R Z7437 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4975 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1123,(R (R Z5573 u53 53) u117 117),Z1123,Z1123⟩,⟨(R (R u106 Z2186 106) u122 122),Z6799,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3564,(R Z7646 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5107 u84 84) u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),(R (R (R (R Z5792 u53 53) u107 107) u109 109) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2487,(R Z6935 u24 24),Z2487,Z2487⟩,Z3783⟩,⟨⟨(R u7 Z720 7),Z5261,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,Z6116,Z1658,Z1658⟩,⟨(R u121 Z2957 121),(R Z7191 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4239 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4650,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z954,Z5447,Z954,Z954⟩,⟨(R Z1893 u39 39),(R (R Z6564 u28 28) u52 52),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3384,(R Z7472 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5008 u53 53) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5625 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6837 u24 24) u52 52),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3614,(R (R Z7703 u24 24) u52 52),Z3614,Z3614⟩⟩,⟨⟨Z599,(R (R Z5159 u84 84) u107 107),Z599,Z599⟩,⟨Z1498,(R Z5838 u51 51),Z1498,Z1498⟩,⟨Z2560,(R Z6989 u24 24),Z2560,Z2560⟩,Z3874⟩,⟨⟨Z762,Z5301,Z762,Z762⟩,⟨(R u65 Z1704 65),Z6204,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7248 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4315,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),(R (R Z5319 u90 90) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1734 u42 42),Z6240,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z3071,Z7258,Z3071,Z3071⟩⟩,⟨⟨Z194,(R Z4674 u51 51),Z194,Z194⟩,⟨(R Z966 u84 84),Z5457,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u109 109),(R Z6596 u52 52),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3412,(R Z7486 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z415 65),(R Z5030 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5632,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6844 u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3619,(R Z7715 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z618,(R (R (R (R Z5168 u53 53) u84 84) u109 109) u117 117),Z618,Z618⟩,⟨(R u126 Z1541 126),(R (R (R Z5853 u51 51) u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2592,(R Z6998 u28 28),Z2592,Z2592⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4387 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R (R Z5358 u51 51) u90 90),Z811,Z811⟩,⟨(R u106 Z1756 106),Z6324,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7320,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z288,(R Z4914 u84 84),Z288,Z288⟩,⟨Z1054,(R Z5494 u51 51),Z1054,Z1054⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6738 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5065 u84 84) u109 109),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1353,(R Z5680 u109 109),Z1353,Z1353⟩,⟨(R u62 Z2351 62),(R Z6881 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3668,(R Z7751 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z656,(R Z5202 u90 90),Z656,Z656⟩,⟨Z1591,Z5980,Z1591,Z1591⟩,⟨(R Z2662 u119 119),Z7064,(R Z2662 u119 119),(R Z2662 u119 119)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4482 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5401 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z6416,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7379,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4953,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z5534 u109 109),Z1106,Z1106⟩,⟨(R u57 Z2097 57),(R Z6768 u24 24),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3519,(R Z7593 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z525 76),(R Z5088 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1381,(R Z5730 u109 109),Z1381,Z1381⟩,⟨(R (R Z2452 u107 107) u127 127),Z6905,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3739,Z7827,Z3739,Z3739⟩⟩,⟨⟨(R Z701 u110 110),Z5240,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1639,Z6056,Z1639,Z1639⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7135 u28 28) u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4598 u107 107),Z88,Z88⟩,⟨(R (R Z912 u84 84) u90 90),Z5431,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1854,(R Z6508 u24 24),Z1854,Z1854⟩,⟨Z3353,(R Z7446 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4987 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,Z5592,Z1128,Z1128⟩,⟨Z2198,(R Z6808 u28 28),Z2198,Z2198⟩,⟨Z3574,(R (R Z7688 u24 24) u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5122 u51 51) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z5807 u51 51) u53 53) u107 107) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2503 u110 110),Z6943,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3854⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z6144,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2962 121),(R Z7216 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4334 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),(R Z5328 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1739,(R Z6256 u28 28),Z1739,Z1739⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7275,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,(R (R Z5473 u107 107) u109 109),Z973,Z973⟩,⟨(R (R Z1923 u109 109) u117 117),Z6664,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3422,(R Z7513 u24 24),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),(R Z5037 u51 51),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5639 u53 53) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2285,Z6852,Z2285,Z2285⟩,⟨Z3635,(R Z7733 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z625,(R (R Z5178 u51 51) u84 84),Z625,Z625⟩,⟨Z1553,Z5886,Z1553,Z1553⟩,⟨(R Z2607 u122 122),Z7006,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5367 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6352,Z1765,Z1765⟩,⟨(R u126 Z3199 126),Z7339,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z293,Z4926,Z293,Z293⟩,⟨(R Z1073 u117 117),Z5509,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6745,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3470,(R Z7564 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R (R Z5069 u53 53) u84 84) u117 117),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1365 u28 28),(R Z5688 u51 51),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),Z6887,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3692,(R (R Z7764 u28 28) u52 52),Z3692,Z3692⟩⟩,⟨⟨Z665,Z5209,Z665,Z665⟩,⟨(R Z1603 u127 127),Z5996,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2694,Z7075,Z2694,Z2694⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4498 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z866,(R (R (R (R Z5408 u51 51) u53 53) u90 90) u117 117),Z866,Z866⟩,⟨Z1822,(R Z6444 u52 52),Z1822,Z1822⟩,⟨Z3320,Z7405,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4962 u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1113,(R Z5552 u107 107),Z1113,Z1113⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6783 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3527,Z7614,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5094 u84 84) u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,Z5736,Z1390,Z1390⟩,⟨(R u40 Z2459 40),(R Z6922 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3758,(R Z7849 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z705,Z5247,Z705,Z705⟩,⟨Z1649,Z6072,Z1649,Z1649⟩,⟨(R u57 Z2945 57),Z7152,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4622 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5436,Z917,Z917⟩,⟨Z1864,(R Z6524 u24 24),Z1864,Z1864⟩,⟨Z3372,Z7457,Z3372,Z3372⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4997 u51 51),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1167 71),Z5601,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R Z6818 u24 24),Z2210,Z2210⟩,⟨Z3593,(R (R Z7693 u24 24) u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5140 u84 84) u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1476,(R (R (R Z5819 u53 53) u109 109) u117 117),Z1476,Z1476⟩,⟨(R u57 Z2515 57),Z6973,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5288 u53 53) u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z6176,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7239 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4346,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,(R Z5340 u90 90),Z794,Z794⟩,⟨Z1744,Z6280,Z1744,Z1744⟩,⟨Z3115,Z7295,Z3115,Z3115⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4714 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5479 u107 107),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u40 Z1928 40),Z6713,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3428,(R Z7518 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z431 65),Z5045,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5654 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2304,(R Z6861 u52 52),Z2304,Z2304⟩,⟨Z3645,(R Z7738 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z646,(R (R (R Z5188 u53 53) u84 84) u117 117),Z646,Z646⟩,⟨(R u63 Z1563 63),Z5918,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2612 u122 122),(R Z7032 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4442,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),(R (R Z5384 u90 90) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1791 u39 39) u51 51),Z6368,(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7349 u24 24),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z297,(R (R Z4933 u53 53) u117 117),Z297,Z297⟩,⟨Z1082,Z5514,Z1082,Z1082⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6753 u24 24),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3500,(R Z7580 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z509,(R (R Z5076 u84 84) u90 90),Z509,Z509⟩,⟨Z1372,(R (R Z5703 u53 53) u117 117),Z1372,Z1372⟩,⟨(R u63 Z2404 63),(R Z6891 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3725,Z7778,Z3725,Z3725⟩⟩,⟨⟨(R Z676 u30 30),Z5215,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6020,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2713 u120 120),(R Z7097 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4518 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z878,Z5420,Z878,Z878⟩,⟨(R u40 Z1829 40),Z6468,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z3324,Z7427,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z328 71),(R Z4971 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,(R (R (R Z5562 u53 53) u109 109) u117 117),Z1118,Z1118⟩,⟨(R u106 Z2177 106),(R Z6791 u52 52),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3533,(R Z7637 u24 24),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5098 u53 53) u84 84) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1426 76),(R (R Z5748 u53 53) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u40 Z2469 40),Z6928,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3776⟩,⟨⟨(R u7 Z714 7),(R (R Z5254 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,Z6104,Z1655,Z1655⟩,⟨(R u121 Z2954 121),Z7167,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4635 u53 53) u109 109) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u51 51),Z5441,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R Z1870 u104 104),(R Z6548 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z3378,Z7465,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),Z5005,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R (R Z5617 u107 107) u109 109),Z1222,Z1222⟩,⟨Z2248,(R Z6832 u24 24),Z2248,Z2248⟩,⟨Z3610,(R Z7699 u24 24),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5144 u53 53) u84 84) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1495,(R Z5826 u109 109),Z1495,Z1495⟩,⟨(R u121 Z2542 121),(R Z6984 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3866⟩,⟨⟨(R u71 Z751 71),(R (R Z5294 u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z6192 u24 24),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3021 57),(R Z7244 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4356 u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R Z5350 u90 90),Z800,Z800⟩,⟨(R u106 Z1752 106),Z6304,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z3119 u122 122),Z7300,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z268,(R (R Z4905 u84 84) u90 90),Z268,Z268⟩,⟨(R (R Z1047 u23 23) u53 53),(R (R (R Z5484 u53 53) u109 109) u117 117),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R u40 Z1939 40),Z6724,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z3445,(R Z7524 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z457,(R Z5058 u84 84),Z457,Z457⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5659 u53 53) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2318 u61 61),(R Z6867 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3661,(R Z7744 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z651 u109 109),(R Z5197 u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1574 u23 23),Z5964,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2648,Z7054,Z2648,Z2648⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4455 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5393 u53 53) u90 90) u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1813 u107 107),Z6404,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7360 u28 28) u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4946 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5519,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6760,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3509,(R Z7588 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5082 u84 84) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1376,(R Z5725 u109 109),Z1376,Z1376⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6895,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3732,Z7799,Z3732,Z3732⟩⟩,⟨⟨Z683,Z5222,Z683,Z683⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6040,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7124 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4170 u51 51) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4590 u107 107) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5425,Z882,Z882⟩,⟨Z1847,(R Z6488 u52 52),Z1847,Z1847⟩,⟨Z3339,(R Z7440 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z332 71),Z4979,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1124,(R (R (R Z5577 u51 51) u53 53) u117 117),Z1124,Z1124⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6800,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3566,(R Z7649 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5796 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2490,(R Z6936 u28 28),Z2490,Z2490⟩,Z3823⟩,⟨⟨(R u7 Z722 7),Z5262,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z6120,Z1659,Z1659⟩,⟨(R u121 Z2958 121),Z7195,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4245⟩⟩,⟨⟨⟨Z164,(R Z4654 u51 51),Z164,Z164⟩,⟨Z956,Z5448,Z956,Z956⟩,⟨(R (R Z1894 u39 39) u53 53),Z6572,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨Z3385,Z7475,Z3385,Z3385⟩⟩,⟨⟨Z387,Z5010,Z387,Z387⟩,⟨(R Z1232 u120 120),(R Z5626 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6839 u28 28),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3615,(R Z7705 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z605,(R (R (R (R Z5161 u53 53) u84 84) u107 107) u117 117),Z605,Z605⟩,⟨Z1499,(R (R Z5839 u53 53) u117 117),Z1499,Z1499⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6992 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3875⟩,⟨⟨Z773,(R (R (R Z5303 u51 51) u53 53) u117 117),Z773,Z773⟩,⟨Z1706,Z6208,Z1706,Z1706⟩,⟨(R u121 Z3046 121),(R Z7250 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4299 u53 53) u90 90) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34141 ok34141)
