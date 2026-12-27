import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 8191246172719034187814) (lf 57349)) (node (lf 819750800901554310) (lf 112162400469046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7822338331541218279556) (lf 1117015861346893920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 7305676342096147333132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 14228217940) (lf 936857586492899398) (lf 1400971)) (node (lf 3288719403) (lf 864785690750517292) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 1103490772168654896) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007251) (lf 7674755343157132083220) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 954865381221548043) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 1008911876090232884) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 111055640641544) (lf 1728707) (lf 1728707)) (node (lf 3383707) (lf 7453232287984164061210) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 10201579544) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 8265006138411358617658) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 936853181466918920) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 747687704002871332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597573) (lf 3187075) (lf 7453340383171314171946) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 136351925076026) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165251) (lf 16443572232) (lf 13893165251) (lf 13893165251)) (node (lf 136355080093924) (lf 720657306387398676) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 253969) (lf 819749693805658123) (lf 1044943977952362558) (lf 253969)) (node (lf 16040452267) (lf 7084387488397454164012) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 1103496271069052996) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 87966836064278) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856673923078) (lf 918844284206678088) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136352328261784) (lf 1008922871206674484) (lf 136352328261784) (lf 136352328261784)) (node (lf 14967005383) (lf 909815090625380360) (lf 14967005383) (lf 14967005383)) (node (lf 3293455) (lf 7453367395972985421850) (lf 3293455) (lf 3293455))) (node (node (lf 864779649745617040) (lf 7822284261949826400280) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197695649) (lf 8486511182484352008250) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 1071967769371164680) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473729) (lf 882806693040783396) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 774702707851493400) (lf 7453340386469849055280) (lf 1409392645)) (node (lf 26941055131685) (lf 126457259802696) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101460473106039078920) (lf 134701314785302) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130857051963562) (lf 720657310145576980) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433735) (lf 109960223064116) (lf 936857580050448454) (lf 1433735)) (node (lf 864788446912544912) (lf 8043681230626878980140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 747674506507681800) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185273) (lf 882802288551657494) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12349284500) (lf 1026937269984591883) (lf 12349284500) (lf 12349284500)) (node (lf 855787295844221082) (lf 7379535399074901999670) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769369) (lf 101166210138120) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326235) (lf 828753601639006240) (lf 3326235) (lf 3326235))) (node (node (lf 12013854883) (lf 1008889887871205400) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 9150566950839874437184) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7010429357724455305228) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 127554355396644) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 425995) (lf 1044946176036126768) (lf 319495)) (node (lf 130303739125925) (lf 123159932829786) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410282221763) (lf 134701180977188) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 747678907909849108) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 9060728884) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 1008906378532012084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 882786895388639240) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884026638398) (lf 936859778536783894) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1302559) (lf 1117019160485757030) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608588390430) (lf 9150485880549023481910) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122060489179290) (lf 891809487940616200) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162411) (lf 7305793446681575456800) (lf 3162411) (lf 3162411))) (node (node (lf 125905692565637) (lf 11543756844) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853827) (lf 9150593976835685220424) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 7453178237092054122508) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244383) (lf 909828290939273254) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548869) (lf 3457393) (lf 1044946175365038118) (lf 548869)) (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167501956) (lf 16441851912) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 7453277316283856453644) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 15301640199) (lf 936859785516154954) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 981879282806980652) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 134705745100848) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 127553281654804) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 1026922976333217803) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986675685277862) (lf 918844280247222324) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1744981) (lf 738675003700232200) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 7453250302382673575962) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293649) (lf 7822194189957278826520) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421873) (lf 8043681238323460374586) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338137) (lf 936856480001851400) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 7453250307880231714852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3383707) (lf 909820589123387434) (lf 1204363)) (node (lf 10994520702000933650442) (lf 116561118134336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1646665) (lf 1103478675124649996) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 101165002047508) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647199) (lf 981879282806915083) (lf 936853182003937342) (lf 647199)) (node (lf 8781505959783715651750) (lf 8412553061706957799468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 1103496271203270726) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 909817289648668694) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 116556688949300) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16510599378) (lf 765702099425329160) (lf 16510599378) (lf 16510599378)) (node (lf 3227925) (lf 909811793030365210) (lf 3227925) (lf 3227925))) (node (node (lf 8265006124671624741008) (lf 8265042148516679974936) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595480224) (lf 1026922978078392378) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140752589668512) (lf 122052099637256) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195205) (lf 101166076330020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 954846692946640920) (lf 7453367408067613327408) (lf 4630683653)) (node (lf 11068262641749675245580) (lf 119860458373196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107132035269) (lf 1103492969715548186) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 7010501419716539875348) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 116553870114827) (lf 999910174259609674) (lf 1695919)) (node (lf 105564995944592) (lf 8412670155297269645356) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412365) (lf 891789696731021320) (lf 53331750412365) (lf 53331750412365)) (node (lf 1121531563521933496) (lf 127555160375318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404224882845061103626) (lf 116557293273172) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559227) (lf 8412553067204515938358) (lf 12953559227) (lf 12953559227)) (node (lf 12691900403601361141784) (lf 936839987327189000) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3277089) (lf 1044926383752790048) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 11543150636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1026926276613275712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 7674512144379207122956) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342667) (lf 7453250308979743342630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899020805) (lf 12214255627) (lf 127555160703024) (lf 4899020805)) (node (lf 130304007577765) (lf 14630764634) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 134702523793446) (lf 14698504387) (lf 14698504387)) (node (lf 24696963152) (lf 7674638249566820237332) (lf 24696963152) (lf 24696963152))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 900822184887795764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 941365585509941392) (lf 81369766199304) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303889002688) (lf 15569977366) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375612447) (lf 10200973336) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 954863185017077814) (lf 106115691405471) (lf 106115691405471)) (node (lf 745549) (lf 127555160375304) (lf 745549) (lf 745549)) (node (lf 3309867) (lf 1044943975939096608) (lf 3309867) (lf 3309867))) (node (node (lf 125355399856260) (lf 13422362676) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377182403) (lf 9150539935839179931724) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 7453205258689818394636) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 127555698212902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 127554489614374) (lf 286739)) (node (lf 3288637449) (lf 105565599039546) (lf 3288637449) (lf 3288637449)) (node (lf 12027628456416746422278) (lf 134701985955848) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076843046387410583718) (lf 7453340366678639755276) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112709673787525) (lf 15436144742) (lf 127557308973136) (lf 112709673787525)) (node (lf 7449468967) (lf 1116987273641361452) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697860) (lf 134703463465030) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1108019663920054450) (lf 909811792090447894) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83572884127876) (lf 900825487650652224) (lf 83572884127876) (lf 83572884127876)) (node (lf 136902151184567) (lf 1035937872303685684) (lf 136902151184567) (lf 136902151184567)) (node (lf 48933972254741) (lf 909811792090447880) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 792718202718519322) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919787536) (lf 954846689523826712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744825) (lf 8043699252721969889338) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018337) (lf 909835981346619400) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211583) (lf 7231916400593078714404) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 3539327) (lf 855785096081817648) (lf 1597587)) (node (lf 11611234467) (lf 126456722931776) (lf 11611234467) (lf 11611234467)) (node (lf 48933703852103) (lf 1103478675661520916) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906463915) (lf 81369766215700) (lf 15906463915) (lf 15906463915))) (node (node (lf 1187975) (lf 1116987273641295879) (lf 891820484265033796) (lf 1187975)) (node (lf 4362477615) (lf 7822284272944942678060) (lf 4362477615) (lf 4362477615)) (node (lf 14027448523) (lf 134705745363024) (lf 14027448523) (lf 14027448523)) (node (lf 2023607) (lf 101166210138134) (lf 2023607) (lf 2023607))) (node (node (lf 48929945346057) (lf 109959619084299) (lf 48929945346057) (lf 48929945346057)) (node (lf 105016045559963) (lf 1035951066443415604) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 882795691481792520) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 999883785980543002) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 7822338305145354944536) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 666609712141336588) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7674728330355460833316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 1026904286984699928) (lf 7674737344151785357360) (lf 13221601413)) (node (lf 1351104630041640972) (lf 136353133035596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 127557309112518) (lf 134705744969760) (lf 127557309112518) (lf 127557309112518)) (node (lf 8523735143) (lf 738671708655091732) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 123154631229492) (lf 1044957173300052048) (lf 2214731789)) (node (lf 3557187619) (lf 8486529189186280128556) (lf 3557187619) (lf 3557187619)) (node (lf 6510223433) (lf 81365337014280) (lf 6510223433) (lf 6510223433)) (node (lf 2007277) (lf 909831583300042774) (lf 2007277) (lf 2007277))) (node (node (lf 120407194820755) (lf 1026943869403299936) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 6376087579) (lf 101166478606344) (lf 6376087579) (lf 6376087579)) (node (lf 3211559) (lf 792721501253402656) (lf 3211559) (lf 3211559))) (node (node (lf 3557138469) (lf 109962706092076) (lf 3557138469) (lf 3557138469)) (node (lf 55530505183301) (lf 8265060189303468556360) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 8781316788803793485836) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 7305703377987562766374) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 12885426187) (lf 909831590682116158) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 15033417824) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448843) (lf 1103496269055787046) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 101165002588180) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1026920777309929483) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1026922976333217844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 87963077885960) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 6272631660065350516762) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 8486529194683838267446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1826911) (lf 108863999754248) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 127554086961184) (lf 3457325) (lf 3457325))) (node (node (lf 6912598055) (lf 15033172020) (lf 6912598055) (lf 6912598055)) (node (lf 125908377215173) (lf 1008918475173527628) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777123) (lf 7305649320498383061004) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457381) (lf 1044939578295173158) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 792726998811541546) (lf 1106053)) (node (lf 162730942431240) (lf 119859250413626) (lf 162730942431240) (lf 162730942431240)) (node (lf 12027736546106338197510) (lf 134703730999304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659657) (lf 8781559983183671934988) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918813498284261508) (lf 16644137080) (lf 7453367415764194721854) (lf 918813498284261508)) (node (lf 12819243183) (lf 7527091331768779194412) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027648652) (lf 1103492972131467326) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 792721498568917014) (lf 2023543) (lf 2023543))) (node (node (lf 116558434312324) (lf 1035933476472012864) (lf 116558434312324) (lf 116558434312324)) (node (lf 136352328261814) (lf 1008918473160097844) (lf 136352328261814) (lf 136352328261814)) (node (lf 134154714497220) (lf 738678302235164680) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162383) (lf 127555698114586) (lf 3162383) (lf 3162383))) (node (node (lf 106113677861009) (lf 7822239225953552613400) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557171361) (lf 954865384040333370) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510223393) (lf 936859778536783880) (lf 6510223393) (lf 6510223393)) (node (lf 3350935) (lf 792723700276658212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 109960223064075) (lf 101166881636400) (lf 872488965)) (node (lf 12550791339) (lf 116561655005256) (lf 12550791339) (lf 12550791339)) (node (lf 44535120437257) (lf 1103503964429336596) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857723248842) (lf 693635712381304852) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302667) (lf 94566456066059) (lf 1044949475913236548) (lf 1302667)) (node (lf 532529) (lf 9150449846254446313516) (lf 532529) (lf 532529)) (node (lf 13893198023) (lf 134706148212846) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 909820588183601174) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233353) (lf 1035940073541779532) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911276699) (lf 1117018059967332404) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 90165859352584) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 7305649331493499338784) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 8412670144302153367576) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 918839885556187200) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 909817290588504100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 882795696851353733) (lf 11543830572) (lf 8781541988576371720240) (lf 882795696851353733)) (node (lf 97318390292621) (lf 125358553464916) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175202411205714526218) (lf 134702523777060) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523735087) (lf 7231871355800711905300) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473609) (lf 125353654517812) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1116987274044571692) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 747678904554258440) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 909834881834975254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590588432522) (lf 1035953267681312868) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956079) (lf 9150449851752004452406) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245001371) (lf 127554757672968) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408169) (lf 101165807894560) (lf 3408169) (lf 3408169))) (node (node (lf 6778429477) (lf 123156845821996) (lf 6778429477) (lf 6778429477)) (node (lf 97926090784102505085681668) (lf 954873080621727816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 909804095509020684) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277145) (lf 8781442903887011250214) (lf 3277145) (lf 3277145)))) (node (node (node (lf 352267) (lf 13690830859) (lf 909834889216999492) (lf 352267)) (node (lf 8707709976289488486540) (lf 136354877866086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1103492970789290026) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7674728321559367811092) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 100064618856502) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 900825483422728244) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 96760244649992) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 738675007189975066) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 123155503644696) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 7379562422871689527354) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321435) (lf 15570763784) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565))) (node (node (lf 100617059360931) (lf 1032244) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747289221) (lf 8486529211176512684116) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 828753600296828940) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424615) (lf 882796792335859750) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 1044943976341749798) (lf 90117)) (node (lf 1035923583015338118) (lf 116560447045686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1035953267077333092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 7453250294686092181516) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 14630469643) (lf 108863999901766) (lf 1663115)) (node (lf 3288719399) (lf 900814488306352172) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 1103492971191943216) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 936830092259754004) (lf 2007219) (lf 2007219))) (node (node (lf 945853788618653843) (lf 981886979388424203) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 855785096552530086) (lf 1026926274868150324) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728659) (lf 114354578178056) (lf 1728659) (lf 1728659)) (node (lf 3178761) (lf 747682206444732442) (lf 3178761) (lf 3178761))) (node (node (lf 999903581619609754) (lf 774702702281457688) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 175926223028256) (lf 8412580091001303466042) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070879) (lf 104459510726664) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 1044926384021225508) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3219847) (lf 855777393594843178) (lf 1204359)) (node (lf 10994466657705893576714) (lf 12483280954) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503777987) (lf 134706147213320) (lf 15503777987) (lf 15503777987)) (node (lf 128108541542600) (lf 738671705165316116) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385041) (lf 837764092583575563) (lf 7674755366246876266558) (lf 385041)) (node (lf 12819226791) (lf 7379535393577343860780) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 134703328460868) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 765702099425329174) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 954873081225707592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 1026937269984591924) (lf 1531963) (lf 1531963)) (node (lf 16577716423) (lf 87966836064264) (lf 16577716423) (lf 16577716423)) (node (lf 3326223) (lf 1044942876024799258) (lf 3326223) (lf 3326223))) (node (node (lf 1008894837821472912) (lf 8486367048604578218008) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 141300197630113) (lf 9150593969139103825978) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 114355115524104) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522881) (lf 891813892295540772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 819738704125280280) (lf 855780692129726512) (lf 2483134469)) (node (lf 26941055131661) (lf 136352864600136) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614661) (lf 134701985955862) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941733) (lf 6125057704176870785044) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 109960491499572) (lf 1044949476047454278) (lf 1695879)) (node (lf 105564995961004) (lf 9150485875051465343020) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845519) (lf 765688905285599240) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284712) (lf 891809487940616214) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12349341849) (lf 1026937272601968724) (lf 12349341849) (lf 12349341849)) (node (lf 855787295844155546) (lf 7527109351664846848054) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426767385) (lf 882796790993436680) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 7305658338692754096160) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 9150620972045170425880) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 981890280339488832) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779)) (node (lf 3195211) (lf 1071946878650351652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 1138740) (lf 8781560002974881234992) (lf 581639)) (node (lf 103915460059277) (lf 125358956118106) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 134705745002532) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 6494019607249497178132) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 8456142859) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 1026920777309929524) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 891794094777597960) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018081) (lf 111056580591638) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846491) (lf 126452897923174) (lf 2214846491) (lf 2214846491)) (node (lf 96114251522628260181950494) (lf 900819989488533558) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410617757850) (lf 909823886718533640) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 882793493800976416) (lf 3195179) (lf 3195179))) (node (node (lf 94569074278532) (lf 12214255668) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907571876035) (lf 1008916276150272072) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041038983332) (lf 693631314334793740) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277151) (lf 936849888703545382) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 8781559997477323096102) (lf 155659)) (node (lf 3288653861) (lf 126456051843126) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 134700912082952) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 792710506137124876) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 15301927012) (lf 127556906319946) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1008900880973856812) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 1103512762401538096) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 1071938082557329428) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 1116994971498381370) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989974287311014) (lf 954873077803057204) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 46734814781461) (lf 765696601867108360) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 765696604954247194) (lf 3326217) (lf 3326217))) (node (node (lf 10625612834976808763408) (lf 8412490000317058220056) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691421857) (lf 8265042167208377647162) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510338129) (lf 107758045659144) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 765702102512386084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1044946175633473578) (lf 1335435)) (node (lf 102816082665643) (lf 119859653066816) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 1103512759985618956) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960203) (lf 855765297221779476) (lf 16040960203) (lf 16040960203))) (node (node (lf 647215) (lf 1008900883591462956) (lf 999903577189843006) (lf 647215)) (node (lf 1450033) (lf 8486340038001930223660) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 134703462678598) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 90165859352598) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 1035937874518523976) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371814563866) (lf 1008926169741606964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16510501062) (lf 792723697592205320) (lf 16510501062) (lf 16510501062)) (node (lf 3162391) (lf 1044946174559731738) (lf 3162391) (lf 3162391))) (node (node (lf 1008911880453030032) (lf 8412616101106624823320) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933327044768) (lf 1116994970625966138) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564843680) (lf 15569977352) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227973) (lf 127555698196516) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 954846693215076376) (lf 7674728336952530599984) (lf 4630814725)) (node (lf 1351106279510458404) (lf 123158993305676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114362699792580) (lf 1103472079396962336) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906676909) (lf 7305649324896429572116) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 116557561364532) (lf 1071967769371279434) (lf 7600842271574581133446)) (node (lf 1466419) (lf 9150539918246993887276) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 909804095508938760) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 1071953475719790614) (lf 2105589) (lf 2105589))) (node (node (lf 10404368998033136959498) (lf 116556688949259) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685107373) (lf 9150422830154240180278) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449987383320) (lf 91265370996744) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326241) (lf 765699903489130528) (lf 3326241) (lf 3326241))) (node (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1116998269160849472) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 666609716570521612) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178833) (lf 765703202024013862) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1677860873) (lf 12214951990) (lf 1071953475720118320) (lf 1677860873)) (node (lf 103915728511117) (lf 125359358771296) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043708269824413548682) (lf 1103489671985922086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963120) (lf 792714904183635988) (lf 24696963120) (lf 24696963120))) (node (node (lf 14027071633) (lf 954863185621057590) (lf 14027071633) (lf 14027071633)) (node (lf 169328347742228) (lf 918836583665713204) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 999880487445102600) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 7453205266386399789082) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 8412724203990356328502) (lf 106115691372719) (lf 106115691372719)) (node (lf 794709) (lf 1071953475719790600) (lf 794709) (lf 794709)) (node (lf 3375405) (lf 7674755349754201849888) (lf 3375405) (lf 3375405))) (node (node (lf 1026915284114751620) (lf 13690830900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 954875279644983372) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 720652912099065868) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375461) (lf 1071957877524906022) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 1071947978161979430) (lf 548883)) (node (lf 162730942447652) (lf 109963645616186) (lf 162730942447652) (lf 162730942447652)) (node (lf 98531217785703672605851654) (lf 134702925594632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 855760900920426508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 15435874315) (lf 122058139484248) (lf 112711552868493)) (node (lf 7449600047) (lf 94566456131628) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 134704134553680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 84668301131798) (lf 2040053) (lf 2040053))) (node (node (lf 116558434312338) (lf 954868683179196480) (lf 116558434312338) (lf 116558434312338)) (node (lf 136901614297241) (lf 1117002666804314164) (lf 136901614297241) (lf 136901614297241)) (node (lf 5704818709) (lf 84668301131784) (lf 5704818709) (lf 5704818709)) (node (lf 3260685) (lf 1044931880908357658) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516176400) (lf 1008889885857579032) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115691323553) (lf 8265060181606887161914) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 936857579513495560) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 7305703376888051138596) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 83571943604235) (lf 882806693846089776) (lf 1597603)) (node (lf 12550774955) (lf 136352327729216) (lf 12550774955) (lf 12550774955)) (node (lf 44535120453641) (lf 1103486372243030036) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878251) (lf 6125012668180596998164) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302673) (lf 1116987274648551468) (lf 1044943978355015748) (lf 1302673)) (node (lf 4362477613) (lf 8265006130714777223212) (lf 4362477613) (lf 4362477613)) (node (lf 14027448519) (lf 1103512764549021776) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 909818389160312854) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 954875276826345483) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648923) (lf 1117015860944044084) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769429) (lf 891802890870751240) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 127553684307994) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 8265060162915189489688) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 9150485886046581620800) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 5682263784414951669772) (lf 6778806307) (lf 6778806307)) (node (lf 3227975) (lf 7674737337554715590692) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 1035911486239457304) (lf 891809489148756016) (lf 11074183301)) (node (lf 1351106279510409228) (lf 13691240524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 127557309112516) (lf 1103473179177041956) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449927759) (lf 6494001592850987663380) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 125351036878855) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 9150611975841031946284) (lf 3557187603) (lf 3557187603)) (node (lf 5436416017) (lf 693635708220506120) (lf 5436416017) (lf 5436416017)) (node (lf 2007229) (lf 104459510726678) (lf 2007229) (lf 2007229))) (node (node (lf 120409073901723) (lf 1035951068658057312) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 891806189405683720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 1044931881311010848) (lf 3227943) (lf 3227943))) (node (node (lf 3020201989) (lf 112161729380396) (lf 3020201989) (lf 3020201989)) (node (lf 55531042054213) (lf 9150503904843137646664) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 738667307118805004) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 7453277330577507614758) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 12886040640) (lf 104465953390654) (lf 1138699)) (node (lf 6936768500368374268044) (lf 126459138850916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 134701315194918) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 127555698065428) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1026920779927552054) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1035930175722176564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933443) (lf 90162369576968) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 6493992588950267789338) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 112160387203096) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327662) (lf 1026920779055136822) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451407) (lf 111063023042568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 1071984265401319456) (lf 3522861) (lf 3522861))) (node (node (lf 6912663591) (lf 15301640244) (lf 6912663591) (lf 6912663591)) (node (lf 117111478853765) (lf 9150566961834990714964) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 7453223273088327909388) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539301) (lf 7305793449980110340134) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1044931881982099498) (lf 1138821)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 13490512067) (lf 134704133701640) (lf 13490512067) (lf 13490512067)) (node (lf 136904835915977) (lf 999876089399148556) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046280383705464964) (lf 1032203) (lf 882809986475393086) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 8412535047308448284716) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 1103496270666399806) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 101165807435798) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 1116998269764829248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116998273120780440) (lf 1035940071326974004) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 134154714497172) (lf 747685501624123400) (lf 134154714497172) (lf 134154714497172)) (node (lf 3211535) (lf 7453340374375221149722) (lf 3211535) (lf 3211535))) (node (node (lf 123705863905425) (lf 8412535036313332006936) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557105825) (lf 8265123232001670463546) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332287299617) (lf 111056580591624) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 8191147092427720228900) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 10201653272) (lf 127555698294832) (lf 1409359877)) (node (lf 12550758563) (lf 119860189937736) (lf 12550758563) (lf 12550758563)) (node (lf 48933166948361) (lf 134705744871444) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723248810) (lf 6051252713483388846100) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433739) (lf 102263641554996) (lf 999906875724726340) (lf 1433739)) (node (lf 401425) (lf 864785694911365164) (lf 401425) (lf 401425)) (node (lf 14966972619) (lf 666609712007053320) (lf 14966972619) (lf 14966972619)) (node (lf 25233924184) (lf 93464394285078) (lf 25233924184) (lf 25233924184))) (node (node (lf 101715631349909) (lf 1117004866834595916) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 125352782102580) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 127554354970632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 738678305724858400) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 8486457120597125791768) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 8412670166292385923136) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 936838888352776228) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 11543085067) (lf 7674755358550294872112) (lf 1105927)) (node (lf 130304007577771) (lf 126458065109076) (lf 130304007577771) (lf 130304007577771)) (node (lf 12175256455500754599946) (lf 1103489671851704356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438291535) (lf 7305658332095684329492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957257) (lf 126452897726516) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 837769590141796404) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 792714901499052040) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640414) (lf 107758045659158) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 981886983952621706) (lf 1117018060974129252) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823350956063) (lf 7527172402059630149686) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 101166881308680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 7305766425083811184672) (lf 3424553) (lf 3424553))) (node (node (lf 6778298373) (lf 125355869110316) (lf 6778298373) (lf 6778298373)) (node (lf 97926681079912863791333380) (lf 8265123239698251857992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 76971719704588) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342681) (lf 855785095410728998) (lf 3342681) (lf 3342681)))) (node (node (node (lf 614411) (lf 13691347020) (lf 936856486981271620) (lf 614411)) (node (lf 8707709974640019669132) (lf 15436071014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448781) (lf 134702523875376) (lf 5436448781) (lf 5436448781)) (node (lf 1666396739890462770) (lf 7674737328758622568468) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 100064014286859) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 918839882200645684) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 12348211208) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 6272640667264605274138) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 7527136375461634375738) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 882809985133166600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 7305658340891777351716) (lf 3473717) (lf 3473717))) (node (node (lf 127005338427555) (lf 102266795671606) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311429) (lf 9150611997831264501844) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 7453232280287582666764) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457383) (lf 7453376409769309945894) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 7674755353052736733222) (lf 155653)) (node (lf 1035927981061849222) (lf 119858981978166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 134699569741832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 765688908372852748) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 14630871130) (lf 999907981276201030) (lf 1155085)) (node (lf 4228259887) (lf 918828887084269612) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 1103496269726875696) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 1044949472692011028) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1008908580172857402) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1035933474257109044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 5905760264) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 6494019610548032061466) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 7084324427007554584600) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 9150449853951027707962) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 127556100014088) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 7010528450110397169700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3416479) (lf 7453367404769078444074) (lf 1335431)) (node (lf 10994520702001000833034) (lf 109964048269376) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15503843527) (lf 1103463281961631756) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425608) (lf 747678904554274836) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647185) (lf 900814492534374444) (lf 909831584239665214) (lf 647185)) (node (lf 16040452263) (lf 7527109346167288709164) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 134705745264708) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 792723697592205334) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 981894678989979720) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1035944469373550644) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830104774) (lf 127554086502408) (lf 135254830104774) (lf 135254830104774)) (node (lf 3178773) (lf 7453376403172240179226) (lf 3178773) (lf 3178773))) (node (node (lf 1008911880453079192) (lf 7527172385566955733016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 1008908579568877626) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140752589668560) (lf 127557308121096) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 909828290805055524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 900803497418096664) (lf 1044939578966261808) (lf 4630618117)) (node (lf 24741897609229) (lf 13422805064) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 134704133701654) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941709) (lf 6272631656766815633428) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 112155286732811) (lf 127556637098054) (lf 1433759)) (node (lf 97318457409680) (lf 900814491930394668) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 792710503452475400) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360888) (lf 909823886718533654) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165808427156) (lf 1035944471588290644) (lf 101165808427156) (lf 101165808427156)) (node (lf 846779546229620890) (lf 7822257256844736544822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691792317210304249880) (lf 891803990382395400) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211553) (lf 7453232291282698944544) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 1035911485635477528) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 9150593972437638709312) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 7305577262904345001996) (lf 1859747) (lf 1859747)) (node (lf 3244363) (lf 1071984265669754916) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 12214255623) (lf 936845485422542896) (lf 1368199)) (node (lf 103915728511141) (lf 126458467762266) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 1103512761596231716) (lf 14698520779) (lf 14698520779)) (node (lf 131407076245678) (lf 7453250299084138692628) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 837769590141796363) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 1035927976698888244) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322191048) (lf 909808493555515400) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018049) (lf 114355115524118) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846487) (lf 136348502573176) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 918834387998048310) (lf 106115691405495) (lf 106115691405495)) (node (lf 794715) (lf 936845484885409800) (lf 794715) (lf 794715)) (node (lf 3244331) (lf 7674737335355692335136) (lf 3244331) (lf 3244331))) (node (node (lf 125355869642914) (lf 12482723892) (lf 125355869642914) (lf 125355869642914)) (node (lf 117111747289283) (lf 9150620998433449492552) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 1044919785340747788) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 101166210547750) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3539313) (lf 936839987864404006) (lf 286731)) (node (lf 2617548809) (lf 136351656640566) (lf 2617548809) (lf 2617548809)) (node (lf 43435608825923) (lf 134701180551176) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870068535266394278) (lf 1044931879968833548) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797121270329483274) (lf 15301640203) (lf 1071967774337515594) (lf 9887797121270329483274)) (node (lf 7449468971) (lf 1026915279751774252) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 134702926594110) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 855768595756695574) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 102263037575179) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 981894675969933364) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385285) (lf 792718200033984520) (lf 5973385285) (lf 5973385285)) (node (lf 3178765) (lf 7305703371390492999706) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884619280) (lf 8486276976612030644248) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691389105) (lf 9150485882748046737466) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338081) (lf 127556502716424) (lf 6510338081) (lf 6510338081)) (node (lf 3522875) (lf 828759099465662500) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3441023) (lf 999892582073565226) (lf 1597579)) (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1103472078591655956) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960171) (lf 891794094777614356) (lf 16040960171) (lf 16040960171))) (node (node (lf 81605370723245044590002182) (lf 1026915279751708679) (lf 127556100227134) (lf 81605370723245044590002182)) (node (lf 3288719405) (lf 837764097147093036) (lf 3288719405) (lf 3288719405)) (node (lf 7449731143) (lf 134705745281094) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 127554354970646) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768329) (lf 1117002667811340360) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414162721943142426) (lf 1026940568519524404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16510599366) (lf 101166075904008) (lf 16510599366) (lf 16510599366)) (node (lf 3211543) (lf 8781559990880253329434) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 9150485864056349065240) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 7527172407557188288576) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140752589553824) (lf 130849266401288) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342661) (lf 7453340379872779288612) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 981868290710913048) (lf 882802289893998640) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 125358016593996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1044949476249747652) (lf 1103478676466827296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906480301) (lf 7453223277486374420500) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 119852807651339) (lf 999913472794493008) (lf 1187857)) (node (lf 3691421747) (lf 8412697176895033917484) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 76971719622664) (lf 5436448841) (lf 5436448841)) (node (lf 2105581) (lf 111063023042582) (lf 2105581) (lf 2105581))) (node (node (lf 10404369013426501148682) (lf 1117012563684425818) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 103972048137830297449857048) (lf 127554489204744) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3359011) (lf 7305703374689027883040) (lf 3359011) (lf 3359011))) (node (node (lf 3557072931) (lf 102266124582956) (lf 3557072931) (lf 3557072931)) (node (lf 46734143692867) (lf 7822338331533634011208) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603336999258325028) (lf 8191020978444014092300) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211601) (lf 1044928583178731558) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899086345) (lf 12482723851) (lf 1071984266475061296) (lf 4899086345)) (node (lf 130304007577741) (lf 126458870415456) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 1103490771497566246) (lf 1679437) (lf 1679437)) (node (lf 202317522141232) (lf 1044931880505704468) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 954865381221548084) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 127553281097736) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3187075) (lf 720660608680460314) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 102264782405656) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 9150593966940080570422) (lf 105015911309487) (lf 105015911309487)) (node (lf 794701) (lf 104465953177608) (lf 794701) (lf 794701)) (node (lf 3391789) (lf 909815091565248544) (lf 3391789) (lf 3391789))) (node (node (lf 125355869642884) (lf 14227767348) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840344261) (lf 9150566957436944203852) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 6272631652368769122316) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391845) (lf 7453340380972290916390) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 7305703380186586021930) (lf 548899)) (node (lf 162730271342600) (lf 112162668904506) (lf 162730271342600) (lf 162730271342600)) (node (lf 12027736542807803314182) (lf 134703328296968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 7674755338759085572108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 16644104312) (lf 15570763864) (lf 112711552835717)) (node (lf 11879702699) (lf 6863008545114027376684) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697804) (lf 16443179096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007269) (lf 999883785980035094) (lf 2007269) (lf 2007269))) (node (node (lf 954846693886673028) (lf 1008911878707740736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184537) (lf 109959619084340) (lf 136902151184537) (lf 136902151184537)) (node (lf 12544182333624451366932) (lf 127553683800072) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293453) (lf 909828290133966874) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954585) (lf 1026904284635496472) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 918836587021303866) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510288977) (lf 108857557303304) (lf 6510288977) (lf 6510288977)) (node (lf 3277119) (lf 7453277329477995986980) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 94567060045835) (lf 891813893100847152) (lf 7158066364012550996100)) (node (lf 102816082649251) (lf 12885934144) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964745) (lf 1103492969312894996) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040681643) (lf 6493947549655459119124) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433745) (lf 1116987273641295883) (lf 1044946177378304068) (lf 1433745)) (node (lf 401453) (lf 8412580083304722071596) (lf 401453) (lf 401453)) (node (lf 14966989007) (lf 16443572312) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 91265370996758) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233365) (lf 954875280517398604) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916399583387) (lf 123153758814260) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332377) (lf 909817289648668680) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 6125057710773940551712) (lf 3326231) (lf 3326231))) (node (node (lf 87650737709102135901454371) (lf 8412634115505134338072) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5033746499) (lf 900825487046672448) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 891802892078989348) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 1116976279532273688) (lf 8191246178216592326704) (lf 13221666949)) (node (lf 97318390292645) (lf 119860995244116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1103475378200330276) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 828753600833699860) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 125353386082356) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1026915281496997932) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 720657306387382280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941693) (lf 999903577189629974) (lf 1941693) (lf 1941693))) (node (node (lf 120409073868947) (lf 1117015861950873696) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 8265006136212335362102) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066955) (lf 909820588183601160) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 891813892027105312) (lf 3260711) (lf 3260711))) (node (node (lf 6778363941) (lf 116559775957036) (lf 6778363941) (lf 6778363941)) (node (lf 55531042086981) (lf 8486457146985404858440) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 765688905285681164) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178841) (lf 792724799788285990) (lf 3178841) (lf 3178841)))) (node (node (node (lf 106507) (lf 13422878792) (lf 127556101013566) (lf 106507)) (node (lf 8707709976289488486564) (lf 136354743648356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 134705745018918) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 855765298966937620) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1035927978913873974) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 1116994970222805044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704933395) (lf 91262015422472) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 7305649328194964455450) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327646) (lf 1035927978309894198) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12913153249393756454942) (lf 114361557975048) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 6272640672762163413028) (lf 3375413) (lf 3375413))) (node (node (lf 56628540203047) (lf 15435874356) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 981901275455766612) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 738667310608580620) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359079) (lf 7453367402570055188518) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 909828291207708714) (lf 1204357)) (node (lf 32438747504683) (lf 125356808634426) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 16442392584) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 127552744783884) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828891648401546) (lf 94561490010123) (lf 7674737351848366751806) (lf 918828891648401546)) (node (lf 11745452199) (lf 8486322023603420708908) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 134705745215550) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 891800691847462934) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256524826167014998022) (lf 105562176995392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136351858475160) (lf 1117004865827602484) (lf 136351858475160) (lf 136351858475160)) (node (lf 1098995421161226388) (lf 792721498568917000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 855768597501820954) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454617) (lf 8264979098121896673304) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 8412697184591615311930) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 999910174259494920) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 1044931881579446308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 10200743947) (lf 1071957878195994672) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 123158724870216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852041) (lf 1103512760522489876) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857723052202) (lf 828750302298767380) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695883) (lf 102258474123275) (lf 127556502880324) (lf 1695883)) (node (lf 106114751783085) (lf 7527172396562072010796) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 720652908340805640) (lf 16040714443) (lf 16040714443)) (node (lf 141303956300009) (lf 127554757672982) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101165808427156) (lf 981901276328181844) (lf 101165808427156) (lf 101165808427156)) (node (lf 102816351084699) (lf 1117019159478976564) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 765703198936973320) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 1044925284241145888) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 9150539907251877609496) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 9150539929242110165056) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 6493920523659648335884) (lf 1892579) (lf 1892579)) (node (lf 3457353) (lf 1044949473765752868) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 11543863340) (lf 909823887658270768) (lf 73735)) (node (lf 103915460059301) (lf 136353669906516) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 1103490771363348516) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291503) (lf 7453232284685629177876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288604689) (lf 126453166161972) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 864791188308672564) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 101165002031112) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563640382) (lf 909835981346619414) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 981886983751221386) (lf 125353386295396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 7822320307239519846454) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060489244874) (lf 855780690384781320) (lf 122060489244874) (lf 122060489244874)) (node (lf 3457321) (lf 7453340377673756033056) (lf 3457321) (lf 3457321))) (node (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 9150566955237920948296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 6272586616372495335436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162463) (lf 882806693175001126) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155211) (lf 14228185172) (lf 107764488273988) (lf 1155211)) (node (lf 8707709976289488437388) (lf 16644030584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167947789) (lf 1103486374122078256) (lf 5167947789) (lf 5167947789)) (node (lf 2023669) (lf 891794095985967124) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 900822189115768890) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 954868679756480564) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 104457765568520) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 828753601236353050) (lf 3482023) (lf 3482023))) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 891817184522125320) (lf 15101321423) (lf 15101321423)) (node (lf 3522869) (lf 7453232293481722200100) (lf 3522869) (lf 3522869))) (node (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 1026937271729553492) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 747674509863337996) (lf 135805324288199) (lf 135805324288199)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 909818390100131878) (lf 286725)) (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172895966150788) (lf 134700106678280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 7305703363693911605260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 15033171979) (lf 127556637884486) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 954857684640104492) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 134701986283568) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 999880487445659668) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 1008908580441292858) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287311026) (lf 1116998268757737524) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14698569875) (lf 15569436680) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 828755800259641370) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293657) (lf 7379472332187444281368) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421881) (lf 7822320309438543102010) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 891820483057057800) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7305676355290286866468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3359103) (lf 7674755355251759988778) (lf 1597575)) (node (lf 10994520700901422022666) (lf 112163071557696) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8486430125394151096454) (lf 1103473177566429196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080093896) (lf 792714901499068436) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385055) (lf 918828887084204043) (lf 1044946176975650878) (lf 385055)) (node (lf 16040583343) (lf 8264979109117012951084) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 1103512763743715396) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 891802890870751254) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 1117009263874179124) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14899888326) (lf 747687700647411720) (lf 14899888326) (lf 14899888326)) (node (lf 3195157) (lf 7674755346455666966554) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079184) (lf 7822320290746845429784) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545760) (lf 8486529196882861523002) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709957996704) (lf 1071971067906097160) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178821) (lf 936849888569327652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 918817895927611416) (lf 7305793455477668479024) (lf 2483200005)) (node (lf 26941055082509) (lf 116561923440716) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 16443572246) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941677) (lf 6493992585651732906004) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 116557292929076) (lf 1044949476315889738) (lf 1695903)) (node (lf 105564995960976) (lf 9150503889449974857772) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535523156041) (lf 101164465094664) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153058410315284664) (lf 96762929217558) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8264979114614571089974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900407449987481624) (lf 909818389160312840) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244321) (lf 747685504979615776) (lf 3244321) (lf 3244321))) (node (node (lf 15235113123) (lf 1116976278928293912) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1008911878103760960) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 828755801064947750) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 999895880608448560) (lf 1630343)) (node (lf 97318390243469) (lf 136354072559706) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 1103478676869480486) (lf 14698537163) (lf 14698537163)) (node (lf 7449747505) (lf 7453277320681902964756) (lf 7449747505) (lf 7449747505))) (node (node (lf 14026940557) (lf 864791193073483830) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856916) (lf 100064014286900) (lf 169328347856916) (lf 169328347856916)) (node (lf 8265082710607389065360) (lf 936830091722391560) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248821441) (lf 122052099637270) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228128799) (lf 94568200896536) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 8412670160794827784246) (lf 106115691405487) (lf 106115691405487)) (node (lf 745557) (lf 96762929217544) (lf 745557) (lf 745557)) (node (lf 3260715) (lf 891800693055733792) (lf 3260715) (lf 3260715))) (node (node (lf 1026915284114751620) (lf 12885426228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311491) (lf 1117002667207360584) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 999900283486847014) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 999890383050309670) (lf 548875)) (node (lf 3288653833) (lf 12214845494) (lf 3288653833) (lf 3288653833)) (node (lf 56630151028807) (lf 134701314785288) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 909828289194442764) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887797121270128132100) (lf 15301959780) (lf 114361558040656) (lf 9887797121270128132100)) (node (lf 4228243495) (lf 1035922479140732972) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 134703329247300) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 891797393312530454) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 102263910547514) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719513) (lf 1008916274136809524) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385237) (lf 891797393312530440) (lf 5973385237) (lf 5973385237)) (node (lf 3195149) (lf 7453277323980437848090) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225552) (lf 900803493190074392) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389089) (lf 900822188511789114) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018385) (lf 1071964470836232200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162431) (lf 7010555471708161441828) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3473791) (lf 127554758049834) (lf 1335443)) (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (node (lf 40136939708425) (lf 1103473178103300116) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906660555) (lf 909808493555531796) (lf 15906660555) (lf 15906660555))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 7674737355146901635140) (lf 1187979)) (node (lf 4362477615) (lf 7379562415175108132908) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 1103512763877933126) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 792724797103849494) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 109960223506504) (lf 48930482233367) (lf 48930482233367)) (node (lf 105016045559979) (lf 1026943867054456884) (lf 105016045559979) (lf 105016045559979)) (node (lf 135254830104774) (lf 855774093314916360) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227927) (lf 1044949473094664218) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 900803496814116888) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 7822320312737077985344) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 127558247759880) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 855774095059959844) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 1008889888475185176) (lf 7453376415266868084784) (lf 11074117765)) (node (lf 1351106279510458380) (lf 126457528238156) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 127556839325892) (lf 1103490771094913056) (lf 127556839325892) (lf 127556839325892)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 123154362794036) (lf 127557308186704) (lf 1140957193)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 6510223437) (lf 127552744161288) (lf 6510223437) (lf 6510223437)) (node (lf 2105533) (lf 12348751894) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897410068490) (lf 119855223881739) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565801365676) (lf 7527136373262611120182) (lf 105565801365676) (lf 105565801365676)) (node (lf 1794139) (lf 792726996127137800) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 7453277327278972731424) (lf 3162407) (lf 3162407))) (node (node (lf 55528894275619) (lf 105564659515436) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 8043699260418551283784) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848296484) (lf 1044916486805815308) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244369) (lf 828759099599880230) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4899151881) (lf 12483387450) (lf 891817192172601406) (lf 4899151881)) (node (lf 103915460010125) (lf 136354475212896) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 1103492970520854566) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696717360) (lf 891813891221798932) (lf 24696717360) (lf 24696717360))) (node (node (lf 936845490254913676) (lf 1026920779659116598) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 34638307581975) (lf 1008908577555300404) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229187940496) (lf 84664140349448) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195139) (lf 6125057707475405668378) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 105563317338136) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 1008906380545622070) (lf 105015911309471) (lf 105015911309471)) (node (lf 696397) (lf 107764488110088) (lf 696397) (lf 696397)) (node (lf 3440941) (lf 1044949473497317408) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 14630469684) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 981896877409255500) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012120989734) (lf 6493992581253686394892) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424613) (lf 855775194571587622) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 7453277332776530870314) (lf 77978150488493595035746308)) (node (lf 162730942447624) (lf 116560715481146) (lf 162730942447624) (lf 162730942447624)) (node (lf 12027736546106405347334) (lf 134703462531080) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835916005) (lf 909804096448970764) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 774698310208405636) (lf 16643981323) (lf 7305793463174249873470) (lf 774698310208405636)) (node (lf 11879702695) (lf 7084369473998944649260) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 16443572408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 127553683800086) (lf 2007253) (lf 2007253))) (node (node (lf 116558232961156) (lf 1026926277217255488) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897432) (lf 954875276826345524) (lf 105565532897432) (lf 105565532897432)) (node (lf 117112149942421) (lf 1071941381091704840) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 101165405241370) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454623) (lf 7379517368183718068248) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 8412670162993851039802) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510288929) (lf 127556636950536) (lf 6510288929) (lf 6510288929)) (node (lf 3309887) (lf 7674638258362913259556) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 100064618266635) (lf 909828291610361904) (lf 1089541)) (node (lf 11745452195) (lf 112163608428616) (lf 11745452195) (lf 11745452195)) (node (lf 48933703852101) (lf 1103496267847827476) (lf 48933703852101) (lf 48933703852101)) (node (lf 15235375275) (lf 7453178241490100633620) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 936856480538820676) (lf 1695889)) (node (lf 4362477613) (lf 8486367059599694495788) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 134706147213400) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 792726996127137814) (lf 25233924214) (lf 25233924214))) (node (node (lf 48929945329673) (lf 981896878281670732) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276715) (lf 1035953265466703924) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 936838887815544840) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 6493992592248802672672) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 8486421091800106762264) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8412634137495366893632) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 6051198665889813790732) (lf 1876195) (lf 1876195)) (node (lf 3293511) (lf 1044943976207532068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 83571944439832) (lf 1044943977012838448) (lf 13221798021)) (node (lf 103915728511147) (lf 123159530176596) (lf 103915728511147) (lf 103915728511147)) (node (lf 99739700883462732043010058) (lf 1103478676735262756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735119) (lf 7010510426915794632724) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731785) (lf 125351036878859) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 1035922480751755308) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 738671705165299720) (lf 114912858317001) (lf 114912858317001)) (node (lf 140753864851644) (lf 127556100014102) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 837756402512576650) (lf 123154363039840) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956087) (lf 8412580088802280210486) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 93464394285064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 909828290536620064) (lf 3309863) (lf 3309863))) (node (node (lf 3557072901) (lf 119858310889516) (lf 3557072901) (lf 3557072901)) (node (lf 55531042021381) (lf 9150539933640156676168) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307766132901) (lf 792710503452557324) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227993) (lf 1044931881713664038) (lf 3227993) (lf 3227993)))) (node (node (node (lf 221195) (lf 13422362635) (lf 891820490707484740) (lf 221195)) (node (lf 8707655931444491223180) (lf 15301853284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448837) (lf 1103478677137915946) (lf 5436448837) (lf 5436448837)) (node (lf 811059) (lf 7305793440084505690132) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 102263037575220) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 93461307113480) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299262110) (lf 1116992771602710582) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658228184424664121374) (lf 12348751880) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391797) (lf 6494001601647080685604) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120685952352403462) (lf 16643981364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1008922873220038740) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726957799) (lf 1044925282898968588) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408231) (lf 7674728331454972461094) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 127555698245674) (lf 1335429)) (node (lf 32438613270563) (lf 126456320278586) (lf 32438613270563) (lf 32438613270563)) (node (lf 15503794375) (lf 134705073340424) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 1071933684510818316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891447050372) (lf 94567328546860) (lf 891817185730150462) (lf 918828891447050372)) (node (lf 12819226795) (lf 819749698637578284) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 1103490773510832196) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 909815090625380374) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 918844280247222279) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1116998273120780440) (lf 112158642372660) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 134154714382484) (lf 101165807435784) (lf 134154714382484) (lf 134154714382484)) (node (lf 3260687) (lf 8191210137324945391642) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454609) (lf 7379562404179991855128) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695665) (lf 8412724206189379584058) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 127556905418760) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 855785095276511268) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 10201686040) (lf 7305766433879904206896) (lf 4630585349)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039095304) (lf 134701180551190) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 129757540335786) (lf 7305631310497920057364) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302663) (lf 102263909990452) (lf 1044957172494745668) (lf 1302663)) (node (lf 106114751766673) (lf 7822320301741961707564) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 738667307118723080) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 101166881308694) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10738671764) (lf 1008922873824018516) (lf 10738671764) (lf 10738671764)) (node (lf 855787295844221098) (lf 126452293746740) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287234073) (lf 792724797103849480) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293467) (lf 6494001599448057430048) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 954846692342661144) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 954868682575216704) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 828743704692031500) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 999889283538681892) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 1105972) (lf 8191264192615101841456) (lf 188423)) (node (lf 95119232770189) (lf 14228111444) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 1103496268921569316) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 7674593213570546450452) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436088337) (lf 136348502523956) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 900819985864507444) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 855765297221763080) (lf 114912724066449) (lf 114912724066449)) (node (lf 1720444884563509310) (lf 127556636950550) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8043618172539877081226) (lf 125352782102539) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 8265042165009354391606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489244826) (lf 882802288551657480) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522857) (lf 855771896036704288) (lf 3522857) (lf 3522857))) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713432342723) (lf 8486511190180933402696) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 828747003226963980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211615) (lf 891813892429758502) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1269899) (lf 14227767307) (lf 909835988728627270) (lf 1269899)) (node (lf 1433647) (lf 819749693805723692) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1103489672657010736) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 8191246162823429537812) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 981890277923356724) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794259) (lf 108856348950536) (lf 1794259) (lf 1794259)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 8043645209526441345082) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 909831583300042760) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 7674593222366639472676) (lf 3359031) (lf 3359031))) (node (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 1117009264277127252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608413863) (lf 1044926382410612748) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309935) (lf 891803991590617126) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p37954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x394163526f861e0b1a936c031080d49ae03f817f24c549a601984068fc706dc0f4471f883e14aa056c0ad0e3e1ff43f18574a4cf1c7c056521b80c2486a932c0ed0966032a931c0ed096a032a8d3d1a7011549864fd83571421497e14d82c6a4bb0dfc0c547b380f2464a38ec0ad0e3a20443d99234a4b71ebc381525980ba01ec37c9236a4af203492ac7a50f460e12929d1ed03214946076924ca49f1ec43e1c8230f85493604082950195492e1ce81a08e3302b438c871d1042204438187b300e20024208524980ca0a5c065524788721352922d1b9032149060b680772481490e05b80c90589490607b82ef232548fe1148011029148f601c808aa47702dc1635237893a01741da9236a473017491bc433082548d602e8433082d1c8e39180aca46708fc162523180ba04b408e522f81660314162522d8e0e1f3a915c719015948a6192835e8ddb017403886ed0e05489e1be82c6a44b017409681208f2b1ff43ca52238166488606282c6a43f08fc160521d84ce0b2290dc0f702d601e419282ef0292481490cd1990e75460e00b80ad23061bba3b4c7e50ed11eae40887aaa42f06e413c47b98f321ee290ac38d058d469e8d380aca427013c12f92118372078a38dc71b0159483e17d83a8a41b06dc8c7520b82760c82904c05d019e021c03892078e0e1c42902c0f702350886192822090130194404520385320dda900c079044147fe8e891fd84261d7440d4777904a1dda8fdc2b3070947e6074839d23c147de1aa8380a3eb1e8c35d87a5103d47ce17391f1820a04fa8f7c82b0f1320943c451eda3321d1a8f5c7fd0ecd47a607482c6a3cf1f443cc8716a3cb1da43f28714a3c7039413382c0a3c30a5c163517580fa03941339174a3bf06742d651dd902e1e7a8edc585097e14aa8ecc2970401475e3bd875d90161d728e9c2cf23a60b9a8ead1af05cd474e3be87a5103e4742404c2971011474634d86b6a2ef45dc3b251cf8d3e1ada8e6c2b90701205e40c88168e431c8405647d3904a1f4a8e5c2cf05cd453616783288f0f0e048a68786a3930b3c17251c782fa0dea8e2c2d506ba0ca28e1c0e303b5209e414882722b91c9e39388230e09470625b80caa2d702cc05c916aa37f018438f8755015a196c0fb51bd844602b48c187628ec320843b051bb85722aea3a9c8110ea546e63a3870790221c1a8dbc05f023946d6096818aa327017c8c951b390521e1a8d8c2e5235f456c35b47778eee0b92387c8230e1d46b687187eaa357208c3b151a982c602b404491a78e32208438646f98f7202b437c8722a34b1c7405651a3815a104c38e91a190221eca3abc7570fca1eda8cfc3b508314676041919b8962032a8cbd197015946568ca80aca333204439751978e5e204438e51958e3e445c08d5193815a1c74379c6f30e5e048a8c8c4b50a5d1cae02781e283b701f48b541d790421caa0e9c1d303b6075c546517b80be45ea8b6c0ad22da1c0a8c7c2a300ca0bec100518d8ffa1cf28c5c16b0235462615183088ddb1bb4395811c8e9f20843a7518790461ce23d7c8210f5d4616056871d0de61ecc208518390461c6a8c0c39306ed45fe3a1818ca2fb02b48b68742a2f703dc8bcc0ad0e3a45de379872f023945d60278096a2e71cc43fe8754a2e31cac4108702a2df1d1437bc8230e4d07b637b875683cb079400f81ec82b701fc0ad516d90421c628b5c04d012d45a603282a3101306dc10046fd8dfa20228b3c69b0e021b728b2c29922054396010803303c5057e03f815e86eb1a6c872437386ea03141b947858d2e0fac28c46ff8dfe1e128a0d1410f0d458e0e081c30d214586349861b0d85457e8a587018e02209a8aec69b0dbd44ee89d8786a2b720548acc8250eed1bee40b86fb0f3e0e02380c70110261ae28abc2ab0701455608282e6a2a71aac34986e506221b1a8a8c69b0d71453e8898034a29b1c043cd514b8d461b7a8a4c1870705451e1c182f3228b1e6c3bfc8290efd1de63bc83830df61e7a8a1c827228320a43ba513f859a0b9a89ec2cd03e60bc289dc829102544e637d878305e544de40c8778a26b0a7c11e51338c920fdc24844ef8c8a119424844e589ca02dc27751318d2a1462897c6a306ae0bc2896c01d00621002895c1bb03720d12894c0fb022143f61df90fca24f17cc3485125822200bc0f4512386960d12890c6a90d911e3e410878ea23f0d3436b511d8862365a88dc0670d5a109a88cc7b5222f1ff439845fd884e17cc2fe8690a22b02f40618034a22706ec0de86908a4f1ab429380670972109a888c13b0221443e35486c2a21b130c065510b8d0a1a2c29451098d4e1b223eec8210fb906ae05880bf034d06960d580b30349441e2cf84b509d9441616380c5034d440e074839d058d440626a87af10421f2a87fc29b0cc943f604184b908d514b629686870a4d43ee2d186d6a1f3167436b50f782f606840d190f58dce1b5a879c5290a4e1ab487850ef81060ee487750f18966019c22183b7084d43be23f84b108d543b60df823ca1d71adc2e588150fdb20943f650e98d02138e32686d689b7136c27180caa1cf1a6c30a864f21cb1adc36e881321c720a441350e18202056286fc69f0d7113f627d84fd0069437633a82e4a1b70adc33750d985aa0d4c19350d7837e0a7410450d5856e092a869c1f30425) (ReplayFast.packedGroup 6 0x4ad695a8071087a401295ac04f18de039c04b809904e209bc2468ff50dae10ec1c886c100e20c6438182ed03ae462a959c819225204442e880fd0d220bf435f831ca563021c0038222a55f17640f252ad8bb212341db8402a55703dc0eb8800a553039c246809aa54f10f480352a5876e1012951c4cb03194a863238278a53f010c0d8929d810e479411152658de6088a91fc281023a48fc6fd824301a6351c01c8fe124ca0494759816b01ee021c947c71124eb46648db5265871e37ec01c805d02f201e4759831702d60bb4803813123161cb488b870f0e12499c0458071098e06840759004a4b31e8c1c1523f823a05e491f92591cba3f849328f7d009e0bb463782fd05ee3acc6a3812901b200ec8c59009222e1c240388429200e10ec21e8ff5200a491c2ec848d080549961088d46a4b331bc9028fe0a48f0ef41dd8690a48305bc3e0523f823a31bc6a382111efa3f84804838f009e038c04b827104de1b5c91ec6c1063148e61538378a40b04ec90251bf8efe1dd2820c6ab22520c323aac56901111cbe3aa911702450476397811d237e4102918c12d2315410617690411e1e05b480b8325051606cc11487652332469c76251bf8e5e46fc949522b89da123c2745205809a4812904c6b1061946fe39791bf02391e4611491ab0f2146fe94782ed03660a0c1078d111a020c940b680f704521d948d4d19902450c2e07a879286070c0c344830aa34f03dc091472f9e023fb47e48fd3023a0bb46a3872f1d650d8e0ba8362a33f058c91f512580ea469a890c291237d447606891a88bfb019c2fe510f894a4962293c5270a511e4e1458792844301e4110510581b6491a414c28f24812096253919e904701d490448218d26448240cc053224920460749104901f059493a480b80ce4992400c16524611ffe24f92388ffb01d491e47fb80a6078a3fcc43d223901c602e8070829301dc0a4408b80ea022a047c075011d089e03c8226844701e4111414b80ee052a0a7c077029d105603184148827018c209408780ea021a22cc07b08b1104603184108833018c20c441780c6105a0a6c077029907de03081f68247017c091411f80be047a090c05f0241046e02f811a88af01ec22b408980ea0222046c075011908a603c822888b701ec22d422580f208923fac693221d1fbe40c87f88f7720643dd478390321e0a3adc8190eb51fa640c87ee8edb20943b646f190221bc23ebc8110fad1ca640887288f83208491546eb90421baa3d2c8210f811e8e3d287a28f1b1e943c6477d8f4a1df23b9c7a50ee51d7e3d2875e8f7f1fa43df47f190161fea3dec80b0f791f9e40587f08cf720a433d41b5905206d23f2c8290fe91e663cc88008fb71e643f347d98f321f6a3e8c7990fa11eb63cc87ac8f531f943ff474d8ffa1f623a4c7fd0e911bbe41186ee8deb208c3d4467b901e19ea0dac74d0369005e37a80168de31bc400b46ef8dde005a375c6eb002d4a6e192816d05160d7a8c5c0f700be462a888c0532221476603291d8a5331a9c8b05135810244d2884c693221144a60299128a20f03ac883446b810611aa04fc07d013d026e03e809a8bbf1a542ef420180ca0802104c06504110816032820484070194101420780ca081a11ec081047943b604090ec8d871a4c361451b8d2e146a213c067084d026603e8098812f01f404b409d80fa02722eec6950bb9178e34a85e28bc31a542f0451f8d2e147a28cc6970a31147634b851c8d8b1a4c36246c98d261b22363c6930d8d438603f90e082b301fc0ac415780fe055a0aec07f02b9435e03290d6a52f192436b5295a5263f22948c5c300694a2e24684e8a5131dec3b8c80b0ee14a1e1078d10a4ff04e4803523f826648a639c818a891f123c87d520581c601f404c809703424814326834d04e94816071807d0132025c0d181a10c9a09bc87a51778c9a09d23c9c07902da0c9494381488e7301e43a487450ffa208c3b38739247d1d8e373834d09c51cf603b816d064a03dc030828f03660bbc94c473182da1cac8f6818a8e5705b403082ef24091bce02f9176823b047494841ad80ee4a2208ec11d0de63f4c7e48f011d6601e4192816d01ee05241928079050a1cf43fe8767045208940d681b1047e1cac7be472fa51a05b402e832500f20a1490287310e5e1ff440887670f260894159922886c7464c09185730e661e5c1b146f3a4fe4a2c147806100ee05b43798325036608a43b287631022208c3978791245249ec1be92951d8a48140928316a52b05b403092948de74a4c80b411da5221bcc93f8fd31f92351c7808eb31bf60a1403c832502da03dc12182250eca2044397805d023a4a3609890068de74a34948807702da4a5c7e98fc91a8e3acc6fd8285064a017407b82430de6089294bc16d00ee01841479297202e3b1419281b301ee4a6611486f38de61d9294bc28f00c205b403b9293064a06cc114876510221cbc94ac20f1a0203dc0915293841e3552948cfed20824a3e1078d7ea51b3c04945cd11041e3c3a944c14f250f47ac1145285826240a2941c585250313fc2b151eba3d61cf293fc2ef1d8a083c680527d81d613a23cbc7e50f2d49ee81b83ab841e35ca1d2c3ab0d9e0e9293ccfe105de3b323e4c7990f911cde4108736a4ef01d406982470086021a93ac0f3024e046a939c27b24e3)) (q (ReplayFast.packedGroup 6 0x351c2d18dfb243a3d140b180cf0072017403b879301da401495380710e061c1438487c10e1e1d2404484c903191e4e08e87930e714ab61c68fe0a4f303b4274521d823a1ce41c9905f853247a27f6c28d23491ce66a385a31bf6033c01c8fc91e0204747f6828b064a05b495687390e1a1c0c043808900e208fc2368429254e401490e80ed1e8a417c0c6837d0b0e0b0406484e6a43b351c7e48fed0516168c6fd80cf00723c04956870300e21c340448087047e4a9c802842908da05b402e8077023a03a490e80c909360b0493387951ef9487607484e8a40b167c0d34f7d86fa0e7493c929a8b47047407285a30f270a6490a8fe08b473f247808fed0f263c047e485a31e8a3fb41458d4701ae0c9482f837d02c61ce40c692ad0e060474072807700e2481490e8f7ca40b10a42c3805d036208a48d5871b0936132c2769004a2cb0a64408c393058d168e6a3811d1fc23f247808c6f073a168c80280db102245947f64811a2ea3df40d8828b064a08a43b287072409168e07288110592168c135826d0dad48168ba8f7d007a01c490292a720091e4e00280070f254ab6192828b0e6e1d8494f801104514aae1c9829923c54a7e192816d0291481621480e518de0e7416382c9019209ac902529d853209a4865529386f20b5c1a25287871a0a64163522986d2032a886c2990302498a665c1811995432e33290c98b7a18fa830c4f70f09417e0b19228a0b70ec4208421f8c8e09ea08ec11d043e40da824c0570801405e2f284269fa706340448f4f8e1e1d12762d2470809382626192d499970a9c88646ed8b6e18fa1d5c7290e21087e10f811d07550f3686584af2191047608e83cd19963f4c78790171c120a240d986ed1e9e058c0688e671f2a358c82f8039209e08fc76280f703ca41842ec904920ba10ec038870320b61cdc0a5505b81a21c1438787549ccf091494f46eda02e3c3c7048d630dda399c09d8c83041a3e54830805325651bb6376813720b91bb614481b300c2418476280f500ee05ac82e8039019e49d438891a50112126c23686ed20b603ac95584e88ddb10f4376504f8072033c94e4ccb879a047410f904f250e083c665527b859e0c9a665cccb1aa9368623c80889997332c9698d009997340414181b301ee058c06e8ccb0486088c96083231b41413e10f9287043e49ec9494ed9880a192424a448f8e06075c95b421f9e02087c7e443cd823a0f347e98f0f202e358c03081b3091e3d3c82f8ed920b608347ca9061255a413c76252ad809e00fc824848d0bb21124932c403006607a2827c0f720be035c0b186ed00ee058c07b905f25563e54827905ca2670b948ac879d0701413e21d84352092413c02792aca0bf04b47624ed981ae058c7628289036603dc1068f9520c244cc376803f209217640f2823f24c9123e7878077202e320c0bc80e3071e3b647628e6702d604a401d905f041a3e54027919f091d4aae2238449209e41241d891b7252b445c00b522b8966139a902c0e32455417e071828900c201f482d80db240a01c438187c120be127c033904ea40b416c899c43d20b90f361e69294a0c710f48144ed982f248121e6c11d0502418c0d983cd01ce082c1078d351a22367c93d8d01056a088c9698d111a02013c60c87652332462c1769133012e09c6138826f0dad36863b292cf23320bb48c543cda0c606cc030811d1db202d405b80cd01c6082c1078d351a2236646908d9f02c636846728d0101ee4b4c1e646f387221b5a1e6cd01009e0a0437983cd044536860b1828101ea4b0419192c7050201e495582230566062c3a187c1093e128c6c88da125b717e433252ab8eca4aac8cc82ed023634021e6c23f07993b6683181b300c20a0408e820b041e34d46888d99009e49ec0b180e11db14b6609c812d1dc547b62c8818d23da46da831c21f1e01417e25090630302417a831c49b0946032c1539062a5af1f048bf52d5854e199295dc51102153b6603e80791db24aea969c12f1b354aee390876925753b6624d84a1093e128c6ce8d911b4206040338ed8a5a346dc90c814aa59f058c955c7670e924aac0c552c7826a366a955c37d06e549ee10f811d041e4b1c690820f03660a04955927b071e4b3c09d831704463404176876502d603dc8d452ab85024b3c11187690e2a4aac0698ccaa59f090c66552c7841e34840bc80e324f60e3c96392cd824a0682963c0e302f20e3c96392cb82760682963c20f03664b1c68052c9804a078a963cce501ea0a0496382b504454b1e0b586f2a58b3a7c0988f6ca5871b5c32481e4a58305248f58228a57f444c0f552bd89820edc21352bb844608fc04b52b98762104a247c099091e069a95bc16b01ee46da955cccb19ca09de020808684e709dc36a8272a4ff0a9c1bb523f8ea61f3a91ec3b7088a10128cfc04f01c609bc04b4edd8c8a1b5a76cc2a70195397676c8ee121e23b7210fc11d247e3d146a3927f1a8e037410f8dfb048600e40438eb30e2203dc95b421f9a8e40241088f7d01ba0a0402792ab047e0acc10f8e5d079b1fec0f2802f079944ce1c8923c879b025c08b809f01ce44ca10fc05d02c601e407a803b233e062c10f87470e861bac3838729075e01c40858429079a14247fa92b58bb21012955cf7d1fc23acc07b900725561c0c95a800704461d9495bd1991001) (q (ReplayFast.packedGroup 6 0x37ce0b7816d1da9209602f88252232048a6f4c1d70e193676142837f06bd366634a81e89aff16f431c4d73850a0dfc390879706bd35560698475008a022a6a3c03f085e104c690d25b00e1340664c90530876411a64cc42f086a413263cc581189313fc2ae48118c9a125a2abc55721c11e460438f4f03191d9e0b882ef02351d5627f85790ab91cf607c86ed82ee055a264c0d5008a11e4045430b8c861bb20a6c15702b604042ae411d8e1e46ac958406b829a01ac08e41ad819213a208eceb9250a3552035c14d035a01ac688830b023a13246b98d010e7a1e4c6bf44c9835a132406f8d98899334840d6814d023a35cc066839d24420334092924a875f03b416241ad875e053426481ac8e73171494844c9a5b24b121d7c1ad029a0ebc74881311e510ebe08e814d06160ebc074922101d24b321d7c28903660e4c1ce83af20e10f0607481a086c703140d041ad861604740d68d211a2235cc1b18d7f05320a240b181b3071a340407b928701664b04191837686c71cf468041ad86160a240d9814d024a04740748d110782068414481b300c201e40b0817902f635fc6808d9d064a03dc177836303590f061c98d7f075f0c943c88f7c87470f0c1e08690861705346a3928d1d65053608e814d075e0c2c6aa80cf1c0608348ba8f8886170ebc0a6811d0eaa033c18587671bc10c2e1d78755019e036c06b80a3019a053408e83a31bd2385418584c91c22383c0bc8393259513260d984c886170c2c70883930e570a646ec430b83660c94114876523321cac18543a3875e1d5408e83a301b6035c39c8f6b1eae1e4e14c838d1bb11ce606691648997491c20043a38eaa05341d780a3023a0834265900519321e4c7d6439b87460e6c36b44e78966109a263c4f70a310ebe0a6811d075e2044263901d05320e341068f892056478c6ec8e03204e00e439c90250bb2079411f90631045131e1d7901d075e3c24810816d029a0a3c408807718f2018408e820d1f121e4c70184e700721cb488b870f0e12499c0448071093611b421484c724f2409a3c9c0e50f2520461d78d5489cf1cac75c43af829a04740d982890eaa0ebc14c88111892378401c8f15071a376427380710e061d8470c4dd981da0b1a624c8110532083477b8f15071a478a408c2991892058c6ec8f5701d220426eccc4902c605ac1068df305320a240d9838d1bb239746f44dd9871a31240b1816b041a37cc14c80e9058208fc0d98289209e37626f9cdf31f4a4aac7ab4df3871a0a648f18ea898930a240d9807900c231241068df31c1e3e9484580391cce02dc07480ed1eae422439c904f20f208fc02b85d903ce00cc76691a5223a1c1c23680710852100a766c4a3093e423483f85f91d3f11142134e67853248cc8274df39be60e3414c80790e421da470cce19044537ce94380ed016e0e3414c8df31cbb413c70cc23f058537ce14c8df31c2a0b0c251929d1c3138be25087c098930a641069271071a132e8ba8fa4881b03940ed43af89963c6c1d781711d210ebe3aa84cb023a05343b38de100723c6c144807900c23cac1d7840d016a02dc0768f2709ce01c438187c10946127c79692db1e49139e793843d1e5110367758de100720a240d9840d00e21c0c38487610e92088c11f8ffa881b3cac1068ef7051206cc74882ef1e02088c11f81e50bb23c8421d8f28875f3c6c78a820d1dee378401c8289036603a41ce840d075e01c4381876109ce088a206c39d1c5d0ebe6f080391c6e3a442148289036601e403082ef01e6046c3968733222e1bbc0f69267075e10340fb849b202e3c923b3c0e51892083477b87931e29168e1cb86d689971d540a6811d0996039407480ed0b4638448518739213206cc144904f047e399c7d692af214d1ce601c843908f21c6e0388715a40e02222d1c5a3051206cc03c8061064a08a43b2876723561c1c8cc918d0e921c6c395929f000a01c474f92a31dc1132e39c8755029a083414481b300f2018408e900909963eb485390711c2200e438a8f5d209e08fc0f285d921323fec3a387450e861c1c38787c100e2022424d8429087211b427490a28e2b0e7438a4e2f8276482c82083168e2b413c273c23f0591132e08e814d0eaa08348048289036601e4030832504521d943b391ab0ed21c1c8cc87490e361c543958e2f0936376474f8039031a01c40448587099610a423684e71dc138be0a6828903660c94114876523321cac3b387950ea61c1c08e8755041a40241858f7d1d9a376409d8039062e01c41768ee303ee10f421a843b0bca3972185c30b1c5d40268048c991f5a41c43c9c267009e026c80587932585402e1cf82c8a0130a24802c1b3064a08a43b291990e5645d47544ffb83160df41644ff58c8a18fa3aac14d023a1d546888ff5016603a46908d0102c60a6414481b301ee4b041918377071a35ca7fad2871ae53f260eb917e9e8b16dc2ee47558eaa3442780c76523320482768c29b058137ee14d82c48f270e5c1644755829a35fc90d8d008e7305b40b58ed08b4705b40b18f5c89930c941148dd9043b1d948cc872a829b04747808fc91a8e168c6fd8039019e1ce414c921d1e8a058c95684c9051a402c16380b701da40143c9807110461c0c382821d0e6e1c3c3aa814c8f2710a421c843320123fd47fd83b70bf2109a264c11d1e02) (ReplayFast.packedGroup 6 0xe126a3c3b11a8d4f8e03380651a8a4f867bd82111fa14f7e0338065086210f46a253dd80ce14aa9edc2b91221239e15c88e6a7b323bc0f98958a7af082c1068d66a7ab48749e9d32505c94f0e06180bf00ce4f0a9e8c35106194f3e10781371c8d4f3667c812b19b54f2e35493c4a79301946a58eb5025a3d1a9e3c065278e33d409b8e24a78f0194098812b19b14f16033894589ee14aa475c94503e623aa9e1c52b09fe16129e0cdd920cd4efe37a83d8a74f4e9c42153bd8b7a18429ddd2d3018602fc03385850d5213fc29553b99a3e4ede6bb812f19f538f671e812d026638a271ece3d02523a6a397c72f03ed4ed6011801902294ece87193b18ca21b6a9d7c35722964eb61c093ab8f4620c29d4c20b1ad14e9e0f98852a74b030405882c6a7470d241d45361a6c220ea9d0c0651a823f3c1088f78a73f083c1068f8ca73b23a40f9892aa737019c03293998b6a18429cbc019004a07a29cac0c3016213b29c9c7090f6a10cc208800900e14e4631a86370c1536760b38d9ca28f05ac0b69146a71f1a2c34781c8a71b0b5c9c5c34b06814e261d8842d08214e1e3d587c4a70b445421353838982109a9c0c5ff25fd4dfe7a9820f1e914df633085bd0c154dee2439379877211aa8f2c28701a646928c6d16304011cfe19282430e7e0524002801123c91cfe39f918d0ed21c4c1108007010d4dde2a9814ea3cb0a048f251a782d6469a9bac05f02e61c829b9c38f07320cfa9b8c0e3012d0f1e28083c70d214dbe07d801f02214db62ac90fca6d70a240fb4c7982e2048a22ec45d18f14b460b580f7024e4b429b4c3fd00a617829b3c19f09c216aa925c34924954d964f9897b020e29629b1c19d027d4d8642f810710f94d7e03282030056032a9aec8150fda17229adc3490dad4d6627b93578d621a4288fc6e7223d4d5635586230d854d4e33a86b6a6a305e414f534f88ca125a99fc5b5267d418e2ef85dd00ae418a9a6c5b7045a18ea936c01d24d94d2e1ab8382a193020c04090c8a6931fa440353478b6a107c30853458d4e4d0e37286c4a6830fc42274ebf9d7e3f3c17790309db33b64249533f8c32177299ec1d50b9d4cee041807f0ac14ce626e85aca66f438c36e53358cca1902999c64f0db94cc68ac91caa65f0b9c996c77d103e1ae2995c69521154ca603e808104f209cc3259312a64f172c992c7e70ef51c7e356871ea6470b348d84f0586ba0dd277dcefb1e0a083c685487ba61a020c04080bd01763e1443d86452643432c31e531f902a45648e448d983a2075446c4f858ad222127bacf851d460bbc7ba4881810601fc98f4863907e218c0838880a63f13e42b1531d803600ac0f1531b858e09ca2f8c5f10d214c6613c9317817602bc16353158b6a1a42989c01b005607a2988c69f262144e689c882ca6230bcc35c86ff103d4c3e2768494a61b020c03f9280a40f00e403892070ff94c2e35486c6a6131aa437286c6a60f0a740df8202a60b45c408d5303852e4bfa980c4f70a3214a429584bf1d3d07160e281c70d214bfe0db82028dd701840d786ea9d3f0edc74f4cbd81a6037465e52fd81b2036c7cb52fb8262048297cc0e504b2026a97bc17d0676055a97ac6a10db94bce07492f182f2032a977c39d05854bb607492eb82f6032a974d07d0872423a973c29505894b9625984e8a5c706e411e4827904e204a970c5010a460f0c3484ec580ae3b1296fc66b25bb1bf440d4d219a42104296dcdcb026236c296cc6410c8a11aa969c0670a594b3e07580e31b91479612191e4a597014c08a51e5810e479490052c78c0e0822962c16b01ee0522961c0db093a45e295dc04925754b0600f801d05c10a7e040829f01954ace87e92b18c8a18ea393c43b0a221c9c03852ad81e603dc6d952ab85320de2393c72702154a9e3ce8382a2f3017c8bc52a380ae17640f4529f81e605ac93a873b02914a7602b8034a52f06c41229200a5230afc1a6864d012609e2846c4b92119465e0b2919702414a360be833b053e0dc2164c0e501350b0e16480b505854a1689b879ea4970d9416b833ea2bf0d748af5233898643fa910c6510cd548762d885caa43717ac902c7e50fd5478e37286d6823303e40ab41138232007408951c78dc61fd28bfc61d0fe9459628c868b0bb9429e27c8784a1470a7c1bc5099862a1b1a846c3bf084d422e32586d6a113191c36b44098c861b5a1ffc3ff0042102283fc6fd0cdd41e6028848720c70ee4200504f89f21472195c3550655410603a80791d6540ae27c851aa03b1a6c2db84650aba407431c502787ee1472812c3f10a3d408637385a4a03b193c80bc5710db5402e166835705e50eee34585df0bba015c1dd8400a01313dc28d500588ca158a7fdc3f70bc13e9623287549efb1e2c89b91ca9ed71ac41834f5d8466448a7a7c5b70c713cb6232855c9e570f2c28c4f278d6214a2792c5bb00693c8614f83769e3f1a5494b4f1b89f21462780c3cb0b913bae2dd85b900693b8627c855c9dab13fc2af4ecd86961b5a75cd1dd07053ace15b824e9d530fc428c4e95846618ea748c233067d0cb6167832c9d1b205c35c4e67853e0cec8e34e5d80f612a43e04e1980fa038c0654e15803a078a708c0510131383e02981e89be7383c0b58df29c1f383c74681731e3d383e0b8816d02ea3a52701c0eb2409)))) (q (q (ReplayFast.packedGroup 6 0x19c032900300460064107905702220304058926ea0ab1ac49804c9f906a10ec339859d0852030c06080b100ce13a482a8c9f278234046ec84e3872e138c16253c180ce01941078ff2a0ab02c421480c309d219cc67588350b3a00949fb941109164154842c2ab041e4f8a82ac6d700ce0194842839720a942160338065274a41567e89051841a3e4a6cbc59d00ce4214a0685a88b3b030403386e71b2e4334828859d1bb24152828c067274a414421e9052a19b1b9c0608433086a40042ce93a520c940069e090cc9b2f01946cb8433086a083c807859d2019365e0338065041e40042ce8e7e906b19cc6758067004a20d48be94251b2a39fc6c98d97086e361ca088d33283e1b9c9d2942784163582a12d17d004a50946d18dab0856362ca088d39283e01946a586e7274a082c6b35425a2fa01940128431085a35246d28d89282234dca0f86e7274a508e1058d64a843209c8e8541f8b5a503609d93b980460064088517d80ce35c46bb84311ae920d633992d300ce01942ce859f106a35c46a08d7702864ee4985885710aa1a6c8e885371026212487194150db6179c42948358852030c058883509d1369e2bc90ee997b365c2168d8c906b33ac41a8cbc99830e5c6ec4cbd804600642638116906b33ac41a80230032009470783f7022d20d66d38ceb0ce64b4c236847f091a122c21493f7281a20d406080b1197a0b1c6b44cbd99d619cc969847f091a50342cf80bf004600640888cbd0af2056265eccbd024a330403380651a8a082c6994cc180ca341c6a68d251b3e3454141816500f612948bd48358b3e16749ad8cc1106a009488f87fa998343e41cb8d68906b0df41558835069a09f241ad41f197a0304033805b004a08f441a8cc1284250946998cf31a72346469a8165284612948be542580ca010c04587130e92082c6a58d1b19ea508e0978165032150860328283050234f2660c065197e082c660541f8182009411f823d283632fc1208cc2a35f46bc89f540d99d610a4a06541b8486091c694540da81a504e1fb94152796187aa06c0230032045aa05c2451a9d4fde01380190d2e1a54202532d891613a288ec0230032447290ac0c101620b1288ec69702293a1e99691ca9cfb009c00c84050c921002339d2151cfa369c9dd89550852030c058893f0a6e3a1c3398d8b0856506a339c0651b4e4eec4aa893f0a6e3a1c6a58d0500ce0f2c35d881510261f4c871851509e219cc29589570d62447436f4e879b4e4eec4aa893f0a6e39f421480c3016210cc743940d018602c403292b528153a1e21784330852030c05884ed216d39f66d393bb12aa10a406180b100ce39f4743893f0a6e3654858843928254f7e21486289d0f131c73ecda719d639f490a84c5277625540338025127e14dc7438e7e9cfb33ac06180b1085213b473e52159b4e4eec4aa93c5119e255c35891d111da430e40a9159227d39f60338065004a3ff473e8d929d0f365473ece2d2822083473e4e7f80ce01947ff93df1ff939f67da843d1f6538b6861843d218933ae675806719c638b473d843d1cf9213680488490af2159c4264e2d80ce33ac73f940300ce338c7168e7d0262167c676c13f107533ae67584351d1233ac2148ced272a10bc2198e871cf1447617788ec9d0f3a1c9cb8e4e9d0f01941068e5e99db33ac21a84331d0e3a0c2cf8e311c8204fc096883a99d733746758ced27761aa43718ce90d8610c4216921519ce44746704ced9b4e33ac67693f708524e54a0f53f7a84204fa676ccdd19d210c42168ce719da338490a911d109e150c4aa511d8852016c01380190af24024a1090ef256a100466a8ce519ae11b424693f700f6129465d911d19a548560328cd9018202c4147828319be485466d54218b3e507e674843119cd4ece3da91a1222e469400591b69b4f161c9d984d10852030c05880671b4e13b46c9541d8ef61d7410a541b89da368a6d3d3b30852030c05884ed1b4d505e2da85dea23b010c88e53a98d161a14295481da75235323dfc7bf1039369e26893bb018603040328d491b4614f4a0b89610bce19946d354198c52189c2da85e0a81f16c42e4540b89da3eec80653b3a76610d4217940f2816134421480c30162019401284ed201a42dca088fbb841a3eeaa08c5d91c1d4ece9dd9419282214f42988961128e4f1446f89650d321ac447b913f27661dd2a08c4d108525042a0cc4d108524eeca0894178a7a14c44a394158d5a4f12a08c0c30162019ca09540f89a2503ca08541389da4302a08c429018602c403384ed2185503e21a84d10852030c058940d89da433aa05c4d10852030c058940b09da3a12309d15905d5183e30986850c1d502e2688429018602c4033940b09da39eaa05c4d1085210bc9ca8e7928164eec314540b80ca397c2ec9409841a393aa03d095210f10d48435405a10241ee217907aa80710a49ca52b5804e006495a53a1a73e4e829cbc5d9272d38fe0338e9d025238fa813c4f7204d500634d86daa7ff119431c46f98df210629fec35522b94fee1da8456a7f305ac8bd53f7817e008c0ac53f5818202fc1c38378a7e71ddc40a53f18baa100a1d5c0890756042a9f7d3eb1ae139de21984391ced4fb6671842b19c14fae219843920ed4fa638187af08214d0e355831126854f9e84581e8a2670b3489953e58572) (q (ReplayFast.packedGroup 6 0x4142148833112a1b8c2d680651a92030480492b51a6e440ca1148338852023c070842d08620e846c480651a923264271812b020a14dc8048849256a252409f93631a6e47440c28913103e1e8c10583848743138c07081052826379c198d00927765034298853712a9038627180f3011e041421483a101c2348c09f81650662127c20784a51b46214c8db8d9b282a1cb479c88490e1e362c1e78049108e06ac2418ccc86630e84271810501c204fc4198d2300ca352c660808f06620bb41778d83198e138c082813f1b4613444278d970b59331e0b280651a9603cc3c98d67050620de06e9178866320cc0b280651a9603cc21480c10162016c407872d0662465406f80d101ba368c6668d671eaa362c1d8804919fe355c12c82c4866301946a58283051e359c8598d8281c30e84660808f09c638fc6d1842b093e362c7ad883701c2331c0b883311b05331e079805b232a01d403d8ccd1b36121c7a140e18182038473e43318852023c71f8da30856362c6b884e3020a05ac6898331198d20de05f82ed1982138c07983a11c7e368c047849f106e03040328d4b05de0de46c14d719982023c71f8da309c603cc1d0849f1ae13d6e0328d4b01820a0c73ed1031acd35c605f80b1034e20de0328d4b00b60e741c78d671b060a0c07082ef02e24654419830f106d0e8604784e3085202fc0588125024e348c1d08d8b0856368c6b88de7035135c608293950a3e35c2664c6870d1e0c321d0c42909c6041466081271a46307473e83a10732332436b4e7d89c604940938d231b2302fc05881a0998f331c664d0091cf9331e60e8cc90dad33062718cc1198e04a40958d76998f023c67d84351d9d33066608d91011e331c8478d769d3b05948db4cc78852030c05884ed1d3a11b42718d9108523d54663804119f603cc6f38d1f02ca4a3c0d54e9d89c60414214802700323a727aac0c301624a2a6c8c08f0866019c0328d91280a3f8c848820d272e3e9a6c8c08f085e10a406180c1016201946c88c8f1fba08341078fa120660b146ec8269223e13b26c8c4291b223d349cb93a09e9b4c049fb80c3018202c46ec84ed223e0b126c8c067280d33b60b28c9f81e646da3b3c173236d023e047806719da1d9c2148c9f1bce4e52676c767011e019c6278ced1b22415c03380651fa208349cb8f929b2333b43b38d91011d3d0e05880190131364603380651b22083c8014f39804e006423f90ef205610026c8cc4f1b213a7680484009b234e5c6c84ced8ece023c0338ced1c7f500c6f3c59f25a535c60ce936099db33b421e843b215d33b685884392181313e1ce93a48ecf023c271806719da3d5483c8f4d0ece48541368067189e168a3b3c06700ca3d0c01d8de7019e1d9c3888087047e35c41068f388ecf019c74e80f300ca3d0c0828e3f007610a43949199041a042c3b38f390a123d6c7b492b50f263d8421c8f64a0f3023c676806700ca083c7a14ced811e33b42714e5d850e39726c8d08500ce41449f14ced826633b26b8c0192591354e3aa8158811f019c2718d71011e365267fc07903661bba0d5c0d10111023e0338cff085204aca1285090a22361ca0f8e7d00ce305c04786d7074206ac664c5a125a5023e0338cff01e601946a280bf00460e649e091b70e5a46ac0478d0f02ae0cc419183351afa354c14781b30451023e0338cff01e646dc396870f004e0064200846d00ca35140588077011e332483c848d012e36446c9826304d612746b0917d01c245ea047c041253e023c191823f069d50a69dd8954a84b0414804887ca83f019c67f9413825633b60828ceca81b24fc29e8946a7eb01040854331817e008c19853c180ce33fc05f802302e205ac6be8d0f06630cc40ab43ab808203441d5532d8d1614728bec28322f949be96e8668a2fb0a246a7452f8d5a14ba8adc5b50bb943162ba87db0e69168e9d2839f873e168a859c38d2749428632885e8a12719441ab92f4a0ef423c6b8843b20ed423e21a842d1add138e27190698ae24b4a73fd15b05cd365e06080bf0dce0de2675c6e70dae0e642d44cc180ce45f464fcc9f086a10cc8474c9fa10610f48404c998b3a36ac2188da4906b42cc21d90c48ce710bc21a90bc8b3b10d421990ce89c703046758673106a167464f8433086a3264271908f220616b2271c429085e10d4651859d0046006427193010dae39fc6608143022133060608cc089c7328c06180c1016241f46ec84e309d1326641a8c9f086a10bc0328d971ff2083c64c4d97906a327c21a80651b2e3ece808820f20d13b7e763820f1d69365e6758835193e10d403280251b2e3f54a08820d1f31365e6758835193e10d403280251b2e50441088f809cff167ca0690929b2f083c41a4d0183ba0bac655d3250b9d328e9fb8ca2993f33ac33988350b3a019c0128c9f1c5a39fc655843b087a42bca08820d1f6532ae033941f2105327e0338c9f218a20d40338c9f0ce633ac65580651ffe420c2ce80c1004a365c1068fb5041e1fec7078d010c96330436b4d9780ce327c675883500ca3ffc0129411041a3ed264fc67319d620d46cb859f0852019c21d8c9f280e41dc0a193b52826030c05884e8993f20d421d867319d616742148067193e42cc656926f26021b5c76f93f521413b7e0338edf00ca400c1778866a603030c058932ca4df) (ReplayFast.packedGroup 6 0x1beaa7bd3a1205553d635785c10d2153ce537856514cd53ae345868729d553c64f894ef8aca27baa76ca2b0aca28b2a75c1fd0c2953a6346833ea9cf0b5c9ac54e589f2146481594e38772538602a8402a9bf041489f54dd94a215b453754dba9a644faa6cc35729ae165c2c483832756452aa6bc35721be51d4409858d21c6452aa6aca6b0ada2932a69c105205553462b68a26a99f29c42b68a52a99b27c42b689eaa99713e45fac05700a614725f5cbf50ad22faaa64c69305ae1aac34854c783a2092aa62c569148d530e52a856514ad1bee37d86b6a9830d5c89954bf83b244caa5ec5670ad629825f7c5670ade2fbaa5dc05708094a4e0ac9293068552e61668de705c952de3558311060952d62b58a06a9671f9440954b18b621a7487554af859a1a9433d4f258bc6177c1fd8f24a2af0d448ab54ada64a0baaa55c2d729531abc18453158d624c52a53c10712e14fce9f990de8a4b1ab420f8524a94b1a7435b409f809e027aa51c19d0b51528616682e4a93f0d248a0549d897a032aa4dc34905ae0d941a05499811e23a2a4bd497148e15b452b54978ade15ac5255495809e0262a49c2ab04e9515e1ab9456a923141c0aa855ea91f076490e548d87aa038292cd25910614a4e0ac9292a917448c19f817d02b14fce16693f2a913025413c54878b6a52163568690a9071a9c30a5481a8961ae2a3fc0c706f13a363c5869b1d1951f61a69140a8f703e408854798e7a16a2a3bc08f125d24b6047892c9223023c488547586ae50e2a39d4190bc551c60be8376a8df1344334546d859a0ba226fc4df019551ae34986e30dad51a62808034a8cf1a8c1ab86dca8cb1ab430a513b86aa474489d927a838f071c0dc85dea8c74ec461ecc3d105951862818034a8bf450c36e545d87da4cfaa2dc65122cd516607584eca8af1de489f515b8c2e456a9d8c6a12761515690e866b28a7082c2f55451a26e0baaa27c77505c951360838980a3eb47d41c2544b8c262052a24c03505be511e2818690a88b041c4b754438a06040a974d2e91aed510601081e8a3c705dc1d451418d26478a196c32d22824722413c8270d7150fe26e85a4a87b438ca1a543b87da1782861d0c321bd50e675c90dea86f0feca12c1e10bc130f640b91d098731a8c1ab9424986730e461986d9187950d632892f4a86705dc065519780be465aa18c10712f1230604788c0a85f1aa4348542d852a0b1aa15c6ad0c4d21d604788749247023c491542583e6340aa11c177034d507e3288f04a7eb1a6c34f8ae68e7f0a1439f515f8d46457a3c8c0d10f214076322901ca3db05a48f64edb81ae3b6a426c0d11099428635090a0a727036c9c951e580ea4792412c1731049443e06d910ea30703a48c14d718c8e35c267fc0f527e920d60308cfe8ce719cc41a537782de4dda9acc69726b1368606a8da0a5e703b4972521b85324bca110c28b0441208e01c88228383070490d4f6980ae3da222bc49d08ad39f60bf8e7c906705fc4194ca381ca328a0d5c0410355504e14d9102a69b191c9a652c7854a4b1aa06c3572295501e07380989c0705ec701480f80be203a3fec0cf0ff93d3e3218f4e998317d466054058dc64c2aa01c3152611155e0bf8556a1db0a7487653f780ee01e419653e389864f8615080caa783077412853a1820a0baa9cbc8170d6d4e5630b86c2a6d706dc100535d85ae0c1296cc1d90b954b260ea921ca56b0a5c103529f8fda1d62947c02f003a07a238cc7190006003c690528ba012101290dc2f90409460e1ce81a6a2fb06dc102517b8746139a866c5b70c86177a85dc0ab082d42ce96c863aa11f19bc96e86baa10b1a3c1845079a2e201c220ac3b1082941a6073809ca0a3130c801c1810b0940060d9936a9fa3014c08b4e2d8ace15bc52447f992ea25c429b897e8b3b16746d287f91b5516762ce8e2c9f77173c7d0d3490cd53da612a85d91ecb06e40f34f6189f2157a7adc17f02313d5634892471e9b170401a47018d361c0222bc3b308de115a7a1c37b06f20d241a24f398bf24e0a772d3e1041e414276dc16b025a3f249184e7d897615642c24e3f8c8a170c23186389bcf379c4e481d913b5379e0e881d513e5365e356860a9ae308cc13a4d038ca21b7441687830fde0bc433b85ea998f16c490e865124353306342867f0d16458c14b8202829f48640a74ca384b232660288096989f10dc23c804501aa127c1d893890f62468437a87cf07b214d426a491380ee03dc0b5918289c7468420843318346447c0d040e18d3a16c49ae86b6811f0194070808f09c60cc421a8eb5085210cc772842f1db63d341078ec68663041468284311a060cc49698d05020a167c09f8cf1026a20ea380c7010db521360208fd2908f041480448378df61aea419c55902b10e860b2883681c30e8404780e1086610d44198065201a330483488470b5a21346279064909b0194107900c908f023c10790cc90670e8427180e102520414423813f20d22134214808f086a10bc6518cc121764c046758832908f379c1d04833811e10cc21a80c100ca403c1079000874310a406180b109da138c070808f086610bc21a81050852326485b83a100ce14b406180bf10650e86032900d256a3eea070c4e3020a03841d08330906740ac2c243a1811e038421684310742362464c84e31982))) (q (ReplayFast.packedGroup 6 0x41b482b85e71fad593603380652c9716f4a3254c38c0e40ba663c6a1198d4e4e24f939299db049c67654bda97a530aa1bc64d286d3fee3248ffa9ae30d2c6b8534f8c8a4d3a979c44725e509de06882769797192c5e555718d561b8cab85275825649d28cac05f2329451e0b191469ae7059c6b953b380be4eca9e7c20d279d59263539394ac8f10e401f80709a4304b49c98433222e200400980051a41591603b93f8ac870afc15e80caac830154200563f81d6470275cceb90d6d58f614d92ecaacb5594af44e719ce235dc0948eceac7718ec8768614ac7357fc16256379a263be41068f02ac6b0d54a89563380fa020c24b563180fe020c2b1562f8ce636aab16c52b2bd614a2aebcff12bad58ae793868f1ed558a634386890205589e2dc83e90bb924de2b3856f126d1cfe069873eac4b178c2ef85b908012ba61aa8ae8ac4704cc0938cf8ac431ac4295561f8d1a1a14183561da30e1c12b0dc5710b5158660c08376ac2f1abc3084bcb8b76077c2ef4b7796ee2f2ab0acfdb041a35b2b09c2d72b9558469e886faaaa31ac4aa850119f8236ac1069010ac1f53e4904545f86aa517c8e4560d8af23b525cdc2cf2c0d2e465c88b9b0ad22e4a5c8c5650ada2e42a23c6ad288d582e03f8081068957de04195f6ac1306041a04f8b9f16406470582451f313e2e7c58241048e38127c5cdf504863e2a54ac35706aa2a52b03c355065158161a98ae6ac073fc49abc4ff26ad58069418560abff0a5414d863aabfb0a5411e55c38b6e177cae195fb80ae1772afcc2b3043136860228da0aabf1a340dd955e9c2b00bc70a5007a00e366c107905cabef0ee401a55f5abea3904674812d1c6157d6afa8d0502663a82afac1270252348a1e2c3c508d51de63bc82e4abe735dc81c820f1fc957c69e192d2abdf572c7b595ed8546080aaf5c4bf084d402e351900a96ef2eac1a98b76abd30d541c155e781ee0e828dfd4a1237e402aae2d5c51ce957963578ff10d212d66add8b5896830d545a055e3807601c29cfc0f302ca45e2856d0ad1a5a4e7c7bc55e183a2084aaefc1d1239157760c0852cabb702d40598376abaf1ac4a2355c38b6e18fc90885de9fe30b647f855a980ca0304ad452a980a24aa2856d5d72b853fc616d80349b0b41146c2820f1fe140be1528202970b40bc85683251e652d665c2835d16b157667f28fa9041a35daaebc21104163502aeacd792076574e1078fe8aba31ac428182db0d21573e2b895a4ab9b414490455cb8d620c22ae4cb9923922ca25a5d46716961b72ae2d5c51da5571e1aa8326ab8b04a46c155c39f9e4e7c6ad55c185c2491aadfc0db0e33018c38c55bd96fa0d745a855bb86ae2d2e1aa8b4aab731e0c41655b781f603f434855b582f20ddaad9c501079156c61898304ab5f0b3c1668b46a63f4c7c8e85573aae6519aad6c2b9275d56ae1aa9434ab5302fc1bb8302ab4f184c40255318d6e4744a984adb83e62b6a937d26f0d6d569661e9400a4530d9c9144bef8c8e447a5f5cbef17d5009e00c802700ce101c22555a3898a06142d655a19322150c5854987ab4214dc29d8986ab432afc2a18988ab3f120436b559d8d5a1832acdccab05c9566605a80b306f1565e0ea8ac6ab2b15c4a0655938d5e1832ac8c3570701563e0ea90d49783159c5e0558d8d2214ac97085f309cd55beab78252a2c34eac36e4bf38f861f325f6c6a70dc645825f4cbed0ace15a45f44bed97e615bc5f6558b87a24cf2ac4c4e109b2032aac3c3e50a314f4e9e985ca9e9b1ab434885bf8b7e3d32ac2c3e50a39209e34d8826ab070adc86d8599070956063b6879caaff0ad410c557da3ce1352869c7f30ebe434a99bd337100555ee0ec8a92aaf30ae4335557782523b1aabad40d2ae7450ca50545183ba5144128557186261b1aab7c7730fe555b6aae866ea4af495c337556b856e436cab4d55d0701559e9a4866ea2934524ab2d28505cd137e0f985ea89af135c26f55638796131aab0c1d9059a4f528edd1db0a51557e2ee805703c5557637e87a0aab714e4587555985722abaaabc6512a695556280841b0791554e15a866aaaa31404348554f856a423aaa6c6f70f61552e17d833ea1470d148518340aa930adc3354ab385722acaaa3c56b0ada2c5aaa2cb210ade2c62aa1c4ff0d21550640d87f10bd5365e2da8d96aa7f0a94100553d861e3daa6cbc41f1b2d2cae5958b20aa77007c0198400a62b1a5498a5539856e1beaa9bc6a30db92fde5fb8541137d54d615a950ea98f0ad4a635533856a092a681c6a31a052cae2b38b2aaa631a7459f530f80fa020c05780bd261d21160478844aa5f549419f552d804a072411a80ca96eb1a6c34f869d16e954ae2678668aa530d041a180812a49549e03f80810685549616e82df00694b0e03d92c2aa47134486d5521892e039c276551f856e0e028b7c10b22de0632a8ec2cb2a371a6c99755198d2a0b742dd8690aa2f418427651558c2e1b22278c4f10cf24552a8ac2cb05c9544e9d686dcaa230744172550fa5be4742a86c6510cd15176324945caa17519c1ab93aca2ab455428e51b1839646c2a28d4510edd54260e894a0aa0f19242f05505806a0b747aa550383ba53f634d94fcaa030fdc28c54ff87ee131aa7ed1d10eef43ac40a86770eed4f4e33a93d2a9f7512c35d54f986a2) (q (ReplayFast.packedGroup 6 0x1c3c01c808908da100c2da95b70af2369c34b83b708da100c0338f85006a5954185415f90f61b9c0c290090b5216b4b4a85790afe43c41db84b52236019c1be858701a2064c3a2870f0e8e466428b869702be153407880fb1d3a5634683454d830a0edc25a911b00ce015406880350baa05942a645d5876e019c02a803521e212d488d8f552caa444c9b78cf302865a1ca05454da36e001407b80872caa444c68582451a11057e02a80f902bd07d6b4a837d0b0e03440c987470fae466438381850dce40242d685a9096a145c02a86970a125a040fa8067076e446c878857f0af215146828165236e03c407b88ed00fe057ea82815e83eb03441be858703261d1c38396812d2a1f5c28485d50b8e07d435986292d1d07d6068837d0b0e064c3a387072d025a546d387d723421d0c0c280750a1215346828d951b36017c1da84a52d26104c13f85e52d2e26b48a9899703ea081c6a545d581a20df42c381930e8e1c1cb4096950fae061480485d512e25a5e0a18315148517564b8810502860c3c4ff89e9147e1a7c37385870d2e142435b968f102a17548ac935b2396284ab4ac37d0b0e03440c987470fae1c1c0c286e70b5a142421484492d025a3ab49cd051b2a366c0b284a50f815a3e2a28daa9b4f1b9c0c285a91b4e16b27e6d5b702213c4e8898e0e8e6303446c28ec90e623c4a7bdc039010e090c7e64d2f81a243b4908968f2d2234bc6938f811ef610d4b404d2f841e34bc67987311a115a467528f8f1de61cc47bb568f81a249dcb468d5d1a1a33e43988d3ead1b5a041068ee5086a3f52b45c663046e18eaa05c04324ee502c043566980aa04429f8c1c504793c3625d855926f13bfe0be833b02993a5e25d9378920b059409689049cbb10d47444d178a9e0562677c055085233bc687c6430c820ef42014cef885238247aa86430c8e17dc30284030066079c7728435202118b6214848b00aa03442c38cef2cfe017c0b281910e8a1d0c8d5862d1a1e0edc32184028c5b343474b8d0b0c6218b46888e5d1a2d3a5e121828104493a3e2ec96689a1f01542148d0f1d1e10d42ea968b080600cca084d0f9e1a343c107920d1dfd33be2148cef076e4fc474b567facfe344c0968e9287130e24b42568b9a263c441088ef8ad1321ec01a4ef5a2c658da747cf33086a3452687cd0f1dea08447864cef99de3a4c21a8e8ead0f0e5cb42c6d7091649e2b41c7090e9a1512b40c03900e159fe09c812f19dd23b60688d131d2600e40b2812d11da0642b3ec0b3018e13a2194c2d5065159ee0bf8156a85350a4b118cda9bbb01e403b8ddcacf3174cb3455c1806600c4ae0525382ca494a3d6c1650f5a494e929811a8f5b049c6df47178f5a1c5ab3bca6d12fa061c51856758dc616b2b39c5b50c2e177ab38c1bf053a0802b37c4f70a514eb6a1a82b9275959b651a8a71030e2602b35c29b247643fa9eac64327a94f4e17a966700be4a52934c2a5040d1dde3bb867127a51dde3bb86b683d7015c93481eaacd3015c0f5566785e20bd40b891b6accb12ec23546898d1e1a2429447df8aea052c8c387dea69319a49a485c8acc713f428c56618fe220bab2fc4690ab95976281852aacb7015cafb56598dc61b0a8dfc6a3237d44e635191392295466e0bb807f01d6466ab2bc64d0585005e1d9804b002d46060bc9180acab148c29081c4aca7458c102564f8bfe3a7ab0ec03b01ea035c0a5961d00e159360b98c9eab7f12ac9c454fd81020a740654de9894a0ed4208471b887611d438d472780761c9a1cac39507161b5a407c173024506ae0d58de9101d515607384b109060264010846aa85304cc0968e26a7ab16dc31d493992721e7296ec12d1d5546e60ec93d4a29b1c2403851438b7a3a5282bcf7d065139fe167951a92af0d5ca0688310f46165c1c14955a286472a4a9d40d275657a24a8c6a9123524fe1a9914c92731e248a64927a9be1472490c0e110a1241606b818b11db46e4038487d828e4712427c87d11da1aa4427892d20c215b449d48ed90fa1ab4427808f11da24ac830856d127123b634386ad10fa23b428c808f120a213c493856d1241249e1e5808f07ee038449449058d62030c05f92d3201216140828f1b07960fc448282cd1cfe5292482c0e111dd23b606180bf11b64b4c2c28f1b079623041f880e111a921f6427856b10f9233e96e86b68cf701943468685061113c68ac82cf09e219ea455c2d506a60bc2427c8cf127e023c493884f12a618644a881d927762554a7e8956909f4eec4aa893f109e193c34486af11da255c78283752a6a24141a888ab1d230d2c7484953927e019c03290570c2124fe42780c301821992427c84f285124562d8882b105a20bc3f687ef0dfa5152427c9152c9a254c4ab869d0d6e204c871881522b2023c49380650ca250d41a89535115656fc1ae88ed06060c3c467884f2396472408381050396076449f895107e2192c99685e0ab7f22ac482834920db3a5411994e89d2b191c74a4915ac9a245282bc0672751245648a82b901620304163895320ae593c0f893bb12aa189c34e84290d6e206c40986fd21c641b4adf8956aca30c34347852aab7f019c9d88651286a41647658d6b0cda05c425581312b7d593e4a98915057202c406082c700ca3f643288956a0db0ae403390530bce19aa82bc06700ca) (ReplayFast.packedGroup 6 0x1a0c36986970a1e232c59480cb28420d541a88aed04720cfab1ec4871c21582659c81d5152157f659781d51515575e15c8d34959f07640e88aceab3b19dc17251f1a3e226f29eec1d10d2a1a5c9ee558d8d2a1a4c3105567888e18a2a49d68300e1506e34a86930c51502e3d787d4a7bb076456453b7883e18824dec9bd026e04ac60449bda76e1a4c34b850f13794ede34b93b70a1e26429dbcda70d2a1a5c28789b8a4b7496c6f453ab8906039c25884e8a70f08cc9255265994a015c932474b8fb21d2a3d3c7af0f4d4dbe2438406a697123470853018e1e022297bc171193d4b7606d9646a4f31b2c93bc1950afe16a275cc69f1d71499634a86972549462e33e868102f614a28b7c6930d2e2972894ca5d020e27da82cc67d0d024f727c2c6af06193deeace9465083e18a27bac6471eab16f431d44df8d4a137a778d1d72bc13b3e07c88329d4f0d4c86c83810436524a74ec5631eb61572733c1dd0eed369e0ec87769ac7192c2ef4d59899a19ba6a9c43920993546aeb80349a7b130cb1e4d35aace173a697c4c3097635fa687c17f2c11343627f83c4903b33dc40e8d3a99ef33dc107820d1f3933de7c182111fad2ade55d9435156d33be1058d4c935b127c2519058932f06dc70748cf89ee588242ec6970dad20ee079816522dd1e1e1d98459270e0f6a3a2c4f71e4d1d0e804873180aa1462389c35d05aa0c9a2f1c6490bc51c3604082a12c7d18b635281f31155175686c83530f0d0e269d5934a85fb169407585a8844f07440ea8b3883eb233c337418f831e2b8c0e88a9a831f07640ea8a7e823b083c6ff4119807a01c2000d009000204941be85870d2e047411f911f0c96046440c808c8233034402180870e1a1c4c3b08749031e0584053816702c60594b3f80f902320c8c94b81f502723aec19d8ed283eb33f497b8cf6823b000408e81f50119064e9db8139025a3b3a08ec193023a000437381850b5216b42c3822708920bf2113c37d0086089c0e889e885fb161c1be81850dce16b42d480010326010c113824501da0bf4096812f25ce355a17ec2fd25ce33da17ec1391dd1089e068885910ba021c88687130e92063c0b3816519fa04e47694193823a00040c286e70b5a057c0c981f5011a091c4e882110892341a0fad0090002049402a8148832703448048001024a01541be858702ca063c3a2870f24ee02340a4ce15022104760c280d12012000409286e70b5a16a425a851706fa161c34b84290326052408e83b72236057c1138165031e1d140fa870f24ee0232113c429076e446c03781251a0a150c0fa808d048e082c4ef8cf52c9e471a0afc15f027204b4763415f82be33e20fad129222659e434841498852049425a805501a20df4b42968707120d240888f5b005e03c4b3f8163031e1d148c3814900de57f46a883251ad9064e0c280d12012000409286e70b5216b402a837d0b0e43bc2a785592cfe058c0c781110e8a03c48c3814a823b064c21486e7030a16a42d680d106fa161c08e86d509160ea42ea8181011a49dc3898749031e058cb3f80f91aa50236046813925b90476092805501a20df49ad8f5b022259fc0b1818f0e8a1c3c93b811c8327265c096815f825e359a08ec06f1c2a023669c812f19e500064d682270d2e447c373818501a240241be858703261d1c3a2870f1b4e5a540fa815f0b5a16a425a87430e0e4d6c7ad82fd0c5a023405a827f023a0e9404380390002058c68443a5810a3e2c1d28d2b086a3e4a1d2c243283610d47c3411d99de0792046c9ad044e1a5c37386d7223e0614068900906fa161c0c9874723321d143878da72d2a07d40af85ad0b5212d43a1870726b63d6c17e862d0a2e158c08e808d011e015431f83bd0b7a17144be810d2d11047602a8181070e050c088883f107600c4ac4830b080502362f2870f01a206141be83a51a1604740f285d90e620234686820f1ab134367bd8d3c8e631cc47eb408d84860232685c20704060bfc8b1411d81a25a44685824305020472685cef11d463dd48c549ad844e1a5c88f86e70dae0614068900906fa161c0c987470e8a1c3c6d3969503ea057c2d685a9096a1d0c383935b1eb60bf43168055135a0e1c6974cef87ee13a2000c075000200e43e08d33094a34d24d6c143074a044401791348dd700bc088462d8dce16b4076869726b616a425a8105079613a41fb839f028625b44b4897b059e0ce665582e885fb4d6c021808908da49e40218087047e49dc03a899705fa502c6868d631ac243b407b83b50dd634fa17ec245047e072c042968d21da3e2c21a9014844f057c0fa96951b4e0df42c380d103261d143879187030a1b9c80485ad0b5212d428b86970daa122c9809685075a0ea417e832306ca13a405785d5044e49dc4cb92c50c5a03e419c833b19de502a4cbcec719f210d47614227891612d402a8323230e145c06882271cce18b49628eab19e610d475345d580aa176c93242278646343c96a82270baa17dc29542278e1e46ac04380070072089c69442fd8dce16a436a86970b5a12d4b4283a9075a145c17e48ed8072021a2eac0850baa3e2a17ec48b096a0bf427445d59a7610d47db408d811a15362b489d685fb02d40c0837b05fa14aa0afc69702be5a541db81850dce40242d685a9096a446c878805501a20df42c381930e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b146e056fd8bfe080ab7dd2ad236d087e10f96e5a5b632eab63c12f1b9548662568dd0843f05840628cbb2d8e4bfc1019307040e36dc10f8dbb05da08446e88079051a36f46d88dbf2df60bec6ec92191b9236d4b7280db02ee4ab48ca56c79b62373c2fd8dd10bfe37142568cbb2d8e32ec05980c5040206dc6db82111b7a0b1cb7dccbb1b7e08446de839d071a48646da56c79b8a37442f2816105da048439a87b9082e1064036800f00264654149828d2d8e370210fcdb70422373c10f8dbcadef1cd43dc8416a433373c65d80d71b820584062805d2dee0bb49b59671040e36dc6dd85ff0bf637146e884ad253a1c1c90c8118adef373c65d80d71b82031461296f71b6e08446de821f1ba20a4cb7d8dc50bfe080c9838dbb1d3601e46e684af232d087e05980c50bf637ec1639307069a087ab7dc161052612b49d9919700f25be60078dbb0832179498356f79b9e32ec06b80c5036e4e0497f8dc50bca17ec6e884ad1a8e4a8c6e156f584aa0b12b79c2ed04015b1eb638dbaade30a141498dbd1ba203b425b9248a46b179491a56ef893a0ecc22c56ed893e1f3c8d093888e5f05c402f82ef001a46948c98753002207da006c00b001a1cbab75cdd1019202d425184ad095e37246e28dcd0846107c2de90b30af213b2b74c37f0e421e5c1768d9d253636c41918db3025a46540788156adcf17ec6e75171a2e24892b72cc25093e12846e28e9b1b995b8e0968db0adc305cc6d856df9b7e48346db56dd9b660c8c0ab529d80f20a2c8d2525185060a246de92511b75491e923929ca44f489c0c856db842236f2b6cc6671b795b5e1088cbaadab06fc0db834b043d5b4e1c68dbeada3199c6e456cf873a36fab66c4311b955b2e0b88db0ad9312b420b56c7ace25b1617d8dbea51b0bb46dd928d1b655b0e1078cbaad8305946d856bf842236dab5ed1a1082d4b1665d9219886a372a85bc6671ba13d662f383b1095a10626d1d1a724324b122f8c5f70be12e0e2228f3896932d246c58433216d2d26215842f1b452ab65b98bc906a62ea254bca9716ae0d745c14a9786ae0d545a44a95952a2a5c550835d15752a5654a8a9f06a62ab274dc5210a46458a68fcf591a3e04c474d4b7796b22dda86fd0df16e52d565aa835d170138860988137027238828dac0d72369448e1a591229baf5af412282411bad5af66e982431d495aee7f88f6aad73259c4ea810713913a06b5c8e8108ea3722b5cc47908de371ab5bd117002d1f8e34a87e2ad6b1cb48d58220ad6705940905207819e481ab58c04d022d4dbe02886950d2e4dbab57c7cd0f861162b56c055022d4dbe1dc936ead57232c65a56a9a60e4c0c13d56a786423daab52d17927665a8e00984109f573eac7f4820d1af1448e891817d067d5a860ca85a89c1b25f452d810713e90476706811d199d4dfe9bf8d24ad3f51344fc555faabe0792a41c5bd29055a761aa8357168d5a6e07f815696830d5c5a04b9996d22e641a98bbead33007c0198404a90b13dca4256978886177276cc07f01061584440807d005a006c8838ed8927b020c040807f068e1a3c2b149378c920fdcb194935926e24f42b4893487130e24a06569587e2131ab00c0bd0172020c03f9600ad2709141218e46ac170d24b0550c98c8e4322ab2c2cf2ac95a4634a968f8c96447aa0ed1a11bd14c3e324930f07da58ca661c2d72c1532fe661941d197e0904662541d848609146955335817a02ec0418081266934a6040807f1a51353e040807f06960d0a694c3490685330e6618d29048e353a792c6491e490ba6a0e82e8a8970764a2591d0ad1b00cc01882e0ad1319242ee532d87ee4cb47fd5687943615ac50b568580621414b3dc5632cf61572b3fca35286a28c2b1fc34b04b20a641a2817d0195509652e856b14dd4f7e2b58a58a7bb28642b38a16a76f28642b28a1aa6470d2c932822f2a5d499601a81552a5147c62b68a1a85bf16dc018823305be3a541859123097a0554235518b8102020c18551838c960ff4a12516f84660d2c6b8916184f6039404c50598b76077c7fd4bfd867a1a425fdc35522c257a249cc355127257a25ddc6950d2e31fc91e8c80928730844a18cb0972f12f496a49bd886610e49328cac928710cc65648cb937a04140a088cb23e2250c8c59182964f1074295494392862c9c34a867d0d261a049db852a96cf036c06c8c84928747c44de8943024a1a4c6108c47191200ec07980d9172d2c9ea0d8c21007626f48f8869311962c9c4a18125188e03cc5b38cb101b62e5e038870303ae4bdc08f8c9d05da0e3c18c4b678cfa1a04294852b097e51624a1c8cb23e219f434084290a5614a425f8943184210f4a2c8cb0965303cc08f4b278d2a1a4c3148c9692871a5434993de919719f434085290ae214ac25f88cb23e226f482c819b032a067434a86830da61a4c34b850f164e2ca44a18bfb17762ff4065931f2aea50845cb8b6706a20cfc14e830c965326f48f8819d032a066c82c88cb0cfa1a04294852b097e15c42878b270eee143c8b74b278d2a1a4c34b8b2703b22fea593d3dd0d2a1a0c369869703b2250c5dd8bfd019650841a88355172e08ac19f4afd83b229da576c69f2645232e8f889bd20b2066c0ca819d0d2e232c2878afc91971a4c34b88cb0a1e2c9a465c67d0d0214a42b8852b097e) (ReplayFast.packedGroup 6 0x49241778db898f31f246d88023005245346e68c7902ca05c46da8dc1243636f43338e091ba131e60188cbb25b65bec6d880f1236e31e488b84a30e123744b238dc31706373a8a6d6fb1b6205cc2508cbb18f300c43e48427085236c422d80f125b646dc8bc9117000645323e4cdb108b603c424d84bf097212cc6e68dc71b9205cc03d96fb2dca45e210fcdb108b603c410f849b097e12e42598dcd1b8e37240b9807b2df6464a10fccbb0f9236f4018821f084e083cb8147c98f923724018821f084e008c014816118f203b44058f59249a5baa3e4c031043e109c2f2845b2df6372c65d91a9234e4b6c21e8dbd0e66445c3e481ed0e1236e4a21c071000f001c0fb51a9a34e445c96d870926ee5c3210fd1a9222e1c2465d821f1b721f246de92511b924b6c9bbd7012c8e370cb278dce8f9300bc0b08c79052e1f2210fccbb2352445c384820f043e36f40528c78843f373c223844525b6087c6e451a99976469e6d880f125b6047a63ccdb100be116c0788031234e0a5c14c82951b7237046dd817100f246a48d296fb1b9231e4928c4471b9d31e621385e518f245ce8b99000a34f36c422d80f10062008c0148161184a032c06680e9197636d409681650236465488b807700061c246d9807101fe040421485fd1b9d1f268b88dd10c0e080a3d6c45b01e200bc8c982ed04091e4e10482ed234d1d063c98dbe8c13008c0148161019a5bec06584b71b91180630086090d21116e22d827f005e080422d87411ba20a4cb7f474188b609fc01796e70405116e6dc82891b760a3c6e0845b067600c40148023003a5494a21445b9b720a0c6de8161005209fc22d828f1b82008c06582891b760a446e8802f184a44d431982bf2ba20dc222dc0231b7249446e482831b7a0a3c6e082911ba2028c13f80f102c2130c6e6845b06f646041bb82ed1b6a0df41c685930f5a36c222dc2911ba212f46e384c11b8a0ed42618dcd051236ec1478dc1015603c4191833b1b66154c9bb87410f92116a928c2911ba2058425b9250a3f301742c784a12df61f043e5910523f211b487e854f01595c566128e9b1b9a070c6e881bf1b760a3403c84a32df65c54b278dc3197601746d892db02e645b4b235717894613146e38e8123f20eccb57571589721902b89c6211b9d45c625184ad095237246e28dc70106202a3ffc171025a1ffc8b89711adf620a641480708fff05c402f96fb00060024002803d023636dc39a919926061ee42f287ff1b8a181c6e8970989460a4c8d256cb80c236ec03c87030f824806b658dc0906b1c0c3d7870508521e4c22384491b8237146e1828f07625c246dd81b3106a03c4900829b1ba212b42f38412a4035c246dd87931b821c0c3b08161075e08fc90082212db95c3e0ab8db2ae130a54b8456a38ae214b291ac4d508da470487e51f9adf613146e38e81093a13528e0c54f0ae93d6614d91c08c1f0ec4256842d0bca104c3dc870b007e1d5c6da8f591b72183c82fd6c31b793d6601f83b1095a10b42f284130f721c2c7ac8dbd01b24b6c0384f59885a00fc3ab91f91b691d5e06b813900e1183e2f2840b0c9e32ec0768c251b72183c148820d1b7e36dc3c9910325de09a412a82651b8203246dd90fb036613b42248db11b860bbc0fb87571eb11c7638e817502d237046da96d320bd1c7621996fb095a018c146807924ce1c8c88b87b9246a1c742f38db9256a0bb46d896a3101d1c7603c828d095a018cb7d871ca46b018cb7d87230f7248d2b85c28d04455c1e2f297071b720a5c95a82c7058a0d34b54864b0c420c446df57078bca179c9198dd0a7674ecc20857039b7247b62ff8dcea24307b48004829887a372a10fd6471b8505866e5821f1b7244846e48161094237340c08dc11b620bbc0bd8db502fe4ab4b7d859b025e5c1c9294161a2423724b7d81611b6a20a46e0817d030236c49568dcd2d8e47b46e54829a2423724b7d88292e0636c2b83c0b3018a0df41bf82c71b795c0e10f8db922423724b7d828f0e5d05868908dc92df6087c6dc816102ee05e465d8db11b664ab46e08077051e0bbc96d9194adf7036c65d4829997620a410f81f11b7120a62f288291b8a031cb7d8dc31d3e373ab7dd2db2242372410f8db900c20584b23870303e6075c3e0800b023636c29fcc42b20b520a66d88dcb2242372424f821f1b724fe46da817702f232ec6d98dc101b620a29fcd1211b9210c424f80df0b3604bc9fc87350fa21f6426a856f0a894fe6097821f1b725accb7d9702a24332ec8908dc102f205f46da8db1255a4fe488b8800a7f3373c8908dc103023734b838db102fa4ab40bc8db501ae5c449fc8dc52e1e36cc03b821f1b7201840b0820d1b6e5c2c933570f895e129c6e8970f1b8d5c2e10f8db9018a0a24141970aa7f344846e0817d1b6601dc0bc8db501ae06046e68db12e0e087c6dc80c50956083c9fc8dbd051236ec10697091b6d5c4621484491b8600fc83c8766a24344846d8570f877e3ce2b86c20f1b71448696d821f1b720bbc0b08121043e36e4177828f02c2031c0628733222e1e5c0f6820d041e36dc6de8dbf075e3764881825506fa36d46dd836101ae01e40d990012242179487f8dd0ae1736ec6de970984aa0ebab83c1792dc636d2b82c47f09d15c0e1778dc0ae03036465d56fb82c205f4b7d8db0adff)) (q (ReplayFast.packedGroup 6 0x3734b7d8cbb00ba01e414481b32da637040ba91bc86c31c746dc82bd0bca373c65d862306c237142f38dd1041a36dc12a90ff097a0c2a1b0c5e50e3a36e44058dc902c242343e484bf06c213046e843619b9a371c24e807b2df60df465d805d05225b4c6e086d902ea1c843cb81f306c11f2603387c90195202e2f28dcf02c20dec6e885e71b8a12cc40584470f9300b4213471d8bca0a5c9819307256a1c746e48dd9058a0d3413d864b22a65c4a38ec5e51b9e4c1c6dd81611d36374414b935f0f92371465d871d2e0e373274dc2971bf60b1c1a686472d511f2614b8cbb0f1e1f2272ed16304050e4e1c98db49b3b36f46db8c79852a5bd25c1c2c5047e5c2a412c82502ad20d624f8165025e10c441a800f2d4920d6097843102ca4eca400c49f08564ae23ffcdd1097a371c2618dcd2d9a0ed403d80632df6126c0df8dbb05025b848c2478f8f1e13046e787b3ae2a5bf23c7c7b302c24d7a397c161097e1cbc14b87b326bd1cbe25f8c251b7a3a6c6d892db26ee1c0c0eb820504060bb4151812102e237020a7cdbf0f1e36f414580792dc6035c176872f1b6237248cb80ed052e058424d91712492053c6e8478f851601e4b7196c101ae0bb4032805d001a05841088dcf1b6e5ba40db849b0f1e20d403888011b86015c3ff4835893601940068037007e370c3ffd5f72c9e371c2528dc48f1f0dfc38187ff0f1e20961918d9c900310ec6e547ff801a0584381878f25365c3a3d9d2b501d236d40768dc90f5b36fc397c2ed05f636c43ff8dc08c6712b414397010c6636ec03c83011b9610d49068dc11b624b6c0b896a48c674c1c18046098b6e1782302cdbb02ce4a722d1c5f91d3e3ce430f83c30c8617821bdcdcf0b4632ec1bd8dbd096e5c3405a85fb0cc9168e6e7837b1b7a12dc0b083010a5f0a942fd935e88b70edc5c1437b9b9e12dc61280ed05360dec22d84e91b7e03b46ec839f0c9a0b1222dc5fb1b7232ec21484491b96370c01f8dbf282636d43ab8835078308346db437b896e43fa10fd6cf1b690826323827c824703b47ac40a9997602a40918dbd00ca36e46df80c1016230941068db7058a09a42d140a9829e0584054829b24c5053e006802b003600b40418dc71b9e12946e285f9088e4e12091c0652e1902a66da8cbb1b7a048c09680a50152126c1078db9029e37041bf821f05da08242c392530322372c33280050e8e181c2fd87071b8a39743ab420985da36d41bf8cbb024602a424d8161184a16141048db3244a1ccc3cb929b1b7618cc9ab82f91b7d087e65d812326d65afa104cc25043d053e6da8cbb041e36e40918c250412053c10fce7d1b8e12946e286071d36080a0a7c16102464ab46d9814f06465b141bd420989360584ac48e090c0e18146e284a51b8e3434295414f815241442a7814f1001048e152970c801b058401480230062087c6e2910d1b66003424d84ad0956129424f8dd11b9a371c6e4855908d639f4ac482a50536040682f8db8801b0f046e881011b7200346e680230052048c6da8d3d20bd048e09183c11ba2469c0068dcd041236c422d80f102ca46a21e0c00d1b9a048c104910d1b66087c6e28db100460f046de926b1b9214bc6da8d21197514be091800d1b9a0f046de8db1020236e4104845b043e37142f3860887830404180d6c31b71048e0808db9043e37146d8845b02460c046e885e70e5e370414c905e824703240808db9001a373410f8dc51b6203c405096fb2e0237246de8c7905360a540918dd11b761ccc2f39120860304046dc8db108b603c415382a11b8236ec0b882ef0f650406180910d1b66040407f8c250d5a0f02180c301052e36f4b808db1054637040b8829d1b7601e43d64301a21a36cc0808031003a008c014802f184a080410183012bc90f0634883018bea373a104c0230052058406696fb019612d46e4400d805e00346dc83c105465bcc0068db907820a8c6d88173043e37148868db3020203fc22d80f1005e309440787350f7214bc8c9807900f6003c6dd8dc708321794104863706021a42297c02f10490f060068db9005e0f0429797011b7a0a5c412c8250bca080a297cdc10a5e087c6e280f11b620f0440787350f7246640068db902e644346d980ff00be116c0179193253a003c6dd8419053a17947b582088a5f087c6e280f11b620f0440787350f7246640068db902e6017c22d852f23264a74b7c452fa21a36cc0808c252e0236f414b8d0b0bca20921e0c00d1b720bb410f8571221a36cc080802f0a5e0812006cdb1001a0bbc8a68dc0801b5b0c6de821f1b8a0f046e885e722e636c40b9845b01e220940069192a29b5b0c6de821f1b8a0f046e885e722e60584176914d1b7d45ce6d880f1052a0a646dd8dc105de45cc40746098e5e37046df838d23d10f06b618dbd1b6205cc22d80f102c20a6c30491a722f2464c8f6812505de36d46e08393078147b6b618dbd053618246d8817308b603c48d4d6c722f1469e03c807b1b7618d46e3510d828e58a410f965c904b087c6e28db101e2008c0148161019a5bec0658dc9096a12c46e688251b8d1f262598dc8843f36c410f87c91b7236fc1778dc119760bb40b0910d2d8636f48a6c38d06f1443614c820f1b791f268f687c898f336c4011802902c244323e4c0310f92109c63c92511b91443688680ed1b82) (q (ReplayFast.packedGroup 6 0x36ec0df807b1b8e00b4058965b1b6e096cb6b8dbc80070af4005800305da36c40b8802d019a32ec10f8dbd01da03a46e48db5087204b49828070843f0af403b8db300f236ec00582ed1b6205c40168cbb001a058410f92cf1b6a04b408d87330f2e209210fcdcf043e4c1a15ec2ed1b6205c401680cd016a32ec02e91a52342466417f825b057a36f46e182111b9e36dc9c092ff1b8a179440042ff9b6200b40668cbb00ba00340b08dc9259e03b46da8dbd24625b746b942bd997600b405880af001a309412d8dbd1b7e0be417f96bf052b06dc923425b805a32ec074825a84530bb46d88dc102e200b406680b719760174b72820d041e36dc6e78dbd01da3724008c1fb0f8246948ca87030ea60014008964700e207dc6e184330bca3a7c6e241fb805a03b46e48db1019a32ec03c800b1b76046c7b491171b861c24b2341a984aa0b0a0a7c4b1083100b60a78301029e00b41528dd12da200b41528dd1029e32ec0d482111b6e373c6df8447089237146e58dc30c1e18ca0d4cdcf029e30940d48dc50bfe139c1e181fb22fa55440e08dbe83f75afc65d41a9997606a401682a51ba2053c1088db70c6636fa0d4c02d054a37440a781fb197608446db8dbf2546370c3078dca805b01940a79701197601740b081a91b9246746e3807b005a371425283b504220dec6db8dbf1ba24bfc90682870bca37046d881710df100b60d48dc900ca058425980cb005a373c2ff844709cd06a66e7814f0352087e2fd90b6835306a46e2814f05560584b6c82030ffe4d7a0d4c7b30bfe0584260935e829f32ec6de8dcf029e087c6e481a91b720a5c2ff878e8353087c6e48dbd029e019c0b083c10352128c24e8dd11b8e0a6c04180ca83530f046de814f00ce05840d48dd1053621ec06541a99b7a06a414a8dbb0512087c6e496fb197601742098079234a1d4c80087210ed21c8c3cc81b3057a0a6432f822906ba3702209cdbf1b7a4a1c90043c1852a36ec0d982891976087c6e496fb1b7a053c02e80c9093612fc2608dcd1ba25b8415ec0790e421da45c14295997608346ce421f9b7a05846e7814f09660a546dc821f00ce49346dd81b3088e13b41bd8dd125e606a41619657047e0af43a88361a3565c2a15ec2c3197608348008db705da09946df946b06310a5614b85ff26bd087e6e7814f0966111c612839f06f637440b08067249a36ec14692f308da06a40d982c505320d846e084810916371c6e184a9076611643e287c70ea61da43d4900104520d7432f414f8352373c6e2814f057a0dec6e88295043e13a41e0846d095a32ec1b084810916371c6e1842f08b2493c20943c1876a0ec46e384191b85087e2248dc3076232ec2248dc3007e372c21484ad08261ee4385821e873f13a43b184ec852b1f246e782bd029e371465d839f1b8e10646e1842f1b8a373c0a782bd073e371c20c8dc307620dec6e884ad035232ec02e841323421d041e082c71b8236d414a80d70c09106622497048783371415e837b1ba212b46e7814f035232ec612820d0e820b0c6db8dc104d2099487d84ed0892372c6e18db107620bbc0b8841922324bea1cfcdc5057a0dec6e884ad03520ed496284130f6246ac16382c3052a08fc6dd81b32e150af60a78dc5035205846e483c11b8e14bc6dd8081249236e438e8db119760af4887828f073d0af60b28171057914be6e281a91b921e1c2978db90db236c2297c21b0782053c6e78161198214bc32047878782371c6e28dc90f0e1f268f08db88f0f06a465d92370f6246ac0d98289221e497c6e892012e160a6490f43c19b8a372424f8cbb08665bec0a781a900ba0f0438e8dbb058e0a646e092012d7a4a7238ec161274a49321e0c14f02c2020c9248db91b8a06a41e08dd11b621b6431a8dba8db3127c65d96fb00ba36fc1c68dc124020bbc94e875320010f0624f8cbb08665bec0d4805d052208346db8dbf073a0e346da8dc102ce31e46dd96cb253a468420980092dc601c21cfd6d31b810e4eb38880904f5096e3d68db4829f0324162849b019232ec02e800d02c208fc1c982c704b609a46dd8db700f206c41068db91b7e440c1c68db51b82035c0b3814f05161c848ec87692daa0884b87439381920b1c1b0cc25073e36fa15ec3931b8106a638e8db90bca373c15e925f1ba2179c6e281a9211a0d846e492f321e2204416143619b9e0af492f8dd10e3a36e42f38dc50bca06a48468dc719760d846e18e9f01920b1a1b0c4c5095200fc21c8e810f0e171c31141a988521c746dc8dcf057a497c6e88291088e11146e48dc306c20584033924d197600fc6e496fb1b961c746dc84a30352020c065829925b65b2c03841a99b92128cb7d8cbb02c2371c74097170766161c2cd84591b6a1f140d48707024a591a1b0c4bf097237346e3807b0f910af638e8db90bca373c65d82bd1bf60b146e880c904fe0a6414a85e71b8a3a7c6e1803f06c2188c846830a86c3373c65d8429088e37246e596fb09465b2c10fc757043d0af638e8db91b9e32ec02e8161057a202c6e496fb06c20f046e28067088a370c01f86d91b7601e414481b30f92373425f80cb00fe020c6d98dc7093a0ecc4898db08f9311146e18dcb085232ecb7091f88db3019c0b0841d24990f0638e8db9057a202c6e4823f1b9e32ec24f97070db236ec12a83c08db3) (ReplayFast.packedGroup 6 0x2a5c5565367909e4f0a9afc5fd0a554d2eb06857928f14d267ad86ed0b4d1e1651e878514954d16086810f006942c60b190b09b97058c6e5483581be20d2999c12f2d6548960b29224a64b1a5ca42446188c25a12677c21119dd46d60b291b48e7f05b439f5305894a4fea981c46f2ddd4bce37394a2a1331b9484c47c786261f1a978c49f27f13b460768ed0a5d71704b4541bd837a59e296fc0cf2d01460614c9180a5b704acb2652cf80ca53f2962c6e3287d3d163218f449bbb01d46ee52bf89ee1d0a95cc0e726954ab616e952ca4eb03cc93a529d85b253d294dc6e726cd4a3631c863f09824f82944c0e31c2148ae221922aa29f014c8a750b181a20632857c29725d94216088811300aa3c6a476c24311d9364e02883b9090e100a6c3c4b12e092d2634390848cbf197c5a48435086210b46c4465f8cbe361c21d84371b25361e857843d1b0d197e32f90b0a1034fbc84052878dc6169293bc2a3040d49be3c182f0a4d7171c310525f86ba516a19ec64d067a5224a9252558ca2375a929c29103ed494630d9344a48f193cad25231821e0fcc28e521fa60e0cfa90cc1fd039141fea0682b920fe20ba900c4c52ce947e635089158ca224549d851eda5be1ada8f5c65106e9478615c9256a1331a9c84c51d98c9a3b3226fc5b109bd46f627b91690a3143068ee95e88cbf197c86051a98c3644228d3d4cb257d465630b9342a3271ab42954811856a20428c2c5b12762598485051738c7e18e415086649baf4cdc334460f8ca2183a6eac079237936f66de8dd71ba945c627c85790eaa0ee42935169a1e616928a6d68d0745448611d81c8a21b0764a5692d8a16f0c1c18482a31cb941d615c9254a0bf50f43f5505189ee402428c805508060edc295501fa28a0bc253fca8f187229fa7b4c1f31f9d3d663ac879d04260e040f793d08c13190c3044f3f8d3a49ba38bc04507b21c5c0444f3583ba3c663f691592b3a172a75bc5af0ce24ccc31d4ea385061a2c8024e7186aa4544413881f0b1a39c274dc51b020a165cab24e8186aa1a6c71786df104e20c42cb8e718f4657a2714d139105620c48ac87890f4638a48e54e2f8ae2163476a8147127138a6af492d12c0d2ef65de89a11bf70c4c9854dd1861e572a6e7c08f125a0dd44974d21893e34826e6c1650319372e099961c9b93041c5144dc7859e566a6e2c4f908ca3a7428e4dc38b6e0a0c324860904b74d3c027825f04b537062fd92689b7f0fb42f14dbd810a375c75182471d6d0d8e05a83629b7700bc019953b1e4a10126dcc0e3013936de373935a9b6b12ac2c88411281615126d9c35306ba2ed26d8c4b108d5367607a8726843b06cc10e82209b2b03f4a344d73869608cc16f948a9a3f191ca3e4d1b809a501a68cc0f902ee056267dc0e31983013404c4cbb856e094a63cc63f04f612f49bd4c258c8a4ffa5c1c033047a0a8471f491383b21ecc17548298b8a0a0a412c825105234741068f3e905308441058d1a904b3cdc68c820f1e6920463288fa12591202eab785ca9013191c119834b04f51ffe983830c8f931adc15c91fc8f8f1aac36447c587f214723d9d3250b991eb628084230a551ea636792768f3315fc2964797a0ea407c1928f188f1f0ad4af047878d3629a23b1d5690cd51d0620f852c8e5f00c401081108e47020c03282a529391c8604184bb25d51c7626e8498874f0d241d346f99ce21be4714813719f51be6098812b19b91b66817863a8cbf2d2421c8d948c671934274460f8b624d2214ac0650529064e0c98d1e8c0b0924297d28905c9120632585e088331a1c75444138c9e4f521e1c713238a088c8f5814a87830d5ca8f437b84221102180c647046618fa17fd34f07ca0af601a85c504760a0e2328ff484b7025c07384ee8453125c10fc0e7012d080642795f083f712840ba87c082c30a9c978410181f20562055c0df1c5d02a633284bd0c7d00b6072825925cd0046241809c801b117c005c6451afd001609f83168007000c65d80051b720a0c1478289041a36f46e08dbb1b6e36fc1c681a8800b00146da8003015600b40578cbb02c2002c6e082852de236f46e487ad0019002e00180ab0015001601680e91b7a000c1428dc1050636e4b6b96de8007001400180111b8a00b405b80b502c245c46e88dcf0bf243fa002c003020200b465d80051b6e087c0088dc5197612842518dcd1ba2181c39740119b6200b424f84ad095637249678dd101523732002c1b7005a02d41018dcf270217ec90c8dc48007000c0028db900175b146d8802d019a02d465d820722d236dc1088dbd1b9e03b407485ff1b9236d46908dc4800b000c6d8802d019a32ec02e820f041a36f46e78db71b7e03b4074838d1b9236d4096816500221f04381800b000a45e2008cdb1005a03a46da8165197604b403c8077251a07ea005c02d019a20a465d40039b6200b406680b7197601746e08171001636f407680e91b9236d409680031b720bbc1068dcf002236da001c00b1b7a000c6e0800d997620246db803d005a36c40748db5025a03b46e48171019a0174b388dbb253a1c1cb88400b800632ec108820f001636dc0db8db8801700b405a8cbb041e08046dc40039b8200b40588cbb001a08a46dc82bd00f201ec6dd8dc7037e000c6e1965b1b6e002c10fcdc901da5b6a005c00d00f2)))) (q (q (ReplayFast.packedGroup 6 0x3fc495c869104e6174c40c431b86961174427857f02b615f42b886cf0da60d3476a8c3d0b0e0c6c2d6833109ee146495f9009020a4ee4088802901f6368c8e587750efa456487191b3103e1e748a88edb14661aa48e393f920ae56da76dc355281a2e6caf48d831db63b4a6d1ca111e7e3d7c7768da31d413cfe79f8d83025a3b4a79fc37f06ae057c4fd92631c631ac414b830c8663044c19893dd022624fc1aa8e750266360a198cf5f1c824f741aa8dc886370d2c22e884f0afe15c436786d3069a3b5436a81850b3e0cc4074831b27ba24fcaf483550f3642a482190e30cce1b8218dc1850afa13dc28c92bf2012041408880fb1e7e4fe44a286b11c620c6c4fd8a1106ae41ca79fc4f7030a15c436986cf0a461a4482b87f51c62284451094750e0219444fd943d143d38c616795652a3628ca427c6cf0da60d341a5845d1daa30f436a884f0b4a0bf42d48185066205e42968e81022638c449f840b098a4304af483552aca2f143cf8ed3020e471c3dd8129088e10fc51c4e319422504c7188e751c72368e1ab8da29dab29a451182cf1daa15f42b38a5f09ee146495f9009020a044417380fb0efa207c79f8691128a415c3fa86bb14f9415e2f98e9e9e7f1a6435486b914f93b562d2856714be3a0627b90f30a3130f64bb896d13023a0435491c7187a13dc26390091d374fe495f85290e5e111408884bf01f617f2740c96f12fe39fe86093811c5f0614b0d4e2992ee30f62b38974978b299c2b38a5c96b327bc516c56713d924fe51585418ace28a222ec5412c1a15e422e884f8da61b3c36a82fd0b5205dc198445d869a0d2c22e8541109e1b3cb0685790eaa13fc36a96a1280e14a42d282fd0b524b4c885852d02ae1ab4879919b003a423411695ff0132111c13985dd039628cc51894b1145d21f6894897e909f1b3c1a58541109e58342bc875508ba13fc36a94070a523c9c2d285a925a6442c29686990d5a1314879919b030a423411684470c761774327887d14fa56ec6eb487d90fa297c5298a77291a29ea43ecbfb1e7e287a427d34b201115061a6834b08ba13fc2a086ad0d6228b45ac893f109e21f45e28c3d29b227ea61ece9b1ce12f16a56853d0a320f2c4fa89e901c25a544f9487d909e24fc1a6834b08ba15043588a2d16b228444fe937710f9213e49f834d069611742a086b1145a2d64356884f143524fe538834d146a0d341a5854f08ba150434c86b1145a2d6449f94a314452db6b028af6927f27e451a8a23141e0b3ca679061148a14f4743893f28724b449884b5994fa153c5ac8c3d16662e8c5e28b6d2b5e38a42b88ed52012051c0829056987b27dc519854f1cfe38bc5104a2d88ba0d341a58a2d291230f4a12856b142e3a045144c3d93ee4ffc29989ec945b0d2c50d85410d621174356948914de213e536941f140d15065169489145a11741a6834b14fa213c27f902b020a421407d852b146a29c44fc8a2313020b3c2a09149265e0d44a51869d287a29ea427c34d069611748f7928109fe157c5168a7d20124d9c082884f146a0d2c53889f91446283c8e594a3059e1a7c8ac932f0b2e4a9a516d1ef08ba0d345168c3d146539fe51089f71c522832427d02b09fe146402a83b92c621b4cb0186cf0b8a213a61ed28109fe30f4369834b08ba157c2b88a210a320ee4815810506aa153c36794dd20c229bc4fb82cf1c52452450693fb12fd30f622e9424945b0d3461e9479187a0d341a58a1129a628b461e834d1cfe4dde29e94d120c2289273fcc3d069a39fc4f34a2d869a28b461ec4ff23de157c2b8834d069653f4a958c3d26ed54aea7e834b13ca5214a6689ed20c227a429e8e70a9fb47bc940834b29fa15b47408465142953f627f91ef0abe15c4a7e93fd059e4e04415915905ce0414287902b14ad53f61a591ef250247c42328b92a3df0d2c0a394d70ae23d6ca7e952b069a0d2ca9689f1143628b49fe91ef173554b6a96902b28f154b62b5952d205627b2a96ce8120565a1aa95c34b29ae3d6c538856b2056297aa7ec34b29ae3d6c22e902b2849535e27f8528a7ff27dca5689f89d1b1b4c9ff493f9d1a1a7c35c88150f12535c511893f1469535e8e294d714213a364fd8a0f1d1a27f2a7ac353065152b64f28e7113cd528e1aa8353141d117622e949d8d524f4627f85790a5111761a5845d27a1522e328952aa7a31b3ca4b86a909fe131c80487f527a24fe474e90510972107c74f462d8c5a29ea22ec6a90d9e117436154858ad627c2a2dd48528f111761a5845ca6bf1a3485b445da8b6117423086a909fe1b4c9f08583200a5a6c9af53e189fe4f82a44ca5f0ad629c2a2dc45d0d521b3c94c945b0fe952161aa9686a8f328a42b58a2ca8b713fc232945b0a5551a61aa93aca8b71b5474f844709213a367468b9aa87b1b4c300830ca18343048a8487d8d460d7441386b90ae2205476a878910f9504e50b810712d94f869f0855c9c530d4c16a8e292819501e23087550af2169426e93e0a7ff180418453fb89fe402442788cf1d3a4a7484653f98d5214aa9f7c28f05163f1a427c4ff2c6240249a59345109e4f129f0c4ff0a4d4f46b4a84ff0d52131c80487f507d23a7430b85272bd614aa9c2c2f706e525564aa93fca7030d54413537795de2c049fe8b34955b59f40ab45abac1a15e437685aa952f) (q (ReplayFast.packedGroup 6 0x56a41e6918106ee3c8415195cb05b65ac47e88272879b04ec369961f0606574496781172d623f4400d90af04e5099622e834b04c740249ee421d86361b3c00b85ad030a16942be8571069611743d4815b024a0d343698373043a471ca02813b201209941318571079a15d450783531e3a42a47698d83256e036c01d91170e124e4c03892dd213e10a484d85211d3e0edc30b85fd258210122bac3552bd23c748548ed31b061e743cd807701ea213c06d878921c61b8436f84a30cea45e41468326879b348c73a426582b6099412b83cd16a6159c5a843cd86ba3c748548d8306ba1a8c16a91390dbe03dc0b592b7105620b488b87890f061c249c9832705e24b7484f821b0512083484d845b20ae4acc9618fad04df015c2ec923c84cb2df42b38b7e843b1b3c1b985ad030a16942b8821d1422098e4fd8389144508760c2821d04c60d4ca1c895314f9098e10e8a0f2702283210ec9fd043a04ec804825722be28ca12bcbc30ace2efa10ecd2320e501ae6919260802f0d2c22e831b0f52056c00b8f1700d6095c1a5845d06361ea40ad80171e1609941a6823f04c60bb41379181043909be7498ef903620494776920302ca3c74090828b0e5a46ac11142638696117418d87a902b6005c035826b1bc6099477c8043024a161c1a6823f06e63c7410e8eed02ce1e4210ec01706360d2c22e87a902b601ac12b8f0b1e3a0a2c1358ddd1bc603b4092834d1c0604ec9698f311c723a4c296910b1be6344c97b805f0e7e033c8cc821d1e51097608b814080d70d2c22e831b0f52056c00b806b1d261b3c1768f11024a1b4c68980d904223be4138825d04c6378c785817102421cb438788ec84c73c5c78e82fb0443083c781406b86360d2c22e87a902b6005c0358f10843b129c8d2406b9a2608441078ef91e0609749b582a51eea45f200bc26300d60c6c36780172d424b4c17e81250b0e11741a6823f0a5a442c39f821d04ae09ac13282c704fe08843fe90a48443051c6f9826f1b4606c411092b71dce376c68280cf0e450886396873523561f6c11083cd2155098e035831b0d9e005cb5092d305fa04942c3845d069a14b4885873f0e560876833905d04c63b1a035c31b0d9e005cb5092d30b520bf40a3845d06960d3410e852d221615d4259873f26a20ddc151806a8aeb4b4c29684b326a21b5488584550c7d09be8168ebb04c705bc67f421d8636005c092858708ba08fc10e945504c609bc2ba816d0ffa368c666902d19fe3aea6d1cfbf1d5633fe2a984a7218a4ada666c125036208843b29199042233fa3fed0291f723b8c0d896b5256d15d685590a502de154c25385750fc2466495b8ed2843b0c6c36780172d424b4c17e81250b0e117410e90ab02de3b4c296910b256e1cfc39a90a50fb60f362a984a70ae9087618d86cf002e5a8417e83cd04391cfe36786d50ff90f36069828502da0aac18d86cf002e5a8496982fd024a161c22e86d50a5a442c25983cd0e7e1c8c80387fda33a0efc87e943f045a18ec33184e68e7f36a4107900e879b034c142816d05564b3c13981b729864acc1e687230e7e40b2391c0770aa6129c056964500ba34121e6cee3079a591210ec285024a386c6ed8ccd01b2591425384af041e385c70f87231bf9005e18d859f02861ff42cf8017043a37ac137826b1e7608447a8421d8b0e0c6c2bf87fd002e04941a5834d047e058c06b821d1bb64adc396919923561d1c0c88da31c16095c1328e051bea06c410682211bfa384c14b83769b4708441bf8df51c2648341078dfc843b167c18d80170b0e15fc2be813f00ba0874092845d06960d3436786d500fa5154131826f04d6346cb5892b901ce4ce401180f101963a6c6d18ea106e60a8c6fd941919ed3a8602e80771da642948118faf21364adc1d981b1007a4a5274dc07720323e6482e904d1d8e06c4b5b92b69b47035c0b1837f032208443a38eab1b37466495b4d23a946368c51a401786361ff4092845d1a0a4adc88b8017199a098c1378d57036234e200bcd0501ee017c03b8ccd28aa09bc95c8d9b1a72005c6c547fd843a0c6c092858708ba08fc3fe816321621e443a38039233233fe95b8d048ffb167c0928ea1256e1cb488b91870e1e1bdc3848cff1a461ff496f846d085239047b18475085e3db487e8f669c8344b4b564cff9d4205ac07b81251c82052c2b38cfe9cff1ac48c496ba843b0c6c1a5834d047e131c36791bd0b3e40242c3821c9b470d744fe421da57213dc36981431cfe368c27b80670a4643c41db821d0b7a1a4210ec143021a04949c28e9b268a458c0e2821c9d3700ac04082e105f2087674d8ddb1c26381410e8dfc9d37213c74d8d051d4200e43c84e9ba56e46643a390b11ebe3d2c10e8f469cff050c7ad810d09ee39fc29190f1076e019c74d8ed500560b8479982f9282258da76ac10d0da64d148a78ef49d3730f47994e7f89ee368e9fc88cf063130f627b93250be6464a516c5bd2649213e0b6816b1da52066239849d22490c6e22e834b069a0c6c4fc89e513ce1b4c40c89f70d52471c427811309ee3a6c28c484f93de402451648198d9e39fa198c2fd034216a218dc6cf109e15fc1a6834b0da6117418d95db034230f4afa86cf109e15fc1a6834b0da60c6caed81a10b5a0ddc14c80c101760dcc3588f2102261cbc27b8519257e) (ReplayFast.packedGroup 6 0x131c8de852b088a57042be8e9f08b617f407d82e1038a3dd2529c29b2b5a294a588c43b085a338a529c34b04ae0a6c00b845d0f2e4f744f191cb22b2254e3ce86e08f2f143c5014793830a0e221e6c57f1e4d0c9e29d854314710be666f81311c55099671081350799095e13286b1002e161c22e834b069a1b3c19381250f52056c4a985092012131c9e291bd119e0edc2be82f920aa43c421385ad0852418412b819b02761514660837701960c0c3ea874d005602040eb87090f26379496f8d148f271e4c76b83251d790be619386cf12a646f42be88cf098e0edc804810d0d624f1495f84f7069611743d4815b1bf609941a686d30daa107c94e80352bee020405780bb21960ddca1e868d0f2e167c27494ff1ef60be40a147978d9e16b409d83032dfa1e5a4a9c3270d9e37ec132829b08ba254c52985710dc21e6c87193fd1789294e132829b12a60c9c22e8a5295ef0ddcb154a538d9e37ec5e286cf0b5206141aa838323ba47424a9c45d0f2121be52f853714890cc61019307052e09ca193c2650536005c22e832710de0cc44c08a5f0a7629f2485d69f14bd0cc622e801705360994193886f121621f4198857106aa457441887a32bd204d47144331869a1b3c198490b84ca0a6c1a6845d002e0c9c43786cf121615c4198c5a9066205e434496a69217242c4fb89690a7627b2485c955178921be35886d309ee4afc80484c7020a0444ae889450a5215c42be905710de242c4aa897f2aca04e40978d0692170d54a1089f690df26045348a7d0a862914830872b8ad2294a193c6d30d9e0c9c95f90090e56213e0148110864f1174193879194be159c5344327822611741a6801704ca0a6c1aa884f1c520c9c4378791121521be4378539275a2c42193c29b0d9e1b4c1a687230ae209941aa83270dc30ae48fb43278f3a1e6c3c490e30dc21b7c3278675064e24d610d8f74921f4cc43ce484f8d9e4a644278355275a25f2427c6cf253245fc08986d30e46213c485c355117f4eb452d486fa75a2c92427c5710f2227d48fc89f28f23041cab28139079b04bc668426588ba0d2c36986cf04ca0f3439593dc8e47169439185a88e7f0efc8468f391ee91cae6fd91c70d6213dc95f9009098e4f1429493f90e5e11142be8ff10bf91c8e70186890a5a0cc40bc8722879b0d2c4374265869621bc1a58a21079a1e4409f834b079a0d3439f8265020a11741a5884f0e564f72439c0310042045a395d2bf098e0434775872a909f213c50e944b13c9213e57b8da717510f361a6832107991e4639f834b069a09941a683cd0f22066c1904791869a1e441a5845d0afa1cfc0d080cb04ae4f72413c62110391e461a5845d0d9e169474093dc8e7f0f341a686cf0afe5a8419043cd879a1ac41a5834d0da656a439f84f7257e4024263872f0e563fc49d48e8d216d1cfe1e68017069625b450b853b14410f361a5834d0da61ea4413873f0f221a240a1857d0799097600c802304b9209e0cd81428f233dacae582a306ed1cfe35884f7257e402426393c5021a1cac2df935e8e574d6439f8ff085371e4436786d3069a0d2c22e829b0e5640240828a111466474c51a47dbabd64ea23c8c34d13cd1cfe1db88ce8e57131c80492bf09ee1aa48e3940527f211141db85292bd6185c2f98c3d20a256dc0888dfb02760b842d681c521de3fd2391c6a9238e50141d1844709ce17fc7c283168e03159c51546018cc635fa2bac4472d2d0c6e1a5845d27b90a6e22e834d127d08866cd8746843b1acc18c401786960d3418d87a9043a099411080171421095e05d92bf2012131c467813b076e15d200bc34d0696117418d87a9002e1b3c2d285ad0afa066c10e8dfb04ca088414d857102b6049439182570c02209c38083510c9e4d341168f750f2118065e08bbc853721cc06542658d62019403380c10a560ddc664422186361ea436780170b4a16b42be819b043a0d341a5845d02b6099439186d5044238640658721092a24d2110c22d06361ea400b86cf0b4a15f42d68185033608746fd8265069a0d2c22e815b0e461cac39f85210c021b54110826b23020a6c904868d256612545f490c117d508863d4815b0fb649fc42788bf04420c946ab820f1f9508861108d12917f3c441929018909f410c6c1820f1fdd1f6e36785a50a4237ec35886d305520bdc34887db0ffb3ecc6d547db8be64f54310460188ba0d2c0ad86d305f20a8c9678601054a4f543c8473f8176087418d82650d9e37ec35880170b5a066c2d2857d069611743d4815b0da64ea429595d10d1e140439f9209259e07e414b81ff006a1e440f0827300a212023c8c62117091cfe18d821d0d6214ac28086d32752574405d82650d9e005c2d68dfb030a1ea41a5834d06a2460479082a3054e51941c1879d0f3e1fb48ac88170e7e00d49c781cb03be4724a988b39243a2cf239fc6d50e7e09cc028844b2832404239fc1cb00ae4724225865f2a622c4a395c31b0f521b3c00b85a50b5a15f40cd821d069a0d2c22e815b0e460f361e681408e471ac40cd92bf2012131c9e288cf02760edc391837701960c0c040964f1709099618d821d0d9e37ec35880170b5a066c2d2857d0f520d2c1a68265020a04ecad483cd257e131c46783b70e460ddc0658307117e242ca8e890e8e4702ec2bacff11cfd0f361a6834b0276))) (q (ReplayFast.packedGroup 6 0x2594a2b88f69cdf064c06189111cde0414032814110aa4b4c2b8885728420d441ab8303108539be06181930a1239bc12e88549cdf4b4c2b880672752142412e806700ca008c00c811510ae39bc72a8e8d10a63a4e2f395a48327064c05f80b1259919ee33d8067119e3a4c42286f9276a3a4e12e867b00ce233a33dc67b0286064c422467b811e23a448881850cf6211437c8105118244fc8ac879d07060d5c497467b811e23a40a08105018624b434f91af1181030e03280c3169219eca6495a881873a4c06189111d36023c7509467105e1bf4abc4ea180ce01943278651290624aa74dc0c328ed3a4e061949891cf4f2c9da40c3818202c41638911017e01941bc8e9b1042186c06080c30cca02c41638e9311ea1944473903c9d27244406080bf06f202c416383571d253a6e47c82b91d7d3a4e15c903092a3019c03286a72779247603296132b51246e2d895409223244448e4919984a1a2c79649119222019c96993a90ae24f0c7498950922f08446a549119222019c96993a90ae23a4c48d91c70dc64a6430e891923f2245a749ce8d28c62462746c06700ca491ca324e7f84760d1273ac2331eba0d0c34682d7030248e474a4e398c7218fc15093f09c5f18741f886c30d9a4592715c6972b6e145c8a74e1f8b7606dc2ef4e1b802e0822567cacf2bf9385e03f94329c2713fc8594e0b880a100432494169b5336a4090400fad4a003c9d94de180ea01ec6f045558aaa12ec1e24e05adee46da701c34b067d37f624e847309aa479c0454df589fa14726f9c3b11be53546aa88d509be7018c25691a29bd74d1428e43dd8a2201241ee4de58d9a16b2283c6910a0b141c2824de38e3e1404a3045058a0a00d238ec64d0e39376e1f881e882370594097811a9b5312b4b7b4afd8c3a2bf26d1c5ad02f616926cdc5b71aaf18048b94d239fa25ab42f04d13860212f474a4cff809e07a2666c6470b8a08c431d43918722576a61ec34b04664a82600c08127c52ffe03b924089db02cc06384ec80d701ac6918a2297d716c40ec85cc97d3170c2e2934497870d2419f47db8fb6442a5e0c1d52af52efe2b78a38977b29742b78a5097575a4c0014ba997fe14d46004b85a2324ada5bfc079050246925bec0ed09d92d4e982924f1bd12d468eb8218969708cc9ea4b3da4b250d2590c495193212423c2c46500151176a80868b1ff5011e11885c50391005e22e8017008e1e14a794a1ba19a0fb431347858f0a005c22e834b0da61b3c50d94bc94e3407c1c14a6f8b62443250dc7f514de2cf24c8c9911436556c5904991931e264c298899094df37ec35484f7098e4fe453795c114e12cf627b9009098e4fe4537872f14e31114af54a6f8d5259ba50dc53f0a6a2c2a3c2c34d08ba1e1451589ef008e299c1a58a190d9e286c4bb8dfb0fea281430b835306c2298a50dc45d0f0a011c533834d1456005c53089ef0696286416781871436298c0ec877906aa29a250dc6cf2c911e16023801708ba0d2c1a686cf29da1e142b28a1b13e229bc94c8dfb147a25e40378a712c9229aa538c1d923921dec3ae82b904312066aff8dd88f0b1b3c1a6834b08ba005c02394ed0aca286c4f88a0714de0d4c3fa861714d60d8615c94be84c713dc28c88cf15ea1d12023c819008e098c00b836123a629c21b0c819008e098c8e5877d103e0d8429e86ba86c311743c28361167241842b2856d14912ce62b28a3a8f0b206413182cf008e005c22e94bd09ee47543c385690f092bf61f68f4495eb0edcaf54a5389ee40244679345076e14624aacb41171d206622e801729e11c967f880350b8a4d62391c619282d18b631390cc86c3117400b94bc8537035440c426388ba0d2c00b93b684af0fb43044135a1de18e2023c105002e117480494bc802f117400b829b06c218b41318257020a4024391895515ea011c2878a54808f0d4c5298789065203d48ac94a1008e0b5428781350aa20e2209ac6cf030a04d42d4810b0ae21c9489c81d719d91e4e2d285ad0ae21e4a57ac1052012143c52f49558a1e27b249cc4bd08d51c8e08290090d9e27dc53e887d024a1c8c49c83890aa2299a391c35305aa161c0c285a90ae24ebc89c80dd02ca3f2467642578c5a0a6c131835305aa0d2c00b825706c21c8c4fb82e70eea4564871877f23661e7486c832927ee29f435195651696503480591f7095e0a3409795e68e4718b414d82630d9e1c8c4aa4a538d9e1e7441583831c5e4ff24aac69f06a63ae435b8185102616a4871857127fa27e2391c2d506370b9c3be881f239d098e316834b0d9e0d8414d82630e460c6c51184f7098e45a42b8835728411e5e2be85a88e472eac57a9457227e06143ba85a921c65652131c34b08ba0414131462d8536095c1a5801706c227ec507862d0ae2278c3918955141918b636785a9030a18b4391c10520121e5a316d56513c50d8612b8361141e0d8414d872313f20d4c8e382b922660e0457e879f0c2e1e0c316472386c20d2c5114361a38e1aa412b829b08ba0d2c1a686d30d9e08fc52985710b4a16a48de87230a5a061409284470a521404273861716720d5c1c1879d0f3e1e6c3c4878321c6519c9ee86a306ae0b5445590d9238a0bcc0d992b706c21cb259cd3dd2bd21e748ac89e3239207645044a538696095c8e386a90da61b3c52984f72012) (q (ReplayFast.packedGroup 6 0x500c37288451086215c5f6917f0d46214c48a88508bd3023c013806506224e7210ec42f1fed009601380650dca00920f1c3b107b1019603288748327041c74340bf817e248a060c20b181d02c60f98d02804b006401286f903c5019e323863a80cb080410e802703260c3c032889500ce041442c885f26c2399c812888a80cf030405882c5004a00640f1802310b2044442f81d10bd1019610e802703260c3c373806700ca1be4407911f0d0619f433f8695223a0c341a8838f071a209440e8621104e21548738856904f0194a1488271882083c6044827825a049c603480f8c9622544458da710bd1be6013834d003200946cc93e68db70d34844421d843a219a2f4c0651c86335c1078e468583394c66d820d1c8d099634f81f4843b064c176821d0ae20c749798026843b064c17680270dce0c740ce9363020a22548e7881510264564871821d227e238210ec69f004e518c8ae86db06a20d74327913f11b622ec1a49143242a0ea20f3cd0505de360a0c9c193043a079c96988570ae2518c2f48852843b064c42a81e780321be401181110327009c0ce814282bf01949e38e60817f159c4924027817e009a02dd5771cd5009e02d80271a72064c9d28d66804f009c10793a5101d009e02d8027018201949e48f8123d2064c7ea408d99ea082c679405b80b6364404640c3826e04c471340bf804a02fc00c81e90582016c0f380c2811b02fc160802700b6030c012808d104e04be132821c811b4e940138065104a057c09c812f011a082c67a48279c1e079e30e8320817f4e9402d80bf016206840f3802712220ae40af8d1c83cf009c061802303ce209c094812d1072203c73591111ea120e604793da904f019476f41e792220ae401381310272079c74c480f804e019440781311f3208347ea480f80ca3a941068eae85a33cf4692820d1e910b0603280c101620b1c013805b0186244415c832103ce4dfc473942883cf016c6c84027818202c40328019004a203c01382c70582207432381e685830b4402d88451222186c42982c106a24eb442b42c1804e191c16042f79fb208346b5402780b6211440782d105ee0d4401382c185a2016c40788510186211448880c10162019c0328019004a210416081e70566075440e8f770d7e186cb2893a685ef0b4402d880f10a2030c4228911018202c40328019004a209c42082c103ce0acc0ea881d1eee3e3c35f861b10a64e9c90e82f70fda3d62413c2d100b6203c42280278d26019c00b92d327961aa429593bb0dc643e48748026901f203c061805b27760c82407c05b108a0b4430e91c68df7153c23545e980ce4b4c9d485711d190b4602d8321018508767108cf1025633520c9c0650422082c6a5405b804a0064061821d00b607a41688313018202c403282c7104d016e10e86b1043a244403282b900b645643ce819280b71bec02d82d101860874189896112220194165830d06a24eb44b2405b9222016c061821d06261bec46f82d112c2019417282e72a22072c08288b3027e192c0c293e50f36438c2f4830d06a250d44b245e98d1a17841f883ed0bd2251a37dc2d1043a244437d88db057221244078815103e1e8c9f2818522b247ca407d1d112c51bee48882b9294a207c3d1821d00ca064e0c983808bd315bc49d419386a2064c18642d180b6087435782d10c324e6a168c0c3043a0b4418989110bd2256c15c86fb0d3625722f4c9110572030c10e82d1062624442f488df03b20e0478c879c8bd30b4410e8da70d5e019c03293a921ce2382168c21d00ca0d447c281938d1e064a02dc21d011e244403380651182016c0ec892905a21abc2da86150572193c2f483511f0a0b5c47e8355125d17a63b1891085a3030c10e8313125a230402d8627011e076449481d1114a192c0e5891100ca33bc6b194170d1a1a14495830d0d3a53e202dc0c3043a2304189892d011e0bb400c80251122231c49594a50d3a205440d87ed22b21fc417291c90cee0b2c16882d311fa24bc02d90cd03c620e42f4880f0bd520e63278b4a901f023c49580650bce373c377c3512411016e04788c11072019c032805b0032009449481e917d63edc69d8f831d5a00fc1d88e930dde1cb440748c7811e1abc9cd8da71251224648880c3043a2304189892d00ce189c15c86af10920b948ac8f590d1e464a424c065059619d4b08421d843a023c4748911011e4b4c2b895ad125d087647781cb043a219c48888490572231ca60894890932124061889100ce4d02477c0c101620b1c4778065103923be42480c31123187418c431b859a0c6a424c88b10ce030c18c884910be558444848d5900a0ae433748498c36254212ec64d04f9087610e850910ce049448880bf0162008c00c825d022e04fc0d38587057200640118117018202c4163808f00ca21240f98e52909301940f98eaf1a7e3f54079803b0a961f543a681d70e1246dc33dc0a100e1097633d825c8d33123c96f467b8a1202fc05880230032045c09f81a717da224212ec3190185087610e80c28327019cb1040c38cf6030c0c98e6f04ba215442484c7282a5a541e5892110a50976033825d119e23dc12e88d50cf6050408280672d2a131c4a2941507961a648ea82cd11de038447a48d58cf65a54263941511aa0f2c07088da91ef050c0a080c311be06140828911123a) (ReplayFast.packedGroup 6 0x1dc6f04f1d89f6561263ccc790c753c5e3549050867b0ccc19e45a38982168a497c07d125d1c6e022871a8fbf05bc3ef4d9d80564ab24a8c01f12a124f609b8d9c815705a405542ff91020bfa494c93d12513c46323916e8e4f04dc3934d4f8c86570a496cd4f12592476a93891c975f28bc4bd818714d5267e5d7853b0a6e267a5d7c9a10a862eba785c4232b6526c61e983d1136126fe29b8543137d3c0e50185671409365e15b91f685933afca9f8d9684cf099c1644eff8ade25ca77cc6e723bd149627f85790a493bd6373819d26713bb6b4a906129a929b652d856b14d93bae2b28a4a949f293c52d4ee793da15bc4f54563833a05122b0c1530ac615843478d0e8ac7054c2b14ee39daa296276fced327e653325dcd5472a892e565dc835317293b6e514856f144d3b5ea5a8a029dab15bc52645278692149a769ca010ada281a763ca030ade280275fc6ad268d3af69ef8a6a9d7715e48de4df59bea09d26d9cdb320553ae6326885c9d6f211c8614eab8b6a39d2750c57f23793a6e4ad900892af298c2b48a4c82a314140a885628b1316244ab4e998a8614dc4dc460d8b7e1832749c3e72d113a3604984949d0f52144f64e2b87d238aa73ac3f72d112f5e27e8bd69cdf3c9c2cf813e9ca7174c5a546f3870e1bca715c5b507fa303a713c6950b6e5742710caef06aa2c0236cd3070db1386605a80989c2f1b3c90f430386de0c0a707c6b12c5937d6a4a82789bd70ff46f1c8ef26b1373e2dc87da9a170a5c6854a4f8ade293a5e6d02b179a3c6a6ddc743022136ce27c8e9c9b2b02cc05b85849b231a5c27c86909aa31d0c01a4c0f8d2e13f44954be786da0dbc0654be5802e09ea5f0cbdd0a3614641f2895a97bb13ec27e895b07f2147a5ebc95b0a35024624a855d012214125eac27519fe09e24c7c53b0a6e263a586c4f916192f4e26d8c0f019505860cd8160874f0d941d34bcd87c2256a5dfc56714c52e368e4928523ed2d8e0fe9616961b1a5c8d34b0b883e233a560c34b20d9251e280894694772c2c2b38b0c946f159c5604895912228e242bca37147520ee44a8bbf1799154616691b08a4f23dc48e4127824e20ea1e1d15929be4022194c52d0a4e108c84641938a76064a07bc0f714850bce1ae90e32366452c2b88329028e3d8207bc857142628fc4ff8a4506ba0b5434f8b631e0a508440a88130cb215c43c4877f0e26471417982f1028e05bc07b81b31ec250841948551161a540c1e14b618572564242bc857171a2d845f3835d0d462f5c5ea8bdd17a61e345f04bd58ace2f5a5aec21b1d6d215e51c8a13148a27fc42b8bd516b92f4e41886dd286a15bc3278be50f0a2f4a5f0d1c5028e15acb068be097ab0d7434d8bd50f1a20c436e9435112a193c3c28a4097ab14cc8e281472c1a28f25aeca13148a454440a87891aa22d74389925f04362f545df85bd05062f326a8c9ff06ba459c327925f14821e1444a4d3d90ae28e25b1c6b723a21a7c5b14d258cc2198c065495592aa2d344aa8db316f12d06330937d097235fa4aac95506a62d045b14d1d84f2444c67f4d05a1a64b22681c64510b933d61558d70946f15a451b4cf3947a15b451b41ad816a06b2678c0b7018e06825e7c565179d2f6e2b48bda99df53947704cd5961e15b45844ccba4e609d2620c6291969303e0cf85ac9813039404e4019803238aa600c0191be92fae00c8c0097d3006470b45078032141a282c0190a092d2e00c8d5094a700646f549658032378a4b1c01917d1258600c8a528e4b0064392495d8032453a4adc0192689256600c928c867b006419e472180321c824a8c0191b75252600c8d948b7f00642df494780323d3249dc0192cb5058600c8160925f0064b1f492d80324c8a495c0192bc924a600c9264924b0064775492380325122490c0192cc51c3600c870c923b0064a9749158032590a488c0191a7923f600c95f691f30064b0148f7803248a247ac0192b1123be00c8ff089af006426b48eb80325492474c0192a51239e00c950491c3006479248df80324d4246dc0192499231e00c92ec853f006414f48c18032486a45dc0191c3122ce00c8cca914b006493140cb8032032a26dc01909b500d600c803489fb006427e43d587aa269244ac56f146d22462b58a3c829b05342b0488b83b216c416694af289d21d62de963a90cf1dc4a99485f843618ea42cc64d28f9215e2b38a3a90ab42fc85a85531e45214e1a58e7490a30f94424c3f90579211611994e90601210e1fb8dc290830ff49b4851c85ff006417f83f9269d20e641c833b200920e63228465050618f42de8e08901f3cb4345880e904f2014aa4480f88ca0a0c77f85608e730064282965f00690af600c8403200a055415e46f98d2217a600c873888270ae43b14201a3f65574aa4415f8436104a091c649093102fe17d9670811f0cec0ad40658032191c61e8233060218f434691230245009e074942c804b07f4ac9402381da492200cc20100ca4b4c2bc808f279602fc2f4815f0df2006401380652806008c9e581150402501418880250dca2fb48bf88eb11b6256408381d919ae388c0988e508bd3057c032820125a615c4013940506221b942f281f30bd223e48bf86a1122a4f620afc6f90032009c032940300464f2c08a936102bd1be6032820125a615c401394050622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e24132864b09860d34359947307fa4294724821b04662e4c3898bf086f739247698e4919e61acc13291810c9651cc35d881510361ef48ac83cb0d3e5284266837b03e909967248fa922c239247d490cf05560994503869f0d6e20548ac950922e109965848ae119aa09927d4ce491f52460672494cca19f3924a668fa9219e45c64ec91618a7a33ca867ce4909ca0ad40e88f9719e610f46954fa98d7620548ac8fa9219e27627d4d5091da53e7e3568fcc9aef3ea46bb821120713926b4a8e489d77192c13e4e498986402437386b30c12433428b86271d762ddc8c94b09963214f458444c38d6639248b084c3002e1a547d286e91db9130e3598e49063218248668643203e16dc8b483731f3e16dc30486431c9245a4035414d88ca309418091730986031c0a65169869608cc63c51619c92190c86686090b6e1acc8b3837322c245a418c901f22e21c8c2228f9f168a14cc5aa852d0af242e28b8c31922ce0dcc4aa8f9ea2d3392400b86090c8643342db918b0d66460c1f490a5046200d41f89168a2df08c4666830b0cc211aa8b0c6b322c145a634a85b7201250acadb51679e2245960288808a2c3433418c901f2bb1457e3568922a2bb27b44ea95091405453e0e88aeca2933c8489f8f489c9343343598319203e39225ecc465184a45cc85984b7164118b6359862c938314cc4e04b778bf243f47a7495596ee25524dfd3072a9526be4df8bd90a7626ba72bc7210929392616190ac99bf395c66f820d1c913e7eb0a8f9ea27347c450a5133a7aa3d3c11e80c926f144a61188c78a24f135c24c511d8be64ea288cc08100fa02bc05d931a9b7336e483485ac8c7b42349c1863ca22b43842944d459dca509c6a250f3857243ca125c24b2b02547a126c2b5049944468918158a21b0f9c2f14267809e099a879c2b51571439e533856914a1136e26d85ac9437286c30450d38c86081480f8e1ea19f15b44e94ead9d5a04c469d50cb856a47b2862c8f5092942fe1fd85e0854f0a9c85f480b8b62202a860c2312149346e67d8d1b0b5925264a4852893673c440268808899f26cc2674e459756391285fd4712c32157a85ec4c322e52dbe4ea856713ad2d565b7969d16a93a8e10d81471d4536cea728db291fb16dc0e488fca17315f481449198c9e24621bcc33f06f205f619f817d06892dee84692bd0c710f564d383d513552d3e22485ac8343368c0d085ac96872d0c1ae835716f52d0e5a18355169d10862109172938f15e439c49c3938619444e350b5819251fa5e3c501285d2e0e2e18b8320ed2dbe5d28bc706a62dba859c0b5016e1992857c6a30dba49bc41650ab847241da852d16104e92e662bc93e096ef2ddc29b8b45973256f41aa83571689421e3228ff51f0218e2842c56b12e9420e3f486770b9542063509254a0fb4cd45a5507b8b8634e488a8664a0ef118c7fa49c18a7627025d4cba9138d2dd65ba86b687470e8c295506da57a1672833c4630615401e2c193e096fb490c5be4fa7a00e3e9a6a9cd5320ce10ec21e904aa0cf359421b8d5e9aa7354c6b34fb78a6e3eda82ec35d1301415e35691270a55367e2a98d9ea0ab16dc32189588ce719ccb1750318b7a251a4bec1f312f9251ea238947006940b684693831e9d40a69bc91729cef39dc73c842f1cf536969f68ce69b1b335c1058cd8935326a46c6843b086e36926c6cd8d087a42e26d5c031080926a685e90cf087236aa267c9a5099e26a208ec11d2129408e32284969367134426689b2a03f59c46e093d4a01f3f940988eb09f9741dc7e5500b9a8a10b46a148fd8c1223f41855007a00e352421d8ff6a00f10f421b8d42815302a431d4f81854208f207bc59d01ed34e631d863d010617a248bc91727ae34e41078f98922f3f5448b8f809d6b0154202405b9d6a083c02d4eb59cc204a475a4d539aa641927d3d0071a953e8e7d184331f4d401e7fc8439201935be2ec8d6e9fff3de46fc82451f8d3ff67fe8d49086235127fec435087a3ff27f8cff11a953f6681a9033085e356a10ec21d1fb13fc67fc842f1ffd3fbe05a80c503453f666a48d430856351210ec21d087210cc7f9421d843a3ff26bac03b0072000a65ec0d7032119ce3398cbc823b421c6bc4001a6fe000408e4d6fa10235bc83d8d749f973f2c83e4d6fa7d610ac6b74fcb9aee10bc8414fc9abda0c227dfc75904313ee635893d09f6f25d42a18d3c9f6724946f14fafa9661ada7d6c56d0ad229822a6c54d13a52efe5df8a589f070b5c23088ee9edb470c04b84e10b593d9e49b932d1ff6043408789249ec70d74a1a4f5f810201f498c4f59a65a0fdc82c81e118013d46040807d04f53d368309171098d3d2e374932a859318641644f4993d615a44f74bdd926e41645ee95008bc71924a0c85e292f325e429e89709e8f1a7c1e186b69e7f0764a504f3d8d76207c3d1881b0eba0acc8fd81d1043204cca7d4f3380de55fa490c3e912413cc60378d7699ab133466a43c3878620526e4c59927c92686a228dc913413ca60f98b049e4b07640ea8a809c43388459a4f23a94e27a2790ca010ad22812775ceeb14911c6e067871a9b9f16d46e748ed819e23b24a8c02b12a126f621489bc9a43035c69048e19d26238275fc6191d7d2f364408bcc804b1704012408f82fa023a422c34b10893a4e2dc8e929bc3) (ReplayFast.packedGroup 6 0x19fc5ec8d9b9b362d626b1cd770b8e39247338d629c9327d4a0f89e49aef272ca8189e29ac7272c4e48de715d92d7611991430cc60de22a8c69f0aa203824e9c9d3144f038450fc1cb0eed274e4fc80e10396474440a87ed0b9e0f2c8ac877713a63b9a4eec2dd1aed0386070826529aa358c13280e113ba287c7dc8956943f402408280e104ca27ae18d8a0893bb099407089f293730b5c0a3498786362daa2afc017069d13c632985ea85e7086cac740e181c20bcc6d38b1e85e7351407091d11026438c40a87ed0d3611f451389eb05e6261c3238a150abe13c42e442f3937227aa0a3ce9122ae35c2070c2f3028e0b5c2b48d45143e399c5ae80e105ae261c4eb89dd0d5e16f46c84b5d9cce15a41e589871e36275a50fc9f91e92474427c88150fda3cac07085c913ea16bc3578d90828f369c0a349358b7a24aa2afd13b06aa2d720a3cee31c9227947738f4913f213e48e88355102a206c40f942106ea1e2437e87a30ae2193c8fb855f0cce051ca868a1f126a0caa771ce491b4e27944fc869b06aa3b6ea9c89c89da7194426f42f39c92369c6a28f4913c627e48e883571026207c17987a313ca547c4c389c89c9311f46d389e69c1f59c47ba4dfd95da0b34ac88deb841644ba4e9c51f1e3604148a449b99cce274a4daceff12e9263e4c795a0935726d44dc83cf13550f564d883d49bc727542b789d29b37399c5b74bc78d262f1a6bbc5c5224134ce8c5905482a300740a84bb98c862ee2493c5c1124d342e2e190aa98f3170c83b44fb89f6561a20cc4191c5d024605780909073191c63c41518172054239cd33b0e71203e41c880e977303246cd4b6981f24d2219ec07f067924be072892e962f342c18644f1879613c24d9c1050a3d261e1198f1122ce26cc00e8021209e261c34691111eb911f623e8d32930f0c04689846a88fb11f428689871b4e37aa525c69f16d10e9e18783a6930f11f4a668ee70a1b1a5c5f7447d9c1e369c4fc8e0f1c92383c23e8a4b23a220543f6933d079637f223ec9871c1e11f4a818de288fb2ee46bb82ed23a220543f681d525924cf42c3881b0eba1db423e8b170a1a0ad4a9a95332a9e47fc10c8657220a48fc8004e49aa06292a720c6751c822012707c2651c1e29da720d1592a2138a642382ea9c1f09944ed8deb23a220548ac89f312ae0744a7b4deb84ca3b8a4c3c9871c1e27846f58f3513f137ae40a8dea9c1f261c1328b3b16e6453c56a4deb8d6e399c9fa49879ac637ac8e888150fda09944c39563267937f678d8f489bd7099452589da9ac709946b1447d83aa1db423e82b504a5378e6d38d77950e15bc5424d639dc635166d38ee69a6734cc6d394cc9a670994a6a4a4b9b4e27224c3d1d1102a456450494b913e5132e6318c75078f0834610438b9dc6369c7a4437bad1a0f1a132c26506f618b44c3838b0b6a120488c86950b6a460c1f4899f22de38aa1c5c4cb0c5a261c32585b509020dec6b18265002e292c63c8b77045a5884296868f0aaa0e2c6994a4b8d5e1acc00b93d11e95132e31685b5130e1204325872304ca1abc34a82d722ca132a4d7c695110213e478d929d1c55267e44084f91255261e52586b31a8a0dec316864306421c8c1618d77130e267c4d782b70d3607d46ad843d107535de1bd86b31a8a18b432183210586433413286af0b6a1a5485685ff0bf621d416b93571db63b9c7148f3d16dd3516304862d0c861c8c72090cd04ca525c8c586430d5e4f445bb852d1a5e15fc74b8d9b0196066c09f4d338a5a58649044cd581aa37f22bdc57b08ce3b825cdd18b0c12389c503462d8c5a5a54316826304c9287e4fa8b9b143d294e27b8a52826b33c42be85a7096e04d24dfc9bf061918b6a4b918b0c1218b41fa826507c623bc86684450b6e190c34a9357217214b25f8cee51a8a34ca5a7c1fd06192c26345935e955b13dc1f48e0e940f0ff41f48fb2924f0b6490c44d1a01213dc3978e0e86f709948c586090b6e0dec1f48dea83f307e4054438b8bf63d3a1bdd4970c12099426886430d2a447c1bd86b304ca190c34a86e70c1243346db838b0c3244b450389268717190c34a86e70dae462c359862707ea0f8c5a788ef07163daa1bdc6430d2a1824866837b0dce1b5c1cc8b4e86f70994187837b0c861a54304912d0dce20ec6db8a071f6d292e525860886f718241bd8a4b84ca13462db83fd23160fa46f1437b8c861a5488f8aad0c861a543738609219a0dec5a7839b1aed0dee268834906f618243738a4a955b1b9c30490cd0d6613441a48399169e249c3048a4ba25a281eb068aad0b550dee32186b3219a182449387230b6e40a406480a921da0dea493c5b70c86189ca9d91330cc2198c9bc823d0c7d1346321869521e9130e0af871286f740a4921891684cb0994763826506f6130c26886e70d3e1adc40a91590d2a45741a6908a86f7134434f86b7102a45641bd82cd09861a542b795112d1e274a268c265292d0dee77382659c923b4c34f826507e23c6c72486b7102a4564a66837b0d3e1adc40a91592a1215321bdc4810d16249a132ce491da60994724837b22c2292a1bdc69f0d6e20548ac91811c92536c7d642659c923b4c35d881b0f7a099432584c3069a1acca3983fd214a59c41e58e4909ca0dec67984d10882423c108820f1efd0dee1bd86bb102a)) (q (ReplayFast.packedGroup 6 0x301a0ccc199074d2b4e91791e2844f089c569515583b25822886c6b3221a0992833c6a722a93a562db8b4a8ac316dca1b869506961b7c1198e950602419c48e88eb172e3d742b0912316ba438449a4e178d8e455470b46c58d4e1b128b3c64b0b6e08cc30491690506459a8b2c6a305e256e48a5516189ee1aa426383e92c593bc60f9950905663bc28aec2b503e63bc4a8448279e6a209a720c1d917192e3e8658e412aa51fa60ec95330ede44dc3f495110cee4b625a7c2b929812ad615c8ab48d0f1a3c3438b4e956b0ad455a4b15962a47245c75157869608cc9494ae995d22be28a7c1e103be00d25d4c3170d560c8258bc6850d1a2c5cb0f48ab91562ea28a4c8eb068d451e23c87ab88561eaa89dc6b12ca11eae38887ab23420ec440083db0bca49aa792cf251606074455a51338a5614b427f8d9495932b240e88b22a25b01f40418494a24314842fe46739352139c3394d779aee4ec25ecc645029a2f625c6c2b9171921ae1f685b728ba19248b9886b1e9d4446324943aa2031b9c78f45ed8b6217b2291c5230a42444a5f9d0b917e6115a876c25503c943a623c9101100143666e795068db3034c5bf41f9a60e07e436c50cfab6e4b2a85cc49d08de44124c2c2b50572261285bc137279e42ae0988e24825f04bcafa4ab185720ad4558426984d20b0a852c2b9139d092e159824a804f009c2d34cfd819248ea4bec97d12d50be6ae282f9026e04ac67e5093ace24ad41394dab803a36aa845c4b70cc918b6996862ca0ef3f7c2558fe69ee7242c3288e0c8513018414446c58c2e1b127b7cf6f1ee6199c7a942298452139282fcd630d16146282ac66127a90a260d982891ba9408e98395ed067d23865e5803503c2238280ac6b111de42da7e9c64b03c20ff4a394d638c9616ec0ef85e08d171a2c8c184fc979b429c5e684f9003e444c6b14e778d6239da490c92117ad3ede2328d4e9f6719242db8bd89f5b54342c593b095ef2bdca124fa98b6e02a27bac4652cf53d9e78d89af15593d2e7b382649e7b3a341314f1187ee178a782c05700693c0612290149dff193c775c5b718493b8e0db86d89dc30f9c1fd88ee9db718847ce4cc3858618a47ce4af7a9e6429ca6e40b9aae202f405d80b9010601fc6fd86cf2506330c57b4ea783b207545414abb95762762746c4f7253a2582731c1d903aa2a225d5c0031756091c731498383aa07644c14e7785b60c226d2ce771b492c863978f1c89b3191405b845f09b22c821e4c5bd0846118c1f283c89c93417ca074e3fa66e55226fec2d71d2135de8d6940e9ac707148524bf79f5a3baa277c46509de4d3c843801f043d2aee2b589d48f4f349495841e38f4e078a55bc64d04d20382550c50100692a7e0bd91da8e3b418413143ef812a0fbc38e4a23a51e3f42508ce3f0069274e0688fd293833494006492fa17a18e22e1c46300690f7e23183df0b865552455c9c117ed21ae322845f096e1242428c2ff12b90d4e71f92b1047600d217fc03328810b560f2847c857b0554087821f05fd073e78e84f9209e1f1415e40918122073c16a83530122274c57681cb10a221961a582331ae2202463c807d012a23ac48e90b5125d2146733869f0d6e207c3d188130efe2adc4e743538d3e1adc40f87a31026438c4f389f92b22519c84982b70c9e27d48a189c885ab073c16a89e2828f0b2c0e5814685ab024473389d313fa272c507886b046647443bb8c79103e072c3d1885c839f214416a81cf01221a7c35b881f0f46204c3bf88150f122bb40e589d30c8a01ac1a98865002e3a9a432cdfd14450d4e34f86b71026438c51a8a111ac659fa0e7c2d510a208fc0e7881506a5073e0e78353a3a2283a0e7c81f0f461e248ac8353012201ac4fd8a0f10ca0e0c1c0942106ea49ec8e480dd056205a432b81cf1ba90d4e04889fc85ab214411f809127ea1adc40a8813103e1e24871877f0f46278c4f389e521b253d41a988ab05aa451c1c1838100c206cc14480dd1baa27e432b946690a302444e988510d6e204c40f90e30efe1e8c54f8e67152a272c5508ab79bfa2782550cabb15422adc6b1c5bd1c912a7e048885113ce02440358eda90bb20240a3809511d5214634d869f10ba4fd226bc4f910a213ba0a8c5bd0c8a1b7c407846508c218040058283046200d40a88d2509ae3a32048cda7012227e242ece67153d203e04a83ef269d1b7e2328301108a1a2c407456184663a44689929111ed14764eb856513b10246048885d1b4e53c2048c9d323a2204c87188150fda1a6c23280910a3a13e47708ee50ae216bc36f95a506a2193c5608f011b89147642e91d1102a456476b8f3f1d0d024642e89d32c02119432291d110361bf428e85bd00160a0c772864f09f2569476b85711e0a5a1c33483490ac208ec26280911a4914764e9846510ba19148e8881321c620543f6869b17b21a2c2d785c30b8a3cb42b886df06a2358c2e483cb1b8a408c28e8349009a24a26b1d1d11026438c9d88a6c90bb274c322885d223e19fc373834d21d23b9428691d1102a45647818f3f16b121764e98d630b7a21746bb4d9b89f23b926bbc9d31aee3924771485d8dce19141a48db710ba1a046cd8ee5984a3cb432795ce9dc72734a8189e49c93474440a87891e0a1c4c327821b2561358e4e98d630dce19141a48db710ba) (q (ReplayFast.packedGroup 6 0x350402e80e71bf200e403a80eb1e82033421d87570e060cdc7f384af02d21f0219bc0cd01da039c6fc80eb1e820e847ee8d41007210ec3ab90ad0e121d24382870f0e0e04e402e8fcf016e02d463488ab1dfa058c38d88ed0112021c0c5893d23ca3f847e3846d047e0dfc72a84ad0aaa4b8c7ed80531fbe0cdc31b86311eca0efc2ba85fd0bb922ae38180ed1f9e0a1c6a0805d01ce37e403a80eb1e82033445580b3016a02bc25684a91fbe3f849b6855911ea36521d0c0ed1f9e0a1c6a0805d01ce37e401c807501d63d0406683a11fbe12b47f284350eae1c0c455c7c10b23059475843a1888603b47e782871a82039c6fc807501d63d046348fe50272164475883a109523f8423f90ef0af213921d0c3b7015e0e8485680f10a463c122c8cd4101d63d047f2813901da3f3c143805d01ce37e403a80cd1fce1644257816925ad225670f953e909b30ec36b42f38eda0bcc31d46dd8d4a0d5c32895128b2f0ad40ea8d048b2b0d546eb453f8a7e16642ca91f48a7f423c2cb925689df1aacad843c19ac62f2c30e953a82ab05543279489292e52f4328878514d905560aa84ef1d7a0244a129489297a3b5ca4b86450a7e5a1c36f8abb293e51e4a3388310f4652240aa83c11dad14fe351835d0db913be0aa8ed729121a8ca5e94970d2a1924277853f284a1b949ad968706ba213436ec6dd10561e243898ea323892136a4b8eff297914fea4b94bd1dfe525ca4481551dae21341ae96870a7e52f4a0085712922370c2db828304760fec39c484d82aa3b5ca4486a3292e52f429f914b0dba15c448c453f82aa3b5c4168817239d13bea4481551dae525ca5e947906ae13bca128eeb0c9e0dd2277d47902aa3b5c743948906ae525c3248b4f275a072cb398a6c830f370c2db8283046240741fd850482ab0554277884d1d7905560aa94250a7e061c75e453f82aa5094a4b94bd0d2a192498785b5291214fc15a8abb286e3e0c9ab484da92e52f42db8bd88a7f525ca5e950f0c9e11946bf44ef82aa50940c3cda71d0d05560c3934302aa5224a5e947905723af4a4b8e8703b22e34b4386df075707941618f9c830f1a4c0c3949707561b0476e43ab8756454c55d82b502aa3af40ea82c303ca3e321d5d4bd292e1b7ca4b948910b251e40aa8ebd2d0e39047434155a97a061ca4b864929124504a3c930f09de3a4c29f8a6d275a0d44a2d8e8705ae0d041d5815511c22aea29fc6490d561a4c8ad85b51dc2550a277c693030e525c32486d729124504a3c86ab0c2e1b0453693ad06a2516c16b8e1726b9061e743853f030e29b41d584ee85a7074415982d287570744159949708da22ac75e889505a72014403880d0eda45643ad87a304a6544417582192a3e47ec169813302ce0eac2b5884c91572044a444895a92e52f477f954889df061ca3c834d06923a1cb4382cf157629b4a4b94bd2a221dec3f392c91f663af20c3c18728f20d341a48e8729125a1c55d84ef1d7a4654a1281d1263d13beb438abb292e52f40ee91c90ef61f9c99e85cb079616bc2774187830e14fe00b8aba830f08fc1be834f0a7e3af40f281870ad63a1c6d3942503a20acc11f837d0d5e3cd43ac879d2bc20e040f7835126ba0c4c08994310586391a0c3c23f06fa061c1a7453f847e0df41a782d70da652f42da9356830f3a1c0e882d7047e295c743837d0da61b3ca5e93570b6a3af40f28da714ba37ec94c81a5210a225429f81871e7521167918a38820733c41b18be9020512f6aff8df4867b0d3474882331582211463c8343097a43fc19e48a5869a191c1198ac1108a12f443ed0b321fe37d23c7c0d725ad1c3683689a8854b17ec15292fe8dd72c740e88ac68a3b1564b3243a996020adc54543a78d3a246ca52436597563912162c01f0dd5066603c8fec82a70d24925823b05ae054c81183652411054e16b83652a7a492c11c82d72c164e1ca4d83650692454c0cc82c502a61b4434b86cb0d2a35fc56981e50cc2349423e851d074e0ea228ec02d01da12520a9d3870b7a0b140cc81530a3a079423e86451b6e0b5c99294bc8a3b4e1c16b83651e9e353c2fd8f84858b0b14373915302a653ca162c34906ca526c9c38ad30332054c2de86af249608ec16b960b22a6056408090e1061a00740188691181e1b4443e8d7f0bf630ea0ccc153249608e416b960b270e526c1b2834922a618c431a870d058a147436b8ad307521a540658d190e4207944e0847d033114760a985bd0d5e0b5c9c3836522a61b2c3738691199207bca7988a510361d74a78878f0a3922968e886bb264a22aa113d155044d1c36925863102a616f4357823905ae526c059870d0d964384348470d816e02cc92582d72c16526c1b283490dae1a0434b869502b21c34018858508d61c7c0cf88f51b560ea401684988e1b1a5c05b80b302b200c4235929b2979066634a81e50d2e21f445241538b7a1abc925823905ae582c9c3949b06ca454c6c8815502a61c3423286351066119c2ad80cb262a1a440f286cb01c2066443e8113114b30b46198bc1044d1c3627f949b02a61abc16b85bd1b22492c11c960b270e0d941a491530aba4c5434886d10d9607946bf8d2f1a4a066408983a7075200b4452849501c221f46168c35186e000c11384732b2d0e9e08986d101d21c3445d849501c221f46168c310422) (ReplayFast.packedGroup 6 0x2422c416b814e03c407c8eb11dfa05ac2c08df9236e1cd43e88d410c634ae47f1801519823f9408c858701b610f4055462b888a3fa22c0ceb101f23bf41db80a70b0210a434c8d408b033ac407c8efd02d603f407d80f11fca029c63491b7222e1c246a092df087a15567f18fe9096617f2291c1190b0e029c0f192dd245a4412271c43b1fc911be21a8fe4815711b424380ab09a9115e7e388ed1f9d104622192e4876b4b7c06787148743350405392df2baa3eac8ba8df8872b11cc6fc42a18f5e075c2088013236d0a065c292f083c700542368479198237e20d1c6291fd104660aa82a11fc63f940f189a9147a0a047ef8395076e145c1508fe31a82036c7f281e31d6226a4053801518d2166c2c78f411fce12fc0bd95eb22360e8477e92b7222e1c2496f81191bf23de403e85231d36068a1d0c05500fe03e44738f5a872b35041508fe31fca3ac44d48509014e3f7478d92dd0e06075c1d0859b07290e86053968325b90a0614082a11fc63ac46a080a72726348488b83959e824adc68c8efc85033f941508fe30862127c20580a7002a2204758852d0b061604065827f106a3d046a080db0e3259140b88efd1fb63d6c1b3942283c70a847f483251fbe41842148fe51fc614240538015198237e40f18fdd07c235049c98281222e1d347f085450b1e3f9c28e83379dfa4adc75841e3a5e2011423c81e2864b111426342a7a5ba11bc1d993bf0e090a8626382a1002a0a9c25884ea854f0a9c6a08429054200549158fdf1fca14247f083251fce12d42754325876a029c6da82811e8233ec6fc42ada8161522153c4e5054300541508fdf0966545a150cfe5014e131c246847f1bf23f846a08281886a0ed425293e925bd08961508fc683f7044c08880fd0a3103a6989885081c7128c2508feb12223f9a057c4790e2d023e23c957d1b4100e62cd8139248a1d5a00ac0151bf2038c7a08d41066e3f8c01c8feb12323f7c6908eb0807300546fc83371fc603941d040159a82403c0748fdd011e02bc05b8015016a00e47a088c71f9e350452b83371fc64b7c903870304861e947e386671fd618d49818fe081d3023c05780b7002a02d401c8f41118e3f3c6a08a57014e481c11f824704863de47e380571eca17647f440ab893a3f82053d00f1a81023e05780b7002a02d401c8f41118e3f3c19b8fe3123611b400a83371fc611cc7f084791fba0ee428e8efd1d2e155405780b7016a00e47a088c71f9e350452b86350c563f1c1408243011e08943b28707201e4b7a047cc6906460c947ed8395054d00e66a080391fca005452b83371fc6166c3ab81390e0a1c24387874921623bf40558fdd014e11b4239808e815735047f2803914ae1d5c382870f066e36847f140a7819a0222047cf0d1fc1005619b8fe31fce00542c78fe4802b0cdc7f18fe714ae023c7ef80a71bf2115c7a080e91a823f3c01c80151fc207ec1568cd4802b02ac0748fcf00ea0cdc7f184a114ae033431a8fc7050200543b493751d610056121828100c6088c00a84e30db215de0b98eb088af35040b483371fc6128452b80cd016e115c3e787e109aa11b423984791fc23f748e0937888af00e452b870708ad02ae19b8fe30942295c06680ab1fc215d61da84732d5e1352055cfeb0aea3f3c0748063015615d47e780e91e8205a419b8fe30942295c06680b70caa19648748fdd0c621f3c3f084d50aee11b42a793788c63295c12fd1a12d9102ae6a080391e8201d419b8fe314ae02ac3818456814f023c7ef8fe7014e3f846a083371fc63f9c318825f1fb918c685c87cd0f864c0a12fcfe1076a038c7a0816901ca3f3c03183371fc6128452b80cd04be3f1c2718b7e84bf014407290ad04be3d942ec8d4e814f038c7a0816901ca3f3c03183371fc6128406686310e0e2dfc33380a68c63038c7a0816901ca3f3c03183371fc6128406686671fd618d47e38b7f0f82468431847c181c63d046a08a570012115a318ca57066e3f8c2508410811f2aec7f387c1011e3502053c6311fd5023e5368fcf01d2023c7f080a7066e3f8c2508a57019a1f2c381870b0fba1f4491a47cb9e8200e452b8456811f0cdc7f184a114ae1f2c3e787cd0e0e1f0c0478fcf01ca03a46fc8f411a8200e422bc7571fc9023e19b8fe3050a0a1c1408fdb1fd63f1c0478fdd08b6574c6a0408f88ae153c2a9808f1df91f2e52b83371fc6033426a847308de37e47ee80e51f9e0a1c3e547c18f822aee6fc80e51f9e29b619b8fe30cce3fac48ccfe90bf242ca3e0c3371fc63f9c2508a57019a01d4758805f02e61f023e5cfeb08b63fa20fdcd41007201747e78075066e3f8c2508a57019a02d42398cd509aa08fc12187cb215a3f1c5ff81fb25c63bf419d8fda8f831f0405687cb0a9e135423684731231295e19b8fe313833f944d4c43d1a81246e3338fea923343f47f04575866e199c7f143a18cce3f3a19bc0cd01da039c6fc8d4100720cdc7f58575074201c445595f287430cdc7f58d4107423f94455c43b086a3f747f4845b1fbd0e8619b8feb01ce37e40768fcf07421c143878d410c6a23b47e3471ba40e090c318c6351f8d0e867f0925b1fbe3f84382870f066e3fac6a080e71bf203b47e795d308b60e847ee45759a8203ac7a081391fc90cde19b8fe487430ad46aa433787423f740768fcf050e)))) (q (q (ReplayFast.packedGroup 6 0x3f8c7ee8d4101b61c9a04ec1031bf2005404e80091caa052c7ee80490976049c77e80f500ee040c6fc8fe5014e005411f815b0042013c2358d411ef2153c02e843b1b963d04390827f045a3f1c0d882230eca1c1c37892dd07623f8c0858fde82b7040c6fc80150131052e081816f1bf1049e0818df9010600540938fe7097615640bf80cb1066056c017801d01fe026404b8e91091208ac1a588b305324d345ea412788aa049c7f181439a82036c0564127820637e422a801518d2120c0938fe720d2350405680d901ae3f3c7a08647073609ac87d9422824f1564a2a41039fca002472a804102063d0406881eb00263f9c0a18efd0ab243bc7ee85111d62049c2c38e7c8287040c7a0801302c63f92081cfe50106002472a80a71a82033c0818fdf086a4b7c0a18efd127a052c00981a31fb9050e6a080a71fca040c7ef843525be1c243a687050dea1c0c3d7845502863f9c0048e550ab2004c8778fdd0a220ec49c484150a920f7425683a6820711540a18fe702f6005439084bb1a823f940418009077e05b477e855921c205640ad801d01fe08e40a08527020505b61df80cf0012395449e81e302da3f720f5c4550287350406780ac82174eac057c4471fd102b67f28fe1001239546a0803b014e02b47f1843d00e21c243a6858f00123954053850f0a8902b67f28d41002a12c405684eb0012395401d80a708fe3f7421d80710e06075c96d8eb0815b3f940048e551a8200ec05380ad08da120c23f8df91fba10ec1da40ad9a820054057814f1b0e57547d5844304ce3f7c6fc80ad02863bf2057c5871fca002472a803b014e3f7421d85112925004e0048e55002603cc75840138012395402080a7002602bc0b68d4125be1c1437b810b0a12208c11f83b508da088402b81eb0ba608947e7824324223f1a112c643002a58e2110c23f010a005485692e71ffd02be7f28fe30012395402080a71fc211cc6a0843d0769004e7f18fdd002610dc7f240139fc63f7405380091caa3f946d087110e52035428892bb002602ba0f1c0830012395402080a725be0ed423690fd0a3a153c0a58efc82df0054b1e416d885200544e08d871fc5052e0048e5501ea1c0c38287370e1e052c00a816f02da3f9c7ed84bb11be230422b41db99da3ac20b1c1630012395407a8eb11a82035c93a893d0e763f740a581a38a9e43ba0c6c0dd24b902b62588587002a06347a08be904fe15dc7f28075015a033c6a040ad8956018c8d280ad2342153cadf90ef1fb906360048e55014e05a4068818d0e8e466464f8eb08287161c7f280091caa03d425580a70fbe153c8778fdd2b7e553495d411988da11cc20080511bf103f6053817b1d6237347a040e3a5ba48b485c40099d62038c7ef80a718d2046401880fb01fa03e477e814300123f8c0d1848f0741068e25984470bf900266a0811901f23bf40048fdd014e123c96e414381fa03ec01880e31fbe00247ee8fe518d210a421b8554823300247ee8fe5023210ec6a0411982863bf47f281190b0e029c95b8735222e1f6438485450a12350405392df2d6237e20a1c05f00123f740d18fe702e6050c6a081db1fc6128429141db8e7a002468c8f1b1a820c8c2a780e31fbe00542598be9022e09fc08c8587014e01340298df91ef201d496f80cf0e0602b43b084af252e08947f541439fca00247ee81190b0e029c7a08d41028605ac384874d0a8a142408941a3801205fc419855702023f8428c854f0226050c0048fdd0232161c2cf8fe317e635020b5c03f0ead038e0718009098d038e758816b002a038c6fc81db0c9a102c0048fdd0232029c634852d0af215fc00b810121f23bf41408fe281c7102c08c8587014e038c7f18eb10a5a15e42bf859f02023d040d18efc82d73ac40b58fe1094a00546608df900123f7423a804507623f9421681190b0e029c82d8b530f621ed42a786f5222e1d341ed92b70a963bf404880f902020c0c0ae416b802a33046fc80e31fc6102c08c8587014e3ac40b590770b3e3d040d18ecf1df9068e11090b082d73f940048fdd085a04642c380a720b61ed488b874d256e152c77e80e101f23f42071cfe500123f7421681190b0e127c0f180d52dda1352004c0091fbe3f946a0843501c63f8c6a092b91bf2015405392df0e061c240eb874d02d6142408b80f9066d05ae7f281190b0e029c2a240e380123f7c7f280a7002a10c407187cf0e0e05ac7f081a31bf24b7c6a041a3890e3302071c0091fbe038c0d18fe50862127c26280550232161c0538d4101b618c426a8df908da4b7cb2084070e1211443a685d901c2152a0d1cfe50862127c1dc8fe102d61f3c6a081190b0e036c318839509a905ae7f284312839038e7ef8fe50862127c08c8587002a038c1dc84fb1fc238446fc80d50ae9038e2848fdf1fca10c424f81190b0e029c2a287d50fae1ebc3e78de91fc214b42bc84bb2cca4dec2368df901aa1352004cd4102d604640048fe308865014b56851701c654040d140e3888612cc00a84e8801300246fc816b076e0464071846d08e63f8487e8fe9088a2e62071c0a71fca10f496f870b0fa21c243a480cf0232161c26a84a1094612747f38feb1fc220cc041871b1dfa3f3c85880e31e8100267f280a7002a330495c848708da3f8c7f0849d1a82036c21e86310f9e1f3438387c300e2) (q (ReplayFast.packedGroup 6 0x1c0f282c301c6026c69580d11d4a10a407a875681a300fc7c88449088a3e5c7c98d211d49026e79281d3030a04fc07e80cd01be034406b81891aca3314567804d09ba026a07ec4290bca03f4081810b19f235ac6b085fb266634fc3998735035e07b43dc90bb03ed042e3ab820d0e06075c08585fb26663b2a085d3331d5d040e2fc85ff05ed03f621481250bca03f467c81651b52107c6b040fd824a10a42f28757041a1c0c0eb80fd0216040c2ff92251d5d042e25693331a8e3b02081c7570e06075c08140fd83ae10a422280fd0207489476140fd8f5e1794b6440e3830a0794176869f06321adc7c681451ab6206c40f8f25020a017401e80d70eae1bf43d1831b0e0e0e0454688d702ce432cb8490da8157033c55a800703ca0b0c7ce903b1e4a0c8418c80ab01c6079476481651f3a074c17681251ad2207406b81fd01fa2b2429b907925f503f6070888f17c103d638181d72449038e1618ab520760c847a98ec90632001c0f28f9d1e4a0bb46b48125070a1e7c40b920b1cda03cc08f820d1fae0bec82281712332017c8e887a10dfa2b540e8820121b6235c06d9708815707947ce80ab070a1e7c40b86b70d3a038a055c0ab1ad1038e56881d1166d02ae0c2903b03ca3e7402e803d01ae04fc764810502ca33dc0f782fb260e411480d80790516038c59b869d23da07d4329843d0155038e0d881d115a21a74a5291d51036375433b87f109e1033e55a82c3019e0c8481c40cf956a001c0678f25024a1aec40f87a3070a20dc0b3881b0dfa1d7440a876d211e19ac2cc84a30526038c82080f500c2578446940f581be4b5a071c0df115a22bc96b40cf956a0794057c2c31f31001e16181e521e6089c6618edb015e29d487982c31f1a3e6418c82ed085217940678a91157222d44588ad91e321d643ce88050432084c9f283810cd619bc06b828f02ce195cb8480ab0ea6001a067d0f305863e3418c82ed0642049421485e5019e2c1c79a80e30eb220143a782190cde1c0c06d92dd2bc63402071cf350fd21d648008212819f161c09289f71e6a1fa43ac821900f2017479a88270fd21d643ce8805051a08648fd951f21b6036c0b384a325ad02be0f290f3044e2bdc66140ad9a123bbc1078ef2814736fc132800b2d2a2ef204ec0171d75021e2d38154802b16b40aa4013802e24bc25d93790b062454065822d1be9002e3548e2f238e0552004c00b010e00243158fdc8013002472a8fe50a22029c6a0809d1fc2021c005803b08520a9c0578fe2801735040058fdd09c6002c7ee80091caa029c7f2851f0a2205044d3400b802a3f8c04e8fe1010e3fa422d8feb095235047f2843d00163f9c2c78012801700547f18d411fca10f40058087076e02747f08009014e14840a089a50a360462005cd41002a3f8c06d809d1fc2021c7f4845b1fd612a41db80091caa00ec053846d1fca10f4038870b0fa213542c78fe7001657aa00ac087002a12cc274846d1d62005404380ad1bf2033c0518fe6819f350406780091caa00ec0538173193e4c0439640ad891a4b92009c0131e8202747f080091caa029c01d80db01c601c47ee870b0fa213542368473251237e2043ceb11fbe02747f080091caa029c6a0803b015a021c6f440ad9a8211bc7ef40a38026441c7a040878f6a1ee488b870b0cf6327a024c43500e20a843814013810e3ac413f804900263f8c2c980df02d2029c00a80a31f9e02b48cc8747244d02b60048ced1ca9028e0048e5501e6004c0248fe30b26037c0b480a7056206443a391990ecd01260098169001239540538eb119da46643a3808704fe028c024408780263ac40048e5501e602747f084a702d201ec053917901ae3502024c18b06fa0abc6ec8fce802702747f080091caa3f9400984a91fd601246a0803b0eae1c0c0eb81da809301247f24013810e3fac7f28013009322ac6a04013810e3fac0248fdb02ce3f947f3809d1fc201ec0048e55002a350401d80d70eae02ac3828709050a4fbc38787491f9e2fac00980fd02fe37e42cd8efd04b23f8c49e92a91fb9004e0b380091caa029c0098277031a062c11f8fcf06fa3b42055c05d0155021e0048e55010e37e406880491fb60a4c0b38fe5013a3f8403d8d4100ba469493a8eb0810f021c7ee8fe5015a350400a843d086a3f8c7ef848d082102b60248fdb0526059c7f2809d1fc201ec0048e551a82017401d80d7015745b43ab4087813a3f8403d8fe500923f6c0b382931a82017421d80d722da05aa024cfe51fce02747f080091caa00540c080ab096a0a7c7e380871fba012428883b31a82017421d80d702d61c1438386f507b211d46fc807d11663fac2c88198810f35047f38181002a02ac25a829f1f8e3f9404e8fe100f6002472a80a701ae021c4558feb051a4e7c758408781ae002472a803b1fce060400a80ab096a0a7c7e38fe50eae1c1438792b91bf2021c476823f1f9e0a641d740ab9fca3f9c04e8fe10012395405380151fc6004c06f859b1bf201f44598feb1a8200ec071843d0eae3f74381870b0cce01443b087d11f9e02ac04d92f904ce08fc7e38f7903625c2a04ec09d1fce040c6fc8fe508aa3504056814301b23f8c7e784830216099c7ef84350012395405392b901c23f7428882ad2b7d02760048e55024e3bf407a81031bf23f9404e8483090e) (ReplayFast.packedGroup 6 0x10a40528fab051b188c32185e116f63e8c696427795160ad40528b3104ae2ccc7bb81f315c208961888f8c814b095c599828d04ee02941488b0e814b0a8413b828d0b7a2cbc1d48b0104ae2ccc54582c3159e07941478f991f1a02943608219044a1d6436a82f285430a345808b350b7a2a2c32783a92a920554401880d21c61e8ca338ae123ee539c05342918c360a3e1d482c3159e07947ce427784ae2ccc30b86a70d2623443218b410b7a058c8668f451a9e3854aaf86f909fe09dc1e2428d966a095c59986a715161b9414680a705220c44570929906ba2c3c15a939504ae2ccc18a89690dca2b3c0f2828f070e0e5c7c7429184ae2ccc37286c524a22b3c0f28b0f280625a40378d2c851b095c59986e515160d2415a828d0d8a4944587828f2806264a147c06f04490a36545825716660ad41a486e50d260c544b49299161e01bc204822595162cbc56782190eb21fb4ac5822516310a2e0378d4c85031adc40a881b0eda1bf413fd0d502be552212bc25716621a745458b350ca2432a133c95d204d095e12b8b2f0122095c3598b2f04ce001a12bca8b166a09fc34d86b710361bf43218609267e2c3c15a8d591632095c2638b2a84ff533413bc3f702a909ae34b84f7079224d2133cb330b8e53c41338b310d5e16f459a8155161a366c23e4267965e2ccc56794b084b7155c5fe425981c6459a12bc5b7050606e47db8e8f04b508ae11d892683ef3a4c47041eb96a247220e9c2b503a22d44a8841a383b20ce2053c0a702aa418489c40a782aa074c0538ba30346072c788826483472bbc0538ba3034607dc5d0869d0d6a20548ac81d303d64e8431641eb84562bbc0538ba3034607dc5d0869d0d6a20548ac82e50596074c0ef81e103d61a544838e9484572bbc0538ba31716068c0f581f717422a9c15a869d0d6a20548ac8aa72a220b2c40d875d042608640f7806f133a08ac6e88b8084571a7435a881522b25444165960e83ef029c5d181a30d7620548ac8aef014e2e8c0e985b5035e072c0f586af05ca0b2c6c893b683d7029c0fb8ba2814f074c0f58b812806454c05341eb8456074ca7f8b4706fa074c0f58ba103e62e2c0d18b9309ca1334869900c8347068c115c1d329fe3d9c5c841e3857235620d1c1e31746074c11580a78d5213dc4ce89070346029c5d0422b95de078c5d181d304562e845a3915d154e2f7489c422ba13207aa0f1cb8b0a8626740f181f7968e074ca7f826503962bb457741e383a653fc13289071ece1d1435884f712c21d0c28c8263005e0b640db85d92b9a18320e9c1d303c62e8a0e9c1f715de2e7c5c581d304ae26741158aa703ba3cd43ac8f3284af500c0e9422b869a1b94112cd0302a9074e5778b9f17162e040e9899d044701bc0fdc1d90572086478c875883a72e7c0e981fb120e1a4c746815483f72e7c5778ba102aa558c0fd422183b20acc79a8fbe83f716c4423891283ef078c5d18b8b173e2bbc5c983d103b2173c3f688051ab20ae415a8b811a3e2a9a0fac1d919563cfa0f1caef1b4e2e7a0e9c1f503c5029e5a381f30bca04940e9831d21a6029a0e9c00b171601bc0aa86a9024a13dc0e941f583d62e7c5a38b8116aa0d8457741eb968e2e0430b82b9174a43340e594c115dd078e5d08aef2b5e46e20edc6e516a9074ea808b93168e10645c58697120e068c5d084e503e61334b298d4883671944a8740d586423f22047c0d5011d06c64d089e6835f3fec132418d87e206320d1c6970c2e419c2da86c322621b941fe83e912560c5a005c61d001506463459500831b18647a240cfa69e13e482780cf2009062e0e580e0831357fc938417f89be4814a07417387e2409402981fa82df06149f2416d8a5a1a242fc917a82d705ac19387f88293014c0a4416b92fe290c29c8a5c82c757ec2ef415b9bee37fc1068cce82970b5c1864143a0e641bc21a8d6c824f16e42f0411f86d24e8a08cc695290d042e5e08ad503a22cea068c98301a1040e27d8d5081fb156c87040f58d66286c13240f384ae0992071c5b70602077c0f082df08d200d206fc697098e4afc27b906107ca24d413140cf809a51ea055c69d1f5e17aa052c43b087a34d2050c2b301370d5ca89403b887610f47c890f11f2d001e16181e51bce028415a8f8d06420b0c0f28de70142001c01d82b51f1a0c641768cc308523e7476d94b1024a026c2e78f911f7634d43f9844509461d7c7c98d2b082e036c10987b70f720a440f6870b2885026e15a809b0b66172c3f9875f0ee6084c0d99532813704947c6831905da3e7405286710b961fcc3f6875f100a19ac337809b043102960928f8d06320bb47ce91ed03ea026c69540a1800e00ec6f3877703ca001c01d8de729622a0454782b919862a4c8ff950f083e07bc32793a91ef5026e2f284a301b6351c96e8f930e0617fc3a792531eed00ee00381e505862ad406780ab0c4218a42f2809b01be049407a831905da038c79b920b1c8e3a9469580f3007610a459491170e1201c405080a525fa38142238f9281c7001c04d8ab501c503d655a81e505863e34071cf25070a1e7c40b91d114ed037e0f283211f1a3c9406883850f3a1e7c8ac881723a21adc33a8d5b026e0b9c59d409b819e2ad40f282c301360c847c680d10272356a068c98b03a2265204dc0ab0c5210a431080cf156a))) (q (ReplayFast.packedGroup 6 0x2762ec8622811b004c08286e50d521b0c027808d0bb20bfc945408da6121b9435486c30026116418a8129020a454c28f8e0d108a00ec0f98fa701ce013ca3e8096807725ac501810713c5004e37286a90d86004c00b821480274c2418a8013025204148a9803b20123834b5c808d12d245744b5403ba6120c54042810505560e740728c0919324024706810520125ae409790d901a2202c9b24013820a1aa4984831522a600ec155839d00260b140978e0d2d7225a408f821b013a25b4aef877b0eba25f4af0409da6120e3418a8bc305961a24a8885710eea438c9d8890a802700ec40486a9020a0b1437286c30c460afc43d8013013a21641e0409d8dca1aa436186231b9e1204325915310f61a4c5bd95c107b1004e37286a90d86188c6e784810c96454c00f801d07f60b841d180130a5900ee37286a90d8600ec04e8622807704a408286a926120c548a9803b04360b14046811fad7225a40e888670ef654244b5403b820a1aa49848315058a5ae47c58dbd108a04ac4b482cf03a225b408f868f0a5632fc15a803a823f1aa498486e50d260d249b9811f068a0a843ed869105df13fc87042cf83a23e2c16782b503a637bc01d83a4858b13dc28f852b15ea14a2094c6a922a649a486b8205040e00cc0e180c9084e384c29540458d524c2418a9153008a435c102917d040e4ad400f8033058a02d406484270a56402427f805b064e02661b28b6e80b7025c04c801722ed011637286a90d8604a4022805b05f21164295804f26120c5435482f10dca1b0c349868f09ee0bbc8a08399069a087c6d2812f12e10be68a99309062a1aa417882f90581016e8a99309062a1aa4178805b05f30e741cb405ba2a64c2418a86a905e21b9436186930582016c22c82f926121aa48a9831505e20e5a17cd309062a1a4c17c852c88b3175c3114397825e25f217cc39921ed016e17882c1000614ac34784f705de25f402d8409041e33846718ce9189e339a177c5d91d8901163549309062a011414dc72f022657acb374215a656188a022c21502520184372930922a61a4c1cb812f071e0e7417c82c100b60a141078ce919a20bbc0b88045009e09c49b84045a11a3394670800301a6011423a829b21ca139c2498ce7086e2d6a14dc23f224a0a6c24d8ce701d60e7a1cbc12922a64c2418a897c842b1b9435486c326120c548a98e9f017a031c25f82150a521a24a6b84f721c209bc1608397073a0e341a0812f19be25b482e896a842b0b1402a894882531aa498483150d2604a422d90f1076e085422c9668842b4c2418a8cd91cc2397c21e821488b74c2418a86a905e233647308e5b086a0856855897082531aa49848315025210444b8821505e325140894129825225c417895eb042a59bc08942f18e5e085666c90ab1cc104a67d384e70e5e396466c843b1cc102360468916801f07cc16686a50b62076496c87eb0fe61dfc3f2875f0efa0bc417a85eb0bda084c10a946d02e20a4c32982bb0252003a22cc7db2b6d115e9848315071e0e3448b928f259604ba22acfc3041a36b2228c4450a5510ae26384451289106694792ca882f569caa944119fe2402c21d84351fe5030e28c815480b7016c9e68d6680b7030c02d440981d604ba1eec2b9145d023616090b707ba04ac04642c185823634108820f1c850f967198cd3041e38d21eed0b727990f6e15a955887b3597401a43d1859a55d41ab93af041645921e4d1c9014d0f162db80671f5242cc25e43b98f3a2014ac143b585723e821d9c2a700690ec634986e3002e42221d7d137102e4d4c17243a986ba54da1d3c58702a90e8e2db8bc720590e869b283d107a6291a1cdc41922c10e560e58105265a09921c3c45d04c90cf62db8e7484b3462c12c41db8dc6076a050c6a301410ce634f90ca866f370444a4327a2fa424a191c3f120bd0c4627b83c881730c4c05c428f8d0a0a3a181c697223d0046073801085ef17045b142f3926e3d62006c66100190b7e2de907a85630fc4556414d8c8e0532157c6e717a501360268f6c855b58cc89342a78c8e44a2150c50107450a4698689c6851f19fc584428d8d2e267a145c2d701c635ca0acd28f02b109de3e2826a84af0cf44524225a0c2055210ec5b10ca220ac416882f0fda1fbc37e940f214210ac33440a5814a2cc410e85b7165e2a2c4088b34843b087458080a516620ea45458b350d42194471f86dd1c422b8416b935902a9087610e8b0f04ae2ccc372930b014a2cc412b8b330dca2a2c1888ae10b2e45fc597421d95160ad40528b3104ae2ccc214821d044a2b3c32190cd0c122dec13b8311062a2b8480f896903e601bc69f8d4b16fa3ff213bc21d044a2b3c8668643014a09dc0fc901e84ef002410e8225159e029459881f315c22e6c0aa421d885202945988257166607948728643205a3b8c13b8b7d043a00240f98ae11ade4d0a10ec42904ee2df405281e521ca40b4598825716660c4418a8ae112d207cc14585d9043909de54582b5014a2cc412b8b3304ee0c4418a8ae112d207cc0378d3e84ef029454582b51662095c59991531ed22b82112c429014a2a2c15a825716660a347ce82770c46089480f428d8852029412b8b3316fa0a44147828d26850a3e2148b7d014a4ad41474291814a2cc412b8b3306220c5457092b512d207cc0378d26851f) (q (ReplayFast.packedGroup 6 0x35604185c2814718ec49c863e813b402404e86b126b216dc323801709ee1a5c0748f510e621be204ec4c700b7140c16d801d005200bc358805b0146597438f809d088a03c41e691c701aa1b9c08983eb2d2a346c94782af08fa0dac18694c30662089c7e28fc11d5a270a06ac0a30d62597422280f1238e140c38f805b05b600bc35880d52d4d03c6051801d005e016c0788ddb022503c607880a30d62597420585030e3e14a42b8805b02260fac1f8811b175e59b48c296768237038400794dc81e3028c358965d088a110c014801d005e0274281871f0a52016c07c81130d2e03c4ae886b12cba140c08d82db005e0a3c095830d298639747f78f6e82570604379862f2505046e2818031003a00a4ae89015071a2c5a078c69700520074358802f013a140c38f82db034a5744078818101aa1fd43678e0925063dbc31b8345240503c634b81a52ba21ac4281871f005e597416d830d162e530c7b740a380b6140c018801d0052389c75a8697126a134202dc031005200bc4ad817f1c4e00bc00e81e90d62597422287c70a062c9c2948029005e00744b280f10062256c092812b061e028c936811b04064c1c05a829700b6386c003411b88da028c21482db005e48240c08007047e005c69d81c1240e0a64938815a81e300bc014803112b6049416d80f1003a1ac417681cb02ca04ecb2e8949097e05fc2148965088a028c93681a32412060408d41c18c9a09f45ea8093053d046e23681cb103a0b4414c80cb019a03940ad80430396379c11f90110116481c3888d072332046a0d1c1cb003a00bc1019307016a0a5c02d8e1b1bcd05fe7138daa82cb072c095c2db1cee00c400e802f0052256c358965d129212fcb2795ef083e382a094c6951dc2394a08fc20d1f6103be1fa83e311de1a5420f86190b6a0bdc4a3409d883a5974550852a81334d940ea96b880cb483c1d640498d5a1eb201dd147099100e60db8cfe80270a6c178400f801e004c04e803920124c2418a809922a600ec4b4804900de1b9435386c30a5617fc03286e50d4e1b0c30b8d4b08ae079a032d309062a01944b4409d8072402427f8b5881334c2418a8969009201bc01c900919d2019629c89ec80931b9435386c30c3627a2022c5ff232500e698483150d4e1b9436186930091004e00780130dca1a9c3619309062a1a4c88e804509ee00e480440458dca1a9c361861702aa4f445df4013a2a64c2418a800f0d4e1b9436186170c361a4c009804500ca211401d82cd03a65ae404c800f00ca1b9435386c322a64c2418a8693008a07d401d405187fe1014028825c813321641d04065801e019498483150d261a9c37286c30c2e004c022811303b2335c42c81e480cb004c98483150d261a9c37286c30c36185c02281130f5a076466b94bb19c20794674883b07aa10dc5888ce7084a10241cf404589ee4024022894480b356dc47582e080274c2418a86a70dca1b0c30d869300260124804883b1472191498486931a7a22442bc8cea8093044c4a284f7008b17cc01cd5b71b75004e37286a70d861a4c00984f72012415c08282cb1e56068a009c6e50d4e1b0c984831522a601bc0ec80130b9e1fcc3be94a112d5004e0378617085e0f4c21d89b10c8a004c1d88154802716f40ec81e513123ed43f485f910bd003e00986e50d521fd4215800e805b2b6c579401194e607cc504400f805a454c98483150226003c37280130fea45fc21486b306fa004411f8039064e000c097882312fa336201cd309062a044c372869304e2005c8a9806504da51f2008c12f085207940688cd71ca238ec71180d702ca00e40088e4f0b36152c3a58cbc8023111c10f80111c9600dc72684a5009100e671d84291aea2412016c013001e454c98486e522fe0c54089839d0d521a4c01681e50582435c1029163003e13fc022402d805a454c98480130dca45fc007831502260e7401c86ed00b20e64214806522fa0f9404c800310b202747308e2519b204c434c409d83e63b1a04cd15326121b9418a8113073a0e64032869304e1019616090d7040a081c1939177003e386202cd30907321b943498edd149d01169b88098807300bc9478205058100b698483150226003c009802d04ae004c37287f5001e4c2418a8113005a454c1a486a90d260e3c1c6836906ce4ca46b88039088e107447b827101dd00e6295852d0d1e13fc2ab912b1e864a8c130844b096a43e4801402da2a64c2402286e522fe0794016838d058100b698486e522fe07948a9804506921fd435484290d2634a4032805906822b4c160930903ca0c541be839d005a490c46d80cd01da04bc0688e511c46335c7278e3b02ca35d401c40598d1e1a3416e852b088a106c1608923005a0162032d3090dca45fc0f29153008a0d241a18bc301fe1a343448833058248cc3204045a1ae070493b8bc2801f1b9400987f522fe1aa42149309062a454c082804500ca147c706803b26ca003c2cb96b9013a242c7b98ed30fde201c67a866a813b4c2418a915300762794485808d86ba02c2032c6e5002645fc984831522a60f2c4238e0d00764d947b9817e808b04140e5804509ee114428f40459c1a00ec9b281f3198e242a009d309062a1b948a986930d521b0c02281050252004c046809d0a3e38344318845007607cc7d38411211a139c8a6806521c9) (ReplayFast.packedGroup 6 0xc080813502fe03848ac876d039606f4a5094e7040a2282001c10102fe000c03d83f703c901ee0bf91590006072c4d982ea800705fc080800307f218243b6807500f222349e0885a800705fc27d807322b205fc071815902021db43f6807500f2093433b80e5047603e49968c01079601ec00182e30b9a09c203dc07301ca08ec60084fd00ee01ec0fa84871c6e0b8c77b40f980e60564072823b006a0b3403b807b020a03e4175828f081a0a6c68882111e1d0a6e34b81350c6e06bcadb86b1053d0a3e039823b006a03e44ad80e306fa04d4359807700ea37846ef863729ce0c7a072c2cd0cee04d4039829b054203946ee80f90bd200d40d7828f053d0a86039807700f601e47848ff501f217a2072c07308be121c304829f051e00d407c809722d60d1c05a80e4853f0a8409a429b859a19dc09a8073265a0a6c14f848718020a3c150c09111e10a7e03d80791f120b8c732429b80ea01e46f682e300050a3e09a8073005e27742e2892706a607bc449864f0155093608080e3026a05fc8ac837d0d660b9c082932d000d07d6039823b090e07d411c86450d2e0cd419d8c99049a24d41478685137d0a3e05b86650c7107d6071807700f63c549b8833b194607d2126c0e306fa04d4359807317ae0c7a0acc68f05960b9c0828f1d0f8a23aa080c0e302fe207c3d1915900e608cc0808c7910ba0d2c36f824d0466072c17282cb1eba05f40ac4101a2b205fc0718135049a0df4080424da2ce072c17582e5020a0b2c179821584b235ca0bfc78900e608540d1828f1266093448086df02fe15844a0417f851e068c40f87a3119204d450f817e851f08540d1856710f2087c441417f826a038c0bf89b90121087e36f81e7843e1e24071807700f2079c45e41a38346216a138ceb3115d08562b7887e828704d4a2e94ff126214dc4a540e3826a038c35b81350d36238c09a869b0d3e23ec0a1821510e109b60788154842b04d434d82148287050c09a80e30d76041434d850f2012252a130c32d121909369fb88c88493235c9fb890882ff1e24126824927ee05fa124c78912024fdc126417f8ace240a071c17f026a024444688610492205410f915900e615848b380e3039654546b9425d846615841e2425791fe0bcc48042498492216a127c0e1026909364648567119905fe438817f10c2369c09a420782261a5c7e6417f902a081c3b6807500f20934127817f1139093e471881321c604d4039969113e215b42b288c5030e2332126c81502a6087a124c81503471db40d1421f8f124fdc436421582a62432103c78911ae4fdc0a98908840b01d403c824c834701d403c817f856a093a052c0a52ae225a209ac1a3112e01d403c885b026a21fc430820510d205fc0e882490ede44dc1758107107a55c40aa417f82fe21c40d182b310b50816430817f10e2068c42d82cd00ea01e415981d10c0904d64308897026a0814441856910f213ec03a817f10e2068c42d80791d661dac8d993f710da1a4c03984d90d52471c95f84f720c223ac2fe8944840b01d40bf88710346216c03c8eb30ed646cc9fb886d0ede44dc44b84f92056041489f8869299251442db888c826b0814441817f10e2221c0d1885b00ea01e409a90a710ee3acc3b9880d2a4508162b288868347081c44388970dc608144418567034621fa103c2050aca220a102c89b02fe21c410382050dbe04d2102c20710da08143c6883109fe225c354869300e656ac2b6889310f216f40a88461200a1a44803969a840f05fc4388647112e081c1a5946b110d081e44b8207293a029a103c07700f20cac3c48952840b05fc03b807910da0cac43841f5a0e23d5c1bf903681cb01cc065807700f2377478380e505f63bea0f3c32b11c505fe007889682873df49fb41358ada21e2080c6b3028503ee0b2815481ef0f2c6e240bd8d66001a049c5c7000d01660408083017602f499040138d2e005c0b284c720124afc009864b29fe0fa42db805901f60434a238b99026a40a202cd18b0c96453c86080348027004c041814309f63d3495f9009098e03c400b84f70d2e024c35685bd145a079c02c4093898e050c009847f02ca3d3480480f1211a187c296857f0202214c07b401382861934804816502fe01f404981f50afa15fc0658d570c021a144b1801283eb050c263864d02ca13dc296852922161ab45bd417f8286193400b8697092a43e4740414381e20c64804816501e2131ca7081e929c60ef40bf81430eaa439a0a1c091060228fc1b98a97028507a61db94e083cf444c2e282a68383347413a41a3802e3ae40b2932b1e2d059683080f102ca068c0e080910a1a53720e0c1a30a1a3bb20d2d21704f9068e0d281a302ca402409584c707e6044407c960d01e2024483090e6834b068c804812b098e0fcc08880f92c1a0fc48308956834705940bfc0170d2e1ba48444165898e04ac07884f7001e1aa42958445062e1b220adc62108a504ae2639009021a0f8427b923120c2056c4b1812b1d35056e323802b010202ec44082df014504ae32383e120c2005c34b8231199a18fc0518467179a1ab443e411980aa016a074c4c701d213dc08c82b08237402427b8743098e016e02d811081e30274074c2d905b64afc0748083006a0efc46740e9813a1a3416c82db257e191c27b863f010200d426383b72c41))))) (q (q (q (ReplayFast.packedGroup 6 0x554c0e882d3082e15a42b78105171240ac5c342cf856e58d212ec13303de13bc4b842218d4207cc3289553100e200c3f790e30bde4ec420596a2800727a40018643147d000e3238003158a0b145da813504ba3cd45f1879d100a04e68fd810121b5000e16282cf000619145d640038c8e000c16786451579000e41382cf0cb2195c32282b703ba191c2e382c5123e097479a81e505861e7411093e52a3e3e6409c816700050b3e3238ea70b8e079416282c307b63c64402866f08f611c423b8def1f2a364c7c842c5801e04d2158c0f113fd0a9e5768395063504d65218135147e369c4f441f584760cfa09aca4303ea04d44f4415faaa6057ca99413583a204d20faca43054e190c2db918b0d2a0ac40fa81cb035e092c8868abf11f228da0faca4305620a9c4f48ac50d36081440f87a3102a456417281f50596054c55787c9239a07bc37742b1948a0a9c4f48a43030f16dc0f082051026438c40a915923161a5400b8e27030e072c0ef82b0830f16dc0f0918b0c120994886818707650a9e4ff82a70572290c8e7881f0f46564452242a7948627fc8e782a7144a290c32189e915da072c23e947313a2290c2db881321c620543c4918b069a459c52281871072086c3898a128583130c1d442a78b6e0ce48e7864f102a4f547a7876d22b2086ca84953315f2072c23e81af08ca28ea127c6a5239a451489e40838d660c6400482a7049d020604080831fe90afe16e8e7e85630b941658b4a855f2dbc5ac8e67177d0a9e57689fc854b189c0fb4249849220520cfd2110145065e0cf819711ea431439090208543368c157429f959e0f244f8429ba6524c4c55b8f50852b12dc93e4051a9760142147d0091d310a2e01090e52c4e3a4cb124271840a2dd2130c357059a1e8c3be86ff070237aca50425d9e6a0ee212bc61d2cb1094e0aa946b1779085616b821484a31aacb2c420b8d4219442d887e70fe2514c90e41b38ca216c405581b3041652c2127cf2915b90936b13895b0b76177400c85de849742fc1324249a2b24f745b795df16b100a63598029295509163708700840b1adc34e91d1040a03c4263824515ae2cfc73382b11805091610284c70796402408280f10d6e19d433891d1048a092456a85c90fe61df407882e71525092612291d113f2399c53b4245840a4744a7f89af14d2474439541e183c250dc132421f883e1a04b104205a3a205547dc879081df03bc99f41e783ca03820a0c3850702094c0b389d2826b2e3c1d7864f0ede04d2001c0030f1d04f600192d68127000c6f9408f80064f4a044c003232d01fe001926680fb000c8d24041856a46ea014c629011e0224314808f02a601042fa82d704ca06bc32485e30796079c03f8081005201f404183471a460d4424a84c50126150c29b81411095024e35d881b103e1ef43d1844101263b6471e813d107d079e314804104ca178c1fd85f5221a506c0fe915e81272dbca8f893e811317fca0d86af05ae385498e82951f950106314809302a643cc161808902a617fc81a81ef040a0d440208b07070255ac3cf84330eb6085a044c2c321e6001c16b9613116e40ec2da86af0d2a07f42ff80891f1a18247158acb0ade1bac1fd89468113385414a8fd8808343cc161804103a207f42ff8f8d1d1e3f62020d0f3058628cc02085e50c4e40ea020c00905ae29e4357830506a207441c0879d22b21e8437e876d05da435412982eb200201043a8870f1ab219bc2698088811f023c049cb1315861abc0a982c307b607447c681e70c2e2ecc049864f043e086c9ea421f83a24354125876f06a21d6c9ae81ef2bc1024e3b1903d06a20a949ae408f93d2024c51f815303ce0b0c1ed821f158a2ed45c781d11f1a0ebc29f85d90ede201c8198cbb21b6128c047421f82a6474440a881f0eda1e8c1028351239a0dd4557864f026b04d49ea420585ae1abc18340938d66054c04941f595062c5498f8aa283cf0b0c1ed903a837b15e497941a388c621aa0bfc1dd264e52820acc64b0d2a3b320a1c52f21a904d610d94c68203061490040f9acb20552072c5b7211a108481640e3802e097204ec243048e3e1a03dc07b048a091c63b407b98aa090c62b4079816a198c21384e91a162e0a03bc3e1125901d6888826480e716f4141406180c2017410b400380ea01cc09a8003102a1adc34e88930cea1aec8e8814304ca072c102852f11c501ce0398075826a000c40a91d112be369c4714073826a000c40a80750d6e1a7444986bb23a201cc03b807900f6238c0a1826503960a2c130407b826a000c40a91d1117101d609a8003102a473c8e888fa8007068c001813500f6072c03a81e701c6474416b809d1295038e03d81cb0346079c09a80e101c60df4432407b8006456409a91d10d6e437447140758ace068c0018135049e087c8e8894e800721843c4876d01c601d403c93f7000601ec75988a280f701ec001817f0f1203940e580f908ba092207cc17f000601ec0ec80e588da1e249fb81350a12456417582e5020a19dc33a825721d6092203dc0030f124fdc0bf915900f6228c07294a101e22392072c789000604d40e5826503b2092203dc7890eda04d403a80792782081412481cb070d000e0bf91590eda01d403c8101000601ec07c81cb05d60414827825101c903e6001824e81cb229c2b488a880f7) (ReplayFast.packedGroup 6 0x48201cc23f0076179401f86950cfe19f4349860b0c5210a4032807b00fa329c40087b10e1e13241088c2b0072319203ec667007501ee0228b670d2632cc6508287095a351c049812519260c7417d8c9b02e23112032c04b007b00f41088c5e807b199c1088c648077179401f80450da61b446448c85182217fc2fd80db1902322c219803b007a30a4032827518f602fc63e8c43052605c4049910f011231fa032c045007e17946088c890bfe32042fd8c8b190a00f4614803b18ae26b434a867f0da2042c63d806518fe4dbc31c406580ba036c02286931002351c8d08125063a0bec32c8c7d188605c403e403d808a322464280db0076315c01e84330d2a1b4c36586930d2e1b44042827d000e089c23e846d225a022c03d829d2ce205540cb80648117022c12f87108077011434a869300961f8c01c81e518fe00dc614823f007502269b78c828097015c3f1403f8cfa1a0401f84b3232100fe054803f019a318201fc11b0152011401f804b008a315c02ac20f18a5012e1088043841a319a01fc0a900aa010c08d8131014e034c224803f0852012c0df918f011204cc38187af192210546474133808a1d5c62682111895022607588de80970a8c2248429008a1b4c368827502661c0c02584290eae011434a86930da2084462681791176089c0448006826711243d781330852317420a8c5a82671ebc21480450422320420a8c7e81a7318c02280d28263046c054804502661794ac6411b8d261a5461086210236015605486950d2618a46108c63196a01540a540718c0e4b1c01984268097011462b80d900e204c461f40438086046c02540d384223222066c045183a08446434043814e02a434a8693000603346208003008a1a5434b814b1822304c60b828500c610b460a83ff08fe12342368c19180a129402180d3048e44940b381751816441c60f414b8006011421a8211190103366068c5d086a3182053c04b014e1a543499566814f308465a841f00ab1b4c36586d10006029c066805511962132025c0a9008a56340a5403f807e30540258c0c82973084099cc890243084463140a98152048402286950da61b2c3688133088e3084644814b109a265c0c8c20f18e9052e0908133088e5aaa099c1210266113a09acbd503c904ce34986950c42046c090412d983a1a54947869711963f446034121a836000c61080a71969033634a869708864a92054c057008a1a5436986970da2079417f8d99080e12340d240a78876329201fc03f007a316a044c2ad08f9011602280a90112029c33e868306120e347c24045814e1a0402280a903de0bb4044837d05561a4c64b838d073a0c3c64e8c51188e059c066897f024208148cc881b0e8e1d748da8216819b04b461040a9826a1a5409981e50112029c3498697019a089c16a8091159202a477a815481531a5434980030c5202a209ac695026607943498697063a316411380d101222b2429d8c948267022443d80a70d2a19f434986d1026618a464b831d026a2d0448a41358d2e49e40aa4133814e046e340871e819b1a54349868118c61c7c31440898112033436886d31ebe488c33f86cb0d2e57fc40c927123d20e4c0aa84db02350336911869306321a540f28c591e4a063c955810b06ae3232044c68301120a647184089a3d20bb405386931bb20b1c0668133043e000ca0d8c511962250c64b860706420bec65c8125193a311c2518293011104ce10f811b8d261a540018629196230844de84ca814f1a543498621014d02a629b8cb4814f19fc36895ff01524c1c63a80a7078e318a053c69521d9018611695ff2541000e09a800f144a04cc4f4813500061b8cb2480a7057228fc78c879d100a4f94ad1866e8007052c00188c302aa04d43498f3d0296046c0aa4003858a2894099806102aa052c0018135032259cc30b85b522b6015c7559627051a15b45e74191814e018451f80e385723c643ce88051b9219ba053c003026a072cb39819080c304d40a5806117be055400180a7147e456c2da83f707fa0fa45e8828d17b5029e0a589f101c62ec45f1806117be055472080a705ae28b2071c14b05da038a0a5c2c5144a052c522419183b228fa0a5c9ff06ae052c4f88155041633cc27c950106c228fa0a5c9ff06ae56b415c91cd0f421bf42c5866e8267018452040e3826a454c5af408d80b2038a030ca45026a003c030808d15be08845418af9275a0d446fe8ae8811b0234099406180c2023403081339426000c09a949f18722892030c221026a04cc030800f155d01861108061026651a45514133829604cc4ff85e50322527409a4191826a215c69e935520b224dc0c8420b967228f20a5c1350dc604ce158815480c3088400181350d26527c0308aaf169a3b34371826c81af194497a8763041620ba030c6510d4204d49d682b90cd60d441ad8359100a201c401880d22b21d6c3f790e30f464ec49f289ff0d560b5c03082e70cee17ac0f7830c80c31634030814b0bde085c25580d7026604f20a5c1350d5607bc0a542218d4204d4110865113d20b4416e82b713fe544c16b83512aa60744403841704021d6caf0825d04310b76001813505a2527c51242d193d208841688651026a554c15a81d113fe2014403880322b21d6c87195df05ca5784a1a8b79059607bc1a894b685a327a432886a1059e)) (q (ReplayFast.packedGroup 6 0x454486f4121812204840988101201204148618a08824304b4098809102420404001853d205604147a68986826304b40de8154825b02445df80910202402408289ea82430b5404880a9020205540908f4716e504860908101015205540488a09000614f41e1915082430404054815501223d1c5b5411b8aca0072080c09113e5038e2db864302c643348c584651dd60a0c0dc8505217a3cb206dc6df04b1034e3218337007903060fa8928813708749d84089814e235203ec2cd06ae1de202dd32502a9012e2668002803b012c533805b003a55c4502809b14d20d5c00e86e300fa0e049d787a10ae21bf42d284c50cdd01f615c809a80b7016c4bb406587a6000a025c07d00962efc6d380c08097022406989d700fa29544428205103e1e8c53480650096158412293dc81a7026c060878703a20a02044c065145601f40448f0281832d6403ec07d003a1acc032801300ca02162e380bc80fb1e1c032805b00fa2bfc59689691e96072c35b881510361db437e808517ba09fc54440859e9201f63c3805b12ee298c7a581cb0d6e20548ac8e2880b7049402d800300fa0304042906101c205cc531408593de0214060805b00fa1e1c0018a6314aa14eca4081cb01e5030602d80030182034c8308b5881a73d24060c07d00b6000c0609061144d030603e809114d2540c4eb8205103e1e8c40a915901361e1c52a808503260bac173814727b9026e0328a2a80fb01f453389d700b629a4001801d17da29943508065145627bc32882b7104e026c5318a0501171874128407d80b6000c00e8a6717da29a40328a2b14ca1a84328807d14320d545fd8101210101f601b8a67003a1b8c1a5908880b701f421489ef14ce1e1c2a186b9102a1f4c02d808514aa520499781cb009619e428a83cb07a6178c531405b80fa299c3c385430d7220548ac89ef024a402426392bf020a016c89f8a0480fb0074a02807d14ca019451589ef0852049418b82630572044c0428a5514d214e43288e6b2cd63a2a03ec065145627bc00e86e32c92088c531401d80ca53b4a78801d143229a41aa807d14ce2e3472093ad0396298c5328617219901f600e8a61143229a41aa91eb14ca39c429e8533000629545858091031a298a00ec01d00ca28ac502807d14ce022634f93970f3e0ae4ac88a6880fb0194515801d140a27bc5308a6906ae2d3c04483610396275c8b38a62803b01f45338a61003a37f44eb808993de019451581d101c6298c2b68a4915fa000c1699522803b0d445308065145629a416b801d13ae0adc1c081550f36438ca1a8a2d14c9007601b836f06da0d440328a2b110a29a416b8f5d22ae438400e8031126a29943508651167a16646eb407d80ca1acc374807d006e27bc5318e67144e47644eb407d8d6601f403286e902b101f64eb8205103e1e8c40d86fd00ca28acac18a6080cb022c53089ef011201f45348065018203840e5931f02a62862060c03700ca034c324918b1b6e037c060808900fa0194124820481a701940a989ef01820194044807d040a20548ac80d3159a577c5ce40d393de0304044807d1cc61dda066c03723b1030603280bf81e20554054c03717dd029e0ec8f188127462c71385b709ee2104392408b80ca054c032808900fa29a42c394ef040a204c871881b0dfa05549db8bf71f5a221427b91d314ca041413b4089a2a60192042c10714a901f65e290e7129a037c032c00f00ca299a03dc64b0605019601b806514d21a6c03d81551e06012c32493971b6e1e2c41682c127b901ee032807b29fe3c8203dc065054e53fc7a440658122298a02bc6e7054101560ea95f8809738b452a40458a9a41845b740438b8a00bc00f8ccd06a60d3a01fc2ed012228bc176809114ee1a7c35b881f0f462d8201ed6711ea900ee21b8002807308143df843e806f00dc01d8039007e00f4021812d0da20114369869503ca2f5400f8279251e1a4c34b8b67041e31c463a86290096049420c8c2f026e31ca025c42918ea17940258c6b25ba1c0c3d78801083e31b2025c69704de4dbc6368c6f246e045c3dc8055185d010e01b86d1008a1b4c34a8039007a07945ea801f04f24a3c01d85e5007e1a4c34b8c85182231dc6338c7b16ce32243148429009631fc5dd936f190e320c0219237022e1ee461880558e16578a025c5e5008a1a4c20f8c81093e20046a387b7024a07b418e82ed2001010e02286950d2e049409b8419186100de01f80450d2a010c0f281b9242608fc6cc805700a600dc6428c11185231fc61884790872481c09b8c86806f010c0dc8d9900a6015c01b869503ca08fc909803b007200fc349804b041e31c46138c6b185e31d4264847908721eac9038c6d026e199c2fc8cb6809700fc02192130372366402b80370d2a079411f803b0d26306c6028c150cce132423c8c2118461eac2fc8c16808700e401ec03d0086015460640438422030201ec0451822010c62b403b8072011434a86930c4230840c88c888073011434a8693007218849838c211912048402286950da61b440db8134807300ec01f804b00ca00e401d803f0d2a079401e85fb024100f634a81e50079019601d803f0bfe181c6588667197100e601d803f0072012e61085fb1846199c60d4039807600fc01c8ca9195a17ec3338cae807300ec01f80390bf6250c001844d0096) (q (ReplayFast.packedGroup 6 0x6e490980c9001a125c105863505c2592c12e92f28193190c03981b90036067437381b71e9e082c97180c90b5215e423541b784163e0207fc64300e6439403a807900364f5418590550cc603fc0de846a81ff0674373918b22021ea413340a98036067437380010c863d140b180a90516353c200847f0b5901e603a800301a6190c2de86b3063206dc03c95d51af2206421e909080f301d40018643036e1acc18c80730bb208f403c93d50bf23f2a03cc5d90002000c321853701fe207c3d186b3063206e490982510ff62ac403c8d5284a30004001853714521acc61e8955239908f62ec8003058609547e5873f061506de359831900ea000c321807301a616f484a85d925d22064af940738e4601ca03ac5b500ea0b240db8ebe8477312400e40e981d20552115c673000506462e8931d21ca06420c4c059177d02462db918b01ea03cc886824b045608ea042c64704ea062413d40598122021402c41b38296055202cc0591a890216078808482a3203c36f846502a2141474e417b8a4a007202ccda7010a1acc02c817b002e1ba41104195a62644620bdc091010a3e940bd4151846220a202cc091010a0a0c4f8864d00b2081440d86fd13f206cc4fa811b02a21e14001864f28dd05ee0788b5881bf037c7d282ae810b05ec0428777139105ee2e38de682b7157400e408582b6193c0428091040a20543b687ed0b8e0b540ea85cb0b5e4ac410d953282b70244102881b0dfa554a09ac01f004208f4051412d950a2bec5758d97163d033e590906109f22124067412b85da2d0c5ca40cb94460382030c6b3025a067403080070b4202f600b824680c304ac0968fb90a5a1acc0ca819b22163c9c280819d02f6157c05e829b0c8e256409a84b921fa032c11680610f4e18f4243815a817b04b40ce80bc82f704ac0968fb9032a1ac488a86890e8a0674102881f0f4606143598007003a4e2c1a883830a8104b60aa812b0d6203c43a284f702f6476c4408251161a1c74070412b830a04ac0ca819b033a024401f88f316ae04b4359828d16e2107c2de8d25000e383ca32428da94a41d440f412b82aa04b4095906103cd06ae7748f711c3a06ac7444285879e000a141c64d02950a0600b813284ff527400e427d8ace531213cc2b92ada473213bc65f0896000a133c8f50b5900de01b837a838300dc0e0425b806e096a130c0371e79097e01b86da82db00dc0b6425d806e448212cc0372b3d094601b8e8c849300dc49a4247806e4222122c03721e908ee01b915e847300dc83e4227806e40c2111c0370de5088601b8edc843f00dc71c4217806e2d2a106c03712b9082e01b8db683df00dc78941ed806e59520e2c0372ca506be01b95d0832f00dcaa84193806e4d5a0c8c03711f1063601b95b682f300dc4734173806e4a720b3c0371d99056601b8cea829700dc88f4149806e458a0a3c0372319051601b81c4827b00dc9704137806e444a09ac03721f504ce01b86d6826300dc348411d942e041c4f2407b97ce44d203cc037000604b403985d91f9612cc2e8801b0ac605140ca819b21f6467c93e918b269e157c47a8d33002e08e403c92b280371acc096807300020c7400d807b023a072c576896a823b00dc001806f020e35e466e85d10c4e1ab4867407b80f61acc18e811d0005006e03d86b3063a000c00d811d9e6225a200dc6b30002000c03d8073063a072c798801a80f7000c03980010396150c29b898f00372bb44cc400180e604b4000801b023a01ec0a49008823b4024039811d0002052208ec6b30026006a04fc50d0025006e00d800100e6072c0988ede80370004039812d0d6600dc1fb8f450b6e189c00d8fd31f3e0bca00dc00d07ee2c8470a81350265000609694ff025a01cc263800109ca17642e985db0006006c5bd859c8037000c0968073098e0004272918b0bb20fa404f801b0b39027e1f485d3003213dc815813f153e14a200dd11b0c0612e47a74001806e04b403984c70bb20fa42e985db00361acc000918b026e248427c857b22260c6488d811c800304b403984c70bb2006c03d86e7033a3be404f879710f613a449080ed036e000209bd18b014606e4490401b825a007c00d802107fa294a09ac037126e446c27b826681ff474452586b680e700dc001812d0b6e06bc132860907ce192412590cd231603fc4758073026a1e4429b815523a236dc40f8a291e0609845ac413584ca462c2db90cd0c92092c0d7860907ce23ac03985610d7604d45b74073806e2f640398c25047614142f84135806e16dc0d782650c92092c8c581551b6e04d449f8a3517b201cc772823b0a0904d640f87a310361bf42db81af04ca5524a8f864f1dd63c0c1ab879081ff04b42db81af04ca05547d2812d0b6e06bc07f87910492474207fc003025a16dc0d782650c120f9c324824b219a462c07f81370a6e21bc09a91d0826f04b42db81af0d761824132918b219a192412583e701fe00742b38135903e05547818b590f225a441308a2881ff00dc5ec8073184a08c42fb80350a0a141c07f90048267000c18e8fca823b047400141318006150c4bc412d81220406080803f14110486257813c820b159c591410180060404090810501223a64096881522b24d9489f8a08820b04840808091000604c42a1828f1336041418d413182023adc0488a08825b) (ReplayFast.packedGroup 6 0x34866833d039602345ec8271003a20542b391592b92061c010402780b2001c0138a09007e002401482830aa100a602c800700a2009e003800900b20814078881522b200a407080cb03960bac01393648053001c0788647001a0164359802902264d943108e7303660c82014c029000e03c400b8027000e0a6c02c8151177d00a600380f1001a1acc312802910e63ad41154029800e03c401386b3001a1894001805902264d9474c8e88804f018409f400980b227cc0038027017e0022013c029000e191c006808d01ea077c35985b703c2462c0048205102a1e2471380170472453c14882cb004e00741e2856904362c7c57595c715f500a6003826d0011009e8c583df0549002600489f88037191c0464009804e3d24006800913ea507c4f14009800e006c06d800d004e03848be86470d6600b45758af30012529418c881b069a1bf4122948b13e1006e01380e10396001c323800d00b22cdc571928f0036507c1558af1187a08cca4a804f216634e2013c007001a01640138029166e2b8c59d86df283e2bc2014c007001a16dc0a64027800e0034359801d004e462c86994f12d2203d42b0831904e2072c004881f010600b43d191cd06aa2db2013c059020241840824021a94247244fd4007801a0164013800700422a34aab8b368043001c014800d0d6616dc5ec802116b1001e0138007008a379c0068059263e2bb402995571536054c554405396e2054c5d340458052009c003837d001a09c440d86fd0fe21d7440a91590eda1acc2db80f517b200840e5801d263e057c57682e505d619dcb5c8125008a2a740a98aaa808b47aca318651214205d42b980ab00c607c41af879500fe0aec10c93930cd900a607081cb03ce0034138881b0dfa20543b6802902be2722014c0e10396009c98f81e70c86001c006827110361bf440a876d02be2bb4014856d13b2082c4e64029954a054c54c4027801a09c440d86fd102a1db401380f50396057c4f0402780b229da010d061004d001e0068271102a1db4359800710361bf407a81cb02be16dc0108fb316de0114013c6271ce900866f1854d09f22fd490893d50c9e4294335401b83e647f4a52400d801a00a4010400d80b6006c02c80270202003432285bd010200a435986ad083e21d4331805309ba015c003405b8052006c35980070c8a082c029c01b00b2009c1128100805300a48a1864f046616f41808d130696191c00d80590d5a014c68681c10556543c53b40538b7a00a4180834b2192006c02c80270202118c02983ef050623ac5ae40298c8e00a41a6824500a7006c02c802700a303ec08040398c8e16f411695ff0cc60aa2014c01b004e016454b80290c9e0dd402c8413179100a635685bd004e019cb38801b00b2040420f8614804f006c01c81e7003600a401382d70c8e00e41658205103e1e8c40a9159029601440c582e480a3016459d8b030dc22bc201cc02705b60b5c3478f75003606242de8081004e0b6c16c868f020500a601382d905ae081440a9159003616f4014826d053e421c232811a8053006c02c94d4804f00a401c8051004e16f402d40518b7a020405a80c5045a1e9a013c0290072005c2de86af0506191404093250326065c0d7801b0d66014c0ae8073241207f410b83ef012a18a403a88f5218a126449d8051010a16f409893910a42009a03ac6b30afe3dac0c18061064101ce2de8193035e0a0c02980170c8a0204236932505da0ddcada9619244601cc118821707de025431482091fa206ac09f816a80e7005c2de81930c7e4a84a2a85a680a708cc8919156807300a42de932502aa16f4040801b01bd00a62de8193264a006c1c5402183ce006e2de86b32316190c00d86af1c4e03bc01c826500424c940cb8131032641248a783bb01462ddc0dc921101261fec09a802902a60c842968d2f04ee49f409f40218072006c03a8643231603bc35785bd0d1e008447784232c41008616b82cb0d1e09940e58003040a207c3d1881b0dfa20548ac876d1c4e190c01092bf03c2087c02980730dce16ac1728b5880e709940e582e502be04b40f18a8080a70b5c6d8967d02ae583201cc01b00ea190c8c580ef0b7a1acc0398091003e0fec0f0824b009e014c0e58123098a01e434782cb079a23d4049840b1cde000c102881522b20b944b4898f00de00e203cc07b00f1024e2de866303fe519203dc4e1001a190c8c580ef0d5e01ec7c281ff0bfe1e6447a407ba31601ec9ea88b302d90246359801b00ea01e40068643231603bc713809301520244304910d1dc2092401a88fd046e03242d1825d1e9e2d24343847f02b256d42d340c9846e190c5a486870a5a06041118376815301e4713918b0b7a176405482d911de035478540a98c86462c03c85d90d5e16f4098822703724bac9ea85f904ee23d4aee868680f300347138643231616f48668f4502c63a4c0fb81290492353c0fe802505ee332423f8521169240842d38161064101d68c5801b1c4e01d47a28a0702a901d603c826500ea02a4a658154815301e413285d90c86462c00d80ef16ee139413b407580f20994321918b003603bc2de80e900ea06440cf40938bf607f45084079803601cc0aa4075a1ca4432039c6430622024a00dc0750002055403c86e704be190c03985bd01a601d403c80a90bb2006c70a90e501fe)))) (q (q (ReplayFast.packedGroup 6 0x279a064c0010dc61e4a062c1c303f103064758041845e380a016c00f03ca042c02082c3005a02be00781e50216010405740bf800216dc32186e32c923d3c5dc892f21164a1a05dc491211a09da05cc06303f5012e0258b1a815b0d8c8f4401d803a35fa055c06319d102a613f800081030004a028092801f003c000407faa42139201bc259006e01fa027c08110aa01c402740a380024b243f688050fe61e8c09c409f813e028c6be806f213d028e02d80771b05027e84d8d7b00e6425a04ec2ef2145026e0ec8a2e812b00641d3409380320552048c04d00a20ca40ad4085810a005c9c686b1061a408c20f817b2cba345a042c6b1002e343c891836f0e821ffa027cf2f21a2154c863401980020064804404994ee28249d78a2e805b3e5c014c0591a55006601686a9005225140488019001e13dc3a183171042188c2f98206805313dc024919309ee1aa40078019005201240ca842312b6043408785bf002e07bc0a28084809313dc04886a9009213ecb1640498122006478b40279f1632fc0398026805300640f2810d021e13dc09280910d52003c01685090092161c3719659280a131c7508f17005246f409d84fb0ae215f4028852b0b5a0b0c3118d172c9e122c48b882528d6013c1a787d50fae05e40eb874701263c94085818f11b20f4444f4093815a4adc8588dd2809300640f2810d09ee0244354802d0136012440e81470292414405d81028093024427b86a9013600646f38049013e14ac0f2809d097e0114165813b0c4617fc48b8095104a024c2cd805903a627c204fc01903ca0ad47c6409d8d5214a204dc00f0585012600c81e5021a0244354802d09ee01240498095028e052405d81030359025604886a909ee207485686c10a5214ac25f8045098e12fc0488019001e07a423f848b09da04cc9418333069d012600c81e50122003c02490ad122e04ec02c88251a56166c559404989ee1aa401681c5028e052405d804912b5024e27b809100321aa469b8f97041e14ac7de8f7f0bfe188a048c6a909ee02443fa83250a5502460b280190d52079400782c309ee00b404891a9038a42b2048c16500321aa40f2800f058613dc01686c10e3e071440e40198736024435496490c2e16d402486cd20124da42ee85df109e0062048c6a9001e0e6cb2486170b6a1b343679009049a177c7af931c805b402400084c7023200b446787c7088a0982046c04b0cdd0036872800c8027004c4d54083823a25b2040cdaf1b3e345203fc4b10df5000e220800280f7103c00140798862000a03bc42f000501d6219800280e710d400140718872000a034c069000501b6036800280df10ec001406380de000a030c5390005016e216800280b310f400140578a62000a029c54f0b090076232801c80a315e400e404d89fe0072022c13d04b900fe352913c80631304038402da80602e2014c04d1b71008604083528027171c1ea400783ba209c3278f55043643540a190830edd00060008059257e001c27d8051002623ac516401380b2014c0038001005a004c35684f70c8a16f404f821e8027016402980071e9a00a402884fb00021ab426384f7257e40248778485090e09ac2de818d041a008408186a30222051477c8d3917ca00c432782cf007d001e00380010d5a016402984c709ee4afc8048061110214943aa84690b7a06340bc8db2800f016402984c709ee0fdc75483e917320182000c05900a6004c03084f9257e15e400380011d524f82013c073004e38041208e06804f0274780400180c60004009802900c20164029802700f213e402b8351110214643a183cb07c223ac6bb860f0ae213142d286cf0181009e009800100b2018427c802900c6014c28d8519079635dc3078571098a2da47b0401380b253fc02c90610026018c00085b1007e098c013817f0041004e02c8053008a0a0c009404580a6011402c806109f200a4031807506a2016c03c85190e8601da03cc00100c6000c04d857119dd016e029805b00b101d627c80570002016eb48801280af3cac724404580c60164029805700c222040168029008a0c8c000850d00620d5406b40458006015c016805300b65a4403186a1008a00c432884cd0b29016e0308db300b1015e016805900524184001806300ae000410e8f6301e2008202cc05900a63e9402d405780ae53fc02d83ed1b85015ea7f805b0c4e038a029c07500ae014c421815480eb014c0aa805700ea418427c88810dbe40140e784d7057a033a03ac00100a6055402b802d004e076407b8dc680e73e1c6f882431f2500060008a7480cf00041294063800229e2030c00121cd016e0008bc480b300045de4057800253ca029c00129b901460008898809f00042a340458002294201fc00113bd00c60008a32805b00045104029800229f2013c00113ed00860008a0c801b19241f38126801303741438120800f00cc018873880030024006800101e2001a006c0090006001c32380270b6e003401486b30c4e418c7a78bb921161c32004c02d000e009c323800d011a00a407081cb001200fc138801d102a3ee48ac8020807f001c323800d004e023401480e103960024138881522b247242b48a14805b03ec0034029804e00a407980072316068c8a78561039600240068271102a45647138020805300343598627004e16dc00480070c8e) (q (ReplayFast.packedGroup 6 0x1b540128117006200cc00f891d11d204d412d4037800a008405b8033084e09dc00f802b005e009405980b5022e055447a80310066007c0158013037200bc05991491a2e02a2018c16102ca04bc4da4027803e00ac0178925016e02cc36686cf028e04f42f0807f225603f4a8c4021aa76022c012816d02a9005600280330456005400c953a802b00bc00a801f002600ac4928005016e02d43328020802b001401981d70455004e067801902aa004c0b28025003e00bc00c8115025e25a405a8005016e00cc213816322764bfc0b6801501da039ca9d8e1b004e07444b3402781f225a44b681ab008e07ac027807720a50056270816c8027004c0498019028e00942d680b3016a043c05b8033000a109c07684e1035254ec04f817902fe005414282b5008d0056095818916c9004e3118005804e191400980270daa00cc015801f000a23ac0fa4005802604cc01386cd01e6009400a86870009005601880ff0066007c201801504ee039c0768013013e04cc01281730292051409b8519039e09cc023882500b60dfc0bd4015804e1b543668031005600bc00f85bf026600cc79c801509ca0bf429081ed00a205cc01b8640802b006401380251bca0552009c1630266009c36680f3002a05840a981fd006203fc019801f080600ac01785bf004a02dc47581310086011400c82fd022a139409780128087058407f94eb04ee014c07680e7010d005609980270d9a03cc0618014804f00ac017801f0b7e04cc019802711de010c098804d01870064045c4e102a90136026801904f9021e61e81e4808700ac00f8027006623bc0fe94a9002b009400c803102960052013c027003200940218521010e03b4073808b0062009407f80270bfe03b40618005803200bc00f81170009030e0f290ac804f00c407f81d704ee03b407380270117005c0d2402784ee039c0768043006203fc05a8161013e022c0c0817f03aa009c0f2805b97e2245c039805b1a61009eb38936b004d022e0b0868f01fe00ac017801f0b7e02dc05980b50066079402994652ce206348a486cf01fa155c17e807e80a717ec4ee404f80b601bc6b040479abe411c039904c8087006400f802f026604dc0a281490062009405a8117008600140ad40438d9e052c04580f9215900c6015802f003e16fc099814d028e00c40a481370c22183407080c2806304cc0a686cf02ae010c0188687057e0e42018c133029a1b34021868f028e00ac017801f0b7e02dc059804d00a600c40df81b90c22183407080470c6a013a018c0190d1e055c015802f003e16fc012803103923f440024031826605340a386cd226600c47aa404f8452013a021c0b305dd00960218033004a3ce4067413b9b0a1ff408fc1ad00ae05e2012c033016e010c21380eb004a00f40ad8093033604ec0c140138026133c08f413b8a4205cc07b403d82960202012c033016e010c88d8427005e00ac00f80e30c1a0094366803c8087010c075801904ee5a6409d89508087024c0ed80b7016a03ac13b80192d321994015953b028e010c78f41db81d609dc07f81d780325a620d0c14709ce068209dc2770bb2033a06fc13b01e2037a0d0d5eb0b49047e6c48ff7023e083c0d0904a8277024c06f8081027605b20e9c6490c45073e0bc8065030104860908122823f362408f8ff6824301941428120838b051c0aa409d835603447cb400f801e027204dc00f013506c600781b08117003c6654049801e0122000c08b000104ae007812a8387003c8524043801e010a0e0c257000102960528000837b003c98b41b7ac9200020d9d299000106be00783dc835b076c00041ab801e2612002c00f000906a61e08000834f003c5d441a3801e0eaa0d0c00f04d1067e0078cfc833b003c8f44197801e2ac20cac00f2445064e007855e8323003c85a418d801e0de20c5c00f034106260078b42830f003c4d04183a50e0002035c00f00d506060078a9682ff003c54a417b801e3c920bcc00f168905d6007966a82db59d4000416b801e37620b2d5710001058e00795da82c3003cacc415fa8d600020aed2c50001056e985800082b3003c91c4157a21200020a9c31300010546007834e829b1b0c000414b8d8200020a3c6e30001050e35f8000827b1af400041398d56000209ac6a9000104ce3538000825b003c4fe4129801e28c2093c00f1469048e0078a288243003c5db411d801e28ba08dc00f139d046600783728223003c0d3410f801e0dc2086c00f12dd04160078b048207003c5814101801e268a07fc617000103ee30d800081f3003c16140f7801e0c5a07ac61d000103ce363800081e3006408940ef801e0b0c0f28f9681d303e400040e38fea000206fc00101be033c04086c10179037e007800101be033c30e82c31cd20794727800f05723c92067c019019e055206fce8301be39ec0398ce681bf003c0718e8519ce03a406f801904de393c1088cfd1cd103a600c80011d0a17fc72f861701c6339c1db94bb2811038e7418e7900de339a070c3b7257a0064705400b8016000206fce8300de01cc73c8e9f1cf502b600780ac81a7003c000815501a628a2044c00f011228a206dc00f062e020206ac3a701a9035e00781a881ab03544f840038572018c33788070f7627b403080650005035600080cb01a759d40c291e0819f471c00040cb801e) (ReplayFast.packedGroup 6 0x840ba901327aa035c22a4051819e032c15c809513e2051c2f280210006193c3288b3b01ea190c2db80bf27aa423498380512bfe05ac0ce85ac80a33f542f39052807b188c067402193f201a4067802101fe032c01e802d14fe006401e802d019e008407f80f500a22c9400e805713e10146065800f012500f600c80690042032c06780ff01ea25a44c88061150e003c5924021803201a4067800301962cec5468b23007a00b44b48061004203ec0078b36807b01a40018a8d1676033c0658ae30142194459b8589007901160228af0807b006401e80cb0566000c00380ff03662cec5918061014a2b8c02f93ae803b032c02d8ae504f21314064400f85661a8432892210402200c0c2800f21c6405a001c0cb019e0074001805101f62a4c59f80a30125014602880650196000c00e82b90b8e02bc0858a931a6a016402a400380a2000c049856f00e220444fa40718b8e033c311801d151e2a148fc857102b9000e00c815500320144067803d0366019400380cb003a0ae42e3858702da003c262857120fe000c69a80a5031d014600c89ec803b00644f6801901960074abc880d02aa159c3d193e5030a014200ec01d00323b9a00ec9f90c8e194432789f50ace007202ad33d253e0152037c0fb019d01a6067803d0179010e00c804280a30144007405f8ae2017a00fc01f05d6143c2898f99255e413200fc01902aa1dec8ac86fd0f3a19bc1c284c5003d017e00c800f02a9016e57283570209014e00c8a5e809f006400096b8809b2cdc9d68102808b0d2c0a382468077018c6b34039803200044ea4037803225d2019c147019900be3d994a0805b054c040402982860202003c0190102001c022803701f603fc1ff82770bfe00a40198039005e00b46af8059209500e67fb80591a8500be014803701f6011407f800707fe00bc1078d890cce363a019c029006e03ec02280ff000e0ffc13b85ff1b163fe4019820f209900ce040803701f6001c07f83ff008a09dc2ff802c8053020401b80fb008a03fc00383ff04ee17fc0268029006601c40168d6680670204014803701fe03ec003804d008a0ffc13b85ff20ca00b607c9103037a067c4608038805300dc07d80450076037c28880d2800f020400380370296064c1104007803205540408033006e03ec02280ff029606142d280cd005a15c4003804f056a079407c802901dd013e04081531396032408d4033810200dc07d8019008a03fc0a580f7022602b400080cd03ca5ae4019808102a603e40d580d1013a00a60148f98808b0064022404d85720482023c9ed01122962022c08101d600dc07d814b008a12cc02386330501011e040803725de03ec26280ff030a011c02781e5009a3e640378d2a809f0204023803725de131407f818503ca013401b80fb01d6441c07f8f9b1f22053c6d58f950476154c77981771a2d013692b817a808f0114021803701f612cca2c85670121011601b80fb220e14b201bc019006d010e15c8122806f04cc074403380c633a466d8061032d00be07d85f9052a09da008c0810136379c11f81cb02a607640e68a0911121a8c166835707a200bc0088a7314e242bc897865b0cba05a43c087830f121e7c1c082ab01ba35c46ea95c7143900be040809b02a607645048de7003229640178a4d0c9a06bca85864f1eaa450c10d85d5143900be23681d91da9002603e9575237e55cca60816900be0022003c08102a6063c1c4817a8003020408981a7047e001c017800102aa03e415b80330382018c66d403383ca379c723403180c239aa000c155010200bc159896903a2001c11f811301ee00c400081e501f2391a018c58712d208fc003802f0566044c07c8cdb00d2074417591590f3a1dec37e8771056602340a0402f82aa048c015c5670151001e0d880071c1a08fc07c802b05663dccb118200805725a415989b508da242c1699220800f020411f81a7005e00ac4b4803126ca001c32289b4805f0ad411f80f9005e00c49b2809903463e6407d8061017227b2018c0ff219900be040823f034e00ae0f280ff01d1009600c8122804327c429a8b22803f06140b64015a4d20314817400f828e16a2002c015001e00cc01084272bd6031c002801f005e060c08b8111027e036a010c015003e16ec017802b026603fc0db8bcb0d9a1b3c07c8e1f0bbe071c30681bb00420cfc09d40218d9e04640be8158802b04e40748033001e03fcaf5818302a9003e00280150042003c0aa814702ca062a010c13301fe4e6200ac00504ee54ec3248e1f01fe003c040814b02a6062c0aa400f804209dcb4c8025002a00c43678033003e00ac47581352bba003ca8c403184ee5a640128021000a007c00a9277032200ac017892501c61764aee8d9c804f048c45f8a5e804b008413b96992a7619241a88025003e00cc367891d007a071a012c2772d320084002953b005e007c08b8033005603043248097026a056ca8c80f70a5a155c8a4813f046a395a010c2772d3254ec08c80150042047c012402184ee5a64a9d864900422f2c70f80f90ff9008613b9699004e54ea00ac021002a016403c8d7c804f02040a5802583263c7a010cd81213a01cc85440159b0601d484f401380320712002c019002a00143118021003e00ac0178925006e17840028013002a02dc019842704ee009c0e984e505fa))) (q (ReplayFast.packedGroup 5 0x2600c89ba800f00645fc40058032002401e8011000a00b49b2897b022602aa002c019000a0ae400381550026003a008c01900260014004803d0572001c52c806100ae25ec535802d001f16a42b88048801300f400980190126001400180070b5a131402381d900ca575a002c019019e0474091800500ca03ec0008128800b000c08e81d90b9e1fcc3be801903b23cfc1758187005a04b2000c0130012000400782ed000a192c093816700d602c2002c0050021003e002800f0023002408e400f8032002c0048123025a00b408681b10226018c0308ce880130004007802d0012004450780030002003c01680090bca093c00d806a8023004c32593ad02ce01aa004c00f005a049400280030126161c00a8a090022002200ac00514ed003e00c8155001e036c000800514ee179401e93ad06a20d5450e82d700820212007c019001e05540158036801f003c06d80130032002c03080010bca014c0138355142e033410a400f8032000400580030bca003c031811319d2041c7b980430029003e00980190c9626049d6835512da0d2c066806680030064001801d000200b4007915d0259003e00e80031de20074159800303a203e4067801f001d007608d801d0016070c010802d13961b744f040218032275407c8113009e00c44b3401d800a276a007c0190039001600c80050246003c3288003076a523a00ec039005a280a007c053000b000c0078005005a513400c86510d4200140168003001e041c0ec810d009e517c2b7808312e60d2c326815f02a90016001800f020e04240ec8005141e04b4350865128be15bc4fd8019140204b40ec948f0fe605542b587a30ee6051c06689cb05660502007ca6f0005001600182ed01b604942d881d9005e222c27984f503e6076435282cd0b620f5c285946d05d2184c3ba805d0eb21e043fb8213007e599c17a808f09be17b406c919902e206d425681988007000c0078005001601bc59b40058032003c0678029004603fc46e801d000a024c0c180d50096192405d83fb07ce00d4af5965c803b00640aa80cb019e008c07f82b90042007401689690076067c0ca817501da236c9ea401d801e033c01180ff003a2cfa011c00313e500566b381751b59003e2f2802101960ae40678051001e03d402a802320d6190c00a40238032033c07a819f032a06f40118297000a080a007c0cb012a27c42f28003167601340078355008a2a3202ac0cf01960ae42f280210c4601547ea81f300b22b9c016803b12d10166067802101960ae4028906b0bca188c04a89f10c860394829807b017e2e5c82186352032003c1ad828900da359a02ac0510bca) (q (ReplayFast.packedGroup 3 0x24a004c00b000b001406780ff000204a40008009000a033c07f801a801300240168005019e03fc000800d14f600041ab8a0a801b024c0028649001200b415c800f0022057c06780ff001a068407c801303220cbc96a93d48027410c81f80731ab900460a88012801f001400b80148013024c00280cf01fe000c000800f0202271415c801f001226dc019896d00220072004c001000a033c07f800f0ade002200fc0010006040415c8009019e03e44c681d1003d003e00280cf01fe000400780610006041c07880aa803b243c8fb401980320222009c0131e3d006e00c8a4e802b004c995401180323832007c01914b5) (ReplayFast.packedGroup 1 0xa01bc00080930016002401280070006006405384c50f3a05bc0b6400b8056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37954 : (runProg 6 (evenMask 217) (s37954,get4 s37954 0) p37954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,Z7615,(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R Z4955 u14 14) u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1760,(R Z5852 u127 127),Z1760,Z1760⟩,⟨Z2655,Z6975,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4084 u14 14) u78 78),(R Z7749 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5195 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,Z6506,Z1953,Z1953⟩,⟨(R u121 Z2952 121),Z7158,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4383,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5345 u90 90),Z1385,Z1385⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6758 u68 68) u75 75),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3341,Z7326,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4750 u14 14) u78 78) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5514,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6851 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3574,(R Z7497 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,Z7654,(R u65 Z23 65)⟩,⟨Z1044,(R (R Z4977 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u107 Z1802 107),(R (R Z6022 u52 52) u68 68),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7038 u75 75),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R Z7780 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5222,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),Z6610,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R (R Z7198 u75 75) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4470,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5375 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2226 107),(R Z6787 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3388,Z7371,Z3388,Z3388⟩⟩,⟨⟨(R Z805 u78 78),Z4828,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1651,Z5567,Z1651,Z1651⟩,⟨Z2490,(R Z6873 u68 68),Z2490,Z2490⟩,⟨Z3617,(R Z7523 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,Z7699,(R u1 Z40 1)⟩,⟨Z1077,(R (R Z4997 u14 14) u78 78),Z1077,Z1077⟩,⟨(R Z1844 u52 52),(R Z6182 u75 75),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7078 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4266 u90 90),(R Z7823 u108 108),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z5250,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6718 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3115,(R Z7240 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),Z4567,(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨(R Z1496 u125 125),Z5419,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2261,(R (R Z6808 u28 28) u68 68),Z2261,Z2261⟩,⟨Z3449,(R Z7413 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z851 65),(R Z4888 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5630,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6892,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R (R Z7562 u52 52) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7721 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R (R Z5029 u14 14) u78 78),Z1109,Z1109⟩,⟨Z1902,(R Z6386 u108 108),Z1902,Z1902⟩,⟨(R u117 Z2863 117),(R Z7103 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4310 u90 90) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z5320 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2071,(R Z6740 u68 68),Z2071,Z2071⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7278 u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨Z1578,Z5452,Z1578,Z1578⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6832 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3517,Z7461,Z3517,Z3517⟩⟩,⟨⟨Z909,(R (R (R Z4936 u14 14) u78 78) u127 127),Z909,Z909⟩,⟨Z1740,Z5691,Z1740,Z1740⟩,⟨Z2611,Z6926,Z2611,Z2611⟩,⟨Z3753,(R Z7591 u28 28),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R Z7621 u52 52),(R u1 Z7 1)⟩,⟨Z969,(R (R Z4960 u14 14) u78 78),Z969,Z969⟩,⟨Z1764,(R (R Z5962 u68 68) u75 75),Z1764,Z1764⟩,⟨Z2659,Z6986,Z2659,Z2659⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4097 u14 14) u78 78),(R Z7754 u28 28),(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),(R Z5200 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R Z6526 u52 52),Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R (R Z7168 u52 52) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,Z4399,Z460,Z460⟩,⟨(R Z1391 u75 75),(R Z5352 u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2136,(R Z6765 u68 68),Z2136,Z2136⟩,⟨Z3355,Z7337,Z3355,Z3355⟩⟩,⟨⟨Z778,Z4774,Z778,Z778⟩,⟨Z1634,Z5524,Z1634,Z1634⟩,⟨(R u46 Z2455 46),(R Z6858 u68 68),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3591,Z7506,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7674 u108 108),(R u65 Z28 65)⟩,⟨(R Z1049 u53 53),(R (R Z4981 u14 14) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7043 u28 28) u75 75),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4223,(R Z7787 u108 108),(R u7 Z315 7)⟩,⟨Z1177,Z5229,Z1177,Z1177⟩,⟨(R u7 Z1993 7),Z6634,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7209 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5381 u90 90) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6794 u68 68),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3415,(R Z7384 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z809,Z4842,Z809,Z809⟩,⟨Z1656,(R Z5576 u127 127),Z1656,Z1656⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6878 u68 68) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3633,(R (R Z7527 u28 28) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,Z7706,(R u1 Z44 1)⟩,⟨(R Z1097 u30 30),(R (R Z5004 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1856,Z6270,Z1856,Z1856⟩,⟨(R u126 Z2815 126),Z7086,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4275 u90 90),(R Z7837 u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5271,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2032,(R Z6724 u68 68),Z2032,Z2032⟩,⟨(R Z3121 u108 108),(R (R Z7246 u52 52) u75 75),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4586 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1530 126),Z5425,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2266 u43 43),(R Z6813 u68 68),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3472,(R Z7421 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z859,(R (R (R Z4921 u14 14) u78 78) u90 90),Z859,Z859⟩,⟨Z1706,(R Z5642 u127 127),Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6896,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7572,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4063 u14 14) u78 78),(R (R Z7728 u52 52) u108 108),(R u20 Z157 20)⟩,⟨Z1115,(R (R (R Z5035 u14 14) u78 78) u127 127),Z1115,Z1115⟩,⟨(R u117 Z1914 117),(R Z6410 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7123,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5328 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2079 u120 120),(R (R Z6744 u68 68) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R (R Z7288 u52 52) u75 75) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,(R Z5472 u127 127),Z1582,Z1582⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6837 u52 52) u68 68),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3524,(R Z7472 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4940 u14 14) u78 78) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1746,Z5715,Z1746,Z1746⟩,⟨(R Z2634 u52 52),Z6940,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,(R (R Z7595 u28 28) u52 52),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R (R Z7628 u52 52) u108 108),(R u1 Z15 1)⟩,⟨(R u20 Z982 20),(R (R Z4966 u14 14) u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1787 u43 43),(R Z5986 u68 68),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2663,Z7003,Z2663,Z2663⟩⟩,⟨⟨Z286,(R (R Z4102 u14 14) u78 78),(R (R Z7761 u28 28) u52 52),Z286⟩,⟨(R u7 Z1148 7),(R Z5206 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u110 110),(R Z6542 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7182 u75 75),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4422,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1427,(R Z5358 u90 90),Z1427,Z1427⟩,⟨Z2151,(R Z6773 u68 68),Z2151,Z2151⟩,⟨Z3375,(R Z7349 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z783,(R Z4789 u90 90),Z783,Z783⟩,⟨Z1639,Z5534,Z1639,Z1639⟩,⟨Z2461,(R Z6863 u68 68),Z2461,Z2461⟩,⟨Z3608,Z7514,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7688 u28 28),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R Z4986 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1823,Z6126,Z1823,Z1823⟩,⟨(R u117 Z2755 117),(R (R Z7049 u75 75) u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4245,(R Z7799 u108 108),(R u71 Z319 71)⟩,⟨(R u56 Z1191 56),Z5237,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2007 71),(R Z6682 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7217 u28 28) u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z555,(R Z4511 u127 127),Z555,Z555⟩,⟨Z1476,(R Z5398 u90 90),Z1476,Z1476⟩,⟨Z2253,(R Z6798 u68 68),Z2253,Z2253⟩,⟨Z3427,(R Z7392 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),Z4849,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6884 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7541,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,Z7713,(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5010 u14 14) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6342 u52 52),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2830 56),(R Z7091 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4288 u90 90),(R Z7846 u52 52),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z5298,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u56 Z2047 56),(R (R Z6731 u68 68) u75 75),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3204 126),(R Z7259 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z638,Z4650,Z638,Z638⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u46 Z2299 46),(R (R Z6819 u28 28) u68 68),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3500,(R Z7440 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4925 u14 14) u78 78),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1724,Z5656,Z1724,Z1724⟩,⟨Z2590,Z6900,Z2590,Z2590⟩,⟨Z3696,Z7581,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4071 u14 14) u78 78),(R Z7735 u28 28),Z163⟩,⟨Z1121,(R (R (R Z5041 u14 14) u78 78) u127 127),Z1121,Z1121⟩,⟨(R u46 Z1926 46),Z6430,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2939 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4347,Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5334 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,(R (R Z6749 u68 68) u75 75),Z2083,Z2083⟩,⟨Z3321,Z7308,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4739 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,Z5494,Z1600,Z1600⟩,⟨Z2401,(R (R Z6841 u28 28) u68 68),Z2401,Z2401⟩,⟨Z3531,(R (R Z7484 u52 52) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z924 20),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1752,(R Z5737 u127 127),Z1752,Z1752⟩,⟨Z2640,Z6952,Z2640,Z2640⟩,⟨Z3780,(R Z7603 u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7639 u108 108),(R u65 Z19 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z4971 u14 14) u78 78),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z1791 u43 43),(R Z6006 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2695,Z7026,Z2695,Z2695⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4116 u14 14) u78 78),Z7770,(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),Z5211,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u110 110),Z6578,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3018,(R Z7191 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4450,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5366 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6779 u68 68),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3382,(R (R Z7360 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨Z801,Z4803,Z801,Z801⟩,⟨Z1644,(R Z5550 u127 127),Z1644,Z1644⟩,⟨(R u46 Z2469 46),(R Z6869 u68 68),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3613,(R Z7518 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3927,(R (R Z7693 u28 28) u108 108),(R u1 Z36 1)⟩,⟨(R u117 Z1064 117),(R (R Z4992 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1831,Z6158,Z1831,Z1831⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7064 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4251 u127 127),(R Z7810 u52 52),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5245,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2016 71),(R Z6710 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7232 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,Z4534,Z564,Z564⟩,⟨Z1485,(R Z5406 u90 90),Z1485,Z1485⟩,⟨Z2257,(R (R Z6802 u68 68) u108 108),Z2257,Z2257⟩,⟨Z3443,Z7404,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),Z4862,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5607 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7553 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4054 u14 14) u78 78),Z7717,(R Z87 u68 68)⟩,⟨Z1105,(R (R Z5015 u14 14) u78 78),Z1105,Z1105⟩,⟨(R Z1894 u53 53),(R Z6362 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2834 56),Z7099,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4292 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5312 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6735 u68 68),Z2058,Z2058⟩,⟨Z3231,(R Z7266 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R Z647 u78 78),Z4674,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1562,Z5441,Z1562,Z1562⟩,⟨Z2336,(R (R Z6827 u52 52) u68 68),Z2336,Z2336⟩,⟨Z3509,(R (R Z7449 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4930 u14 14) u78 78),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1734,(R Z5671 u127 127),Z1734,Z1734⟩,⟨Z2602,(R Z6911 u75 75),Z2602,Z2602⟩,⟨Z3729,Z7587,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4079 u14 14) u78 78),(R Z7742 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5049 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1937,Z6470,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z7147,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4366 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5340 u90 90),Z1369,Z1369⟩,⟨(R u121 Z2115 121),(R (R Z6753 u68 68) u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7316 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4744 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),Z5509,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2428 107),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,(R Z7491 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z954,(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127),Z954,Z954⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨Z2645,(R Z6961 u28 28),Z2645,Z2645⟩,⟨Z3787,(R Z7608 u108 108),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R Z7616 u52 52),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z4956 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1761,(R Z5856 u127 127),Z1761,Z1761⟩,⟨Z2656,Z6976,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4091 u14 14) u78 78),(R (R Z7750 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5196 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z6510,Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z7163 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z436 u75 75),Z4391,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1388 u75 75),(R Z5346 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6759 u68 68) u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3351,(R Z7328 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z754 u75 75),(R Z4768 u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R (R Z6852 u68 68) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,(R Z7499 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7656 u108 108),(R u65 Z25 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z4978 u14 14) u78 78) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z1805 107),(R Z6026 u68 68),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7039 u75 75),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4199,Z7782,(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5223,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R Z6614 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R Z7203 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4474,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1447,(R Z5376 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2232 107),(R (R Z6789 u68 68) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3390,(R Z7375 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z806 u78 78),Z4833,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1652,Z5570,Z1652,Z1652⟩,⟨Z2500,(R (R Z6874 u68 68) u108 108),Z2500,Z2500⟩,⟨Z3619,(R Z7524 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R Z7701 u108 108),(R u1 Z41 1)⟩,⟨Z1079,(R (R Z5000 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1845,(R Z6190 u75 75),Z1845,Z1845⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7082,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4268 u90 90),(R Z7825 u52 52),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5256,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),(R Z6719 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3118 u108 108),(R Z7241 u75 75),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),Z4568,(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨(R Z1497 u125 125),Z5420,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2262,(R Z6810 u68 68),Z2262,Z2262⟩,⟨Z3469,Z7416,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),Z4896,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5631 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6893,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3663,(R Z7563 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7722,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R (R Z5030 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u117 Z1903 117),(R Z6394 u52 52),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),Z7107,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4311 u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1296,(R Z5321 u90 90),Z1296,Z1296⟩,⟨Z2074,(R Z6741 u68 68),Z2074,Z2074⟩,⟨(R u126 Z3302 126),(R (R Z7279 u75 75) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4706 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1579,(R Z5453 u127 127),Z1579,Z1579⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6833 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3519,(R Z7464 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4937 u14 14) u78 78) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1741,(R Z5692 u127 127),Z1741,Z1741⟩,⟨Z2612,(R Z6928 u108 108),Z2612,Z2612⟩,⟨Z3754,(R Z7592 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7622,(R u1 Z12 1)⟩,⟨(R u20 Z971 20),(R (R Z4961 u14 14) u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1765,(R Z5970 u68 68),Z1765,Z1765⟩,⟨Z2660,(R Z6988 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z270,(R (R Z4098 u14 14) u78 78),(R (R Z7757 u28 28) u52 52),Z270⟩,⟨(R u7 Z1143 7),(R Z5201 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,Z6530,Z1962,Z1962⟩,⟨(R u121 Z2961 121),(R Z7169 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4416,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1392 u75 75),(R Z5353 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2145,(R Z6767 u68 68),Z2145,Z2145⟩,⟨Z3359,(R Z7339 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z779 u14 14),Z4778,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1635,Z5525,Z1635,Z1635⟩,⟨(R u46 Z2456 46),(R (R Z6859 u68 68) u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3593,(R Z7508 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7676 u52 52),(R u65 Z29 65)⟩,⟨Z1051,(R (R Z4983 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1819,Z6098,Z1819,Z1819⟩,⟨(R u117 Z2748 117),(R Z7044 u75 75),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4226,(R Z7791 u108 108),(R u7 Z316 7)⟩,⟨Z1182,Z5230,Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z6638 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R (R Z7211 u75 75) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,Z4494,Z550,Z550⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5390 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6795 u68 68),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3422,(R Z7386 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z810 u78 78),Z4843,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1657,(R Z5586 u127 127),Z1657,Z1657⟩,⟨(R Z2504 u110 110),(R (R (R Z6879 u52 52) u68 68) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3635,(R (R Z7529 u28 28) u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,Z7707,(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5005 u14 14) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6294,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u126 Z2816 126),Z7088,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4276 u90 90),(R Z7839 u108 108),(R u71 Z333 71)⟩,⟨Z1235,Z5275,Z1235,Z1235⟩,⟨Z2035,(R Z6725 u68 68),Z2035,Z2035⟩,⟨(R u126 Z3200 126),(R Z7247 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4587 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1535 126),Z5429,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2267 u43 43),(R (R Z6814 u68 68) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3475,(R Z7430 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z864,(R (R Z4922 u14 14) u78 78),Z864,Z864⟩,⟨Z1712,(R Z5652 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6897 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3689,(R Z7574 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4064 u14 14) u78 78),(R Z7729 u108 108),(R u20 Z158 20)⟩,⟨Z1116,(R (R Z5036 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1919,Z6418,Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7124 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4330,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5329 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R Z6745 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4736 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,Z5488,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6838 u68 68),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3527,Z7474,Z3527,Z3527⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1749,(R Z5716 u127 127),Z1749,Z1749⟩,⟨(R Z2635 u52 52),(R Z6942 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3775,(R Z7596 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7629 u108 108),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4967 u14 14) u78 78),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1788,(R Z5994 u68 68),Z1788,Z1788⟩,⟨Z2664,(R Z7005 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z289,(R (R Z4103 u14 14) u78 78),(R (R Z7763 u28 28) u108 108),Z289⟩,⟨(R u7 Z1149 7),(R (R Z5207 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1972 u110 110),(R Z6550 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7184 u75 75) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4430,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1430,(R Z5361 u90 90),Z1430,Z1430⟩,⟨(R u46 Z2154 46),(R (R Z6775 u68 68) u108 108),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3376,(R Z7351 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R Z784 u14 14),(R Z4792 u90 90),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1640,Z5535,Z1640,Z1640⟩,⟨Z2463,(R Z6864 u68 68),Z2463,Z2463⟩,⟨Z3609,Z7515,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3895,(R Z7689 u28 28),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z4989 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨(R u117 Z2758 117),Z7055,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4246,(R Z7801 u52 52),(R u71 Z320 71)⟩,⟨(R u20 Z1193 20),Z5240,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2010 71),Z6686,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z7221 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z557,Z4515,Z557,Z557⟩,⟨Z1479,(R Z5401 u90 90),Z1479,Z1479⟩,⟨Z2254,(R Z6799 u68 68),Z2254,Z2254⟩,⟨Z3428,(R (R Z7393 u52 52) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),Z4852,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5596,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6885,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3645,Z7547,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R Z7714 u108 108),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5011 u14 14) u78 78) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6350,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 Z2831 56),Z7096,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4289 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z5301,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2049 56),(R Z6732 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3206 126),(R (R Z7261 u75 75) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z641,Z4654,Z641,Z641⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨Z2310,(R Z6822 u68 68),Z2310,Z2310⟩,⟨Z3501,(R Z7442 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u20 Z876 20),(R (R Z4926 u14 14) u78 78),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1726,Z5661,Z1726,Z1726⟩,⟨Z2596,(R Z6903 u75 75),Z2596,Z2596⟩,⟨Z3708,Z7582,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4072 u14 14) u78 78),(R (R Z7737 u28 28) u108 108),Z194⟩,⟨Z1123,(R (R Z5042 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1928,(R Z6434 u108 108),Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4348,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5335 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2091 57),(R (R Z6750 u68 68) u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,Z7309,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4740 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u127 127),(R Z5498 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2415,(R (R Z6842 u28 28) u68 68),Z2415,Z2415⟩,⟨Z3534,(R Z7488 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1753,Z5766,Z1753,Z1753⟩,⟨Z2642,Z6953,Z2642,Z2642⟩,⟨Z3783,Z7605,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7641 u52 52),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4972 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u107 Z1793 107),(R Z6010 u68 68),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2700,(R Z7031 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z296,(R (R (R Z4119 u14 14) u78 78) u127 127),(R Z7772 u108 108),Z296⟩,⟨(R u71 Z1165 71),Z5216,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z6582,Z1977,Z1977⟩,⟨(R u57 Z3019 57),(R (R Z7192 u28 28) u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,Z4462,Z514,Z514⟩,⟨(R Z1443 u90 90),(R Z5368 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6780 u68 68),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3384,Z7364,Z3384,Z3384⟩⟩,⟨⟨Z802,Z4807,Z802,Z802⟩,⟨Z1646,Z5559,Z1646,Z1646⟩,⟨Z2472,(R (R Z6870 u68 68) u108 108),Z2472,Z2472⟩,⟨Z3614,Z7519,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3974 u14 14) u78 78),(R (R Z7695 u28 28) u52 52),(R u1 Z37 1)⟩,⟨(R u117 Z1067 117),(R (R Z4994 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1833,(R Z6162 u52 52),Z1833,Z1833⟩,⟨(R (R u117 Z2767 117) u125 125),Z7068,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4258 u90 90),(R Z7812 u108 108),(R u71 Z325 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5246 u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2018 71),(R Z6713 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7234 u75 75) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z584,Z4546,Z584,Z584⟩,⟨Z1487,(R (R Z5407 u90 90) u127 127),Z1487,Z1487⟩,⟨Z2258,(R (R Z6804 u52 52) u68 68),Z2258,Z2258⟩,⟨Z3445,(R Z7407 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),Z4863,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5611,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,(R Z7557 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4055 u14 14) u78 78),Z7718,Z88⟩,⟨Z1106,(R (R Z5016 u14 14) u78 78),Z1106,Z1106⟩,⟨(R Z1897 u53 53),Z6370,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2842,Z7100,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z341 7),(R Z4294 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5313 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R Z6737 u68 68),Z2061,Z2061⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7268 u75 75) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4686,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1563,Z5443,Z1563,Z1563⟩,⟨Z2339,(R (R Z6829 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3510,Z7454,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4931 u14 14) u78 78),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1735,Z5680,Z1735,Z1735⟩,⟨Z2605,(R (R Z6913 u75 75) u108 108),Z2605,Z2605⟩,⟨Z3732,(R Z7588 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4080 u14 14) u78 78),(R Z7743 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1127,Z1127⟩,⟨(R u46 Z1939 46),(R Z6494 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7153,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4367 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5341 u90 90),Z1372,Z1372⟩,⟨(R u121 Z2117 121),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z7320,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4745 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),Z5510,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2429,(R Z6848 u68 68),Z2429,Z2429⟩,⟨Z3568,Z7494,Z3568,Z3568⟩⟩,⟨⟨Z956,(R (R Z4952 u14 14) u78 78),Z956,Z956⟩,⟨Z1757,Z5777,Z1757,Z1757⟩,⟨Z2646,Z6965,Z2646,Z2646⟩,⟨Z3789,Z7612,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,Z7618,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z4958 u14 14) u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1762,(R Z5954 u68 68),Z1762,Z1762⟩,⟨Z2657,(R Z6978 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z247,(R (R Z4092 u14 14) u78 78),(R Z7751 u28 28),Z247⟩,⟨(R u7 Z1137 7),(R Z5197 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z6514,Z1956,Z1956⟩,⟨(R u121 Z2955 121),(R Z7165 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4394,Z440,Z440⟩,⟨Z1389,(R Z5347 u90 90),Z1389,Z1389⟩,⟨(R u121 Z2126 121),(R (R (R Z6760 u68 68) u75 75) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z7332,Z3352,Z3352⟩⟩,⟨⟨Z758,Z4771,Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R (R Z6854 u52 52) u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3579,Z7503,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,Z7661,(R u65 Z26 65)⟩,⟨(R Z1047 u53 53),(R (R Z4979 u14 14) u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u107 Z1808 107),Z6030,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2716 u84 84),(R Z7040 u75 75),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z306 7),Z4206,(R Z7783 u108 108),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5224,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R Z6622 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z7204 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,Z4482,Z546,Z546⟩,⟨Z1461,(R Z5377 u90 90),Z1461,Z1461⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z6791 u52 52) u68 68),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3412,Z7377,Z3412,Z3412⟩⟩,⟨⟨(R Z807 u78 78),Z4838,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1653,(R Z5571 u127 127),Z1653,Z1653⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6876 u52 52) u68 68),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3620,(R Z7525 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R Z7703 u52 52),(R u1 Z42 1)⟩,⟨Z1082,(R (R (R Z5001 u14 14) u78 78) u127 127),Z1082,Z1082⟩,⟨Z1847,(R Z6214 u75 75),Z1847,Z1847⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7083,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),(R (R Z7828 u52 52) u108 108),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5257 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,(R Z6720 u68 68),Z2030,Z2030⟩,⟨Z3119,(R Z7242 u75 75),Z3119,Z3119⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),Z4570,(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R Z1498 u125 125),Z5421,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2264 u43 43),(R Z6811 u68 68),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3470,Z7417,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),(R Z4897 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6894,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3665,(R Z7566 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4061 u14 14) u78 78),(R Z7723 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R (R Z5031 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z6398,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7112,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4315,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5322 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R Z6742 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3303 126),(R (R Z7283 u75 75) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4730 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,(R Z5463 u127 127),Z1580,Z1580⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6834 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3521,Z7469,Z3521,Z3521⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4938 u14 14) u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1743,Z5700,Z1743,Z1743⟩,⟨Z2613,(R Z6930 u52 52),Z2613,Z2613⟩,⟨Z3756,(R (R Z7593 u28 28) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R Z7623 u108 108),(R u1 Z13 1)⟩,⟨(R u20 Z973 20),(R (R Z4964 u14 14) u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1766,(R Z5974 u68 68),Z1766,Z1766⟩,⟨Z2661,(R Z6990 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4099 u14 14) u78 78),(R Z7758 u28 28),(R Z271 u14 14)⟩,⟨(R u7 Z1145 7),(R Z5202 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R Z6534 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z7179 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,(R Z4419 u127 127),Z470,Z470⟩,⟨(R Z1393 u75 75),(R Z5355 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u46 Z2147 46),(R Z6768 u68 68),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3372,Z7346,Z3372,Z3372⟩⟩,⟨⟨(R Z780 u14 14),Z4779,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1637,Z5530,Z1637,Z1637⟩,⟨(R u46 Z2458 46),(R (R Z6861 u52 52) u68 68),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3596,(R Z7512 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7682 u108 108),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R (R Z4984 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1820,Z6114,Z1820,Z1820⟩,⟨(R u117 Z2749 117),(R Z7046 u75 75),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4229,(R (R Z7792 u52 52) u108 108),(R u7 Z317 7)⟩,⟨(R u20 Z1183 20),(R Z5234 u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1996 7),(R Z6646 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7213 u52 52) u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z551,Z4506,Z551,Z551⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5391 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z6796 u28 28) u68 68),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3424,Z7387,Z3424,Z3424⟩⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨Z1658,Z5587,Z1658,Z1658⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6880 u68 68) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3641,Z7533,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R Z7708 u108 108),(R u65 Z66 65)⟩,⟨(R Z1099 u54 54),(R (R Z5006 u14 14) u78 78),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1867 u68 68),Z6306,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u126 Z2818 126),Z7089,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4283 u90 90),(R Z7843 u108 108),Z334⟩,⟨(R u57 Z1239 57),Z5286,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2042 56),(R (R Z6727 u68 68) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3201 126),(R (R Z7251 u28 28) u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4644,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2268,(R (R Z6816 u52 52) u68 68),Z2268,Z2268⟩,⟨Z3477,Z7437,Z3477,Z3477⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z4923 u14 14) u78 78),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1714,Z5653,Z1714,Z1714⟩,⟨(R (R Z2584 u52 52) u58 58),Z6898,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3690,(R Z7576 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4067 u14 14) u78 78),(R Z7732 u52 52),(R u20 Z160 20)⟩,⟨Z1118,(R (R Z5037 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1924,Z6422,Z1924,Z1924⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7126 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4342,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5330 u90 90),Z1341,Z1341⟩,⟨(R Z2081 u120 120),(R (R Z6746 u52 52) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3318,(R Z7303 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4737 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,Z5492,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6839 u28 28) u68 68),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3528,(R Z7475 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1750,Z5730,Z1750,Z1750⟩,⟨(R Z2637 u52 52),Z6947,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3776,Z7599,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,Z7636,(R u1 Z17 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4968 u14 14) u78 78),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z1789 u43 43),(R Z5998 u68 68),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2665,Z7022,Z2665,Z2665⟩⟩,⟨⟨Z292,(R (R Z4114 u14 14) u78 78),(R (R (R Z7764 u28 28) u52 52) u108 108),Z292⟩,⟨(R u71 Z1158 71),Z5208,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u110 110),(R (R Z6554 u28 28) u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7185 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4442,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1439,(R (R Z5362 u90 90) u127 127),Z1439,Z1439⟩,⟨(R Z2160 u58 58),(R (R Z6777 u52 52) u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3378,(R Z7356 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z791,(R Z4793 u90 90),Z791,Z791⟩,⟨Z1642,(R Z5541 u127 127),Z1642,Z1642⟩,⟨(R u46 Z2465 46),(R (R Z6865 u68 68) u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3610,Z7516,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3907,(R Z7690 u28 28),(R u65 Z34 65)⟩,⟨Z1060,(R (R (R Z4990 u14 14) u78 78) u127 127),Z1060,Z1060⟩,⟨Z1827,Z6146,Z1827,Z1827⟩,⟨(R u117 Z2761 117),Z7057,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4247,(R Z7806 u52 52),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5241,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2012 71),(R (R Z6694 u52 52) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7223 u75 75) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4516,Z559,Z559⟩,⟨Z1481,(R (R Z5402 u90 90) u127 127),Z1481,Z1481⟩,⟨Z2255,(R Z6800 u68 68),Z2255,Z2255⟩,⟨Z3430,Z7398,Z3430,Z3430⟩⟩,⟨⟨Z833,Z4853,Z833,Z833⟩,⟨(R u1 Z1672 1),(R Z5597 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7548 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,Z7715,(R u65 Z70 65)⟩,⟨Z1103,(R (R Z5013 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R u56 Z2832 56),(R Z7097 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4290 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5302 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z6733 u68 68),Z2052,Z2052⟩,⟨(R u126 Z3208 126),(R Z7262 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z644,Z4666,Z644,Z644⟩,⟨Z1557,Z5436,Z1557,Z1557⟩,⟨Z2332,(R Z6823 u68 68),Z2332,Z2332⟩,⟨Z3503,(R Z7446 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4927 u14 14) u78 78),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1729,Z5667,Z1729,Z1729⟩,⟨Z2598,(R Z6905 u75 75),Z2598,Z2598⟩,⟨Z3725,(R Z7584 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4074 u14 14) u78 78),(R (R Z7739 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5045 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1931,(R Z6442 u52 52),Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R Z7141 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4350,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5338 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2093 57),(R (R Z6751 u68 68) u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z7313,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4741 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u127 127),(R Z5502 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2423 u43 43),(R (R Z6843 u28 28) u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,Z7489,Z3563,Z3563⟩⟩,⟨⟨Z935,(R (R (R Z4947 u14 14) u78 78) u90 90),Z935,Z935⟩,⟨Z1754,(R Z5767 u127 127),Z1754,Z1754⟩,⟨Z2643,(R Z6955 u108 108),Z2643,Z2643⟩,⟨Z3784,Z7606,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7646 u28 28),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z4973 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u107 Z1796 107),(R (R Z6014 u68 68) u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2706,(R (R Z7032 u52 52) u108 108),Z2706,Z2706⟩⟩,⟨⟨(R Z297 u78 78),(R Z4191 u90 90),Z7777,(R Z297 u78 78)⟩,⟨(R u71 Z1167 71),Z5217,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R Z6594 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7195 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4466 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5371 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2187 u110 110),(R Z6782 u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3385,(R Z7366 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z803,Z4819,Z803,Z803⟩,⟨Z1649,Z5560,Z1649,Z1649⟩,⟨Z2488,(R Z6871 u68 68),Z2488,Z2488⟩,⟨Z3615,(R Z7520 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3975 u14 14) u78 78),(R Z7696 u28 28),(R u1 Z38 1)⟩,⟨Z1070,(R (R Z4995 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1836,Z6166,Z1836,Z1836⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7072 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4259 u90 90),(R (R Z7813 u52 52) u108 108),(R u71 Z326 71)⟩,⟨Z1210,Z5247,Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R Z6716 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3102,(R (R Z7236 u52 52) u75 75),Z3102,Z3102⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),Z4560,(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨Z1490,(R Z5410 u90 90),Z1490,Z1490⟩,⟨Z2259,(R Z6806 u68 68),Z2259,Z2259⟩,⟨Z3446,(R Z7409 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),Z4866,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5615,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6890,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3656,(R Z7559 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4056 u14 14) u78 78),(R Z7719 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,(R (R Z5019 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1899,Z6374,Z1899,Z1899⟩,⟨Z2843,Z7101,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z342 7),(R Z4296 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5314 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,(R (R Z6738 u28 28) u68 68),Z2067,Z2067⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7272 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4690 u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1566,Z5444,Z1566,Z1566⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6830 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3512,Z7455,Z3512,Z3512⟩⟩,⟨⟨Z882,(R (R Z4932 u14 14) u78 78),Z882,Z882⟩,⟨Z1736,Z5685,Z1736,Z1736⟩,⟨Z2607,Z6920,Z2607,Z2607⟩,⟨Z3750,(R Z7589 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4082 u14 14) u78 78),(R (R Z7744 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R (R Z5056 u14 14) u78 78) u127 127),Z1128,Z1128⟩,⟨(R u46 Z1942 46),Z6498,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2949 121),(R Z7154 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4374,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R Z5342 u90 90),Z1374,Z1374⟩,⟨(R u121 Z2119 121),(R (R Z6755 u68 68) u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,(R Z7322 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4746 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u107 Z2432 107),(R Z6849 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3570,Z7495,Z3570,Z3570⟩⟩,⟨⟨Z958,(R (R Z4953 u14 14) u78 78),Z958,Z958⟩,⟨Z1758,(R Z5778 u127 127),Z1758,Z1758⟩,⟨Z2647,(R Z6967 u108 108),Z2647,Z2647⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R Z7619 u108 108),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z4959 u14 14) u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1763,(R Z5958 u68 68),Z1763,Z1763⟩,⟨Z2658,Z6985,Z2658,Z2658⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4095 u14 14) u78 78),(R (R Z7752 u28 28) u52 52),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5198 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z6518 u108 108),Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z7167 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,Z4396,Z456,Z456⟩,⟨(R Z1390 u75 75),(R Z5350 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u121 Z2128 121),(R (R (R Z6762 u52 52) u68 68) u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z7333 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z777,Z4772,Z777,Z777⟩,⟨Z1633,Z5522,Z1633,Z1633⟩,⟨Z2454,(R Z6856 u68 68),Z2454,Z2454⟩,⟨Z3589,Z7505,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,Z7673,(R u65 Z27 65)⟩,⟨(R Z1048 u53 53),(R (R Z4980 u14 14) u78 78),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1814,Z6050,Z1814,Z1814⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7042 u75 75),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4211,(R Z7785 u52 52),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5228,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6626,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7208 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z547,Z4486,Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5380 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6793 u68 68),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3413,Z7383,Z3413,Z3413⟩⟩,⟨⟨(R Z808 u78 78),Z4839,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1655,Z5572,Z1655,Z1655⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6877 u68 68),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3632,(R Z7526 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,Z7705,(R u1 Z43 1)⟩,⟨Z1088,(R (R Z5002 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1850,(R (R Z6226 u52 52) u75 75),Z1850,Z1850⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7084,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4274 u90 90),(R Z7835 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5266,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2031,(R (R Z6721 u28 28) u68 68),Z2031,Z2031⟩,⟨(R Z3120 u108 108),(R (R Z7244 u75 75) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨(R Z1499 u125 125),Z5424,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2265 u43 43),(R Z6812 u68 68),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3471,(R Z7419 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z856 65),(R Z4903 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5637 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,⟨Z3668,(R Z7568 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4062 u14 14) u78 78),(R Z7727 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5034 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z6406,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2888 56),Z7122,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4318,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5326 u90 90) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2078,(R Z6743 u68 68),Z2078,Z2078⟩,⟨(R u126 Z3306 126),(R (R Z7287 u75 75) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4734 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,Z5467,Z1581,Z1581⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6835 u68 68) u108 108),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3522,(R Z7470 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1744,(R Z5707 u127 127),Z1744,Z1744⟩,⟨Z2632,Z6939,Z2632,Z2632⟩,⟨Z3757,(R Z7594 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z7627 u108 108),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1771,(R Z5978 u68 68),Z1771,Z1771⟩,⟨Z2662,(R Z6995 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4100 u14 14) u78 78),(R (R Z7759 u28 28) u108 108),(R Z272 u14 14)⟩,⟨(R u7 Z1146 7),(R Z5203 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,(R Z6538 u28 28),Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R Z7181 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,(R Z4420 u127 127),Z481,Z481⟩,⟨Z1426,(R Z5356 u90 90),Z1426,Z1426⟩,⟨(R u46 Z2149 46),(R Z6772 u68 68),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3373,Z7347,Z3373,Z3373⟩⟩,⟨⟨(R Z782 u14 14),(R Z4787 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1638,(R Z5531 u127 127),Z1638,Z1638⟩,⟨Z2459,(R Z6862 u68 68),Z2459,Z2459⟩,⟨Z3606,Z7513,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R (R Z7683 u52 52) u108 108),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z4985 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1822,Z6118,Z1822,Z1822⟩,⟨(R u117 Z2751 117),(R Z7047 u75 75),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,Z7798,(R u71 Z318 71)⟩,⟨(R u20 Z1187 20),Z5235,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1997 7),Z6650,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7216 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,(R Z4510 u127 127),Z553,Z553⟩,⟨Z1475,(R Z5397 u90 90),Z1475,Z1475⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6797 u68 68),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3425,(R Z7390 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R Z4848 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5588,Z1659,Z1659⟩,⟨Z2507,(R (R Z6881 u52 52) u68 68),Z2507,Z2507⟩,⟨Z3642,(R Z7535 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,Z7712,(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5007 u14 14) u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6322,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2825,Z7090,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4286 u90 90),(R (R Z7844 u52 52) u108 108),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2044 56),(R (R Z6729 u52 52) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3203 126),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z625,(R Z4647 u127 127),Z625,Z625⟩,⟨(R (R Z1547 u78 78) u90 90),Z5432,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2295,(R Z6818 u68 68),Z2295,Z2295⟩,⟨Z3498,Z7438,Z3498,Z3498⟩⟩,⟨⟨Z873,(R (R Z4924 u14 14) u78 78),Z873,Z873⟩,⟨Z1723,Z5655,Z1723,Z1723⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6899 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3691,(R Z7578 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4068 u14 14) u78 78),(R Z7734 u28 28),(R u20 Z161 20)⟩,⟨Z1119,(R (R Z5040 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1925,Z6426,Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7130 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z386 u68 68),Z4346,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1358,(R Z5333 u90 90),Z1358,Z1358⟩,⟨(R Z2082 u120 120),(R (R Z6748 u68 68) u75 75),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3319,Z7307,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4738 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,(R Z5493 u127 127),Z1591,Z1591⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6840 u28 28) u68 68),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3530,(R Z7481 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z917,(R (R (R Z4944 u14 14) u78 78) u90 90),Z917,Z917⟩,⟨Z1751,(R Z5731 u127 127),Z1751,Z1751⟩,⟨(R Z2638 u52 52),Z6948,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3778,(R Z7601 u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7637,(R u1 Z18 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z4969 u14 14) u78 78),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z1790 u43 43),(R Z6002 u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2694,(R Z7023 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4115 u14 14) u78 78),Z7769,(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),Z5209,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u110 110),(R (R Z6562 u28 28) u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7186 u52 52) u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4446,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5363 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2171,(R Z6778 u68 68),Z2171,Z2171⟩,⟨Z3380,(R (R Z7358 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z794,Z4801,Z794,Z794⟩,⟨Z1643,Z5545,Z1643,Z1643⟩,⟨(R u46 Z2467 46),(R (R Z6867 u52 52) u68 68),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3611,Z7517,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3915,(R Z7691 u28 28),Z35⟩,⟨(R u117 Z1062 117),(R (R Z4991 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1829,Z6150,Z1829,Z1829⟩,⟨(R u117 Z2764 117),Z7062,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4248,(R Z7808 u108 108),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),Z5242,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2013 71),(R Z6698 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7227 u75 75),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4524,Z561,Z561⟩,⟨Z1484,(R Z5403 u90 90),Z1484,Z1484⟩,⟨Z2256,(R Z6801 u68 68),Z2256,Z2256⟩,⟨Z3441,Z7400,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),Z4854,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5602,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6887,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3649,(R Z7550 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4046 u127 127),(R Z7716 u52 52),(R u65 Z71 65)⟩,⟨Z1104,(R (R Z5014 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1893,Z6358,Z1893,Z1893⟩,⟨(R u56 Z2833 56),Z7098,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4291 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z5306 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R Z6734 u68 68),Z2057,Z2057⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z7263 u52 52) u75 75),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4670 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1560,Z5437,Z1560,Z1560⟩,⟨Z2334,(R (R Z6825 u68 68) u108 108),Z2334,Z2334⟩,⟨Z3505,(R Z7447 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z4929 u14 14) u78 78),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1732,Z5670,Z1732,Z1732⟩,⟨Z2599,(R Z6906 u75 75),Z2599,Z2599⟩,⟨Z3727,(R Z7586 u52 52),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4075 u14 14) u78 78),(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R (R Z5046 u14 14) u78 78) u127 127),Z1125,Z1125⟩,⟨(R u46 Z1935 46),Z6450,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2946 57),Z7145,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R (R Z5339 u90 90) u127 127),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6752 u68 68) u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3326,Z7314,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4743 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1603 u127 127),(R Z5508 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2425,(R (R (R Z6844 u28 28) u68 68) u108 108),Z2425,Z2425⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩,⟨⟨Z943,(R (R (R Z4950 u14 14) u78 78) u90 90),Z943,Z943⟩,⟨Z1755,(R Z5773 u127 127),Z1755,Z1755⟩,⟨Z2644,(R Z6957 u52 52),Z2644,Z2644⟩,⟨Z3786,Z7607,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R (R Z7650 u28 28) u52 52),(R u65 Z22 65)⟩,⟨Z1028,(R (R Z4974 u14 14) u78 78),Z1028,Z1028⟩,⟨(R u107 Z1799 107),(R Z6018 u68 68),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2713 u120 120),(R Z7033 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4192 u90 90),(R Z7778 u108 108),(R Z298 u78 78)⟩,⟨(R u71 Z1169 71),(R Z5221 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),Z6602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7196 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4469,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1445 u84 84),(R (R Z5372 u90 90) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z6783 u28 28) u68 68),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3386,Z7367,Z3386,Z3386⟩⟩,⟨⟨Z804,Z4826,Z804,Z804⟩,⟨Z1650,Z5566,Z1650,Z1650⟩,⟨Z2489,(R (R Z6872 u52 52) u68 68),Z2489,Z2489⟩,⟨Z3616,(R Z7522 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3976 u14 14) u78 78),Z7698,(R u1 Z39 1)⟩,⟨Z1076,(R (R Z4996 u14 14) u78 78),Z1076,Z1076⟩,⟨(R Z1843 u52 52),(R Z6178 u75 75),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7075,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4260 u90 90),(R Z7815 u52 52),(R u71 Z327 71)⟩,⟨Z1222,Z5248,Z1222,Z1222⟩,⟨(R u71 Z2021 71),(R Z6717 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,(R (R Z7238 u28 28) u75 75),Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),Z4562,(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨(R Z1495 u125 125),(R (R Z5411 u90 90) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2260,(R Z6807 u68 68),Z2260,Z2260⟩,⟨Z3447,Z7412,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),(R Z4867 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5616 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6891 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R Z7561 u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7720,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R (R Z5020 u14 14) u78 78) u127 127),Z1108,Z1108⟩,⟨(R u117 Z1900 117),Z6382,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2851 u53 53),Z7102,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4306 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5315 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,(R Z6739 u68 68),Z2069,Z2069⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7276 u52 52) u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z651,(R Z4691 u127 127),Z651,Z651⟩,⟨Z1574,Z5447,Z1574,Z1574⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6831 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3515,(R Z7457 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z897,(R (R Z4935 u14 14) u78 78),Z897,Z897⟩,⟨Z1739,Z5688,Z1739,Z1739⟩,⟨Z2608,(R Z6922 u28 28),Z2608,Z2608⟩,⟨Z3752,(R Z7590 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4083 u14 14) u78 78),(R Z7748 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5193 u90 90),Z1129,Z1129⟩,⟨Z1951,Z6502,Z1951,Z1951⟩,⟨(R u121 Z2951 121),Z7155,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R Z5344 u90 90),Z1376,Z1376⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6757 u68 68) u75 75),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3339,Z7325,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4749 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,Z5513,Z1614,Z1614⟩,⟨(R u107 Z2434 107),(R Z6850 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,Z7496,Z3572,Z3572⟩⟩,⟨⟨Z961,(R (R Z4954 u14 14) u78 78),Z961,Z961⟩,⟨Z1759,(R Z5788 u127 127),Z1759,Z1759⟩,⟨Z2649,(R Z6969 u52 52),Z2649,Z2649⟩,⟨Z3824,(R Z7614 u108 108),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37954 ok37954)
