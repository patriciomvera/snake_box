import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s36415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8781541981979301953572) (lf 90117)) (node (lf 125355869642914) (lf 83569997578264) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132458639373) (lf 112157300195392) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503516619794991923246) (lf 5682227753418909384712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84122371432581) (lf 1143997877296545816) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719399) (lf 9150611964845915668504) (lf 3288719399) (lf 3288719399)) (node (lf 14832803989) (lf 8265096220299510841420) (lf 14832803989) (lf 14832803989)) (node (lf 25233924200) (lf 7010555456314998652936) (lf 25233924200) (lf 25233924200))) (node (node (lf 1543675923) (lf 116557561364544) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1144034160575987752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 9371981940512506298464) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8191120057635816423436) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 116555346771979) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681079912863791333380) (lf 9371954890327439704108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 1103489670912180246) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 999880488116797460) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 3219847) (lf 882796793409601574) (lf 1138823)) (node (lf 819750800901554310) (lf 7822239225953552613400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 1035951066443415616) (lf 1695823) (lf 1695823)) (node (lf 2105521) (lf 7305577260705321746440) (lf 2105521) (lf 2105521))) (node (node (lf 3020038157) (lf 123154631229480) (lf 3020038157) (lf 3020038157)) (node (lf 12819226791) (lf 94565113888808) (lf 12819226791) (lf 12819226791)) (node (lf 16577716375) (lf 1026932872340865100) (lf 16577716375) (lf 16577716375)) (node (lf 2007261) (lf 882780300735184904) (lf 2007261) (lf 2007261))) (node (node (lf 172051) (lf 139647037456448) (lf 172051) (lf 172051)) (node (lf 12013887643) (lf 7379517379178834346028) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 675614719150833672) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 6272568606372032331796) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 7822338331541218279556) (lf 7822320307239519846454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 134701181108260) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293515) (lf 7305676347593705472022) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 112159246352395) (lf 882802290967740464) (lf 2483134469)) (node (lf 10920940888539839889416) (lf 8043681219631762702360) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16040845519) (lf 8412634141893413404744) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 6493947543058389352456) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 918828887084204043) (lf 647199) (lf 647199)) (node (lf 1499315) (lf 125351036977192) (lf 1499315) (lf 1499315)) (node (lf 14295834777) (lf 1008922871877861460) (lf 14295834777) (lf 14295834777)) (node (lf 1153061708849987774) (lf 7305577262904345001996) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10256632915856673923078) (lf 1117002668079775816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 1103463281961631756) (lf 17114587343) (lf 17114587343)) (node (lf 3522857) (lf 6272631656766815633428) (lf 3522857) (lf 3522857))) (node (node (lf 794649) (lf 1144037459110920203) (lf 794649) (lf 794649)) (node (lf 1646665) (lf 954863183674900534) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1103512761998884906) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440987) (lf 8191264178321450680342) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 954846692946640920) (lf 1071965575314260038) (lf 1105927)) (node (lf 11068532857727317475340) (lf 8412670144302153367576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 8412724213885960978504) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 828753600028393480) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 900819990092513334) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 1026932871938015272) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350227) (lf 9150593986731289870426) (lf 122610379350227) (lf 122610379350227)) (node (lf 3350935) (lf 828747003226963980) (lf 3350935) (lf 3350935))) (node (node (lf 1677910025) (lf 1117004865827602443) (lf 1677910025) (lf 1677910025)) (node (lf 14161584323) (lf 9371864818334892130348) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 738671711003901972) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 765693307493105684) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 9371981917422762115126) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1103490773108179006) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 765702103586127908) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 765703203097755686) (lf 155659)) (node (lf 125355869642884) (lf 774702703086764056) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601153036) (lf 1008922871206674496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114718439) (lf 6493884492663606050824) (lf 17114718439) (lf 17114718439))) (node (node (lf 900803497552822404) (lf 100064886702120) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228243499) (lf 9371981900930087698456) (lf 4228243499) (lf 4228243499)) (node (lf 1728711) (lf 9150539935839179931724) (lf 1728711) (lf 1728711)) (node (lf 1040507) (lf 8781442887394336833544) (lf 1040507) (lf 1040507))) (node (node (lf 5570224147) (lf 123154631229504) (lf 5570224147) (lf 5570224147)) (node (lf 16644513974) (lf 1144037459110920232) (lf 16644513974) (lf 16644513974)) (node (lf 6510321741) (lf 9150621013826612281444) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 891813890684928012) (lf 3162391) (lf 3162391))) (node (node (lf 221205) (lf 1117009265149542484) (lf 221205) (lf 221205)) (node (lf 125907840311491) (lf 9371972904725949218860) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 134702523695130) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 8191048005539336503318) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3441021) (lf 7305703380186586021930) (lf 1204363)) (node (lf 8486322024707295297670) (lf 900803493190172696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1035953265466703936) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 5682272789415183171592) (lf 974931) (lf 974931))) (node (node (lf 95117487743109) (lf 126453166161960) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 900819985864507432) (lf 35737416605737) (lf 35737416605737)) (node (lf 2040021) (lf 9371981929517390020684) (lf 2040021) (lf 2040021)) (node (lf 1810621) (lf 8191264170624869285896) (lf 1810621) (lf 1810621))) (node (node (lf 696341) (lf 954873077803057163) (lf 696341) (lf 696341)) (node (lf 103366039781530) (lf 819749697295401004) (lf 103366039781530) (lf 103366039781530)) (node (lf 12913153249393756454942) (lf 747672313188892680) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 7453160227091591118868) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1026943869403299936) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 900819988146356278) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 134702523793446) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457357) (lf 792716004769005590) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 83565568262155) (lf 1071953475720249392) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 900803495471939608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679561) (lf 9371864833728054919240) (lf 1679561) (lf 1679561)) (node (lf 1859795) (lf 7453178234893030866952) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 139646432968744) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 1026937270387376212) (lf 16711950489) (lf 16711950489)) (node (lf 2105599) (lf 8781316788803793485836) (lf 2105599) (lf 2105599))) (node (node (lf 10268893331) (lf 954875280517398604) (lf 10268893331) (lf 10268893331)) (node (lf 140200551833759) (lf 8412616112101741101100) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818524) (lf 1103472078054785036) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309867) (lf 7305649324896429572116) (lf 3309867) (lf 3309867))) (node (node (lf 6510092305) (lf 1035953267949748324) (lf 6510092305) (lf 6510092305)) (node (lf 57729259970569) (lf 8412697182392592056374) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 1103490772168654896) (lf 59930564976683) (lf 59930564976683)) (node (lf 3211615) (lf 828753601236353050) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 981868290979348504) (lf 7453376426261984362564) (lf 581639)) (node (lf 95119232770189) (lf 9371900836136794882072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 9371954905720602493000) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 7453232278088559411208) (lf 2040055) (lf 2040055))) (node (node (lf 139277) (lf 954863185889493046) (lf 139277) (lf 139277)) (node (lf 101717107859607) (lf 1144026463994478632) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 9150612001129799385178) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 7453178237092054122508) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462613) (lf 981901276328181844) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 8486457131592242069548) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971941) (lf 1103486372243030036) (lf 59930430971941) (lf 59930430971941)) (node (lf 3473717) (lf 891813891221798932) (lf 3473717) (lf 3473717))) (node (node (lf 2751766563) (lf 1144050653250650123) (lf 2751766563) (lf 2751766563)) (node (lf 99740291179273090748661770) (lf 954873077803057216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941733) (lf 1103503967650562116) (lf 1941733) (lf 1941733)) (node (lf 3408231) (lf 792723701350400036) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 855785095410728998) (lf 548883)) (node (lf 56628540153895) (lf 8043555118842196099096) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832738507) (lf 1117009263874179136) (lf 14832738507) (lf 14832738507)) (node (lf 17114718383) (lf 7453115184498247565320) (lf 17114718383) (lf 17114718383))) (node (node (lf 221195) (lf 109960223064104) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 819749693805658152) (lf 7449600047) (lf 7449600047)) (node (lf 1826967) (lf 981896876067078220) (lf 1826967) (lf 1826967)) (node (lf 1007709) (lf 909828288926007304) (lf 1007709) (lf 1007709))) (node (node (lf 14161191059) (lf 126452897726528) (lf 14161191059) (lf 14161191059)) (node (lf 16644513944) (lf 1144039658134208552) (lf 16644513944) (lf 16644513944)) (node (lf 761933) (lf 9372063007504822370404) (lf 761933) (lf 761933)) (node (lf 3293463) (lf 882782499758440460) (lf 3293463) (lf 3293463))) (node (node (lf 761877) (lf 1026940568519524363) (lf 761877) (lf 761877)) (node (lf 112713432342661) (lf 9372062976718496792620) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798886) (lf 1103473179177041956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 7305649325995941199894) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3359103) (lf 882798992432857130) (lf 1597587)) (node (lf 26940786663433) (lf 1008889885857677336) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695943) (lf 126450951569472) (lf 1695943) (lf 1695943)) (node (lf 1007667) (lf 7010438362724686807048) (lf 1007667) (lf 1007667))) (node (node (lf 918813498284261508) (lf 136348770959400) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132681310224) (lf 1035927976698888232) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843353) (lf 8265123246295321624660) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902529118) (lf 5682263784414951669772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954846693886673028) (lf 1008916277022687304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956087) (lf 954857684640202796) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114603743) (lf 1103486371437723656) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 6272586620770541846548) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 123154362876000) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8265060179407863906358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1103492970520854566) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 8191210135125922136086) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 774702708119928856) (lf 104465953521726) (lf 13221568645)) (node (lf 11745452195) (lf 8043699234030272217112) (lf 11745452195) (lf 11745452195)) (node (lf 1646737) (lf 954873079279550536) (lf 1646737) (lf 1646737)) (node (lf 2040053) (lf 828752500516749320) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 1035922479140667403) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 1008916274136809512) (lf 20669825044) (lf 20669825044)) (node (lf 51133398278219) (lf 9150621005030519259220) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105569) (lf 6493929530858903093260) (lf 2105569) (lf 2105569))) (node (node (lf 100615985488019) (lf 1008918473160097803) (lf 100615985488019) (lf 100615985488019)) (node (lf 1597507) (lf 9371846803936382615596) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1103489670241091596) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 828753600833699860) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 1117018059967332363) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 1008906379203444790) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609034) (lf 134702926594110) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342687) (lf 8191210137324945391642) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 1026904284635267083) (lf 999906876395864132) (lf 1630343)) (node (lf 6936768500368374268044) (lf 9371927857734559154200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734814781461) (lf 9371972920119112007752) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 6494019600652427411464) (lf 17114783927) (lf 17114783927))) (node (node (lf 401425) (lf 1035927976698888203) (lf 401425) (lf 401425)) (node (lf 105015642841239) (lf 1035944469373550632) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1144034160576118874) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 828752500785184780) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 1008922874092453972) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 8412697176895033917484) (lf 1613893) (lf 1613893)) (node (lf 13134568226422340206628) (lf 1103503964429336596) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408183) (lf 7305793440084505690132) (lf 3408183) (lf 3408183))) (node (node (lf 6778331173) (lf 83567179005976) (lf 6778331173) (lf 6778331173)) (node (lf 8043708269824413548682) (lf 1035937872303685696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 1103503967784779846) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 891813892295540772) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 999900283486847014) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 9150359763266782461976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931085) (lf 119853881704512) (lf 13758931085) (lf 13758931085)) (node (lf 2105583) (lf 6124985639985762959368) (lf 2105583) (lf 2105583))) (node (node (lf 1269899) (lf 116557561364520) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 954857684640038952) (lf 16040468655) (lf 16040468655)) (node (lf 14967005383) (lf 8486511192379956658252) (lf 14967005383) (lf 14967005383)) (node (lf 2105581) (lf 7231979435594699227144) (lf 2105581) (lf 2105581))) (node (node (lf 12013756563) (lf 7114063883) (lf 12013756563) (lf 12013756563)) (node (lf 12684976283) (lf 136347495776296) (lf 12684976283) (lf 12684976283)) (node (lf 15101305045) (lf 16442679400) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 909804097522712588) (lf 3162395) (lf 3162395))) (node (node (lf 253979) (lf 1035947770391609434) (lf 253979) (lf 253979)) (node (lf 117111747289221) (lf 100062672191542) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1103489671851704356) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 747680008495218710) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 3473791) (lf 891813893100847152) (lf 872488965)) (node (lf 57727649128485) (lf 1116976278525181976) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 139646433312832) (lf 14966972619) (lf 14966972619)) (node (lf 13651140118577370775602) (lf 8191029983444245594120) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 253969) (lf 94562295316491) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 109955995140136) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 9150566961834990714964) (lf 15101239497) (lf 15101239497)) (node (lf 140204310388927) (lf 6493920523659648335884) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558434312324) (lf 1035937874786959432) (lf 116558434312324) (lf 116558434312324)) (node (lf 96114251527134608588390430) (lf 1035922479140831276) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114587355) (lf 1103492968507588616) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552459926) (lf 1117015861950873696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503794375) (lf 8043735279319965663286) (lf 15503794375) (lf 15503794375)) (node (lf 57731273269289) (lf 134702523826218) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490133) (lf 7453376400973216923670) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 900803497418096664) (lf 107764488405060) (lf 11074183301)) (node (lf 26941055131661) (lf 9150503878454858579992) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 8412697192288196706376) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 738665112659066888) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 1116987273641295883) (lf 1433735) (lf 1433735)) (node (lf 65425170161703) (lf 1117002666804314152) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 9372062998708729348180) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 675616916899020812) (lf 3252619) (lf 3252619))) (node (node (lf 6715326495144419672198) (lf 1035940071326973963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033746499) (lf 8412634126500250615852) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1103512759985618956) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 747678908983590932) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 126450951569419) (lf 12013838499) (lf 12013838499)) (node (lf 1646789) (lf 1026920777712959542) (lf 1646789) (lf 1646789)) (node (lf 109412288176132714901618730) (lf 134705074077790) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3490145) (lf 747687705076613156) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 83572212711448) (lf 8781560015069509140550) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 9150593950447406153752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200348022960848916) (lf 1117002666804592712) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 7453250292487068925960) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 109960223064128) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 1008926169741606952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 9150612004428334268512) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 7305658327697637818380) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 1035944471588290644) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55530505183301) (lf 8412724198492798189612) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260036) (lf 1103473178237517846) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277119) (lf 891794097059708948) (lf 3277119) (lf 3277119))) (node (node (lf 88255274378863047984037892) (lf 981868287690604568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 954875276826345536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 134705073422430) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506539) (lf 7305793448880598712356) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 1071946878650482724) (lf 155653)) (node (lf 1026915284114751620) (lf 1116976278524985368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 1117004865827602496) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538449985582) (lf 6051162634893771505672) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 684626317392527492) (lf 94560953106443) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228259887) (lf 9371972893730832941080) (lf 4228259887) (lf 4228259887)) (node (lf 14295802005) (lf 8412670172889455689804) (lf 14295802005) (lf 14295802005)) (node (lf 16712130745) (lf 7231916385199915925512) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 119852807749643) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1026943867054456872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 1117015860944126048) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 765688909446594572) (lf 3260687) (lf 3260687))) (node (node (lf 14698143899) (lf 116557561544788) (lf 14698143899) (lf 14698143899)) (node (lf 112713432342723) (lf 8486529189186280128556) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 1103503964563554326) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 1071938082557460500) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204359) (lf 3375485) (lf 891803992664358950) (lf 1204359)) (node (lf 1035923583015338118) (lf 8264961083723387158552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 123152416636992) (lf 5302214727) (lf 5302214727)) (node (lf 140753462198448) (lf 7453151213295266594824) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 5167521805) (lf 125351036780555) (lf 5167521805) (lf 5167521805)) (node (lf 16040452263) (lf 1116987273641295912) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568218308758) (lf 9150611993433217990732) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007229) (lf 8781532959386884407304) (lf 2007229) (lf 2007229))) (node (node (lf 204821) (lf 139646432968715) (lf 204821) (lf 204821)) (node (lf 104466222563498) (lf 7822239236948668891180) (lf 104466222563498) (lf 104466222563498)) (node (lf 53332690034767) (lf 1103466580228128776) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326235) (lf 6493929535256949604372) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 1144034161180262490) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 1103512761596231716) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342667) (lf 7453250300183650320406) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 116557292929035) (lf 7453376415266868084784) (lf 4630618117)) (node (lf 10920940892388331913224) (lf 8265042148516679974936) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695949) (lf 8486421118188385828936) (lf 1695949) (lf 1695949)) (node (lf 2023651) (lf 828747002958528520) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 918828891312324652) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 126450682822696) (lf 12282388643) (lf 12282388643)) (node (lf 16711852185) (lf 9150593983432754987092) (lf 16711852185) (lf 16711852185)) (node (lf 1153061708313116862) (lf 7453151215494289850380) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10256632915856606773254) (lf 1144024265575612488) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325167) (lf 7822320301741961707564) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 666609718919331852) (lf 17114587295) (lf 17114587295)) (node (lf 3162411) (lf 6493992585651732906004) (lf 3162411) (lf 3162411))) (node (node (lf 532497) (lf 1144037459983581280) (lf 532497) (lf 532497)) (node (lf 57729259987013) (lf 9150539923744552026166) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 134702523875376) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473755) (lf 909809595080851478) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 954846693215076376) (lf 111063023288394) (lf 73735)) (node (lf 11068532859376786243596) (lf 8486457120597125791768) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 8486511190180933402696) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 7010510420318724866056) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 900819990360948790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 1035940071326973992) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 9371954915616207143002) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 7010456379322219577356) (lf 3449251) (lf 3449251))) (node (node (lf 1677893641) (lf 1117004867103031372) (lf 1677893641) (lf 1677893641)) (node (lf 15235326147) (lf 8043735273822407524396) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1103473178103300116) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375413) (lf 7305703368091958116372) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 1144040757645852683) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1116992771199942710) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 1103503967247908926) (lf 7315693645) (lf 7315693645)) (node (lf 3457381) (lf 828759099465662500) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 828759099599880230) (lf 286731)) (node (lf 1368103) (lf 7379472332187444281368) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1026937269984591936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 828739306377019400) (lf 16040911055) (lf 16040911055))) (node (node (lf 900803498022609030) (lf 9060220968) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449468971) (lf 1116976278525526040) (lf 7449468971) (lf 7449468971)) (node (lf 1728663) (lf 9371900864724097204300) (lf 1728663) (lf 1728663)) (node (lf 1007723) (lf 855785093397463048) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 125353386082368) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 1035953265466703912) (lf 136351858475160) (lf 136351858475160)) (node (lf 794717) (lf 9371981942711529554020) (lf 794717) (lf 794717)) (node (lf 3211543) (lf 101164465848332) (lf 3211543) (lf 3211543))) (node (node (lf 221197) (lf 1008926172358901850) (lf 221197) (lf 221197)) (node (lf 125908377182403) (lf 1035922479409578028) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 1103489671180615706) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 6272631657866327261206) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3473789) (lf 792726999885283370) (lf 1335435)) (node (lf 26940786663461) (lf 918817891968090136) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 125351439925312) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 9329000488) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055115281) (lf 954863182198259752) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745049) (lf 1117004865827848268) (lf 1745049) (lf 1745049)) (node (lf 1153055660864929980) (lf 909801898499457032) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 117108257235091) (lf 954873081494143048) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465551409306) (lf 9150404810258172526636) (lf 104465551409306) (lf 104465551409306)) (node (lf 12913288357382577569822) (lf 1103475376321282056) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522845) (lf 675621314945531924) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 1026943867054456843) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 9150485880549023481910) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 101166210834470) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490125) (lf 882806692101259286) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 83572212170776) (lf 882809992917844030) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 9150485864056349065240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843405) (lf 8265096218100487585864) (lf 1843405) (lf 1843405)) (node (lf 1859763) (lf 6125057697579801018376) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 1008900883859898412) (lf 1302673) (lf 1302673)) (node (lf 20669939748) (lf 918844280247222312) (lf 20669939748) (lf 20669939748)) (node (lf 16711753881) (lf 9150611997831264501844) (lf 16711753881) (lf 16711753881)) (node (lf 17249067233) (lf 6051207673089068548108) (lf 17249067233) (lf 17249067233))) (node (node (lf 100615985504407) (lf 981896874993221643) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019320927797406) (lf 8486403088396713525292) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843423) (lf 1103478675124649996) (lf 1843423) (lf 1843423)) (node (lf 3326251) (lf 8191093040436098662420) (lf 3326251) (lf 3326251))) (node (node (lf 10625756967207314849808) (lf 125353386131556) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1477237857281687560) (lf 8486484158687564480566) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 61030076801099) (lf 1103503966308384816) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244383) (lf 8191120065332397817882) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 1008889888475185176) (lf 8191246189211708604484) (lf 1122439)) (node (lf 103915728511141) (lf 8265123213309972791320) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 8486529204579442917448) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 8191102041038283653128) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 981884780365135883) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 981901273039798312) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 9371972930014716657754) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 6125057699778824273932) (lf 3178761) (lf 3178761))) (node (node (lf 10268893333) (lf 1008922871206674439) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 954857686116761644) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1103489670777962516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506485) (lf 999900282278887444) (lf 3506485) (lf 3506485))) (node (node (lf 6778298403) (lf 1144050654123114616) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385788735498) (lf 981894675969933376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941709) (lf 134703328591940) (lf 1941709) (lf 1941709)) (node (lf 3424615) (lf 8781442902787499622436) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 882806693175001126) (lf 548899)) (node (lf 88858040197222780681601030) (lf 8264916047727113371672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980237) (lf 1144030862041055296) (lf 13758980237) (lf 13758980237)) (node (lf 140203773452463) (lf 8190984947447971807240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 352267) (lf 109960491499560) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 94562295316520) (lf 11879702699) (lf 11879702699)) (node (lf 2023623) (lf 9150566957436944203852) (lf 2023623) (lf 2023623)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 126450682822667) (lf 10403111059) (lf 10403111059)) (node (lf 12819341491) (lf 126450951569448) (lf 12819341491) (lf 12819341491)) (node (lf 15101305051) (lf 1117019159479009382) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 7453376395475658784780) (lf 3326231) (lf 3326231))) (node (node (lf 761869) (lf 1026940571136852058) (lf 761869) (lf 761869)) (node (lf 125908377215173) (lf 954863182198341686) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 1103475378200330276) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260743) (lf 7453223278585886048278) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7453376411968333201450) (lf 1597603)) (node (lf 57727649128487) (lf 1026904284635594776) (lf 57727649128487) (lf 57727649128487)) (node (lf 1827023) (lf 1117019159478976576) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 7231799291609604079624) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 139646432772103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 100062672109608) (lf 11879702701) (lf 11879702701)) (node (lf 2040009) (lf 8412697198885266473044) (lf 2040009) (lf 2040009)) (node (lf 14093884496544902529086) (lf 6051198665889813790732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558434312338) (lf 1026930675263766600) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956079) (lf 981879282807078956) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321375) (lf 855758704245981192) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 828747003763834900) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 123152416636939) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 8412634131997808754742) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273498665) (lf 134701315325990) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 7305793441184017317910) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 819738698689216523) (lf 891820490707484740) (lf 10000375941)) (node (lf 783720904639398026) (lf 8265060162915189489688) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843345) (lf 9150539933640156676168) (lf 1843345) (lf 1843345)) (node (lf 2007269) (lf 7231862342004387381256) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 1035922481624170540) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1026930672914726952) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 9371981933915436531796) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 828744804203675660) (lf 3187075) (lf 3187075))) (node (node (lf 10671546515) (lf 1008918476045942860) (lf 10671546515) (lf 10671546515)) (node (lf 4765294659) (lf 7822338316140471222316) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1103490769752735756) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 7010510426915794632724) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 1646791) (lf 9150593966940080570422) (lf 1646791) (lf 1646791)) (node (lf 109412288176133265261609002) (lf 134703329247300) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375457) (lf 7453376403172240179226) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 1026904287253135384) (lf 1071964470836527172) (lf 1122313)) (node (lf 8707709976289488486564) (lf 8412724187497681911832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531274456545771588) (lf 1035937872572366920) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2023655) (lf 828755799051681800) (lf 2023655) (lf 2023655))) (node (node (lf 9731940489) (lf 1035927979182309430) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 116555346772008) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867210) (lf 9372063002007264231514) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 7453223273088327909388) (lf 3293449) (lf 3293449))) (node (node (lf 10268876937) (lf 1026937272333533268) (lf 10268876937) (lf 10268876937)) (node (lf 55530236715075) (lf 8486484153190006341676) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134550210374361710628) (lf 134700107366420) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424567) (lf 882786897804951572) (lf 3424567) (lf 3424567))) (node (node (lf 3020201989) (lf 900803493189976088) (lf 3020201989) (lf 3020201989)) (node (lf 927853687049044106) (lf 109958276907072) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 134703462809670) (lf 15906480301) (lf 15906480301)) (node (lf 3391851) (lf 909828290805055524) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 101166210678822) (lf 1204357)) (node (lf 100617059360931) (lf 819738699360550936) (lf 100617059360931) (lf 100617059360931)) (node (lf 14832738445) (lf 1117012562409111616) (lf 14832738445) (lf 14832738445)) (node (lf 17248936113) (lf 828743704423596040) (lf 17248936113) (lf 17248936113))) (node (node (lf 1400971) (lf 119856096297000) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 981879282806915112) (lf 11745452199) (lf 11745452199)) (node (lf 14161600663) (lf 1008918473831350348) (lf 14161600663) (lf 14161600663)) (node (lf 2105565) (lf 7453340364479616499720) (lf 2105565) (lf 2105565))) (node (node (lf 14161240211) (lf 136348502523968) (lf 14161240211) (lf 14161240211)) (node (lf 12819259563) (lf 139646433312808) (lf 12819259563) (lf 12819259563)) (node (lf 15101305037) (lf 1103458883646619656) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 1071933684510949388) (lf 3195163) (lf 3195163))) (node (node (lf 253975) (lf 119853881704459) (lf 253975) (lf 253975)) (node (lf 125907840311429) (lf 1116992771199598646) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 1103490771363348516) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 8781397859094644441110) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 909828291610361904) (lf 1409359877)) (node (lf 57727112224777) (lf 1143997876692058136) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 1144050653250650176) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 675614717875765256) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 900814488306286599) (lf 385041) (lf 385041)) (node (lf 450611) (lf 116553870213160) (lf 450611) (lf 450611)) (node (lf 16711950549) (lf 9371927890719907987540) (lf 16711950549) (lf 16711950549)) (node (lf 140203773386943) (lf 828743704692031500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1237015) (lf 109960223342664) (lf 1237015) (lf 1237015)) (node (lf 11732696719070564040734) (lf 94565114052652) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967070879) (lf 1103503963624030216) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 7453178241490100633620) (lf 3326247) (lf 3326247))) (node (node (lf 532511) (lf 1117015860944044043) (lf 532511) (lf 532511)) (node (lf 15503777987) (lf 8265096208204882935862) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738633) (lf 1103489672254357546) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 8191246163922941165590) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 900803497686532120) (lf 1071964475802632260) (lf 13221666949)) (node (lf 24741897609229) (lf 9371864807339775852568) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470404363979179180050) (lf 981894677043822664) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8121147495) (lf 8781388844198808289288) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1144024264971190312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 8412724223781565628506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 6051225687487578062860) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 112157300195339) (lf 1253401) (lf 1253401)) (node (lf 5570617411) (lf 8486421102795223040044) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 1103464382010146836) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 6494019607249497178132) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 126453166194790) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 9150611981338590085174) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 16443179112) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 8781397866791225835556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 1116976279532273688) (lf 999907975907491910) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 9371954879332323426328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531274456545656852) (lf 1144024264971468872) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 206716307161192) (lf 8191120055436793167880) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187977) (lf 109960491499584) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 1026940568519524392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 9371972933313251541088) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 747674510937079820) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 8486511174787770613804) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260004) (lf 1103475377260806166) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309887) (lf 8781541973183208931348) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565667) (lf 1008889885857480728) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1008918473160097856) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 134706147213416) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539307) (lf 882795693897973796) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 828755801064947750) (lf 286725)) (node (lf 125355399856260) (lf 1143997876691861528) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601153092) (lf 1144026463994478656) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503584176538181550126) (lf 6124949611188743929864) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7379382255801213173892) (lf 94567328481320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 1035911484293300248) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 8486457149184428113996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018041) (lf 7305703361494888349704) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570207763) (lf 123154362794048) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297241) (lf 1035951066443415592) (lf 136901614297241) (lf 136901614297241)) (node (lf 761947) (lf 1144037459111002208) (lf 761947) (lf 761947)) (node (lf 3293455) (lf 7305703363693911605260) (lf 3293455) (lf 3293455))) (node (node (lf 14698111123) (lf 1117009264881107028) (lf 14698111123) (lf 14698111123)) (node (lf 125907571876035) (lf 1026915280154820652) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 134700241584150) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 7010456384819777716246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3391869) (lf 8781541983078813581350) (lf 1335431)) (node (lf 1035927981061849222) (lf 8412535036313332006936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 1117015860944044096) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 8191020976244990836744) (lf 1007735) (lf 1007735))) (node (node (lf 5167751181) (lf 125353654517800) (lf 5167751181) (lf 5167751181)) (node (lf 16040583343) (lf 1144008871808172072) (lf 16040583343) (lf 16040583343)) (node (lf 1843413) (lf 9371972922318135263308) (lf 1843413) (lf 1843413)) (node (lf 1941725) (lf 891787499989942280) (lf 1941725) (lf 1941725))) (node (node (lf 5704458261) (lf 918844284206678088) (lf 5704458261) (lf 5704458261)) (node (lf 104466222563482) (lf 8264961094718503436332) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701915) (lf 1103472077786349576) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 828744804740546580) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 1144034160575987723) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 8412616117599299239990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1103475378334548006) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391821) (lf 7305703369191469744150) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 123154362793995) (lf 891809490222497840) (lf 2483200005)) (node (lf 1400875) (lf 8412616101106624823320) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 918844282260521032) (lf 1695945) (lf 1695945)) (node (lf 2023635) (lf 7010456377123196321800) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791239) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 7114063912) (lf 12282388627) (lf 12282388627)) (node (lf 16711950537) (lf 9371954912317672259668) (lf 16711950537) (lf 16711950537)) (node (lf 1148553160883421374) (lf 8191020978444014092300) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87421443301523) (lf 954875280248963148) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325151) (lf 8043681230626878980140) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 1103464381473275916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 7010501419716539875348) (lf 3195179) (lf 3195179))) (node (node (lf 794689) (lf 1035953267681312868) (lf 794689) (lf 794689)) (node (lf 40136939708425) (lf 9371900852629469298742) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757233557544) (lf 1103486374122078256) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3490139) (lf 8781559988681230073878) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 981868290710913048) (lf 130854232637544) (lf 188423)) (node (lf 97318390292645) (lf 954846691000483864) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 1008916274808094792) (lf 1794259) (lf 1794259)) (node (lf 17114800375) (lf 7231871349203642138632) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 954863185621057590) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 112157300195368) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 8486529214475047567450) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795))) (node (node (lf 1261021641035644936) (lf 1144026463994478603) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13624729795) (lf 8265096202707324796972) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1103475377126588436) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 792714905257377812) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 136347495776267) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 9372062982216054931510) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 134702925938750) (lf 7315693613) (lf 7315693613)) (node (lf 3506533) (lf 7305703376888051138596) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 7305703377987562766374) (lf 548875)) (node (lf 30239321546787) (lf 7527046284777389129752) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249124504285601103884) (lf 1035944469373550656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911023) (lf 7231754255613330292744) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 4295294987) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1143997876692402200) (lf 4228243495) (lf 4228243495)) (node (lf 1827015) (lf 8265123241897275113548) (lf 1827015) (lf 1827015)) (node (lf 1007707) (lf 882806691161735176) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 125351036977163) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 125351439925288) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241820749) (lf 1117018059967381604) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 7305766414088694906892) (lf 3227927) (lf 3227927))) (node (node (lf 1812111373) (lf 1008926169741606923) (lf 1812111373) (lf 1812111373)) (node (lf 117111747322053) (lf 1116987273641803820) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 1103490770692259866) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 6493992586751244533782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3506557) (lf 891813892698193962) (lf 1597579)) (node (lf 22542605918217) (lf 954846689523925016) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1117018059967332416) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 6272568599774962565128) (lf 1007715) (lf 1007715))) (node (node (lf 112711552835717) (lf 136348502523944) (lf 112711552835717) (lf 112711552835717)) (node (lf 91880723694654925561987088) (lf 1008906378532012072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843401) (lf 1144026463994724428) (lf 1843401) (lf 1843401)) (node (lf 2089087) (lf 1071931485487693832) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235077) (lf 981894679258415176) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548461) (lf 900814488306450476) (lf 1548461) (lf 1548461)) (node (lf 15101321435) (lf 1103478674856214536) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 9371846809433940754486) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 1103489671985922086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539277) (lf 101165136936982) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000343173) (lf 774702707851493400) (lf 891817192172601406) (lf 10000343173)) (node (lf 11745468587) (lf 9371846792941266337816) (lf 11745468587) (lf 11745468587)) (node (lf 1679505) (lf 8412670170690432434248) (lf 1679505) (lf 1679505)) (node (lf 1728691) (lf 6272631650169745866760) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 20669939732) (lf 954873077803057192) (lf 20669939732) (lf 20669939732)) (node (lf 1117015867118911640) (lf 9371972926716181774420) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105593) (lf 6124994649384040972300) (lf 2105593) (lf 2105593))) (node (node (lf 10671562903) (lf 981896878281670732) (lf 10671562903) (lf 10671562903)) (node (lf 4362592305) (lf 900814490588217388) (lf 4362592305) (lf 4362592305)) (node (lf 1843421) (lf 134702523580428) (lf 1843421) (lf 1843421)) (node (lf 3375405) (lf 738671709728833556) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 125351439925259) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 9371927874227233570870) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 134701986414640) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 882806692369694746) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 1008889885857349643) (lf 8781541999571487998020) (lf 1237127)) (node (lf 97318390243469) (lf 8412697165899917639704) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1026930673317609544) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 747672311913824264) (lf 17114783975) (lf 17114783975))) (node (node (lf 139273) (lf 1008906381149601846) (lf 139273) (lf 139273)) (node (lf 135802102669463) (lf 1008922871206674472) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 9371981937213971415130) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 6272631652368769122316) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 1008922873824018516) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235375299) (lf 9150539918246993887276) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 882786899080019988) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522869) (lf 101165002719252) (lf 3522869) (lf 3522869))) (node (node (lf 3020234789) (lf 774702701744554008) (lf 3020234789) (lf 3020234789)) (node (lf 120410416455883) (lf 1008916274136809536) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941677) (lf 1103512763743715396) (lf 1941677) (lf 1941677)) (node (lf 3457383) (lf 855785095276511268) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 891813892429758502) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8412490000317058220056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 1008926169741606976) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712428351662) (lf 630578721601978376) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 614411) (lf 112159514787880) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 900814488306286632) (lf 11879702695) (lf 11879702695)) (node (lf 1630359) (lf 9371927886321861476428) (lf 1630359) (lf 1630359)) (node (lf 208915397443676) (lf 101164197412872) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013723795) (lf 126453166161984) (lf 12013723795) (lf 12013723795)) (node (lf 12819341467) (lf 1117019159478976552) (lf 12819341467) (lf 12819341467)) (node (lf 14832853205) (lf 1144040757645885542) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 891789699013197836) (lf 3490073) (lf 3490073))) (node (node (lf 1279072873453092876) (lf 1035947770123173978) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907571875973) (lf 1008906378532094006) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 134702523777060) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 6494001593950499291158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 8781541985277836836906) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1035911484024553496) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958095) (lf 1144040757645852736) (lf 1958095) (lf 1958095)) (node (lf 811059) (lf 7305586267904576503816) (lf 811059) (lf 811059))) (node (node (lf 918828891648401546) (lf 139646432772107) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686289) (lf 1116992771199516712) (lf 11879686289) (lf 11879686289)) (node (lf 1646745) (lf 8486484175180238897236) (lf 1646745) (lf 1646745)) (node (lf 14093884496544902398014) (lf 6124985642184786214924) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954846693886673028) (lf 1026930672914726923) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 1008900880973955116) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862863) (lf 1103489669972656136) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 123154631311456) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 918834386655871030) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755017) (lf 1103512761730449446) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 7453367393773962166294) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 83571943931928) (lf 909834889216999492) (lf 11074117765)) (node (lf 1417261) (lf 8412634115505134338072) (lf 1417261) (lf 1417261)) (node (lf 1008919579920498832) (lf 9371900862525073948744) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007253) (lf 7305649318299359805448) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 94565113888779) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 1035937872303685672) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 1117009263874359380) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7305586270103599759372) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 1026932874287022156) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 8043699245025388494892) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1103503963892465676) (lf 7181475939) (lf 7181475939)) (node (lf 3506477) (lf 7305658332095684329492) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 1144039658134208523) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 9371954895824997842998) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261412394) (lf 134703463465030) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408225) (lf 6494001601647080685604) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 1035911486239457304) (lf 8191264204709729747014) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 8486511163792654336024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531274456545771540) (lf 9150620998433449492552) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 100064887128118) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 1117009263874179112) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 8486529217773582450784) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 738667311682322444) (lf 3326217) (lf 3326217))) (node (node (lf 12416393365) (lf 1026937269984591883) (lf 12416393365) (lf 12416393365)) (node (lf 46734412128323) (lf 981879283881033772) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134568224772871192612) (lf 1103512760522489876) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522871) (lf 7453376399873705295892) (lf 3522871) (lf 3522871))) (node (node (lf 6778363941) (lf 918817891967893528) (lf 6778363941) (lf 6778363941)) (node (lf 981897982156300426) (lf 1117002666804314176) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 1103512763877933126) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 101166076461092) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1071957877524906022) (lf 1335429)) (node (lf 127005875298467) (lf 7379517368183718068248) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480269) (lf 1144034160575987776) (lf 15906480269) (lf 15906480269)) (node (lf 1958065) (lf 7010429355525432049672) (lf 1958065) (lf 1958065))) (node (node (lf 1663115) (lf 123154362794024) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1008900880973791272) (lf 12819226795) (lf 12819226795)) (node (lf 16577716423) (lf 9150593979034708475980) (lf 16577716423) (lf 16577716423)) (node (lf 2105533) (lf 8191210127429340741640) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 136347495432203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259547) (lf 1144050653250650152) (lf 12819259547) (lf 12819259547)) (node (lf 14832804045) (lf 1103463281693196296) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 6051207677487115059220) (lf 3244315) (lf 3244315))) (node (node (lf 516127) (lf 119856096428122) (lf 516127) (lf 516127)) (node (lf 125908377182341) (lf 1144014369366474806) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 1103492970386636836) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 6494019608349008805910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 101166881767472) (lf 2483101701)) (node (lf 57727649128457) (lf 7527172385566955733016) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972615) (lf 7822338331533634011208) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 6125012661583527231496) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 900814492534374444) (lf 647185) (lf 647185)) (node (lf 417827) (lf 119852807749672) (lf 417827) (lf 417827)) (node (lf 15101239449) (lf 8412724220483030745172) (lf 15101239449) (lf 15101239449)) (node (lf 1153061708850118878) (lf 7010429357724455305228) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84022336846697872777953286) (lf 109958276907019) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 1116987273641459756) (lf 12819292335) (lf 12819292335)) (node (lf 140202699612367) (lf 134699302060040) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408169) (lf 8781343814799604269076) (lf 3408169) (lf 3408169))) (node (node (lf 794655) (lf 1117015862219309152) (lf 794655) (lf 794655)) (node (lf 15503843527) (lf 8412670160794827784246) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738601) (lf 1103490771766001706) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359067) (lf 891795196571336726) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 918817895927611416) (lf 909835988728627270) (lf 13221798021)) (node (lf 26941055082509) (lf 8043735262827291246616) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 9150566955237920948296) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 100064618348598) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 954875276826345512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 8486511200076538052698) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443))) (node (node (lf 1677910037) (lf 112159515033676) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 918828889097732140) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 1103466581033435156) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 7305676346494193844244) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 9371972910223507357750) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 134706147819630) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 828755800930730020) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869319544422404) (lf 1116976278524854283) (lf 8781650087062056714310) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 8486529178191163850776) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 9372062992111659581512) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161192) (lf 765686710423339016) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1450129) (lf 112155286831115) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925142) (lf 1035947767908483112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1035951066711900256) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383))) (node (node (lf 10404368998033136959498) (lf 1035944471856726100) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042086981) (lf 1008900881645305900) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 134702523662358) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 8191264177221939052564) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 1026904284635398168) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1026932871938015296) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 5460866824533992112136) (lf 69826438291535) (lf 69826438291535)) (node (lf 3162479) (lf 7453376408669798318116) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 7305676356389798494246) (lf 548869)) (node (lf 1026915284114751620) (lf 6715389545532692463640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249052438445024641036) (lf 981901273039798336) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110621361574202983892762670) (lf 6272523563778688778248) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 900799099506311300) (lf 100059182333963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 9150620972045170425880) (lf 3154468903) (lf 3154468903)) (node (lf 1827027) (lf 954875278302806092) (lf 1827027) (lf 1827027)) (node (lf 1153058410315284664) (lf 792708308187611144) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1812127763) (lf 123151745286155) (lf 1812127763) (lf 1812127763)) (node (lf 12416630936) (lf 1117015860944044072) (lf 12416630936) (lf 12416630936)) (node (lf 6510321749) (lf 9372063005305799114848) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 792710507210866700) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 1117009263874179083) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 9150611975841031946284) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 1103512760656707606) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 7305604289999667413014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1071947978162110502) (lf 1597575)) (node (lf 1035927981531652230) (lf 819738702179123224) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1144037459110920256) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 666607518621007880) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 126452897726504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 100059853537320) (lf 1450033) (lf 1450033)) (node (lf 1745097) (lf 1035940071595622476) (lf 1745097) (lf 1745097)) (node (lf 1941693) (lf 8781541966586139164680) (lf 1941693) (lf 1941693))) (node (node (lf 5704458261) (lf 954873081225707592) (lf 5704458261) (lf 5704458261)) (node (lf 104466222497946) (lf 8412535047308448284716) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825364451359) (lf 1103473177297993736) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440925) (lf 7305586274501646270484) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1144034161448697946) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 8486403093894271664182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 1103478676869480486) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440973) (lf 7453277321781414592534) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 8781541988576371720240) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 8486403077401597247512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1843407) (lf 9150503904843137646664) (lf 1843407) (lf 1843407)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1008900883591462956) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 136347495432232) (lf 1466531) (lf 1466531)) (node (lf 15101141145) (lf 8486529211176512684116) (lf 15101141145) (lf 15101141145)) (node (lf 17249067257) (lf 666609717644263436) (lf 17249067257) (lf 17249067257))) (node (node (lf 100615582834835) (lf 954875276826345483) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200551833775) (lf 8265042159511796252716) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 1103466580496564236) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7231862348601457147924) (lf 3244331) (lf 3244331))) (node (node (lf 6510092313) (lf 1035953265466703883) (lf 6510092313) (lf 6510092313)) (node (lf 57729259986953) (lf 8265123229802647207990) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 1103489672657010736) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539291) (lf 1071939182069088278) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 981868287690473483) (lf 882809987549134910) (lf 319495)) (node (lf 97318390292621) (lf 9150539907251877609496) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 9150593976835685220424) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 7305658325498614562824) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 954863182198259723) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1117004865827602472) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439179) (lf 1026940568922259546) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 1144026464867303500) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 8412670155297269645356) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 134702523645972) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424565) (lf 855785094202769428) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 136348770959466) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 918844280247222336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 1103490773510832196) (lf 7315497005) (lf 7315497005)) (node (lf 3539301) (lf 7453277329477995986980) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 792724800862027814) (lf 286739)) (node (lf 30239724216359) (lf 7822194189957278826520) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980293) (lf 116555346772032) (lf 13758980293) (lf 13758980293)) (node (lf 17114718415) (lf 7305541231908302716936) (lf 17114718415) (lf 17114718415))) (node (node (lf 106507) (lf 9328656424) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 9372062965723380514840) (lf 7449468967) (lf 7449468967)) (node (lf 2023647) (lf 8412697194487219961932) (lf 2023647) (lf 2023647)) (node (lf 1007725) (lf 891813890416492552) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 125353654517824) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 1117018059967332392) (lf 136351858475160) (lf 136351858475160)) (node (lf 761941) (lf 1144039658134257764) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 7305793435686459179020) (lf 3277079) (lf 3277079))) (node (node (lf 172045) (lf 1008926172627337306) (lf 172045) (lf 172045)) (node (lf 125907840344261) (lf 1144008871808679980) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 134700510019610) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 828752501456273430) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3539325) (lf 101166479114282) (lf 1335443)) (node (lf 57727112241189) (lf 981868287690801176) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695947) (lf 1144039658134208576) (lf 1695947) (lf 1695947)) (node (lf 1007699) (lf 828744803935240200) (lf 1007699) (lf 1007699))) (node (node (lf 774698310208405636) (lf 136347495235595) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 1026920777309929512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2040033) (lf 9372062994310682837068) (lf 2040033) (lf 2040033)) (node (lf 69826438225983) (lf 5534689831825006821388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83572884127876) (lf 1008916276754251848) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 918828887084367916) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 134702523547656) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195173) (lf 6125012668180596998164) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1035951066443415563) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 7822338321638029361206) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 1103490771497566246) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277139) (lf 7305766419586253045782) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074084997) (lf 774702701744422923) (lf 909831590682116158) (lf 11074084997)) (node (lf 11611234467) (lf 7822338305145354944536) (lf 11611234467) (lf 11611234467)) (node (lf 1843401) (lf 8486457146985404858440) (lf 1843401) (lf 1843401)) (node (lf 1108019663920054450) (lf 6493992579054663139336) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695889) (lf 1026915282369413164) (lf 1695889) (lf 1695889)) (node (lf 169328146415636) (lf 981894675969933352) (lf 169328146415636) (lf 169328146415636)) (node (lf 1794139) (lf 1035944469642133588) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 6272568601973985820684) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282175639) (lf 1008918475777507404) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028272) (lf 9150485875051465343020) (lf 175926223028272) (lf 175926223028272)) (node (lf 2105569) (lf 1103486371706159116) (lf 2105569) (lf 2105569)) (node (lf 3391789) (lf 6494001592850987663380) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 125353654567012) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8412724203990356328502) (lf 13490512069) (lf 13490512069)) (node (lf 58830516477995) (lf 96765278486576) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 101165405372442) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 1026904286984699928) (lf 909834883848290372) (lf 1368199)) (node (lf 103915728511117) (lf 9150566928849641881624) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 9150611991234194735176) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 8781397851398063046664) (lf 2089207) (lf 2089207))) (node (node (lf 3288473609) (lf 1008906378532012043) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 1026937269984591912) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1117012562409242714) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 6493992581253686394892) (lf 3227913) (lf 3227913))) (node (node (lf 10268893321) (lf 1008922871206674443) (lf 10268893321) (lf 10268893321)) (node (lf 8338874188302428700867) (lf 9371900847131911159852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568226422340206660) (lf 1103492969312894996) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359031) (lf 1071957876316946452) (lf 3359031) (lf 3359031))) (node (node (lf 55528357437477) (lf 819738698689347608) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 1026930672914726976) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 1103492972668338246) (lf 15906676941) (lf 15906676941)) (node (lf 3342697) (lf 882806693040783396) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 909828290939273254) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 774702705905336344) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832738501) (lf 1026940568519524416) (lf 14832738501) (lf 14832738501)) (node (lf 16040960177) (lf 5682263782215928414216) (lf 16040960177) (lf 16040960177))) (node (node (lf 1155211) (lf 116557292929064) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 918828887084204072) (lf 12819243183) (lf 12819243183)) (node (lf 2023575) (lf 8412724216084984234060) (lf 2023575) (lf 2023575)) (node (lf 2105589) (lf 1071957875511640072) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 9060565056) (lf 14161207443) (lf 14161207443)) (node (lf 12685041819) (lf 1144040757645852712) (lf 12685041819) (lf 12685041819)) (node (lf 14832853197) (lf 1144050653250650218) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 8781541968785162420236) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 1035947767908483083) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1026920777310011446) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 101166076616740) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 828753600967917590) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3441023) (lf 909820590197129258) (lf 1089541)) (node (lf 26940786647049) (lf 83569997774872) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 136347495776320) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 7453160220494521352200) (lf 679987) (lf 679987))) (node (node (lf 918828891447050372) (lf 139647305891880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318457409680) (lf 1144014369366392872) (lf 97318457409680) (lf 97318457409680)) (node (lf 2039961) (lf 981901274113589332) (lf 2039961) (lf 2039961)) (node (lf 140204310388959) (lf 6272559594774731063308) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 116558232961156) (lf 1035937874518523976) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893667069982) (lf 1026915279751872556) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070927) (lf 1103490769484300296) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 7231817312605183361044) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 1117015860944044039) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 9150503894947532996662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 1103478677137915946) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473749) (lf 882787997316579350) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 83567178874891) (lf 999906881764573252) (lf 13221601413)) (node (lf 26941055131685) (lf 8486421091800106762264) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8265123239698251857992) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7453223270889304653832) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 94567328989228) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 109958276907048) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1144030862041235540) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 7453160222693544607756) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 1026932871938015243) (lf 12282224791) (lf 12282224791)) (node (lf 5570601027) (lf 8265060173910305767468) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 134699570495500) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 8191102047635353419796) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 1144039659006836836) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 8486529194683838267446) (lf 13490512009) (lf 13490512009)) (node (lf 109412288167125515646877738) (lf 134703731900490) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440993) (lf 828753601907441700) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79790579942186610048679940) (lf 83569997447179) (lf 909835983359918150) (lf 79790579942186610048679940)) (node (lf 8707709976289488486540) (lf 1008889886529028120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531270608053633044) (lf 9371981927318366765128) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023607) (lf 7305676339897124077576) (lf 2023607) (lf 2023607))) (node (node (lf 1187981) (lf 1116992772475125814) (lf 1187981) (lf 1187981)) (node (lf 135802505322647) (lf 1144030862041055272) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 1026943867457142880) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765))) (node (node (lf 12416393353) (lf 1026937272601968724) (lf 12416393353) (lf 12416393353)) (node (lf 46734412161093) (lf 9150566939844758159404) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1103472078725873686) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 8191246162823429537812) (lf 3244351) (lf 3244351))) (node (node (lf 6778298373) (lf 954846689523728408) (lf 6778298373) (lf 6778298373)) (node (lf 981896882577490058) (lf 1144024264971190336) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324327) (lf 134703731245130) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457387) (lf 1071957877390688292) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 7305793449980110340134) (lf 1597573)) (node (lf 127005875364007) (lf 7527091320773662916632) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 1026943867054456896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941681) (lf 7231790284410349322248) (lf 1941681) (lf 1941681))) (node (node (lf 1155085) (lf 123151745089547) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1026915279751708712) (lf 16040452267) (lf 16040452267)) (node (lf 14966907031) (lf 9371954907919625748556) (lf 14966907031) (lf 14966907031)) (node (lf 2007277) (lf 7453367386077380771848) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 136348770959424) (lf 1220629) (lf 1220629)) (node (lf 12819194011) (lf 819749694476828716) (lf 12819194011) (lf 12819194011)) (node (lf 1008927827197329612) (lf 1103464381204840456) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277083) (lf 6124994653782087483412) (lf 3277083) (lf 3277083))) (node (node (lf 778271) (lf 1117012562409111563) (lf 778271) (lf 778271)) (node (lf 8412670172896167502018) (lf 7527172402059630149686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 1103503965503078436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260747) (lf 828755799991205910) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 83571943604235) (lf 7305793455477668479024) (lf 4630585349)) (node (lf 10920940892388331929636) (lf 7822320290746845429784) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714439) (lf 8265060189303468556360) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 6272586614173472079880) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 900814492802809900) (lf 385055) (lf 385055)) (node (lf 417811) (lf 123151745286184) (lf 417811) (lf 417811)) (node (lf 16711852233) (lf 8486511196778003169364) (lf 16711852233) (lf 16711852233)) (node (lf 1153061708850118846) (lf 7231790286609372577804) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10256524826167014998022) (lf 1117002667811340360) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819292319) (lf 1144008871808335916) (lf 12819292319) (lf 12819292319)) (node (lf 140202699612319) (lf 1103512759717183496) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 6125057704176870785044) (lf 3457321) (lf 3457321))) (node (node (lf 532505) (lf 1144037459715145824) (lf 532505) (lf 532505)) (node (lf 8486430125394151096454) (lf 8486457137089800208438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139051561) (lf 134701583761450) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391835) (lf 8781541974282720559126) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 918817896196046872) (lf 108864000032838) (lf 7231862348606289805445)) (node (lf 11068262641749675245580) (lf 8265096191712208519192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 9371927884122838220872) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 6494001586253917896712) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 100059853537291) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1008918473160097832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 1008926170412744794) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 1117004865827602439) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 9150503889449974857772) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1103472078591655956) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 8191120062033862934548) (lf 3260721) (lf 3260721))) (node (node (lf 12013854883) (lf 1117019159478976523) (lf 12013854883) (lf 12013854883)) (node (lf 1646729) (lf 9150620988537844842550) (lf 1646729) (lf 1646729)) (node (lf 7315742797) (lf 1103489673596534846) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 7305676355290286866468) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760605869320014209030) (lf 1116976279800709144) (lf 1071965570348154950) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 1026904285038542872) (lf 3288719403) (lf 3288719403)) (node (lf 14832804037) (lf 8043735291414593568844) (lf 14832804037) (lf 14832804037)) (node (lf 25233924214) (lf 828759097586614280) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 116553870213131) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1117012562409111592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321755) (lf 9150621011627589025888) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 7305676342096147333132) (lf 3211535) (lf 3211535))) (node (node (lf 10671579283) (lf 116557293109332) (lf 10671579283) (lf 10671579283)) (node (lf 97926090784102505085681668) (lf 9150593961442522431532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1103486372377247766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 909808495569223700) (lf 3408193) (lf 3408193))) (node (node (lf 94569074278532) (lf 1035911484024356888) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132458688525) (lf 1035940071326974016) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826438291503) (lf 5534653800828964536328) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244399) (lf 891802893152731172) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p36415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478604c81b12275477e0f8909aa3bb00cc1d3470383aa0812294c14702390316062870310021f3429446ff8dfe092a854c0512151476e14f861489af01ac027808689a7135c269909ea3b31c0c06251d781fa469e21880e2a27703f4386c43301c5059e89d80a68107059c041470180c603140318701101e1c348d3813ca3ab024c89f51d38f1a1baa8e8c71b0f1d443e02d910ea39f03f407151a986b246a28a1d143018944661439118a39b03f48e451cb8f1e1e6e410879aa393026c14980e287eb02741fa46fd80c6031437e881f0dd601ec0028208a38f0ad40714791818a1bf4380881f101e1bac3c88079000e0eba8e2c0fd23850fe604e83f8a38701bc14a80e2a373068c04891b8a383033c07082b6a37f08c48ca51bd85ae1ce28ddc54b0a8946e608391b785ae44fa8dac039014d1c1606287050f9e200c30251a581de108c8d251b381de10a42c491a4a363113407147078e0e03128d7c6af0a5546b6357833a827f018c0b0813ea357032c06e82b6a35317341f551a785a608828d2c23d078e1b6603186d88dbf1b7c1da51a38dfa0312104c2090429202e413880b0c71468602c919f82ea04ba8cec063045a00f403b519b8dde1d728ccc16101da08c41408738a32f018c01f83c900f146561a682b0a2471abc302473980c645343e787390426003c0029122a29b018c37987112299450e8a18216a327018c0b081408ef320043bc5191a28e1c723a4c7cf0e911e2e407878aa31f075c13b47978efa1e5a89dd13b0189463602a82692317075c0ff513783aa44da8c4c6ef0df544460379110848f024c1234765904e1d928c3c4310b45461622c850108e5460e02c812ea30303d413682b6a24b025c07a826d224945fe091812914c945f614a82208cfb19f48bdc6951026209c412473f8ed2201c39f5111852a44428bcc6590cf91efe41387bea2ef197433e82db04660d3a8bad1470e8d45ce15385f50c45205640b8814a2e31c14062516f8cfe1164280916d902611d43d9c8270f6545ae2a991698b5e426a418c833106243fa8b3c43501c51b8607986e0a2cb07540ff516380d603ec041516180da06cc17381588e8b092437fc0c50dfe1d123a1c81f0e85457e0e9858d04311cd640787348ddf203c377515980ce08c48ac515d80ca04fa89fc065227d456e16590fd0cf91d6e3a2875b055d456601d80768ecb1d9416546f990421be288bd117055d427e31c8695213e20228a8c8210e89450e8a18734a27b019c8a8513b8dfa207c37b473181d6097415746e1812e44ea36fc797018a1b8438346d38e621ce436986df0dd61e5489e51578e02031236cc0c50dfa1c0436986d90dd61e4489ed13d00f545564078790a2a71ce43e78794a2a3074c10a514f86b20eda8a6c077000604f28a5c6f90eb720843ad5149813a10bc0715145a28a03128a0d1410189451e407870ca28b1c348a1c80f0e01450638190c3027944fe06287010db21c340a147618dbe1d8289ec00707611c2640f8708a277012c057512980ca44a289cc065007a03b40b0911580ee031488a86eaa26f0a8489ac06f05ca088238fc8010e3d447e88f8730a267068409e513185420bfa897c81f0e6144b603580828e37208438d478d903e1e32895c0c50e361bfe41086fea253041c893c0c50e021b64386813ea24b0154057470f8e1e200439b5123827a01dc890c709223f207c37550b9813a42e288ec6df0e71446e41a87f3904e1fca104c739018a1b7c382420184020074104511983a6084a88bc0c50eb2445640f86fca22701bc150911183aa0882044c06b0111443e2418134a21b423c33d510b803e442601981fea15b014485651078cbe1ba635988310dd2208e4118694a123196484847758d92182435f46e78dce1dd2882c1df03c2193a881c14f05fd440632d85b50cf543fe32c90f0a1fb204c87dc8270ec91b8e40a86e30f020d3a87cc2a7069d1e0e3c1834ea1ef196433f50f5a17600d235ac6610d691dbe419876ea1e715243d988270fa943c634486b4a1df20c44198762a17b0b343b3c695217a1d9a876c5170d55203640686388f6b205c3da47158cca1afa372c6e50e291ef641987bca1d7205c3b350e9805e00c42b150e783ca0a7c12950e58536094a871c549102a205c3eb50e18d8e1a1a86fc66106620b6a86ec01b00620e8286dc1d903ae0ca286cc3250652435e04d81d7053a094a86ac49f09320472869c10f025d42ce1b290b2a1a3027421b836507f1433e56e8c890b7a320a866c12f005e0812865c2af0e62207c3ac50c9865a0ca2863c0710ce60efa862c7932187200438750c181aa036c01a50bf8d2a1f8485ec817105142ee0ec81db0c9d42e621c83f8a16f110407150b580d603e404350b3813a10dc1f850a7813a0d7c85350b1886242be03883cd06ba0efa856c06b01f60f6c04350ab80d610c41ea83bea15301ac07d83db0109429e207842f07e1429634a834f104a209c3bf50a38a061a341f185df09b2428634a87bd213f20cc411509d8d1a177c1f185d4a13719f42b888130fbf209c3ef50998d2a1d4c403882aa12f146c35550958d1a140c1f184dea127167c84050918cfa1acc847c811211b20cc418508b8236061a844c6490c8a16a42d182a30441421e32e867e88c711842318034a10b19fc841c62b059542060ee829b0451) (ReplayFast.packedGroup 6 0x114c33786c10d7a06bc959c61101c523c6338866511e2421c4ef52b1922612944d7528f8bb64a3a957c12903294ab618a86aaa55719bc36052a98fee1eba953c913135e024404a9289094a25ea952c091012a13f42898519132e4a244bd52a391a217844ec4913838a244a950c6950c4a19fa94fc5390d814a760eb8252a53717bc4ec89c725330254049928ca52f20543fa5295a2f619fa949c4332523114c071528b812a024c2fa928aa51f025404985e9138e2764946c5550bad4a2e2ea89d8a513116426f46c58cde1b12943c0670f2a455488e915700160852942c095084e1f6a7e8c01b03fd3ec628b84f89f13015c0584f859f0a06847d84f859f123e140d48fd09f13069c0d181ab1f113ec60d281a31f614a0e1ac83c725030ec493fd1d300f549f60328817218a050a37bc7090ded49ee141834d066d49e63298204a4ef00fc077823d079201ea93ac283069a45c43bd8336a4e703ac1fe804302cd49c601f83c5076249be8e98078a4db012c058526b8046061a934c53724cf1194279526589da422a931c48b09e549860d382d70279497e23285130a5a13ca3adc2570eb549761ef808a8c2f185c355525b8b2a166c32752598ac6193a1b3c36906ce193a37fc09305121bfa88fd11f0429495e8da83a0a4ab10c41df5175a2ea092a929c60f0d79494622c84d8a49f073c8ce911f042549363b382cea49701b40d980e2a4930a5c15b52478cde1b2c29886c0a48b06d40ac4ee9831e3ba2921c16d22c2006c896524185320ada91fc6210c3e1aaa91ec0e108a948ee267817ca4731474355523786960b041945235852e06dc89d50b7836e42da919c353075d48c602e83a0a3ef06cc03691f685ef46d41d242f185ee0bc4327522f8502161c30050b7854a42da82ec49520b948b60198204a4570b2c87d877f069d48a68ae9227a1861b6a912c43108a9488e3759158a3cb4794375522186ba0e8290fc7db0e0e1bac3cb807b000e0eba865c2810b0e432c10a521d8e761e5c1d9521b8d760d2a90cc02503fd485e3b082b0a42b42ec103521380f6484688f9118a35306848d4520f8b120d4c1d8520d8cde1af2905c10b02b148260d0810722b9481e1528275887e038a138c2750d4e09c2902c6bb054a0d2a901d0bf0ae948060178206a26744643879132a3ff1c2489951e58e1204fa8ebc0f7083202ca8dcc35d07491d6e13f81d10eb609228dac36306c2193a8d9c077224244ca8d7c6cb0cde14c435e51a98dd61c248ae51a58ede1d8a8d1c8250fb215228ccc7ab1049465639b90c30285457e0b09132a2a703dc057514f8cee0c0a8a1c67705f50c068a3814285f30be43238300a273454c1d85123820e050a380c06f0e014336216912282cf023c0b3420980ce0822848c067228520ce04a91a4905f0a048d946d380d21b4a416c19b227120ae1419194905302548d44827885a46ba410c28d2371207e034915e902f10948a7480f80b24332406c19b23c9202603891d6827f066c09f480783364662402c08f2369200e34490908d6b1a2435a407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa2ecc68b0bb1175634585d48baf1a2c2eb45d38d16174a2e8c68b0ba1137634684dc89b31a3426c421380ce084a053c08f014d0926049824882fb02440be43b380d20eca1d8c06907610fa604a83e8875f01a41d743b780d20eda1dac069076908660338218842b019c10a421780ce085a0a1c065028505060328140827b019409e43e7812a0f9a125c09304950fae04a83ea8d631a2435844df8d1a137a26dc68d09b51ace34486b2810701b40414801902e20323f5c8170fd51dce40b87728fc3205c3f047fd904e20223d2c8270f491d3e413874e8e4b209c39246d7901e1b5a3edc81f23451e1e40f87fc8f0b1e1c3c2476d8f0e1db23abc7870ead1d063c387408e571e1c39547178f0e1c5a3ecc7db0fb11f163ed87c48f731f6c3dc47ab8fb61eaa3ccc7db0f311ca63ed87288fef201c3fb47ed900e1fb23d4c8070f511f8e40387e28c7320cc31c47f190661fc23bec77d10091fbe3be87ee8fa31df43e847cf8f9e200a22dc80108b51f3640087cc8dab208436a478990421e22397c8210e5d1a564178694904b20b434a4809904a1a523d7c82b0d291b7641486948c73202431c445b8f5e116a00ac6dd00291b6e36d80148daf1b5c00a46d58daa00528fec1a305120cda88cc067223144ce0838065226547ee079804b225945f6037917ca1cf026c87350e581364392870c65121c1434e02c90d287e302741f840b7812e02da059c097016515ee329857aa12701bc849422180de08821f9c09d07e50fde04e83f6845301bc114422580de0892111c06f0445089e037822684a7026c12943bf80e20efa0acc06d02b102160358084811701ac04540b1812e02c2057c097015d02d604b80b48af3194c2bc45818ca616022bec6530af915fe329857e890b1954242408780d6021a343c6510d0d422e04c908a830f02640c350b5809e42d2840c06f210147e636586aaa3ef0a948b351f59c46063470851f38ed21d4e4038752a2b303bc8ac51f18be609ca8f7c18b03123b0a8f6c28301e20d3415651eb8a8a47a623284f8a3cf45343bdc7cf0ef51e8e3be87a2810701340414719903e1c628f2c10102ba04f28f1c031074d)) (q (ReplayFast.packedGroup 6 0xa0410446d38da608529dec2c127770cb419253b9839e4ede1478214a76b012c07980848f171e2c3ce53b3a1820efa9d8c43f077d494e3649252a75f19c435f53ad850a03ac8ab53aba20a08829d4c3e90c021f3c3d053a789aa05f28d6c1ab052246b2891c1a122454e96233836d0c9d4e8e1438218a74307741295349834e050a3a5c51707da49a2155c0f3010d092604a85cd03a6092410a93490e75092615582490e964d263be860085570aac9a48600a73f0e7402c857ea73b193c9cdc43b06da0fca9ccc7af272f1fdc2e85395824604a45305393825221829c8c8130fbe15ba9c7c6090cda1af29c6c65b0cf54e2e22e93898cee193a9bdc5e326f54e1e0268088a70b0dec9c1c5550add4e060a78677096a4df29bfc6290c564cfa9bec46509e64514251537b86f216ec2b744718c6611c42ba53798ab215e29bbc7ab0fc910362f380a50f5e1ea4206537589fe149426c5373870a0e5401a51e38036478a9b8c5e503de0aa4131536f9cc2404c1e29014a6db084480d536b8ab20ee42d45369823e0b3a88fd11f00f54d9e2859294a6cb19a434353638cc6155c84f47758cda1dd29b0c0d326bf00ac110535d8f7211ca4aec5e712b93cce799818b1d754d6e166876d103a19fa9acc5df11ad4d5e288850512994d5604b8019013600ac9a9c20504f14d462b8934f8fc61da29a6c2bb02460b329a5c2bb05991c162138704a6931f3c8b8534783163aca4f1c9e30d294d160f681f511494d0e2aa85709dbf3b7c0c58edf012e026c0c48eb6a517141c41286dd0f724a2a4aec5e112b94d0622c8474a673027404c85152671218e091812910c54cfe23a933d859a4cee3b687baa673117c27c5337803200ac0ff5335807201da999c09701323cbc0c78edca66349e413c4f318f5e1f8c2b74edf812e026c04c8edf031e3cc2997c7f70ba54a0e2119282a65b1564327532b84f200640158204a6534aa42e95327813a026498cc4650a7213ea771c09701324c6477153258cfe1b9c40e53238a4a136a990c09d013247a298fc03900f24624402531d900220da98dd2b70db93cd64bd84729dc73cd40c78ee2a63306240c58ebca62f00a4068817102b14c5614d81dd04454c4e8cb9311a24204f2987c295260d4c365778add06f22b32883c6890bc217dc88341e383c60794327530b8c9e07941945309812609fc8b8530783aa088a982c42306b20edc8e583eaa607109c1ac858d076d4c062c683b4a5ff0fcc1fc8517108d4bf604a84250fb54bee11e901aa5f30a340d59156a5ef197c35947818efe1e0487d881521094bd60278084906320c440852f38aaa15d24aad2e901c602641944925a5e624941bd8954a5e70df41bb8932a5e345ec843526fa4de0eba977c43f0d7949fe93f83b4a5db016409a52eb8b3e08a2301c5cd0c054ba604d829d01c54b9e8538ec2a5cb0a8411052e38202041c758512780ca449a970c05d00694b7e0e8825b048d4b762af92db8cea193a951c0ab04ed451621b92a28faf066c8a281408fab141c2a487d50fae1ecc40a847b08ea0f0c314867aa5b3091419152d7894a12b41d052d3a1d61e0295ec2c106454a9e058827693bf154c2b8483b8fb220ea4d7c5190d55244e33581398d9a1a1a099c139003604ca203c40713be244c25789aea54b0a741a552a386ca0efa4f1c72b032927663f087f4875317a4355439f873e007c1d449c78d9a1aaa4cbc2bb0eda0b2a4bdc7b91049101e2038813254d101e20389c70fe627644acc5dd253123463d987df0ade18cc23947c38a1a0df42054407880e26bc36892a710261efc20389af254a17a432986ab11a24a9c40987bf080e26bc95e895912f61f0c4f18689065a4a8c3fe497ba54a1414287899725a625ea96ac45f09094af628892a7102a1f0c4f186890dba177c4ec4407a54e204c3df88d10f4a101c4bd87250a0e024404792ae880f1f0c4f18091012a023c96a92bd257e265c28a848506e20e5c2038958a5ab13f427f8509132e2564969c45f25a30e5c24252cf8bc2175641187f10ba94b360a792c98cee128a95ac67705f90b7615d833105b94a6e3d787f70bad0d86324857b0af201741b083a08e9b1fc43a648d1a56a2344287897a91a31f0c4f186590cfe4ad428889590caa13f43498095011e024c409874f0fe64a6c96486ab065a234413081e713b24a642eb89c70aa24b2e1cb857ea5934ad428586d1135d4b1e33b814f05f94b161978324a587156c2bc52c18aba00d295fc52509b94af6048809508ae117c26f8996a5771ee440d867ea57311643e092b78f6a11d295ac11f0122023c95388130e4a0652953c7c321ee278a947c8130cfd4a2e40a84750c5219fa3e1c6c90f85471e2ae855b006923c622f84f2908f119427a47c393b21f0c48989af11e2265c289852f254e4a2c27a86bd0d8618ec95647c3908e1f0c3fb928e91e3244c4d7853111e1427615991c691e3211c3e187f7122626bc478851b12b2483404985f5213a2762478c8f125162762478c8470f82205447886bca517211c3e187f7251e4a2c2f085dd11a2271c32992b1865a1aaa953c8470f861fdc947863f0c8a1aac35e928b13b2178419688d0908f024404a884708ae4a9c4cb850509bd4a9e2328846a51314049444847a56225ec48989af0a624a94423808d0a1e4a9c4cb84f5088e) (q (ReplayFast.packedGroup 6 0x3d8c30e8f791ef608d42d5485580e2503442a8f6893bb1db41684855878250341d6885500d6009c00b83a1081e3a441fd8e9506b201ac0378e610852035c03080230b12205c3c7879b07ce133c26a81871c8521561d684290782009c00b940d07421064207806f00da01841e3941320c63eb480d8f0b012a06a407389dd207a50640ad885493bb01bc80d806d1f5a009c00b83a1081e418c030861d20ca4f8c147930302b62772a06c06b00e2120ca0a8e1a9ed350347b4541b8c8e128a87ec67b21fa0b32a0cc0ef04620a04a07c7db224e1bac0018076a807074c104513d850e44f2927c22d249d4f3e169834aa68320c48bc51cb87fa0f9a7d5c0c9002e02c27c1c22b277d251601380170caa194c1d24925924a25141bc8972908b19c49e747d58a024d021d6c3ad108a1f5242ac48327c51f5e24187d6908b1294a0647d782ea4f8a23bc48302ea04c21d6c7d5075a0f04036885513723e0c3eb89ad0b6a196c33d881321f61ecc42283c5239611dc2668fab10d511de255896d08ee4f3631b82cc908b0eb43eb89ad10aa26e42da87d500d621d474a47d79f060eb43ea87d710aa01ac42288751d1b3a541e18e8c908b26e41e0806b2806211474a47d7878201c401380170fae504424194090749472e0ba94189f071f54a068f83075a12aca0c507191da19dc9e64f838faa01c4035940e9f0318ac1664f77902643ec9a54f6580e23ce679c818b1d811f561d687d500e23ddc7bc854b10aa26e4422c5b520e11f561d683c101b60324037806d0faa0f141e38f731eb23cac7c0854b108a11541fd840f08323dfc7638423239600e407389ad0b1a3c7e7c1861d1eca08c41408f1ea83321ac03a889c8fab1f5425788548fab01ac0378e191c4a0eb43ea84b11372389c2c490718b7626b44e2d40913511f562a589c4875b01ac2a383ad10aa41c471289c500d601bc70c8e2500e238842a388550782009c00b84ab091e389c1e185891c3e0e949e287d493bb1e4c8aa90c322ae00248ae49c58782036c064845507f601ac266851d25a21174242840f1c4601ac0378e1900e2388471391cb0b1227144ee50718a8e0eb4038806b20e2503e43a8e8ea7bb17d4038806f0b0a169c4ee85c1114d4f6675683c31d4546f68aa83b6a0e34ffc1d6806b02ea41c474a507b8aaa17742b85071878201ac1d6806f1cc221540138017078616247468483074a50243eac9dd0faa25e2835c5590af527162da85bb1389419e9ec8e6c915b05d418847998f32206a43ac17527fd21be94286ea907f154c2b745cb851a46f21d6c5cb281e0eb43ebc7d700de01c42d385f507822154036940302ea21bc1e288ad204218749ea883f208121be42a806f00e2169c2fa806d20463ef430e93d5208a20fe0778231050205840cd91bd10f6200c44047d780e20f0442a806d07920f1ca01817520d63ecc2478161278a21ba1d6c5cb281e0eb43eb83c907822154038806d280605d47d9816110f616d443a47d780e201b47de806f204641ec42a806102ea03b40b0887510f620fc9c6865b1022206c84687d90a9213fc4328539110243fc35885fd0fad0eb62e5940f07822154037806d00c20f141e388ad28324084838817501da05849ee887b107e16341d687d720e6419c40186bb110150662e5940f07822154a0153dda7ba2772456d4031f6d172e1e0885501b6032403788ad078a0f1c7ac8f811ee61154207841907f63dfc763809508460d6401c80e7239650647c1828f0b1a4ea44ee85c70b961f54340897910260e5c3ef856f138950660368f2b00de3d6430e8f6504620a044538f1f80c23c7c0cd9114a82f43ec16851cb86b2108c06d80d70b064f542a284cf23960eda456c3c110aa01c4037806d004e005c7aa8f271ef20f2411a8f71115a229ca0483a509560584437c87b0b7621ba456c5b5115916ae0388f7900de3d542fa8587114e169e2d586430b4d503e038940f282b3da4a09c3c71ed93eae24181611f55503e1e0885500e2503c266848328214f7634093dd10355046a0883c9078a417aa08d053078e4162a07c4ab281b008c00b8136a81740b412c90389dcf063c0c48ee68753194c1d452d188ba147496854098ce64f12a03c6590d611f5e16b828d0fad501601380170bd617a41d1540382ea120c26653d58cda4f52a00c1c51221472e8e583e6a7ff008c00b812ea2530684894526b81ae49aa9fec76510254fee16b9140a7f34fd49fbcdfd0316385a9fac18f03123802940c013000a4a029b1c2bb0bc24d8a9b2c6cd26c94fce2f48578a7e30e043c486eca7cf01b403593e6a7df049c23d522b857648aa938c35324e14fb69a782caa7d7466c15753e991da26b4108889ca7cf4f9470d806d00d638be0ae8e2ea7cb05840b18f24a32b465410c53e38046005c09a50ed81b6032422a90ed27c3036c06485eb08a94f7e037806d0cd60b0417f53dd8fb2142c2a453db869e1e1441e53d984563a1a78fc07100de01b40b081631e3e3c9c2c48f2aa7af24bc42c81c711f14f56038806f0c1216aa42ac4b710aa06fc0e2886a90ab24140e08854a7a708cc72753d184ca0ada9c9c12327254f3e037806d06824f361608302a79743cc23950e18cca43829e4c231045a3f8a9e3c013076d4f16038806f278715642d453318d464cc293dc19d24f54f068908140a77f) (ReplayFast.packedGroup 6 0x107469d8d271a5a21be0d4886e909b108c1e080db019201ac22a93e1083621340cd8f111d5603c47434f1180de01ac74382811cd93aae2119126909b036406b806f00d60f0c4268e651d061aac2c4819b01e208cc14086c9279e4242420cf65012a01ac420841310873a7c1e18eaa90833c441e080db019201ac22a8841097a107442183771a693d96047806b1c1a0f0c70a4f118122023c049806b1caa380418c8e069e1b1c2c8ae4d8d839609bc6c683ac90eb21d43024d8d8782036c064806b109a18846c686a90a9a43b422a926b08364fd26c6c06b109a48fc1968f0c909b34f41e18d348e5b036c0648027002e115425e83a084df072c1e383c5075a0f0406d80c904de153422a841708363c42137c1cb078e0f141d6815b0782036c06c80c9004a3d94396884d08aa4f841fd8d8d1e0a104c7b4861d0c4237ac83790730d56108c1ac858d051e4ea413785cd04a640c27b4cf05208136361e383c51e220f0439680ed078e25146c690c30de2063c8ce8f07247e3c341358ef4909b009c00b84bd109a3c4422583a09e23063c788484d8192005c4264f6583960f1c1e283ad078212c40378f65031e3bea7b2c0db0192115403784192041225e09488969d1b01ac9fa486f850211f60789126841f1b24355420d875a047c9f381cb00d6083c1068e8c841f0eb4035820d1e0a063c705420d81da01c4a0883c103960f1c06d80c9004e005c1069063081e11f2106c1cb078e21bc1d6806f2036456481e919d1fea01b47d68101007601dc030809508460d647b2870b101a066c106820f22ad3d96037901b01b203240308e1f27a240ba437c07110de50427b1c19b1ec304048ae486f875a01b41e0894501b60324a028f6108aa1064437818f1da53d861d6806d0a9e1534355886f031e39547694f2783524572437c86f07593c160648017083202c2710c3c91bcd1cb6080872c90df04048f2472da3ca45620e5c07100da072c0cd8199033a3e1c7d783150396066c71083ad1e4e01b403883c101b6032422a8fbd07923ecc20c818f1da9072e71083ad0782036c06b80c900e2008c0e5845527c23d847b1872d10de3c1428b81871dcd08368a38101101a083436b4f0582c603b401d807100c21aac91f86191eca0f2411a80770dd6063c7828f171e1e0a0420792851e253d960c78f1490df01c40c78d528e5b036c06483c127c2115403884190826106c3968de7079237ca396c16301da00ec03880610d5648fc30c872d051e3d941e4823520d221bc03b4f65851e058c076807100c241dc822928524453d8e06d80c9078211547108071075a01bc0c78ef90832407c1e490229ec339541d6807100de3d840c78ef89ec3395471083ad1ec601c4118822d046a3d84822826b1ffd3d860388f611e1a3f927b1c16301da00ec038806d00ee1bac384818f1daa3636080813e8e5b41b41e4907e8397032400b81cb109a1cb220ec54d08391cb671083ad02c603b401d872d0dde01dc0c78d8c9ec3005c90c4f0d81b2032415b4d8d80e201bc77c82351e29072e2a38e21075a058c07680d9019201c40e5818f1b1a3b9c793832d062a3c341a682b71e093c9e06b802300e20eb47108d8d1dce061c289818f07823c9ca028f0f07923c52793c0711aa639de2a786aa9b1b062406b80c90046005c058851b082639546c6925f030d36360388d8d083939560648017065a02ba710c06b00e20eb40c78e0f00d601c40368e35033604040ae915d0e221d840648017015e095472a8e211ced3956035807100da38d40cd810102ba4574385915100de399c14381d3048d38860648017015e0954037807100d6399c71082671caa3a14115828101e20aba710c0c9002e09a40574e1f8126074c36a48758d5a0d2a3ebc649090911de2078484875b01c403583ad08ee1f5c710887500de01b403584291e4e387c7328e331d4205d40d48f551d0618749f193d909524f727aac58904660a040789287076e003400993be9e4f01ac01180170786467c7134f1f8a3a11742424e218fae11dc038806b1d1a3a3a43ac8751c4110762a786ab083a3eaa721c6730b51385e2f4892587822492440ce33078638ea426c44b01611f5e42683c90fae11dc038941100e221d47bc486585ae201a42ec6730945215612e80a6909b01c423b87d720a621d47b847d788ee01c4a088477078a0f1c3eb81751ee51f5e23b83c5078e4ffc7b9447788ee0f04013801701b6032423ed2d708a911de42a8023002e11dc1d6847d0fae0f1c3eb83fb085201bc0368f591e56103c20c81a91efe3b1c04a83590072039c42683b726063c7a426c0e7012a01bc7ac80d900c200943c791550df2455c402828704aa094c7b047d780d60fec21480d700de01840118e19081e388c1ac8e270b12205c3c7879b07ce133c26a81871c2d16ae038806d0c92190c251447d90aa0f0423e87d70a9a01c40358945280a153c35580c900da009c00b8e211e4e058422580b107423b0425e885d014a0cb4426447d878201c442a83ad0a42036c064806d08aa105c20787d71e4e3dd40d484250b5611f427984ab00e201b4793806b1c42148425181610cde21944358525110116ae03880db019211543eb84191d8201b420b8027002e0e942d58683278a4df49358f648b5701ac0388e21011e01b4793806f1eaa0184266815b2832)))) (q (q (ReplayFast.packedGroup 6 0xcb4209827b0af250d2a1bc5dd183d50d6a1983f88fa71ef43e949c78ca2271aa19c01f040950c60e28cbca85f1b24360942d8c761aaaa15c05904f5245e28b8917108d20c6418867ea853155c2fb85d8a84f04a4a114f779eee421a7b7c39b1ed707f42bf49178896245a7b3cf671ede1abc7b554258c6a0b329f0d0eb059926a640087f4922f104c48b89a927c150762ac840f0af126a634e83ed07de02744d4941d00c2112449754238dba4f8e875934a93530fb4122809d07c226a49f154218d164f4436e929b197a43ac31a9420935326c49e889a8a84304a416649178826245c9f0529b8d164a6aa0fc6890ffa204c8bc4917881e1a741f683ef013a245ca0e85ab0af15076127818527ba00d407e81fd04f54a5e94b938c922f0fb4122809d07c2113448b93dca833196484d5415902619eaa09c1c1146550460e08a36a81b04a4a024917838a245aa02c47b26774cec168492780c2249a48bc90b27a2245aa00c29f0c454ffe33286c0a7f7043409b53e189e2145c1f6809d065a1aac9f093e3889a4f729f0c63b27594f76126818301c54f4634585dd27a14f669e68474a7a3155494d49e38252278a9e7c689276f196494a53ad80da01c4251517ba2f61a022eac68b0ba94ea60d684a2a74f1a2c94a53a3884e4ea29c8c51108191bfe0d186fe910316bc44053318d3e4cc29c7c08f27594db62db936ca5f3019c97c527d835249f2865c28906753ef611990ca9eab192c7de48558bba3d52020c04110a94e2e0d293a6a70b17749c253598caa4e2a980c42b26014afe27f92bea5e70a24123482b81e220aa414c4231051209e0d58826903f0a2c40f481780d2205a740c1b11d0121360d8884ca5d71774979529985464baa940c3310d6949960db9204901b0194406480581ce20128f6c5e726b141a6364938e8557012c1554ef38362499238ac6c70e293bb62888950918302c402b91ec91073bb40478093119226ac83489b2816b02d4460808f012a17b42f4888304023bca441c5e90bda220a937c3f507e6117c936c35f09093bb646481f51355230646080b5011e024c2f685e90402220c776526b803a007c8cfc25301c20fca460c5ed1d06467c46083fb24da038414f83f306ca49aa936ce8311820fec129803307e610ec21b926b8d16176c04a80930b4e101c95485570bad49862c686d2816b03dc05a52238c66137a05ac8c107f617b405a521989ea19341944883910607c40f688cca33f23042ed8095011e024c8cf85e9139a07d413087550f56102c1be83791302129c49e51ed803e014c96a83f6a3cb110414f80e29107228c0fa8882a33f17b446a49a58d121a344d2519d8c8e0c8a8c8c1f504c1443608f82d0a1db205433d50e5891a168a84fc1d5044141de3d7906f8f521022460c5e9118217ac4ab48c18bd617b42ed808f012623040fa895b20d309843a69298a0a70b0417d5041928e254425d8960a06316cc0f785e513bd407e14a82269fcb00bc00d82048f231e44000800d24dd3ef6192832b065a439a7dbc1d504493ece94b867e9f5f192c2d445cb82c2172a7d5c0ef0da53e1e32682fe9f0703dc05a4f7f84ae47b2369d2810da53dee22081b70d7615127b9c1d327453dc629c88468d971b2c3604f6980b204da7b2d06320ca17348174f5586fa4bca788c50514b93c3633a85590b453c16194826521b13b660948c4c9d570df41bd8aca9d4305bc8fd40f381e649b274cc64f236a3a362b080349d0f196488686b09d0707748724e81887213bc2a24e778bda0ada72ac01f025d387e33985a29c2f06cc1a54e0d852a088a6c6d19102f924962f1856e9103196c2a993910cf51cb615d909e875b178c84d41cb8b1a4eda030c06103960eb444083c7124a01b43964925878a0f1c0368f051f6d220603083ad00da01ac4928061039601ac0368f05110124960c78dfe8e5b063c76c420d8a3a1212030c061041a0c4403084a927260eb22a6c6b1211e19fa137c1cf1f0501860e583ad04de01842a6872c90df1b8c340472d831e056c080806f00d63c147088e05012a108c39689251c111cb61e0872d00d601bc7828e0500e2385430e844b0b12169ca0089ac8a9b0f042a68060909b13bc0c3454d881e1cb2030c26f075a072c1e080db019201ac6c680610a9a11542098e0d0782036c0648455082601ac1e1818f1c29210e31f88418c76128a2a6c15b1082152c2a6806b0826210c214818f1c25210e0358843031e3822421c10100de01ac0c78e0510de384a2a6c0db004e0fca20ec54d1ced01860e5826f108236340ad83ad020201bc0358061083a210c2118359109a39947418e990502066c07893fa909b011c080806f00d601840cd884d1d02397c93082d7051a1c2c8a086d51c3e03a40e78e711c124634727484d820201bc035884d1cc60a0c23e484d82022492421c06b108510760e5826f02b60eb4080806f00d6018420e8e691d3e066c1a980471e1a387c73c831f0312392220ec26f075a107472a884c924b0a0423ec19b08f9213618a8e8c8a9f07fc2bf441d839609bc4208d8d02b60eb41e080db019201ac20e854f08aa4f8420f851724d64fd22a7c54d0a9e12f40cd884d0d56108c22589249c1b063c706492580de01ac70b8e651d063d54750484d80d61a7c3298d35083e249220ec423020201bc035884d0a96) (ReplayFast.packedGroup 6 0x17dca4254fd89ce13c4a7e950b19ee3414a838c9aaa1b18dc23c550baa121a2c196869502521db416882cd03ce0ae413c90c9013e05ec4f155098bbe177464b54fd89e253f40e28c2b18723004a83c1290bc65416344837d12f553f627384f107c253f4a7bd5030d160cb40e28c2d29ee300aa81c5df0bba328aa7bc8250f5e0df43d587e3081653dc975550183ce09e2a7ec4f10d16071409494fca9ff1a2ca7c8bfca9fb53e494554fb86fa11ea945c68b17fa177494554f98bbe4a2aa7bc1e7013e09e2a7ac67509460bd42d354f386da53bc1f9801d03b6033c0588278a9e317dc9cc54ef86da158aa76c36d283553ae0a784cca8df1964a3754e9865e0d3aa73c12926fe52b2a72c1e70595538e0e28d0489cf139c27894d49e7b3cf40c58ec8a9c3300c0e28c9ca9bb15642bd857903fa0d7c86083f2a9b705ec42354d5885e51f41f954cf8da2144c958542788da061427a49df83e2277aa0dc42f07e54e762f185d5904a1eac20244e7848a13c419683e10baa1b246b684e720d24e749e8941b19aa321c66785530cb616bc1d681f115e5506e9e894db06fa178ca668be302524d2c618c76b0eda1ee434a862f08f122064408c30a73b41a49ce941b19914e769ce8cc728ae320a9cec68b299e515c2ef942717ad139e36486510cca4ffc4e386bd0636139c9ce4d6d868219c436045d5848a13c4a6283e11ada17549e88c8719ae178c34488250f564f3c66a84b318a20de420245d59906333466494570d12177c663929b0baa154431385f528be4a546654d6d848a13c41f08d6d29a945fe9e684789adb4f44a6e84b3095e0e7c25b813322fe537c1be85e31ada25eaa6fcc01038a326aa6ed3d129b60df42f1812908f61ee441286892996345aa6dd4cd1955535612284f107c2506c25784b7272a535495b94d99856535e0e28cf6a56f1a2c95b54d597fa534e0e28c96a837533ca0d94d1a99a3432a0dc68b0bbe4a6c41286330f72506aa67cca3299b04a4a6554578bbe515a95bc5df256d25ee4bd847aa9974dfca3754c982524c6aa63c2c125b953161b2843707e5511627a864d2775506e094847489e310442784841813a10ec15292a289e313c43298841297513c620884f0a46f061c91b519da33a1b029d4c2c1067e0c8a278c4f1288a037c1fc836b065a210486893a9035e06cca0d8328a7530cb406f83f906d6434419183270c8e4ea2a22c32d108213c4a2283270652190416382c125621b241a580e105660fe4a198272a88b0cb442084f121a2061c01882c907f20c8c070942d2889530e030892ea9770cb4a6253ada13a52ec0fd827289e3210428b832d2432060c9d684f1298601b403880d9298e0c8c964834aa6a7005c0129352a98f0cb428b921900e201b4278941aa98b104c91f8276a987027442083ed0a2e0cb490c8183298342742098276a97f1a2c2aa85dd297b42fc2b853fd85764ff2a5dd09d006a02b413b53ad865a145c1f68841013a5104364942f06864ac431f863b275a4a8a9ccc68b0aaa17749cc52a3a13a4a8c07154b991fe07144b754b78ab252d6339864ea96717042da8b0a94e707145395439838a50e2a56d4530cfd52a6127809d292e036ca5a8463295149b604e8035025e49b2a54d49729521474126824f0caa0cb435586c9296a036c86884ab296652b2a5ac01f28ed52b609794aca967434401882c928860fe49dd94b181be0d2aa56c09d090a0d7c01a82c9023a510c70b93baa953093ca4b80db013a52a423194aca95f19bc32754ada92e52b2539c1bf14e552b628e94a9081e121408694ab895604baa54c01b003e061c06f83f8a92f147422f949709e9529e61694a5838a33e2a51cc3729430714681549f8d8e4ffaa4bc3ed07de147432a809d065a0614355942b08be005ca4b86d111f2527603081c5125d526e030893e91f3018447c549980c224eaa4bc51d071a1214260812ea8570614127832d08be14749ee803501560e6424280fd28555256196824d01b6494c360831b068a11344aa549381f6021aa48c11f0599523e19782da81b7009c06d548d8ca21b3c355516f824e45ba946c5dd2519522e9e88d10a91316f458d548786223652a42c66106621aca06dc0db07f1520e33985aca9031ee43f2522390464a6c3de9222a8ff0fe4a3ec36d28f70d7c2bc547983ca075c2bd540185265002a3bc44307f151d6198934b21de1acaa39c38f26f151c60d68113030d51be33f946d902643ec3d993d8a8d74ff434052b7a5361b7431992b6a1db43b43fa546990261a027c0c7fd0dba204c8758f810cf551462ac945ea5734ae4a285467896e04caa32c97b08f142868509450a8c7514462d5461867e0bf2a2fc6670b45516625b9458a8bb1fd487582d0a8b71d8c165545986d600c4328866909464e941608158a8af155c94d545582b2128a420c4431081514ea0b8812a8a311649ba544f8cde494aa26c0350592512e234864ea893199492954478c92128aa16d2530d9250b2a22c34b288711a40aa92c8a87f0554a1ac4690239245e02e82049083245ca1f943508220fe404e82b506d60cb412690d1247e19049dd924b108151061a2942ea87f245c1fc803106d60cb48688187035a50d42088841247d477e2de91dea87b303ca1dc1c5198150e661b8c3117324db45625435922e0fe41af836d049e)) (q (ReplayFast.packedGroup 6 0x19ec2de8a98a9b71a2c4bf88250f56322c5b794c1814a1022a3cc5df259d515e2fa9484a84307d4948c2bb059513a6273921909ce13a494883e1284151160fa837d1862102c16787a90c621ebaa10cf6f02524f74a1080a5288a1a2434a882513c61db43d5817b2696102c1be8bd905820ca43548846a88b04a468781f506fa30c416854219ede328465681f528031a244eec9dd0d294f767b7812916ba2e14a828b8ea523139c90c9290a59f1ebc3fb89a8a56f079c835529189ce4a423d6c12908161e9c3d687b50e5611e4957845702f613d2948c1290d1625fc9ec526ba9b6278a926c1f505a125fe2ee897ea433506c2a7c033003e153a4d4c5570bee17422eac37d0d1617524bcc623052a25ae07e82b691cb029483b48418f561022274c4e707c20914472884112d626a44bc86930a224674a7c8b53190632242aa928d03ea1fd43f085710b7613a24bcc50f12d725ac27388e5108209144bc8e83048a53141f0921892f32dac66b8c8719923dbc0fa8978a4331a2c9e88c8316ce515c9678cc70bea169a4cbc9970d29467e34482bb249943b621d80e29edf3dbc2f285e316b93dbe5c285e7194125fe2f085df16b125ae27389a911ca210412283e1299a25ac6018c37185a2cf42ef855506fa4a340fa89d90ae925ae27394cd13522394420824512d625fa4d4c6cd085e0fcc0198985a802094a4bfcb8d1a2e32ac4bf8d0c92d709141f081c5130a144c4b54985825209141f08985138e0c644234985a7a24adc651497f83ea179c4bcc689014a25ce84c826092d75424a1048e5805e00c48cf4841a4d62104019854f86da0d7c2a7484187e651e486044e787c20cb4273869309fa271c4b589a90d9241a46b6942f28824ac431f863b0ca613d435e831f0bea2104287897312fe261447289790aaa19742d790ed0ba126a64b583ed09ce13f419689a92432060c225850f0a160cb404e896d298126a6273850b252225ac27384fd13520cb44e3844b198526a6948896b09ce13f422686910896093c126824507da0fbca13809d07c233144b68cc10cb2038c01a93dd288a13d419f84570c922eec7b782bb197a15544d4928ca523143c273496b89ce13f4196896b285e51041a192912a37143c8cec50b0a2232024b5c32d09ce13f44e3919d0a1e542ca7f832d09fa271c28585111902322ca6786410ca60c8c197896b103a1e141a782a704e609dc229951980aa02c28cec4e707c2091419684fd138e143ca7c919d2a17144464454ff8a222fe2a7cc511190d467619684fd138e142c2888c811916533c3298c83251a1fd440a896ba19e45e2274c44f1879139e196809d09e2139ca89896b138e13a419383290c960b1c160919d251651241f98027213a038ca1ec0f704ed4a2ea89834aa33b032c06f83f3003e0d7c05882790af208124b5d28b065a13c4273951312d61b24834919d1ada0cbc1a29291287a53e460894fb838a330aa7cd4fb0d162fe4a7c8c0ca9f71a2c19694fb0bbe1a54852876d038a0a9c5dd827329fb0aeca72496ba51613c44b58cd719aa321c60786890cb24a542f18cc9038a194ca678cc092d713c494584e7298a0f844b58cd91822071466194cf0c7618f43298ccb273217d42fb85a319a125ae345896b17f2177c3fe881321ee304a4b5c68b065a0f844b586d1299e19043298323065e53f42ef8825214a1eac1538277013e1022a7ec68b190617749cc9173214925be153862292d71a2c1f0896b12de53ec2ef86950ffa1e143738813038a33145dd8aed05760cc48bb496f865a1a2c16090c90646061419794fb0bbe1ff485281c510260a9c6628aed22f209cc2db81fb29ba32fa4b5c68b065a25ac15c82c129f6177c34a87850eda0b2c0f38273054e0d3c0e28cc506622eea4b5c68b065a0954191832f29f6177c41187fd214a07148468813198a25ac4b79421197a43fc8bc81bb038609fc9cc842d0b7a445aa7dc1c5190153de0f88ac6a73b1f943f3876d0f725434167535383e22b22945c32d09e2139ca8993530d9246741a29291251604a49ce547b854e09ca9ced4cb29454a2e19684f109ce544c9a986c9233a0d149459291813a144ca1683f3004e4a42945d35309ce0cb436484f107c24e749458653256213a419486470c96494ca3d83f2a5174a2ca7b8c24a5171a2ca3788250f7204a4a8594ff29f64a2a9cec68b065a1b248ce832f1ada0f849ce8653256213a419482b90c8e192c92983f306be15fc0f38129059e1d8c3b690fb0ede207434a877f0bbe071456f8bb122ee3272a7cc65b2a294e763458129299a540ca7b942317a54e362d7938ca6a713c4a7c935307c253f4a6786530252532c6868d1719560df4344939ca9fb5334681546f8bbe17745fe53538d160cb427884e7013a51bc28994cf2432194c0bd81830252532ca8189e3013e09dc9a9842f213951be34594f909e20f84a7e812928de327468385df0d2a1ebc3b687f7059a0b4431a81e70ba241ac2fb8cfea8df04a4a3781290d16327ca8bc5df27b31a54412876d0f724f62a8ac5df252953e6a7c81c5186e30e4094946ea9f3151ca7c5513819a038415983f304ee007c058551184e609dca87c05501ee02c2a7cc68b29fa13c40e294f91806177c0948695104a1db43dc847b08ea0dc431b82cf03ce1602a7cc68b025253e4a378c04aa0f) (q (ReplayFast.packedGroup 6 0x271c189831509ea115c5c1868b27322cdc6149363172d2e0e3648d6d20d204a4287939928ae1a2ca918b83164e1d8c2ab86398576198c31c53679a122f6c2ab9397269541be287939920dd433e36486c50d7a191431d92ad09e941be34581290a1e54745c3906f17b52f569ff89c7062a3dc22d5c4e9089616ac274851727fa139ca13844907c22f548678c091826303c598850b0d1217843d787f71352507460650cfa8760f84a0894db0d1202741f789272582079c36685e1219e142c2079379197e26a43fd8aed055254c2867c5e10d2a1ebc3b695310fee0b2c1538635219e188a5eac5ab09ce2f546048c111826303c59886590d1217849b34bd5a7fa16aca6d94fb09ce5044a1d84e907c2178420785790ab219649e7867f0a16204c5ea8cbeaa631d5c3b6952ea58316042bd839b258143e619790f8aa5b142c65f53fd89d2112c2d584e909ce0f846b0868927fa1b34a968c0f18162cc460485e503ea142c34a93990eae1db42fa8623054e54be131818f05a154b6a969430a9e32d9ca788b68aa5b1a4c2858cc1197a2d940fa85550892312ca97952d0ae154be34986cd0fba1f9c3f887570ba217d431182a70326098aa18d43b282250c40fa94bf08920714625952d8b7e2bb2a08c1c516c94ff627384e90b563584a0893fd2a57142c60453fda7fa30446078c0b03ea52fc2dd844917d153b69a782d0a82350442858cbd19862d940fa86590cfe204c87d819105a1504634493fd2822332466a85e5276d50469fe85e1279e53ea9fec68916ce2dac5b692b78bba4eda6b0ccc5038a304a5eac7f3135116ae274844b09ce358428783e12a3a04a45ea93fd0d1216ac59a8c230bc220943d787b90fee26a4610937906e211ea2d5c4e91ac254740948bd527fa143c1f094ed256e145c4e386890252143c329942707de02742328669108e0c5c25b864f0aba16ac01a839b0b02079c168876d0d2a1784a0852b78d1230dc2f08695104a1ebc3b687b90fee11d44d4863718664adc16754ed89ce2cf425b81c114114ff661d8c27038212dc51d4bd58252139c27485172a3a3584224850f07c22f540e294ed27fa271c4238317096e515ca94c1bf14ed4ff634485171a06178434a876d26964ff45e954ed96fe12dc0df8a1297ab04a428781c51a0a2e0434585e10d2a1db49a58bd50582515a9fec2c10ca613342329381265b19dc9964bd1a996141c5be8bd1233f07d48b4d3fd210d358627484e722d204a4287951d1ac253b46158b3b03ea17945cc919f187153b6a76952903ea1794225812905a2143c3b686950d12538aa94c1c508962df2a76c1c5089633da6b0c1290a1e53b46158b3b03ea17946b094011a2d53b622581290a1e535ca7681f50bca52846b0c20105a21db434a8d971ac20c1409954ed838a2df28b4c68b09ce13a4094850f2a3a45a4a9485dd0dba43ac3da924d0252143c224934b29da2c82a94c68b0252143ca9485e127b154a659b9527838a112c5bc51698d1604a428783e122d2177436e90eb0fc2549c926844915262cb42df9384aa4f1a2c28785dd0dba1ed487582c10252515ca92c44905a20b340f88637152a0dec23c54ff88922d3ca76c37b08f545a634581290a1e45a459b85e10dba43ac56081ed05a145a616083e122d2515e345850f0bc21a5439586dd21d604a416882cd0c6a4a6c122825b04ae4abc852817b065e0caa8b4cb87038a12bc5bc506fa69617843b34b298b76507a4b7c64d0655175633286bc89d3139c27486c9243217546b683e112de2dac64394f917823dbc5948cc892df1b246b683e112fe25bca7f8c0b16622fe45c98b2983ea029415d906f0ed20b2a4b7c97f0d9235b41f0896f22d22ca4a22c5110d164e6436e85f521d61af43328bc328422db2594c55516a62ebc5948c88a2d325fc34590690d920f846418cc719961444a76496f92fe1a2c83486c926ee15548b48511273217d4362832f12de42928b4cb53190a2ebc0fa866322d14dde4bf868b1906331c5de85110cc64a526a1c6630b5e19f2594c1f505761994a2b82ca8bab13a43648d6d09ce17545944b5d88164ddc2ba4b299ede04a428783e11a862d741be8c3126962ca45dac0a528892d766a18f6f176a2d749a581f5085e1db41f98695006600c400f8207026e35826a1cf6f170a32845ec80a5269610bc3b683f30d2a00c400f80b7026e350a3d6c37d014a1eb22eac4e709d21b246b683e12a3a17529cbd3970ed1548687582cea8af515c3b445d592fe1a2c094850f0d921a54412876d0f5654842ea93990bea1af4332934b176d5486094850f2a42548c052840b06ee54949a58b96aa4b07149a58bdb174a13145e75523a6962c9aa90d34b17655476094850f299553b62ab87af0cca515e3fb86bd219f17d42e844e989ce486427484e70a1e46742888c8b16a653e486784af1911433e64181f50aaa1a4c33c8659219e426a274c4e709d2515c5b58c87014a335c1f085e70d1241daa2bc4e72432515aa6dc1c51989515e27484e728ad530602a80b6a8af0f84a8e94db07c225fc34587af0fee26a4a9087fd106a20943d59457273217d4a6094c5190a3224a76945ea8af53146658cc71816194421783f306d60db4a63945f28ae2ef2a90d4c507c22d9c5b68b692732199c2fa951fa9da168aa8ec97f29b619649d355058cb2) (ReplayFast.packedGroup 6 0x16a4306822096df1b345da8fb3085e0fe41b5836d19a20f845b785f519a64ffc197868b2732302c5b38aef220f1784837c2a92149334e9cc8ccd1816331c5de8b670662441a5b7c42f20de112434583e116de112c7d994f10bc2208c3f889a9286230325b7ccbb199a2dbc6698c5503ea14142d894bea5574a8c2f584570d9a194496e92b0996b32d42818c84a54711d41fa845701be0fdc8689458a237177c2ee8c8299a31944160866b0c9d272e3b882db0416169a22bc45716e611d4364939719a210ec30889cb068a4aaa7d9c5050a1632c2668c42f20dd1b8e371867a88af11d422b8bd18bd210bca3f44df9f6626a222bc475176a2dcc23a911b08ae304c6088c090cb22dcc23a8c0709fe17749d344578aaa177434590d107c2137c65c8cd91986149427f8bd125364e64412882319a209142fa87c5211a4afc9ba928102f6115c5e194f515d70b0419544df95d60f8428284dea52f0cc491544df8bba1a2c41287c50dba43ac94a86290c56137c0c482cc95d717743458cb11976142c32c86dd102a19ec2de8aeaa23711d45b987ad0bd61a2c6598ccd199632f427f93b70bc213c45b34d138bba26a42d7929697a326a488d923696e711d45b9940116e61b2423a90d127fa11d45da847516e641a43648d6d26ce4ea49519363282e2f446898be319de2e342a986630d1a11642f2872c97a311d45b9936727521b246b692a3282e04a45e8541d8bca1ff2a0bd36329a15006a0092a30f594d761bd93830fcb4d743f254018bd22eba9b3d3670bd22dcc23a93a925462eba9b3cb730d9211d4868936727fb4ffca24834528b20fe2549c1f503e22a4a9b3c47516e64ea4951842f0d9235b483483e120de17d42879399025254749b385e1170d41be06d809d0d8a0d0c83752a38bd61b2423a80db013a0cb496e92b1285a50bca20863b0686525495153dd8bd613c29d4cb7308ea4e5ea2783f4a70b42fc9c153778f9e1e525b9c47516e61a9c2f685eb26ed16b611085aca6ef0fd407080df07ee00c4019825309cd420e3b69082a6c714042838cdea63708842d452dd89fa13c295ec05d074932962ef85dd19494ae62f08824a49b0cbc95e52378bee197c358516b88b23cd27a4c2bb10164a3a7a3c5010a1a141c6464b83824e532a5b9c47517062ebc5b94bb5885e112c1fa4b7396e6143c1f08475170604a45da8689085e0fe41fa80330062007c1af8207026e112c22494d91e9217940fa88231e8e1ef41bd946318c93d26094850f16ea4ae45be4bb599e2343c5c7868d03ea17944ee4b8388ea143c27887ac96e7143c65084f108ea2ed4a8e850f194213c423a8b83089604a4345850f07c23d242ee93990dba17d42fb90eb0f6a493486883e129fe10bc1fc836d28be2dec95c8b729e931a2c86883e11e9210bc1fc836d22d6178436e882321d61fc44d492370bea50942e85237a8be339495c8cf4a14333840e28c1a9e931a2c67c8b8719d217848504b838a1e3284278812908ea48dc094868b0a1e43441f085dd27321b7487587b508860fe40198031003e0dac09b8207263611249b181f51706357c1678f4906f60ae415d8585175a4b7463b53638252143ca92531b8d16177436e87e1297e4e140fa844916a149ae0fa94bea46f1a2c6758b8908b2178498d51b185820ca49d48186a33b178459b516b96e24ae45bc4ca188ea1eb25eac6470c96168a273c18709cd2ed62a79476975f153c472c42f07f11eb621783f489cf48dc193447587c211d42ed86990d3e1a942f685e90bd61eb427390691ada32844728b2396d633246678bc119aa07d4331916a91cb2394644944519952396834937711ca14449cc85f50d7a195c9d348e596a632145d786632361139e3d684750bd617b42ed83e109ce335c64394f90d1223945b544e7976a1a2c23a85ed0bd61eb42f485db07c22f54273926b0bd632245fc85550d1617ac56e81f50bd6176c15495310fce1a542b8919d0b7e131461e44e78d1617aca6285e90bda1a9c2ed83e116de2d4c5b685110ffa4f449cc94f10ee209142fa945f0b4e139c325820b16460c8c15d8661291d2f565b3868b24d6320a5dac7ad08ea1a2c2f585e90bb60f845ea8bb524d714444724bb5976a322c32c91b183ea155484d85bb187a4e9c8ce84c70cfe293c4098123282d2f562ed85ed0bd217ac5da868b16de2d4c28887fd102654125dacccd1906196428893a68f5b11d42f585e90bda1a9434f86990bb60f845da8ca117aa54746558d0d0f5a2e32650c66527fe512435e83f327360dac27a831d0c9d2ed623a83e117aa17ac2f485ed0d4a176c5da47ad8a1e1eb25dac50f194204a48d881f5176a50046564bb58252143c5da51b18a1e4f72650c50f1942343c5c280a50d1249aa7b8d33d08f52f5623a85db0252143c34593d8970704a4287939d25d516ae0f88aa489d300748be44e78cea17aca62951e88eb13a42d584750a2e1b2427390cf0c220fb44e5c09d0892113449380e289cf060c1a284f50c8a1b0223ac5ab09d2145c36484750ca61aac3378f71062a1b0223ac5ab09d2139c1f08b830a2e1b246b683ed013a272c5ea81290a1e46c42f2951d17c64d2c3b5876d0f721a543178474a363532c5c649cb8a2e433c30886c92a3a272c68693ff20df0d148d84b838a1e145c86785f50d9235b4834906f27fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c36b88c5243217a428a8655256216b43648b5c967f07ec59f4b5d8d161b7440a93b7186a196c33f48c58bd248642f485150caa4ac42d686c9038a231259fc24f04f123169e792950ea7196c68046d788ae1454a1385e90caa0f842ef85e10ea62cbc19692b10b5a1b2436b8c050cfe2ffc2fb845f0a2a13d40c19427102620443f9908d28524bdc122832f0646191c16084a7095605649be47538bc2177c22b845f0a2a509c0138753038a2d5a3a9c5df0bd2115c28a94270caa0f8419692b10b5a1b2436b81c5193e326433f85f70bbe204c40887f3211a50a4a4292f7048a49345d846d78cb2196c65445ad8bd241ac0fd94dc88ef15740fd857a86e7115c2d6837308be1454a1384770dae142c441844b16fe30940fa850b0322064c16887690ea64dc45834883804e2e7236bc5110a16328c2258cf888ef115c2d6837308ee1b5c2258883184a07042558a389107112c0e28b7f03ea177428a845f0d161b7487587e1185d1b5e22b845f0a2a509c01384770aaa17742d6837307c21b5c6018c25167a02940fa8b5d06f22fd426081c114711b5e22b845f0a2a509c01384770aaa17742d6837307c207145bf8c9d03ea02945ae837918ce13040df8a7888ef115c22f8515284e0dcc23b844b294d11de616802729490dce22b8515284e16b459f8bf708921a4c1f0850b08ee0dcc2528c1e88ef2cfc28584570a2a509c2d68bf708921a4c1f0847706e7112c441837303ea1b5c40986810cfe4e3432c85bb18c641a463446d78a2a117c64b43738aaa145422f88c5168e16ec34088130fbe43ec3f985710ade4a342e881eb03ee0dc41b9828b090a091c08f8747059a0afc36b447788ae1454a1385ad167e2fdc224844b0a162de463084771a2707b458144778a16145422f8d130b6a33d48348cfb0cb219fc40990fb05a2047c23b4d138a161a4c340881d2a620aa45814bf788be14540138bf699a753b49754c978fbe43ec617d2eb19a60b425fbcbc10aaa1a4c288850b16ae07d42538c3f0b762ebe84d862b28d52cfe2d68457192e11242f58baf17ae30bc28a83e1273217d4867868b167e49ac2dd93b717ed2cfe59f8b29165930be3458bef0dba20548808c2920d24edc6174bd78bba46725d7c5eb0a2a1a2c1f08d130dba43ac40a8baf273217d486793cf210a1a040fa85bb16a12ebe225868b0dba205494a9087175e196c36490691ada2f5a5d7d3cf175d344e2ee85e12a4d325e2d683e108ae1a2c22f851509ea05ec4bf9427004e325c6898555273217d486086c90d7a195c94a50c18dba1f8425393b7180a4dec5fb4d1397fa2cdc41280a50e521eac6894c9792fe115c34586dd104a43ac40a87290f56325c0e29085210e43040fa91df164943069e7908503ea2e0264bc45f0a2a13d40bd83e1038a325c8608b78a3bf1b246b64027885e0fcc0198027003e12f493650c1814a344e205819519a70dc408f848499a352a4a5d490ba85652ea2d6c5ad0bda115ca54890a994b0b0419e832293970aeca35490b8bda145432a94ba8b5b17b422b85150caa4ac436494cf08be509c34583e10b5a540c5ce890b187630b42aa929b0dba4e6412290eb0fc217dca7b8c3325d6272c1b88b9b090a0aec9b44b9d8a22142c64e490baa060cb41f0890b038a1a2c6838cf917a64f444cb8331048a079ca3d90a492171954345950310461fc422f83e10582242c12289cb038a2dce68389a919fd272e160832d0a2a117c32a8675298e193c1f98561019e2dcc860490b8d16208c3f8948b27a250a494d8d090aa24b6a2d6c4570caa17b4a67890b0b5a2c8c22b868b0bda145432a92b10b5a51bc36493b70d1630bc5ce86dd057643ac9a982ca8b5b53142f684570a2a195495886c9299e0f842d68ca11782344c28589ca97bb03c413749cb8cb214445d88c9905760cc40c89475059a17d487d89ca9783142c95145ad8bda115c32a94cf19a653142f684570a2a195495886c9299e0cb422f84f503061a2c1f08ca50dba20545e0939927a24e342fa82452a264a2c19186470c960b1c0e285ad1a012f068438bdc921719542f694cf1782242c591c50b0a222fea485c5150bda2f0432a92b10d92477c28a942712160b04a62832d08be0f849cc93d10bea091419194f519a1242ea3782c10a2a1954196845f0d1602741f0890b10461fc44d48c290cea531c32783f30aa21584067929b006a23041228b22a3bf3014617851126a652fc2de8ac8978317b428a865525621b24a678bc10cb2334c349850b254615548ef851115bd4a8e2888c9699a7196434581c52a124a52668d4f326b12f065e08ca18a16144464f4bc1994a0b04196868b07c21b743fe90eb0efe2ebc9e8824506460cbc1a782a704e609dc0f388c105a2033c08f926e975f071467d4b7391822c8e13c87c18a2a117c23ac05d00b2121222bc47517a2115a278c5250f8220dc95f90ff02f64b1222bcca10bd62dcc22b8475196e3324591850509e22dac0fa85e5196e1a3421783f906d60db46688bae96472dcc22b8cc917822dac2f28cd508ea334c66b86c920d235b45914cd396d6179465b93cf09fe2ed46604bc196e6115c23a8cb70a0a4f74650454f8bd2153a5d7c99717812dbe19890a488af11d495185eb25562ebc95592a308ae2dcc23a90d1085e0fe4019836b06da33445b7866728be) (ReplayFast.packedGroup 6 0x1ea43db50e3a1c619fa5a9cb530bce177c5b54b53990e17845a9514f829e453a945c01d00660e82936d26d0a1213fc63f526d9902140c658526b8ca64cb2926cc3d0a12312a59fc68b167d326e842876d059618c4315929496fb11649914b5796fa177c2f08b5696fb326c2f38b7ca43348642da85b71599486662785c115e1477e346868b196d46c615d865d05b54676154834e90b3018442c516b8a0e11ea5f0d0c106451f4e32c865d0cb62f8226ec4ff0a921f4c26e5101864a0c9c04d90c0a19f026404d8326a1830b1c1648034a1371a343458ceea10b20749504cfda8ee107a67cc29304a533de41187bd2129083e32985e9041d32b61af83f2971f194c163855d0c9d2d865c785df0bc22d825c7cb8f0bce32b2668c5e9138d32a69ed86b2994307b41654c3985824b625e8c5ef28e52ed685d81fe967f1a243468cf096730b041a0832496530b041a08322918307b494848838d1a45aa2eac6c70ba91eb659c86250c624d6a22bd179081b426c40986350ec9036e31593ec804f009c5da802701b61eb21d6c11f0627514c34040db88ae009c28e85eb0caa036c36486ab0d9219bc929831281b7115c06d85eb0a3a1954668430b865e1b8a06dc30b06e6115c01380db081a345c6788d051a1e0eb45c7868d09fe1ff436e81f5102643ac842440da946103428584a71105103632c868919be14145be8cf70bca4a52185cbd1004f115c28a830b08be509c22580268617328418543ad971e1794687430b88ae0dcc18585150caa10343648b29075a22062f692b0875b528c83483ad1ede41a428a845f09ea05ec460811f090a0dc40e28880875b326c67b8b7d19fa07d42a985af0cb60eb2594c5e925624862206c37308ae0c2c28a9427081a528c594850b038a30ac6008c390bc64f3a594cd05193633dc34486590bc6231628892949183142c46081c5032a30040528b3a91831c9c39590eb0d2a18c4166440d8a2a02742f48b2906be0e4c1ce83f3293200d406788c1081a0cb459f440d96520dc44628cab1a2e2e345ce840c918b23140e28c01167630e4285840d8d121032462cc231a0a326c5be86890a22179c4624c358bd21602594c45f0a2a1214a5585e90f821602440cc2b16761794440490b8bca30d2441c1c516510c2e1b9845708be145427a844929320fb42f58183013a1134071830b0c22433a185c4570a2a117c27a837308925264485840f090a047c1858b5d110632a428581c5186e2ca66158b3b17e617945944ca9838a30e2441c8831a09242e1f683ef0bd6145432a809d12150c2e22b845f0a2a103c1b984f5013a0fbca138ca919f2117c28a840f090a047c2249499013a0fb420983ef0bd612ac097801d0f8253bc860888309be0c2c11294389107340c67b888316f94306196942b04f133e6a718c389953117c28a84850956145422494990bd6509c09787c125813286254845681b7036c28e842f07f200cc018801f06d6130c936437388ae12a41b94c9983ea07c454e4c978d9a18342d38c3b852a188a54dca9b0a0613fc64e4a9b99c21424649437386e62a6c3d64c3583ea265a54dc45706e62a6c23094769537103c28e8485085e2a6c1fc4c2f83ea07c45514c059a0e071461d4bff8a1614146704bb19d060c8a5c0c2c1236204341944b7b86520c945b9c29d04a52c9607094b0953700c400f94aa910719640fa94ac89cf0cb427347538b762ae236bc1f5153516b633a834a86270fe436083132749137e160935886e7115c22f8515284e0dcc26f86d7004e220c59285e90caa4ac436485ad07c22dcc0e28c030bbe1d4a5b9c68b193a33fca3c8d06964b17a490c4753964a30ca36bc45708be145427a844907da0fbc26f8373284e027436b949b185d1b5e36b83e10ea614542f4839708be121408f8b5d09ea195459e8c330bc2155c59286c9219e30146b685f50c862e6c2e892cb05761fd40f39520964b1a2c9678c3a8ea714541cb844b07c207145ae85e90d162dfc2f092a90ea51b5e22f851509ea11241f683ef0bd2509c32a809d1762142c28a85e9072e117c242844b0d26047c5ae83e116fe1b5ca2e875399fe155c2e88b2516e51b5e0f68b0689bf0dcc22b845f0a2a13d4a13809d07c21b5c26f83ef07da30d428a85e9072e117c242844b023e1a4c27a865517fe30142858b5d16f6204c33f86590ea52dee5ae90fb0fe60b445c089a916f607b45824b81970207b45844c35889217a432a8bb1a99e30bc28594c2964b17d486744df88ae117c28a9427004e17a490c85e90a2a19541f092b10b5a1b2465086590d26144428584df19311b5e1b9868b0dae2c945d84c2f8bd2060c196942b27592ec622b845f0a2a0e5c242811f16734a5436e862b27c12c961b984570dae0e5c5ae845f0a2a121408f84490bc22c945d88b2d08962ce459a9101102643ec9a581c1163e4e045044bb188ae117c28a84f508920fb41f785e90306509c04e832d292e23e49d64b2588ae117c28a84f50dae0dcc1cb8b5d090a047c2f486551762112c5ff8b25180b1b2495686c097ff190c32b92cb17ef19fc0f39452964b17845fb86590cfe204c87d81c5269606fc592938114252fde0e28b809763115c22f851509ea11241f683ef0bd2060ca138655013a0cb4a679497293a4eb25aec5e926f11b5e22b845f0a2a509c01383730bd2)) (q (ReplayFast.packedGroup 6 0x1ea482c507299523b6334891a918f04a49a5489d85764d6a435c50f08f5162e325864305fd02ce44e80b313720184259892e87ff45b433d40b391da26b432d94cf282a1fcc030892f11da533c4d680d9019201c40378017120a21ac15b88c708920aa44a780b32b16403c8228dcf0bce3c1c2fa858b0ffa0ffc4d8486b91da533c4d6865b0cf620643f6886b12da17d44d885570b2221149f4496d8bda23b4a6789ad0cb619e433d881d0f0a2414364806f0c460a9c4b68309297525b6a7493ae90d723b44d6865b299e01bc03689bf0cf62044846886b0a424d041978905250241c2435c8ed135a196c030892f0cf201bc25a886b061e52ea435c061125e129c4b6806d00e212d443592c908ca45bc4c548ed91da16f44e248ed80e201bc2d393d50bea26fc401832f2b1a23b41988904ab1b01c4037806d0cea558c3258302ab1701c40379049208a163480755898b3e53ea865c1a321953d8e0ae8f62a8e71b24a3954958bba52529f0c5dd27c13ece2878fb2a70717749c152cb8bde4b2a020c0eb008138be2898e2e88ef17c423b44d38d1a134a866c29121991c1604a8704a28301948a05275833a49d2ac3c58d2272072aac2c7370de201dc0028214a2530244894558388960fca41dc549107643c2309c66d0c261afaac0c5e92aff513c3ba557d80b60e829adc12326b54ace30792b28a6b14d4929557b80a20222abcc097013a107aabbc099013a13e2abac15505fd55cea829520aae3193495a556f8c8a191c08e556d8ab60e2c2bc556b8b0215ec2ad83a0aad32fc42fb8bf2aacf1674327556588b211e2926d24d0a0e143461f55638cea16a291ec0cd247955862ae926caabf0b04881532d8cee4cb2176c2ed0c9d4f962db8bf09c5f14b44234e1ba7ca38bc70d555d8b8245ea1ffc3ff0ba1556e25883109803179c2f08c00a89719cca2555598132026c194504ba096415c357905a90a321444428075117d54f604e953caaaf06dc19255558d3a188aaa9c0c701a60adaaa8c2fb229e0c42aa7c5c10b6a2c5aaa6d505271311949c4554ba3d613daaa4c54f07e5551e2f48b5d221241aa9b1c0cb26c55516a778622aa8753bca84554180ba15e2920d4ef24814d9e32581d926cd54fe0d6811302b13f460178fd0aa7b0d7c01a553b95da084465f4bdf80121f6a35ad0f10d6a2f7aa9cc2fb02e20c0aa9bc14f22064ad4a9ac2a1044554ce1528614aa6310f41df42dd8cc20b72a93d291234a0b72a84d5090c45549633b92a4a79319d4a82864e975b45a45d64c7798ee16dc56d4e7f9cfe39449e48fd6847f07b411f5523891e42eaa90c6772895547e3e99294aa0b0b0ca8251d780ae475a171c2e30c9d544e24b848b0c9d53be06680cf0c2939fea778e7eaa1310d422a5505858a00d2a7fc43308a953ee15182228d6719643594249851e09222a6c6590a9953de3148472a9eb16dc58d54f3993e0f8c67154f18bee340a950c5df254153be11b822b1cc153b674a94e3a07a08c480d54dd8cee11a4162864ea20719dc88154dba59a13325efc65f17bd39fe80593c91cfd1e460348790a9b3055c96454d1983614946124111821e04443275323a6461a1aa54d4a9201608d473f436f88ce0dbaa67c89d0b6e26b2a63c91b2987222c2db8910a1df43bca4254bb93722274476936d135952c610890dea9572c1c1088cfe8a6714cc0ab84a2a95308cc11e8e60a94b116428084daa94719cc2d2537b8aaa4dea22bc1f508ad5276537850314b13fde18882fe9fbb3f747fb85cd1fe5525e223845312a952562aa85d0a91f0a5c1a5548b86821dd2a40c341248d51ee33a85a4a8f31a243458cd6a8eb0df4a3a45318a6241a2a3bc3070d0d136e26d8822a8eb0dec62354738686184435f546f89920c1a67bc68b0a0633da06dc0db0ae151ae339864f1d1b157c7465469870e12129f6c5e528d120c632c8830a5d74fb4975546983ea1b749ffc7e121d60b44165811f0c6a4ffc242546382b60c3aa2fc34b054a0a842d3480185761984400545d88ca3ec25c6c5e50bba2e32441c50719361ff4441856b28d1516636486c0a8af07d464d544f8d92182483492350c45511636486bea8831b249d754398b7a2aaaa18c5af0b7a2c127a4c65d1e912dae2f285dd16d550be1be837b187d2ec61608bb120a550b618390e08b5707d42d546d783e21b5aa15c2c916f5480602c9200a84b1b343339417860a1a1aa00c12727b14ffe1b88574a1df43bc94853fd8bd6271a9f0c5550ba54c2e9858b7aa70b1a2c9c253dd86f646129a1d291269e4d0a9edc1f5275b4fb49a153a98d1a1a2c673532f8f5e155499753a7842216429cbc01d005e04d213ac07104e94e0623c9481270542fe94881ed161910161f184049edf07b4569497f92fe3dba42ac68b217e21529bac05302694dc615193aaa6d30aec96e53678af201740ff52b98d164ae2359c67f211e1aca9b1c0df08a94d4e2fa85210ba94cf621c83f4a65b119c32744db8f7a136a879c37721e64612648c68d0d163242991c4cb060d4b76093933d0fa94b6e9b98578a213017488483a0a5b33a0c1728322a54b0ca495283248d6320d435852c58d121a2c68b52ad8ab24aa2955c2a3044133e60eb8cf88afb15642be52a98772387a951c5e920d549b62f4857a9e8f3d1c93652a188b20f8c1bb8473080a) (q (ReplayFast.packedGroup 6 0x35406980d10042031c04e809923d657b435484e10ce61e5432595588f2b034c01585a92b62193a3c7c09d0132144c27c86450c9216a4723844f0da21a1c4e988b10b7e25021f5c5831c1e0fac24884bf2672133c04e8e3706b2108c04b8dff005a006404c8465076e3ec43c783a70f36472c71944bf9c9a035406891ba87d70284726809d013602641f58e3f1cf238b473d84d50f290fae1f58e4d0142034425f945f013a0b9c74844bf9c9a028470784bf0f2b0344a2f809d013219d417382f52ac6192427d8139134112fe1ac84230b06034c0688099076e1e5488e834b05a60bd47b98e3d09aa39aa1f5ce0f1c72027471b8359013238a421484d5012e37fc2c1879d07d60f9c1fd83fd097e5804719479d885246f43ce44bf813a38dc04b8dff005a00641fd83fd1c660e8c25f83a6814339347078069013a025c046802d0032026c04c8e8b23a2580c98b8e312c0e3e1440b8e291bfe38b471c8e3709aa10a41ac80a107ce0fec1fe8e3307b20e8a050c2890f421e7c3d187490e3e1c1c9c580a1001e4bca40bd1d12c064c5c71881a70b0601a404e8097011a026c40b8ea91c2639ec21182891c0239068aa80e922ad380604e8ea906b2108c1db48178b0602740168019013610a440b8e79051238041db83b506a60f0474f8e1189520e92700c099013a3924083809b1cf2025c708878f0f26454486192df1e4e395c8fa815b101d205e2c180970132205c3c7871b1d363904700810727153a6e04d80991c7e041c89a4e418b06205c8aa8429034e01a40468099051258148ab80eb1c824d84722c61d0b4d38c62c1809d01323a6c72296071c62581474e56078a96027406a80d1018e02648f585450a2e12cc22a5605820e39c2b01c66702713a2e74591d18132026c5754e8b861239344f5809b01322bac47b891f06623a2a726ce4d0ee93a5e04d8099065a0c9a726ce4d21c2279c04e809b1ce63a4430485cd1d2d44d604d80991c7e39ec738c81723a24e2a726c60901a600ac89a85a69c0f381c726825d1ce1391e06980d105ca0d2a707c0991c8e025c0c58e0eac0300b400c8963074e0f8caffd339134157f623284fa9d4f3a9c2c38e66a58317bc96054538b7a07c4a299178abf717bc2bc55f98bda271a3ebc51d072e1f5c96555f78d16177cafac5110ff957ce34995578b7a555a880c035030a44027b5c5f1073a3daa07ac27901ea02c215fc5392419048615f8121059957c628587fcabdf099c3705189a3122012af6c6a123d6026407155eb83aa5622af4c5e301b5579e8e185a4abcb0c246ed522d882a3e22689c05d245a0e9264ccc991a262de2af1c635059557860c78d50abbf063c6a655dd831e3512aedc653009e08140eb82010d461a7c15590b504ed57660c78d56abaf04a453355d5a3a6262aa0ac5e52829574e0e78281042957460948c4aab9f1bac03b55cd815609eaae5c415074d572620c8f88ab8f194432a812918a5571601384f2a70b17749c255c3a56646baae0c54124a556fe0948cc2ab7b194c32a91b8ab7719043519558ab7318342d255b787aa0aaaadac60d0c454e9e33193a6ab6717a436395a70c45407e206901f0c451cfe80d8fad05ae414211fc73f047d13ae28790bc86d70dac27583f883c7078c129541583ea036a468c8d1282956c61778220a7574eacad7c48d0b4d4eae15082e5275555ce1dc85a2aaaf07c406d50678be215ea807d5730069150e33785430d813f660d895569cb33f648338e589fb33f64118822d1fd13f667ec8237201d38d60318e348d0b1a141884e3580ca01a471a55ad847208ac73655ab89164eaa8cdd58b046e466a22bc6590bca115aad4c6550a2a1aaaad3c5d5246a1c52ad2c525280d1e2e35286a904ed0fa61aa83e90f160e02ad1c5ef0b0156862098053016d3b860c78ee09dbb063c0c48edca09b41342c49010a4c310ac93053f1807e0d541fe93f12b3f039c03d559dab363fd481e822b2035566eacd8239045e402aacdcfe304663f5aaccc50f0ff9351e0c4818f1a8d3b960c4818f1dc93cbe7978eb49e6f062c79b4f2f83163cba770c1891dc1565e0f881ed164d56560278bb4ab27274c0fa88daa6bf4d7c071558b807a562aac8c23d00fd563e01e8078ab0b08c4ac2558d844e088c1759104a337466c156558b846e01daaa3c35908460ec2a93c03900f132b62178caca9d3029450c525d81f64972a71c5f10af1533e0ee829b044152ee0268134a75f03f41ea80868b87161c9dc873b0fde170a9bbd287076229ee0068013041128ee53d8c27038228ea53dc1c5037e29ea913c585076e4ddc30042df80ca019c16f4b5985be4ebc0329226881b0a8c11340db881a189c06d440d881a19ea54bcb59152d2d6e02e820696b352ec5af85b70b7a17045ad8b59168245961dc86730ab22d748b292a2a9772a5c25484b3297545961ca91650b5152ee5a085b90b7e2d6caa38b58a34b469494853e98abe0eec2d453af85b60b7c0d3915ca63b4c74878535b80ba54f28b7c0732952538a8b6c06d2202044c01a50718cc2549a7d5c58d0b0e417a6e7c2811f5532ae68685e3195527161aa80490db526fe04d809704e222124dcc1a91ec126c607d806b036e1c324d6c09b0536038a4c5c42306b20eba4b6c1131099253e0d4814287e303dc21784130162007c1f8492f81de) (ReplayFast.packedGroup 6 0x264afe418d93ce26f44f5898901aa03444d085450a4a11640c690a312c506364c484590a4a17ac138818d0d12262404e80290032026c04c8d21064e0ca409b88f7065e0ae40948661263a173c7be418d812e00a400c809b01323f2c780818d026e3d7a138c4590a0e1aa485189632af20dc49e54131804200b40148019005604c425993b2826312dc25486670272031c069830713920c1c00c80290262218c76f8841018e0214010809d012e026c015809904e207fc102878b23d2122493582b905c2212c9fb8235047a3d3a138c019018e021404b809b04e2242442887230f29242604b809927ed212e425889925ba226a420c3b900411c8e12d82591e8512fe257844b12c612fc28685030e4512fe25f88db0896258c4f380991c5e26841f185df014a210495c44bf897e02642988e2f01a60344014809b09cd22261dc89408deb08842d244bf804200b400c802b0052113c9d940a180721714acf87ef0de9008605084bf0042348444480210cd61a74484868693a74d1c79649099272026c04c89d305ca2baa444c0210cd604e4182884b037e223a010c0d301a24d94010888f11122424694834b116e0cc47714d29a6ca0084484809701321994363932311260f1c471490982ea0c1a010c23526ca008406880d5018e034c9af809701320c1c0ba890893a7034c063801900560adc0ff8817846a08f411d8fd48f97025c00c809b005609c445f8204897f0284458823b047a08d406980c70032026c0158099097e2bac49c82b703fe3f541728fe2897f028445882350476035406980d10042031c00c802b26be0c248b78fd71cee0adc10288170f963a5a1f3d1551315028605083e7097e274c2f489e09a430b04aac49e181aa026c04c8aeb0582040ca999555065124e604d80991271274e1f380d3018e272604d8099056e24e616090c89257187480e4909a666062479744bf81420f9c25f861d1e1912fe95188bf266d0f9e05083e7097e035406980d10042031caa98e9726be1f2a25fc3e72aa602842f883e71212205c36684bf012e0264343830702ea4fe2484d5530be2031c00c8087225a132c40bc097013623dc4f088b10cc6084415d8e97065a0cbc13c82db03ce46923d1d0fb25210f9e05088170f460f9a47ad40b1e11238e7738f388f4722fc069802b0452031c00c8087225a07fc26588b1061256721f3c0a1102e22fc3d183e6917f025c04d85f10f3d1e8e00c802b03fe1e8c46d88d3110a1b1c33293230b7222fa1f3c3e701a6232e068834a902f0f9c05080d3005608843e5c0d301a24f0c336834a8f47025c04d85ad9c0e16b470182571c1116b612c825b1c9d0f9e1f380a113ce1a2c47b809b01320cac1938e970c9a192c35386a911b655dc2bd85e11342079c282899687cf02842d687cb0f4624541f3949f0e2a152c48485e9012e02647aa857b0af2142c9fa81e706e2501425489008f9702842d680d300561f2c33288170ab24c6a40bd49f21c24c5c069802b0452238c2a5881711ea17840e28e97119523d60e289b491c71a2c6908d291a660b5c47a4817812e02649fa81c50136026419583270c9a0ae435490bd2aee14144c747cb8142035406987a30c2a1b343e4c5e90c450f9e06980d50c2a00ac11483e71d4d1e8e06985e90f450f9e2c483e68f47156433385a9213e41aa2d6c5ad1162194c01080d101aa031c069935f013602641958e970612193432395952b391e862f6879f865a09da3cec6471f5d1e5604b809b1d6e3acc12b8eb88f1f3acc2b58ebe8b5b031c00c8087099644b2050c5ad01411c8eaff89888b5b031c00c84e187be021a081c09b01320d0457540a18206028470780d30032026c01580990582432410384e10b1216b446793450446392a2d6ce0f0b1200640158207014216cc069802b044622140fa8e4a89c30064015809b01320b04864820701a6031c4e488d303ea088c45482b702d34f4c72541038142383c08183e70b1227840b483eb81a6035430a43e781a6035430a80d3005608a404e8e6901360faa081c0d3005608a404e809b02060f9c73483eb87d639bc2c289da87cf16244f081698b1202740168019013612cc2548939074a0f0c73a8e9f1d460a1c21183590b9a489a081c1030b1227244f084b307cd040e069802b0452040c0b489e087cf24e42df88a882d300b400c84b3095224e41d283c31cc9040e069802b0452026471e80d100521384715815907ce040c70c81691cc10f9e069802b0452026471e809d1cd216b435d8e6b09aa06941f345ad80520344069802b045213847158159013238f400c8e631d2e068c10383e71c9616b4265959289c3034c01582290d5a138473586bb0136397404c8e3d1cc60a240d08107013a39a421180971c0a01a404683e70b5a0f04720898a8b5b00b400c85ad0b620f0c4e98e111cc916b64a088e3096e12a442d936912550f9e04e8e6906b2108c04c8e3d005a00640be871d0e4645543d183e689c3026471e81a1013a39a41ac8423005a006426a852b0f961f248aa879b07cf0ebc1f383c107860fec1d18e64897f19bc32380d301a2026c04c834b06550fae72e85cd1cdd028606980d11c9a02842d684e1097e0fac09d94470b5202847268e470272393427084bf13a627ac4d088b10b7e250422789bd0a4a3a4a270c09d013257f472680a10f1e)))) (q (q (ReplayFast.packedGroup 6 0x53402183c10566055c4a0892d0dee05024c1c311256910060a680430782194c32a82b304aa37ac69e8967073e56f4487861d00c60fec2078019006e355c6fd8df71012039c213819702ce0cfc1488de480871944021807300c60f141e48df312ce0b4c4c1831102e205d42008d73020220340c790c31aae099c1368dbf1b4225a404981d1138a37da4c1c04312ef0f246ed4043878218f431d86410d460ad42f680431a7a259c30e95db0556022c0a685a304f24c54447816f05fd010e32883c300860c246ea814d1a5d010e1e183c10c7a18ec32086a30bda010c69b925d0c3a2284aed82ab02de168c17f931504f1010e16980210566053430e880912ee25f40a5804292fb19441888d2e92ef34fc329865104ce09b46958d250ad625a469c85cd161a17046864969882653124b3c6512bc9254e48782ab04da099c1598dbb1b3234d46f58093047618746f6828b092a12344968de9085a20b24a6c033003e4cc2496c6530c7a18ec34b86510caa3604246861d21620e7cade890f0d7a1694225801d00ba016c2668221125a356a4a0c65102b605841888d7c8def430c378814d078209544a086f704da243c6cc803d047603b403b4941a1861bc438586f90ca6194432a80e70072201403b85110b7e170411d940d19951bde06880710ca618f431d86a30ca2195415a85ed04aa3544858839f2b7a1874abf85a50896017426684038dee09e2021c15b032e053420081410086355c1e48d1a8803347c1e48d848087010c1e086530ca2195412a870b0df225244a0840308020ddc1bc8ccb261a170468c917a92931c2c37c825507f6250607480a68def533c169819702b624b4258922507f62504ade805b1a3a350437b8d5a9283354469a8d810def201437b8140925b123408f817905ca063c6a48d1b1ab235146aa8d4f047610b414886af116a20b20a6c2b307820ad42f686a30556576c13c8087003e0064045863d0c7618744049255029a1694a678915810e0134155863b0c82223c17e831f1a8e359a487c0572b79180e1458602921324247fa901b045a3a52484c909046a08bc72849099fae08ec73048f3a8de1a1a474c129189d235e86481af0645234ea5494ec919f4d9c10048bf914205a245bc22f046a396a455c8ab038206fc55f48ab93f607144f848a58a8a173c07148a182ee497244cc4b7060d205e36686690d0e12a40ba813282d3396444c881702d1226e5498ac09133396411c823b045e397a44ac5e31681224e3359416911f03e40bb808a90a3063c7bc484b81f21726028808689cf0e940198b5a856f04a4a8690bc84e3143c2888c84804300ac00c80c701a6008433c884b0bd221441388255056e139c454822313c207fc184959a89cf09c44258255031b0064015818c84e3212c42885c9099e09c444780d301a200a404d8915110a139a447c5e9012e026c196950101a6034449c8e97117e0cbc1a582a7110a48ac4794271803200ac0ff82709113177c67b4851804216dc44788ab0b9216d44498449112a0f8c2ef855710a21a3441187f10ba226a42fa88b7235e071445048858ab21824834866d21c921e622e94b49097008442585bd10c622142e4885110f2515a428c4cf10a121e62ee85e511ad218e2f680970032026c01582051081212e04d89cf114a172434684cf0132243c425893915d6233c428832f220d212e01088a5003200ac102867901a6031c04b809b04420c24ace82b71cee210619682788b9300a400c85c9026e008499c88632672172408f884b129a21444ce868b0bbe21040f389dc908317a499c8021254616044cc83931081212e010878b0892264c2dd892c8b931724010884b10c7264c2de889a9097172442584ab133a21444318968908316d449645c990821722431c12910c521064208021267221a4a668021113216dc4be484180424ce433c801900564a8c0f3884103fe025c04c886910c63b8449c83089083008499c886929ce260a2e4d3390042172409488d28b9321e44208edf267221a401085c90b9a2224469c9770b7a2262444c68b013a0264acc8825106a1ee4990932708ca38bc28b84fb0a42501c4b389d713860df48b5487f813a026c04c832706561aa432684f889d704a4275478b8bde1e2a43cc021139e16f4455487387c64f42434c50f0a22142c4a4844b12e1212e425809909fa02748f488518a1614149ab844b131d212e01080290032214499c812f1082212c43485eb0f16112443985bb10b5212e42884a5003200a4097884b038226d2425c12310960082434c86910be0f8c43c4841813a025c04c91ef1dd22102431c8411dbe17a406a80d3012e026434585cd0b92209479e90bd0dba1ee431b82bb21d60b440f392a30b0218541b88479020623a2428c02110c62144a65898290a30064014813510c6212e4208edf0b921eb2420c09d012e02648f78f3a8f2b048c3d6478b8a3a0e5cabc44bf897e254c27f894c897f140c284898e84e3008444285bd0b6e233c95188d2831b07fc951413186220bf2010c131004221fc25f81c1137900862558131097e00844c4818d0f1609c4010844901aa00b483483be84e3279c0168029003200ac1388963137a1e5499389a08f2b141c95088888f1712340104271896a4eca0c6c131004212fc138818c8b9f0354068809d0132552a138c48d013a) (q (ReplayFast.packedGroup 6 0x52ea09bc0bf0c76190409b814705fe56dc4a941478c8209b41338097017e18ec32882b306220c240ad8303028e20240d795b71a3e34ac69e8d23045e44ca0a3d5b71a4904de30e804304da099c05f813707be0aaa09bc1370c7618f42d486511a4a347c6958d3f1a6e34f40e7822f0336024c215858d06ea170c5618b150412113c0e49430826f0a1c1478dc0817f03b40fc86510612100417382e505a60c440ad813704ce051c0a280432b1e1bac384912f06aa493c05f822d223205046bd43558caa35e440683551ac5100620081f90ca20c440b8856b1afe03b40a381d102b60954021958f0dd61d0c979456b81da051c32881f906120c44169815b0336010c9e0958e880319440fc8309062205c40ba82d302b604dc1338147007a35ec6b2880d01da430c378804300f107e609b8147028a19540fc9375080107e60a381f90476376a0fcc15b01da051c09b82671b72074401e82b504aa01dc376872f03f2225c2b584191ba5225e7c48dd30ad715ac6ed4137828e195409b815b026610064968992826f010c2f686a3028e079c13c81450caa0ad415982550802047c09b801700b6225c073931f2a4e144437588e9063e062c6c589171b1d23a628880e7011e018c30e88e907fa245c6fb8dfb1bca10bc0c58291033a47246c787db036210b46fc49178ca6194432a823b0ad62c3ca658aee91d3023c6ef8ded033a0a440c587db1b1610b48f08de8912f194c32886551aa2355c11d856b15de54745874401808617b4351814703ce09e403181450802350430e80e72a4e35d4375808f0316357418f8d69033a0a443ed9285085a35bc4268d708803010c32895df061210040a695d888031a8c44b861d0c7a18ec2f683d30b461bd420081af1a8d225e30e80430bda1a8c0a381e704f2026c31e863b0caa0ad415988090b461bd447484452392225c11d822d1b6523a631e863b0b4619541ba88e91bf637cc2c68db2915b10ec1f9481f8ca20c446e9414d8ca61954ae38ed90b7a053237dc0570ca6195437d414781da051a402c05b026d1bee1af95ca86ab014c09b4147828e010c30e863d0c760acc2f686fb0b0616942d1806f0862100c1e983548dfb577c4c94355832e0d548c081d5222249e41698157006e01644a080790dd61c243a281410dfa36023a2cd57031e35ca37ed1970dd61c240a095dd1ab50d560cb8da11b320d54a6782d302ae35dc0b081412242465a1aacda30ca61a8c32a82791b260a2c4b48d9d06aa17346368c5106fa4e8a37dc0430c3a018c329865105661bec037930f04464c546d08da3006607346c986fd24aa366c2c288048dfb18746d1828b0126095422484452836100c6ce81970b9a109c3a246fb828e010c30e82b30df64604132894d103e1bf4012801724f1207e92a83751bd6259c6fd8db31b7e37cc16983530856207c2c6913886eb194c3288375100b31d456a85bd18d51bf630e8043028e1bec13286410d46111446b84028df7194c32a8da11b4636446cc8587046a2c2c56a8af108920df4571414780861874329863d0c7619541598147073e0f342d186fb0446245c6d08da31b363644147823524c11bee3298655003a477237bc28f046a1bf2201c6530d460ad42f6909d2392025c9954147808617b412a83fb0892106437b82651b42352401c88050df61bbc20141458ca2051445681450caa051c0ad8132828f051c0a2810b0ca63f946ca810d1b1203b46be80ff235226a20a2c1470ca2051418889930ca63f946ca892d8ca20c440218ddb0476058c32989fd13e615ac1ec8dd2828b051c03986531fca03fc328815b133a065c0a2817906120b4c4da8d5f1aee00ec09e80ed21861bc4021892c936b0acc017899d0c8218fc0a2811d035e18ec328814700e605e418483030446160c16981b102b603fc30e8043136a1bac076958e936b065c3848787027a361c6bf90cd1b052676159899c9353010cac7499d804600a431d863f101244ec0a484a2932719441888d66931304a44fb4147856a006c4a28147003624d625a808686eb0dd42c385891be90dd66da85851b5d051e15a801b128a056c3298fe501fe00bc1598d2512a60b4c0a38d1f0c3a34f469f819b027a1c4488e8375126a088c6938587045e4ee249ac63d0c7655ca1bac0ff056a006c4a28953028e347c0ad82d30086066c09e90c31a7a01943298fe51a4a00c432a83a51a6a01242b58c4d15a624d40f486db138a0dd469c8c41082625264a48d1a92a719441848d2e928b44b44be492d82c601e2201c65100f201ec0ad823b290d100631d86410ca20bec188814b060505360948acc8087010c0a68401078218f431d86410d4617b430e85a3080637ac6f383c71a6a223c92e82ab02de1bd417f44038c7a053431d861d0b46010c20083c10ca61a8c3288655056a17b44a2839f215a110c20c844b08060c4437a86f7013647240a583c10c76190432886550c7e0c0c91a94da8def194c351865504f2253495e46f5a62a4c3c13c44039baa376c1e38d2e8803194418489671baa374c1e390ad1a5d053602183c10c7a18ec32882b30c3a05341848dd32b7a42c400e86f4829b010c1e089530566100401088090c3a05340388043078218f431d86a3056a17b412a86f71a6a25f4ade90b1029e0174abf84030b491bde159840100422024200819705a6) (ReplayFast.packedGroup 6 0x160c2cb8ec10c9e0f1c6a78ec503623ac4971915f26261c4c8618ebf0f2e1bc44e4807908da001c1d8842325cd0dae41681b91d9237f40768ebd032e037c06e80631a822afc16991111d6600f42068221299e01dc2c1859d0b3e3adc37791051d820a2494184291d860dac7624abf9bfa03b40cb8bdf1d6600f455f807697bf06e47648dfd01da3af46ad8ec1078e353c03f8ec50dd606c4384915f1d6120b66fe80ed1d7a065c06e8eb905060d3411e86c505a6485c8a646c59bfa3af41a6828301da427c759919b04aa095c9d08eb6837337f40768ebd032e03746ac81b91d6206c476286af0d8a3ae411e833910560b4c3ae909f0dde562c75946c59bfa03b40dc8eb103623b142168d591d7a065c06e80d701a2018c6a086c504763acc75d81d5213e353c98782d305d60b8476085990c9e046c4e48ebf232e4c4c5ef86ea8d8b3b1421686c505a64444759882d116b533c0498eb68d8b3af476286af085a17d40768197229a1f3c86685830d8a4c3c45a882d1d650ce6076834d047a479c19c4d5b81ba167c9834d4f81da065c1e384290f220a441418ec90e03187475c41b99ab2065c6fe809103723b042c2842b078e1b64380823b03aa3aca0dcc13b02f606e46a08403020e356406e8dfd0e02109c7618d4f06ca065c06e80d7004237f46a0909f05a64c4c75f805d216254f4a8285992a411c060838091032e03743804d5981ba37f405d828b05220a1475b8ebd1d7207740d981af1d5e3ac40b082091a9f3acc01e823b23663466169822084130cfc888400580c60a3c2c382090fb60014ae7491780e2008407192e905420a5c75b8eb51d72024c0e98d1901de245c9df4d4984fe351e07e8eb891af008469f8ebd1a8e235c75b4d3f85060a4469f4d4784fe0a2c69fceb91d9203f421a91c29a73533c75b4d338f26430c0a048a191423aea694c367077d348e1e083c9077e0d7475f4d19804216242c38ec1240e3b2210cc1a700ca0b5c6569157227e1cd40078218995b002400591948dbf160c1e083b91d8201a436f4ca184fa0a5414b8eb51d7a074c16b82190e1e448a5b9c9491d910926213824896b73abc17a8ebc961709fc12b82ae957f44848c94a6982b605840ac8eae8deb09fc37a49eb878e3b1a37dc06b0e661cdc8a890c30282457416b92e31d7a026426b81af25d23acc0718eb7052e1bec75c49e1801e08524ebc06b01f2038a0cec19d05061f6a144c0930512455a4e7c281050e3ae48e68eb6939346d497049c59d760ba4757488f911e3aea4e1c969011126d62c48ec683bf35040f081df080125f6214897d1d8926c61748eba89d313a4043499da13e3aca4a9c43906d5235ea6787ff85ca3aea1acc0932805073607d81cd0782135a0e6c0f11d8e0a3c215858d135226743ff86050eba03ec03582a726ee0ac40cb83351d7a254c0e68ec52b0e10cc1ac92e911ae3b0a4d4c2331d8d26762c6842b22aa1cd41d88013039525a60bb8eba9283103c65648d79d723adc14381d30b1a085439a875d1d8e235c4158ebc91af10ac46b8ec501e2250246bc8d712d1264e0108ec692fb108c761809d136125a62c48233012610ac07888e892cf103c75f494d89de434248bc587046644f439d877d129a1734761891721a1254e2168941833e25020e6c5870466008414081cd001600140e98eb7053a094c12a831f055e3ac43ae86ef00f637f44a98ec5085a06944744953853a26c24a6d22f129310ac2168ec1128b123476249418b0e08cc47489358126024475b892d863e3ac2474c28100ce082488b81cd03a609545b98eb68def161c47486f6922f06640cf8ec509de3ac248aceaf093e3b12474c0010016447a46bc19b03323ac44b68eae912f1cbc75d480d82e23aea397c1991d621c0e0b8953e82db05b475d46fd8b1a0d4c21583b68df7074437ac257048d1b568ce92d31941170eae080e28ad73b84799440189261002201c499093a4412200c4890c9d0dd62598355896a0c42136c32d11ad05360a6825b04ae3b420a6cecb04b23e320a3c043235505160948c10826f04a453440bfaa0a4ad2041c1230252283a025c6c90a85010e05f81450caa010c1698953028e194402182d30612359caef804305a602fc4a982b5009624d44a24043810602fc31e863b0d460acc2f6861d008612542d186f5044e3a841748d2e8087010c04180bf0c76190415a82b304da0f4c09b8355128a4ebc4a98d3d05fa05d40a643558c760f4c3208651003a088417e831102ee05d469e814d829a347209bc06f0862100c1e982b506aa135c89b8375026d0d56037843108060f4c05f86a3056a0acc2f68355003a088417283750096245413c437587a600dc0cb80bf056a25f468f817902b612c40a08053129248921aad3af12a60b94697426d8c3a020c03780bf0c7a18ec32086a30c7e0ad415985ed0b464c3c37a93150446089c04b801d039a251413682fd246a128a136c17702ea347c69b8e351a4a34ac68e804501260404406870b0daa0d4c1ac8d350df634e209bc6530e05020e05f80831a4e07246d44083826e020c05f897d03f3053c4a94083826e0ad4041816f039247ec37e41c98ca207e209bc137017e19440e4831104da346c0c781751a3909b63288137039207e60bb8310839302fc0a2863b0c82195417f89531a9a063c6b3814782e6))) (q (ReplayFast.packedGroup 6 0x3aec173872e88731bfc21c80268dff044c758809103be10841488eb500ce476438f80ff1d864e2c35bc4911d890b560898eb101fe209c3af871f05aa110421d89691d890b563af871f104e225c0898eb1065e0a4475a8117022a00a40178d4105aa160c92d8ec11d8e0b6441681a303be03fc018835909a705f421184cf09430fe476142d9800a08cc11a8eb913ae37f216ac75f0e3e044c75881a301fe00c44e782d51d8648ec85c42d58062209c4e7889702263ac404881df03460a4475a8067022a045c0148023000a038c25091710e921d7c3bc871f065e03fc0178d410f1e185475b86ad0d6e074c86592f30c9e1bfc0be82d905aa15442f084d2939f044c7588031022e1d7c38f80ff1d8a24bc4b4d38b1d8524be1fc83f30a2e13d2250c4a11d8a10941b58ec28943350424f8ec10942108c76144a1889a4e6c250864e8ebf00c408a8117104e044c75881a30122077c1488eb500ce225c8ec80290046001421080e3125e3b143af913b01f63ae48df8dfc925f35042148ec124b60f4c9d84897804600a400280e522cd209e0898eb105223ad40118029000a3b2444b80e501c610c4219842f1d823b1476184d5104d20b63c78eb6904f4c0c4168826912f3b240898eb103460a4475a80670122077c447915722aa052424a8ec10dfa4c0475f83c12af627ac6fe488f822a044c216842b1d8a4354760478fa776094a148c9b105211c662cc85a10c9d1bee6a0860f1d9210ac2c180911d8e0f1c44b86d88def03f407d8eb91bfa05841e395908afb008c01480fb234d0a46017822083bf15f413e802f044215f437b8ec90522077a37bc02904fa008c2be8031003600bc6a090c108d2088c307c5972acd16769dd8e83065515f675a802307b70a3c7648005086a273a1b5c43b25fd0ce60d5872f05ce3af2176c42b084e3b04761809d10110a36356819b05a6031c75c800502c23aec1728ebd1a7e0ce47634217846224ba104c2c5022e0bb20e7c43f000a0a644c989d6832f0a94035800501f2264c1a5860f01c505be14c9166828344747b940d1891a3b02061c2351d8d022e1e083dd1d8e483c75f400581163ae40028dfd07be223a045cec7000a37f40a08eb5032e08cc14080f101160f041ea83db1d823afc2c4835326ee4874061408b82823ad41408ec7046600146fe819701be032c856808b010e135c75f878f02b6007c75981cf186a2b4c1e18ec102de42ac75785830df6085203fd0c3027d001676380ed06d6050475a8235032e00147608589078e4ddc1468ebd01a20824890807e800b050475a8235042e3b141b581970afa3b0c04a800501a23af497c87350b3a172e24a8eae8b3b0a3416b8213001e44fa068c1b302c23aba002c57d1d8602540a08eb5046a085c762836b032e035c0688d41000a3b242ce919700ee3afc01b835d216219cc24485952182193a2cec1411d6a019c0cb86eb25fa0a04380457d86ca050475a8235042e037c868818325fd0dae0a08eb5046a037c05e82171d8a10a42128ec11d860d941b583c107923afc207958326c50dae05e82171d8a10a4760836b0dd61094761836500f600dc01f83d31d7e103c96b9362842f050475a8197036a06dc75785cb1d79030e06181411d6a162421482171d8a06d40db8eaf05ae3af21b5d12f0e321c2406181411d6a0dac2c18215001e15f409f8eae8afb065c06f81ad036a3ac476284251d860d94270d23b07f10dae38480bd02823ad40cb84e11d7a0dac76281b50b963aba270c1b3035e3abc971813e86d7109476182b187a64512104c197036606bc1048eae83730a14158415181de562a0a0c14102a237f44d884e082a3050406e8d4102a21bdc7648ebb05d2089c2ce95aa82a305440a080ed00c606d476281b31d7a06e40cb80dd00ee1bcc377876106d60884a6781d51d6e3acc7bf82891d7210b430e8ec886d726c40a041518282037406b80d11a8200f401f8eb31d7e075411182210cea0bcc0a889c8828322840a041df8ffe3af20a0ceaf1bfa06e4076816103be3b240a081d51d6600f403b86eb0e120dac0cb857c84134b8c8ae41df9bfa058407681971292077c4b48001000600f48a08eb3050a0dac1048eb892d305840dc81df01da065c4b4807700124c424b4c6f700c606e40cb80ed03be46cc88a8eb1052206bc75e44e181ba0884065801d09c106e606580dd12d23abc5ef81b91a66088400e816d82da44b2699c96913892f7e4b48eaf019603740ad8bdf1bfa44b400e89b104412f7e4b48eaf01ba3aec55f82e9213d25a64508dfd02c206e22bed15d035e4b8a0dccec71bfa037411d8eb31d76427c17482e50371050606e82231d8e5624760822105a6160c0cb80cb028215f46fe83c712d23b1421489b11d5e34cc1da4969836a06dc0dcc1b91d5d15f6763912d2152013c2be878f13f9050606e822102963abc76382d30446160c0cb81410e26430c3cb86f112d237f41e3807d000e0eca55fceb304763b1a416c7cd0f251bde7638ebb129217d406e86f71d6a058475782e90442089c0f084951c3d1bde11a828f032e058475780ed0dee0f1c206c4951d81077e16980dd0442078411385f503be387a1d8c00d1d6e0edc2c1931486d73b1c0dccdfd01da3af40cb80dd01ae03446a081b91d9220b41b5823b1d663aec0ea909f261e356c17582e105a6) (q (ReplayFast.packedGroup 6 0x3ae40b681cd1d9205f476080050852486c76241d39d7205b40d28eb502fa3b040618eaf04963af40e9897d100e37f20e9ceb901e2074a125c16d01e2069475a80c31d5e20840618eaf004600a4002842101c603ec4328dfc82db03c40e68ec9034a3ad40618eaf034205f476081df01fe00c407082a5053e3af475b82d702da134c0e941cd834a3ad40618eaf034202440be8ec103be1634215833706763ae407881cd049637f416b83cf1d790cee19b817d1d82069475a858d01863abc1498ca11d6d0cde0be8ec1034a3ad42c680ff004600a4002833701ca038c219842f1d8a39c4761433781863abc0d28eb504960b5c75e817d1d8210ac0d081df012201948b887cf066e16340028874849705f41258ec0866f05f4760842b034a3ad42c680c31d5e068404881df01fe0b4c89f82ed82fa3b040618eaf01fe008c014800501ca038c219842f1d8a49f476141a5805e069417680f11c1a3ae2176c17b034a0bb401786ff03a50bb60be8ec1018600bc2158ec905461bec11441a5805e069415087ff044106960d28ec6849710ac0e9c0c31d5e02440d080ff03be44fa0d2c17b02fa3b040618eaf004600a400281a50546225c0e9842101c61bdc07e80fb0dd63ae46fe870922be058416986c483a7030c0be817b034a0a8c44b8eaf0342024403281df23b2430c0e99122834b55bc5ea85a30c9204720bec0c31d5e092c0be8eb50052030c75781a505ae3af40ef82ed0b060cdc19d8dfd079e00141eb88091d710f5e0ef80f1066e0bb42c1833b1bfa08c41ac8eb701863abc0d282d71d7a23a4048892c879f0a5c14e8eb91d6e03c4118835882fb0694169802f22fa533c1108eb91d6e0a84078817d1d790cee17683b90036270a19bc2ed0062006c0118029005e35044a48ec90b361654a2643018b3e2dca10ac0c31d5e008c014800504290bb601882d988620f4c1df4215a46a03f475e91c305ae3ad20d2c431003608540d294931bf906960d28eb90062085423483bf01863abc07f848d1d8a06a40a190c302c203c42c180c31d5e077c6a095851d6a1c642cf81191d923ac42169128842b085486186f107ae37f40d28eb9079e138475f421581863abc10a824b8352251210ac0c31d5e03fc0a141a581863abc07f8031034a0a5414b82931d6a3af475b83d3077e160c9a481cf8e1e3dca0d2c029000a20220bec09301863abc0ef80ff005200bc00281a702fa3ae40d28eb5052a073c4eb8dfd02c208548a082ed1d92167c1114215852a074e0178d18839f05f475c81a51d6a0a540618eaf034e024c03281df005e108421e8437087e47648b88ec51d863b243bc87cf0b9a46b435782d30c0e160c11441a581863abc0d3809300ca077c16b81a5084210f421f91d91d8a3b243bc91ac834b030c75782d703a605f475c81a7012601940ef80ff00520c043a3877722ae092c19d85f91d920a640e78dfd1d8e058416c873882fb05f4758811b023200bc6a081a51d6a1c6437f80c31d5e03fc9a481cb8e221dec93d41a581863abc0d381df01fe074c16b83010e8e1ddc12383370552446439b90c3269105f60618eaf034e03fc0e5817d099e085407f80c31d5e069c0e5817d03be024c26781a51d6a0b5c0e9913f22460f948ba41a58126077c0618eaf034e01940bd857d23b2430c98487cf005e0694764871d0b06434476185cd0c011c760618eaf034e1c6e0ef80ff005e44fc37fc2d304490696151859f034915f6061802f0afa4a6437dc2c5286915f67648427042b434476141cb81863abc0d3809300ca077c38e871f228e47640b68eb5042a072a270d2771d8d08561518b728397030c75780ff000a15f409f8dfc834b08a4169912282db1c843bd87490e3a1cd40e982d725e6084c15491fc8187077c07f803102263ac404880c3034a072c764829905463ae475a80f100ce05b4760849f1d8a0dac761938b084a44aa0b6c0c303963b241518eb509c20a7c75b81d303be006c06682991d7205b44da821482db08c40b68dfc89c3030c0e58ec905463ad403381131d620a6475c80f1034a038404881df01fe00c439987350e36134c8ab429181da37f20e5c0c303963ae408982970526045419541cb822e04540178d4103963ad41488ec10e320554112429183963ad407882911bfa0b5475d81131d62045408b81df005e0ba437d822485ab08f476342918186033400d816c839726a407884911d8a10b40e541cd81e2163413781cd1d65072e0d2806702263ac404881df22ae45548b8911d092a3b042c693c7039506960898eb1034a1ada061c2d51d92223c0898eb103321bfc76180290046001406180e301ca0a4475a80670122077c07f803123b21c7c27046ff85aa3b2421380290046001406180e301ca0a4475a806702263ac4048811503be03fc3af8ec121aa1cbc76242d5800a0b5475e86ff02aa0d2a3afc0290046001406180e301ca0a4475a81131d62077c07f84230d6e019c048872f834a476438f938a8dff00a401180050186038c07282d51d7a0a4475a806702263ac4048811703be00c435686bb1d8a06944978ec3084a13548ec87cd0a5510e616c8ec6818710e406782d51d7a0a4475a8113022e225c219842f09f6030c758842f1d8610cc76284d508623b242d38eb508623b042c68afc8187030c6fe92431d7510e616a8ebd0872) (ReplayFast.packedGroup 6 0x34c037800d1d86173406192771d7e017401a835d1d820f1c56b411b80de00148a48ec30282046c760414180de00142188140823701bc002811b1d8a10cc0a0c99301c5046e0378ec7017222846fe80050042038c21a8ec90b0a0a14419811b1d7502e675c80b91d8d046e19c81a91d5d02e64508dfd004202e42c181a502823ad40b7930f039a3acc01e816d1d8216141e38ec900f610ec375811b1d8505b614a817c828302e401080050b0e16247648ec1053209d205cc8a11bfa02e40378eb5046a229c05c807100de391205cc021114237f400680051a8202e411a823b1d6a3acc75d91c322220754175842105c205044e48ebf08623b040b69270817302e476480211142001410a81971d6a169c0ef91c901c63adc1488297012644f475e8735091a252497c8ec4832f085401088a11bfa00148e18421077a3b04217843311ae3b0c762819722223acc0a08228832f22846fe8095078e065c07686d8842b008410a8eb502de0a549878eb3039a08a40be8ec0849744141114229914237f41e3803d084249fa10ac0b91d9222846fe8005051e077c8e48eb7052244f489786eb042a3b0421581ce842b22846fe8d23114237f403d803f215e3afa0efc28f004222846fe800501c210840e681cf10123b020e7c3c70da5073645082908173008400280b8834b22846fe823504763ad49878eb2832f06a40d58b5a82fb3504244958d1d7505be00291c482db05844e2414382e20564245849705c50506039829082371e344c540c3800a01bc4d68eb70de61d84375878700c6008407191c305460a8475c8ec91d7a03c411e8427250a06e419a8602817303f40b7408b9bfa022c05c87008117264c002808b053244ea05cc06f01863ad2045cdfd1d72022c210800501c6030c75a80b902820a3494982d31bfa022c0608421000a151408d84cf25c63ac46c69192828337f404581610d89046e6a08140817337f40618eb50116350435d811b017205067408ec308463b042cf8403044502e697180b91d61046e00292928187201c43282d324ca3af205cc0c11ef6133c6c6813e81170a8c1528eb510ca3af2006c03102fa3b040b68eb1001a108421484231d8a3b0c27783f8801b05b475880c31d5e077c07f8023005200140068ec50172022c76481cd0882038c8f080fb1d7237f40b0847c8117003476280b902da3ac4011808b23c23ae2045c17d1d82046c75a858d001a3b1405c808b01863abc0ef89a90336069205cc11b1d6a05f476080c31d5e077c0cb80b9039e3b242c682191d7a0a5c14e8eb91d6e26a489e873b0f2e4c0c37e8ec3214e3afa05cc0e102363ad40068ec502fa3b040618eaf01fe02e40788eb9042a0a6414981431d923adc388858d0281073e08d8eb501863abc0ef80ff054a0a7c75e8eb7034e0b5c8ea419782363ad40068ec502da3ac40618eaf03be03fc2778ec3012a065c0e78ec9054a3af40d391b6839f065c0b68eb1001a3b142778ec3099e046c75a817d1d82030c75781df0b1a08649828ebd0b9a0a7475b419781c2003476280c31d5e03fc05c80f11d72085414c829302863b2475b870b0f36073a08dc11b032e0a6c75b809303be0a5475c80f101863abc03282a11d7a069c8ab914701fe006c893813f02b637f436f8088839f05b4758817d1d82133c27788291d85065e08d82951d7203c40618eaf05423af40d3829b1d6e024c38d411b801a3b1404580c31d5e008c01480050866038c0cd80fb1bfa05840068ec502da3ac40be8ec101863abc0ef80ff224e1e4404a83c51d863afc27790a68117008c014800501ca1c32006c02f01163ad400682a11a32022c75a800d0542030c75781a902da3ac40ef80ff023644fc049831f1d6d046e017811a801b022c75a802f032e00340788eb9052a046e17685830445003675e811b02fa3b0407f80c31d5e065c4a787130f2e451c0458eb5035205b4758811900ca077c017913f0512003475b83b70536160c95a8228823705f476080ff01863abc0cb894f0e261e5c8a3808b1d6a06a403281df023644fc14483b0823705b4758811b1a8203c475c82952b1a160c176419781163ad416980c302fa14840b68eb1023600bc42e82248117030c757808b05ae092c75e408b81163ae40be8ec1032e3b242c681cf01863abc0d481df01fe0bb4656913e8497022c75c817d1d82065c764858d039e14840b68eb101863abc0ef80ff0036008c014800505a63aec18f834b1d6e1754049824b01ca03b40718dfd088a021a125c1a928c6449a0e7c0c31d5e03fc14982971d6e3af416b81cf129d065e0cb81cd82da3ac40188095039a3b0a0cbc08b1d720a6444b80c31d5e06a40ef80ff224e44fc0b082d305ae37f40cb8ebc8117030c75781a902fa3b0403281df01fe006c078824b1bfa0cdc893870702b61e5c0458088866f024c19b8eb6867716344d481a4866f05b475880c31d5e03fc18f8ebd05ae072c4a7424b81e2030c75781a902fa3b040ef823103a726d40d241cd887606141fc41a5a50e29ec1db416d82da073476480230052001414c91cf039a10d4764416d839a3b2421a8eb901e2030c75781a103be0244032824b0e0e1f440d28eb503a60b5c75e82d302da07347648005240a3b141a580c31d5e068401886ad0a56133c26a84a08497030c75781a51d6a074c16b8ebd05a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8320a0c14102fa196c66e877502822be40a0817d131e196c66e80b30396065c32e8141178e05f41a48347131e02cc32b85e3191a11342e141cb828205f44c7865b19ba02ccaab8197ab02336a0a0c17d028246ba0bec1410cb218ac3138ce302fa33ac58085bd03e20b2c3b487e30ae615c40cb85e318be112464a41a5a69e15ca0bec17d0cb219745e6865b19da15645808653134e268c32b84b114e2168c1dc8c5f0b8201d49518b5d215a06e474a417d8cb2196c6768559294505060a086590cb633b467881a525462d7402e85590ca6269c32e8bcd1346195c0be81b927864fa4a82840083730b8410e81b882fb196432d8ced19e206949518b5d00ba156432989a70cba2f344d1865702fa087416081b9aa4227220bec659134e196c676865d179a268c32b93c327d254140be41a58cb233ac32c8b010bba18ac2de81f12759065e1bd84a5197505f632c865d179a195c0b7c49505fd0506304814082db18948bd41418cb6337432d865d1796491c1a489951332114cae1413d8062395208dc09d00de0a8c8764005800a3c1c77a82571e05034603780d08193179c052851112e5030612f91f3059502e63b388c081170cbc359407fa9fa4a8a007c50f0a16330a006c69b0d32454c20f400b8d1a5292004c64b0c860bea003c10d030d0016002902b04b63fa2002c25d04b23f82001c413016e007ca0d400180060b4c0048eb50002001c6a48d38800702e475788a11bfa0584000800701ca001475c827f0506000c75b8ebd1d823b1c1e39591063e1bac8ff8eb08013001c00080c907b5000e00082831d7a09fc75b82851d920a0475a87ff2125000600480011142001c0058ec301163b0405c8eaf1bfa003c75a80030dd61c248978451228a160c4f0813e801702e475788a1084e10940064003801e3ad405c8eaf114237f40b08005000e3ae4060800101163b0407280770016000c75f90b10b0601fcac2400f8182001c066899d01723abc4508dfd02c2001475c800701ca562c37587430236003c75b411b8de61d840028eb9000e039415782551d05030600082d301823ad405c8eaf000e22846fe80fd100e3ae2060c2d3018202e4757800701ca22846fe811b1d6603f475c81612782562a08dc007019a022c76081d50602088a045c0b91d5e22842158429001b022c7644009914237f400282d51d71000600080091d6a00343ff88a11bfa444c55f400d80123ad4000800d02b63aec1728306801f074437a400981723abc4508dfd02c20024006c001126a02e47578007033603944508dfd00c6503a004c007019e033406384388003000475c800581fa001a000c009114237f400082370462050475981d51d69000600380e5114237f403180b91d5e3af40d3800122ae1cd48a380051d6a0b5c0b6800f2691001600488a11bfa001401e8eb303aa001c0668220800b002405c8eaf1d7a069c4508dfd00c6001c0728001001a00145349114801722846fe803f027900060048ebd01723abc00380cd012600040058eb702363acc0eb8141027a1bac897816d213e3ad20b6c2d70425050600380cd114237f411882211d6904f600380e5114237f4006800514d201da08dc00901723abc75e88a11bfa08dc08d8eb505ae221a08dc8b500133af40038d470236002416980b91d5e069c4508dfd02c2072c09e411b85a6001c07288a11bfa018c07e92751d7103460ea89c8818712cc18840b9800e03f42068eb901723ad435b8281114237f41188429033e001c07281d281730034002880d13620562003c0d1000e3b0403880b901863ad414088a11bfa08c40788063000a10c408d8ec70042038c14f8eb7012605048ab83590dde160c93b90b11d7d050608d80071d8201c421880051d8e008407182a50281046e763811b1d86025476480071d8210c406880b901863ad414088a11bfa08c40788063000a161c48b8ebd02821c14942909106621d640dc41419d7a069c0d589148237001c76082b10b06030c0038ec101723b2408d8ebd01a23ad414080f10432172a08dc0071d8210c406888a11bfa02e40618eb50462001448b8ec681a3001c7608071000a252476480d11d8a109476183d3229218348a240d181a2001e08d80c1000d046e4508dfd017203c40618eb5050208c44da81cf1d8d001e08d806d0282108c2148ec3000e3b120a0c0b901863ad414088a11bfa08c407881d2800f10cc4508dfd000a452400383c1078a152c4b38454800f02e40618eb5050222846fe823101e249847648ec7053e162475b913d0e7644bc3cb86eb0766001c10b411b8172030c75a8281114237f411880f11d5e046c2c181411d923b1c0e784290115050605c80c31d6a0a040788140823702e40618eb5050203c408d8ec9028310ac19d411b9d5e02e40618eb5114237f41188ec70b120f1c2038dcf105e022e0458ec481c3018c90f40c3823602e44508dfd01860b5414d8eb705423af407081410eb220aa0a0c09301e222846fe8063033903861518ec905423af44508dfd08563b041e680e11d8d030e08d829b1d6e0a8c76480b901e222846fe8ec7047a030c759875b161617343ae8ec30dde250493b8ebe818702e408d8ec7114237f411e82a11d7a01bc00681d501864d6c070cebf24ee1bcc3b0882a8187075405c88a11bfa08f408d829b1d6e0a8c764827d01c2) (ReplayFast.packedGroup 6 0xdd603084a509564f5a06cd4cb0a0e12c405940d780da01ac0bc8e1b10b101c69ef84b301b2035c870834b004a4384038806f00c223844a183310d9a1cfc3438667209a24da012c4e712220dd400b8025281208121bac37500de01ac484888a89cf160c4768679298e0dd4273807100de21e2273c06d06ea01bc273832f05f2237447c88ec89cf17d41ba807100de01b448d88dd05f2139c4cc89210d764b22490c8ed100624824ccc583298623b248dc8ed06ea01bc47cd36d11151cfe037806d0e7d23b648d86cd06ea23b4343437586ea23e24cac3210c9d264e4c989951a1216fc63a49958b7216cc637499395b22c3c2d88b14931f192c323864d0b524dc45ea497d98620b34318863728c925e63f693a692e7194c5c7944c92d3188c91e896a92cf15740ea857a86930d2402545a18cde51cc36481df0c461af41a2913a89d34e0c1e8c9d92929052e07d82ab077a167c1e884b1091a11542f5814b09d2188c34d8027083d052e1de817701f6021c00c85a100d6087c0a580e2929f274c0c781891db525260c78f0a87a30f441ae925512920f44028893506ba12ac4a2494987a255ea4a2c3a5074217bc8354935809e0f7ca49492f865a0c8a496d32d201d245e48b8fb9084a3eea48bc42908463f0248ac64f08d711b423580348eef19243bb48f19e16063c7b648e99ed220142bf48d780aa0812468c50f0252277245bc187065522d634e897891670614236811c914f026c8f248a181de08f49f592769133195491c4897a10e423ca42488f804e1912443c689132d220e2888c4090f341947d5901a90eb143ca8547238e460002435d0c12549219677c900d04b2401a03bc03b01da058c03b485d812609fc8ab47ff8be21ffc23b93728b4b191c32585a490ab215465185e7170d21562f285e316bd20ce5c68b870bc23432365c6710a5e1b2a294c2c50a5120be4498746905b070425b8a2c9053071453548278cba43f2398c66f06ba15041df40418082452c3984821981620842ee8c0e9043555c55d480d8cb616dc33d48098aae4e9a146c6170519201e10f860d29451ffe3ff85789003048c09b47538ea616f42e08bee8ea71d4c56047ffa38e07f42c047d188ee4b6a3e7c67906111e6e06995050f351f3686e88048f3719dc89880be8f23039c99a4787824604a452e477d884e44fa38dc1230e351dee3d987d48ef3048caeb4777823a3a323b3c4ab11551d7e35791a28ebb142c9e7475b8a1633123a3c1bf14bd1d0e84692f68e7312dca3b47378c960cea39ac50f2a551cce65e85dd19811cbe60685f7181d1c8667f8d03246e341a38fd51d17f11c76351871906051c6e0948a2c8e1f50dc611470daa3a2e4a385d3e30e4d1c16188833a8e03234c45544e189c254a461146ffaa3a33222a0c54125dd1bf6095812d00690ece32f83b286d70db41b546fb8336464a37bc65510f11bd611b95ac8dbf1a2440045718ae21dd236cc50f255d1b4e11892fa89d303e427446c58a3a51a235bc0e72a4d1ad601c959e8caf19cc9f446458a2a23c20e9c3df03a5186e33795c08c2f03dcae446078d1a488a302d0ff0d69180e283935c8c0317749c045d58d1a220a2e8c5e310a9173628794e68b97143c4f145c38c16560a2c2c5e127b515f62ee93428ae717948c84571a7aa513a124c50721e5019e03382488a6719dc299453d8a024a82295c50116f910562dd94b28747016487a435f80ae0d7c20a83a28a4713bc85c4509853e4a72273c6451f0d13860e081c5146d1376284837d11a1134e57985bd19911286111930f0aba15ea21fc53d24a510f63339451278641ac151909e88774c541914439849e0ca221bc559259510c62f992b0881b154c9d341cd8caa0732201c39716b90f6e3e0921487af04a443543cf80ba139a0acd14302b10ede2ee85e516750ece2ab85f70b210ec605285112132098a146c32d04f50536146814d1d9d0d6611382a106450cee17e82ff0542092a19ccf9702c2398219bd10529f50cd632e867c860307c4175c7af0d2a1f8c3b682ea85db17940fa87df21f60baeaf1857085cb141ca0042e388be4ffa16bc89906110b561ee839e85870184a4d880312850a4e30d86168523192c16282c326e64fca147c38f2b4509d62d7865b22b508a6114827515c10a3604f814d1f1609747ce427d805e00cc94592c1074909d6986822906ee2b4a114ceab26190866094812314c50856a7b867e841b1b74316856e837b476ca9983228163014c05840a38146146425484ab1a0e070454740a38a32028c68284ab03822a32051c5150a3a146405194f3037a14541f182190419028e0518215094e12ac52642158a3a085410cc4fd0bbe1e5210bcadb0b7a31c210ac4a71891028e28e85190146327c0dec4ab0382296a051c515167e06f405181c1041b12ac53841bd8bbe146427e955d1611028e28a8b3f08fe13f4352820d0b82028c2dd85510af22c42051c20d0b8216d42ef90770bbe023c05187af253606f40c587f709ba1744291828b0c0a1df44598706841b177c1068409042a18a433e42158bbe062c67b420d8bbe46620efc66f288906960f881a505a1074e0b993868113013c04441d1836e1dd20e7c5eb0da2425a0e6c6d1135d072e2ee932e832f065c8139003045a3ab20cbc8b71cde08ec7ed414b82960b04a30417d8732)) (q (ReplayFast.packedGroup 6 0xc0c0108a83867e038a40fc679099a053c33a85a5067a0c0a17cc5bb16210bcea8e8b8c8117152c258867906222afc2fa867505f2167c17984a32ae2022c54142f3957e12c433c831105f2122c179844b073e30c4114881f0c1d0be625885f50cea2a0c359832f05f20bec24a879c950714c45e58a82957f112c1cf84b10a6219e41888c310452207c2a58c3f0cea2ba417a82ef157e1666324859909452ba61cf8c310452412c5418b8d17c22ba261fc6750b4e16940b74c318b7a17045228c4117c23132611c8610bbe31025f9c155025d13fe32c84ff0a4a438a5f6c6a50d36188a5f0c50d17052f2e2528bcb17192f7e324849b2ac52f2e2878b82978f33ec2dd8c68971b31542dd8ccc95072a0c2dd8a4c87b7117c1ed4b7d836e038a1d8c5e70761087610e956287b719541ed47818f020d3a5b9c1c517dd2d6e344868b1a1d2d16a8e8cc6962b119c4eb4b0b8a222d0257ec50f0a2230f255fc4011c3d1bde4aa86f694f714145a24a6b8ede46c2534c50f0a16312a531cbef13c706fc522490b825243f241fc2772176235a0dac2c1036a06c42ce83028a0f51c4181406180c212a40924275857609d2092c12517ea018425288e0824b1b24030812517de141c4f185e5065a2cb2283c12514c62fba092c1250a0e0cb437a81250a0e0cb439fcb490bc231b2283c5db0d92018444c88610d9201842ed88991882177c6364125824a29a4030873f0a0e555c41f850b15a120fe0e28375168e242c41f450786ea16bc32d85071263142c33e473f8d9219541ba85ed110213f43fe8813271a0714498873f107d29a609284d894c7555c55c4a5d8b6e31aa52dc1bf17e927ae0df81c117d9278e2ed85e311322f9a4f0cbef038e31823f8c66f253d1f763ee87f127c123ee2858ba291db14442858c3e912b3b4c7c7825b1f3d21ee0fa8a948a0f50545a34125894a01860308be910f612bc0308be910f601846268c53024a204c2258375187a2184afa4125a10e4e345d0948b189d0186092806117da141c47d8bef112a2f9c2f5857117e22ae40f885b3297e2fca44acbed0a0e0dd42f1837d025225ea030c06111da049444a8539117b145c453c4652b8922563648895114e177462d8ad7025207c499d87d4914f143c1ba86dd0f6a0714172489598c23b6462c87d50f761db40e3934b117a2912172cc572ba21f52030c125249a23b41ba84d9112a21e436e87e105ca14e483481c500c1225630d866528e60cb42f695f90a3e14e49938465293e009c27d8345063e038c492943c89b3071463042e586ea218444a82e5096e136451e406195a250bc0308c62912b225461f4017802e229a48ac017122911ae00b846a8b43005c2d04777802e1dda496c017125925ce00b89728747005c1d146fd802e1bf23ffc0170ffd1e6e00b879a90d7005c43547d1802e1f42148c017052109f600b827c8373005c0dc49d7802e51aa4e4c017139102fe00b80be93a7005c9e449cf802e44024e2c017238d229600b88a49387005ca2649b5802e56024d8c0172b4d26be00b95b2935b005c5f049a9802e4aca4d3c0172a79268e00b954c933b005ca4b4999802e54124aac0172181250e00b92c0927f005c74c493b802e4dca49bc017239124ce00b92e8924f005c4aa4925802e4272490c017216d246e00b92349223005c89d40e3802e038a01ac0170069118e00b846291f3005c84448ed824a5474470c1c518cd23762fa832f03bd1cfe1ba8d430e7d20fe5d1948b18c51ede2f68570824b12bc46e8bef17ea112c09284b1145104965f3837d10c2143c092847b0f6e1f8c2988bf10b5e20fa46ec4b10a1e06fca668a4a9117179444548bd91262e9226cca4909b2290244acc6509b2315a448c37d1479222e0fa88d090f7071462548798bca2252430c5e30bba311242cc1c7148918a640990fb118d02ce286837d0166189c31487e5124921160f88553057618e4a2d482797d6071462b47cfa1d6231a39fc57118c51bd62f285dd16991a464498a448b2316f42d78ad4842b1b7440a87b5042913a61f184e889b30f8c281837d08b246143db87b10fee1ef4a4a935309b113761ce939f09090526164814911650dd63458bf306ea07146324375895e1a2c26e8c5102520dd2273cc5328ea31ba26ec4ab094a1a2c5f98a49038e31921ffc1c514850dd6348868b0d1e1eb463c430b86fa2fa2161c66f108e54fc9be41358a72527a061c21d28f501c61a9837e80df189431783fe80db17ac44c406b8a3247e2030c5b3107d009628a92d4804712a41884017802e06fc0124017802e008c0618858804712d400b8023060a0184a4d889100e201840f8893303da22f42f881e7004a01bc036806b0dea419c835864b0c8624dc18185b70cb60c2a038c01700460c14a4d8061112201c449b85b7101a196c409881921f61fb41658635057221144a182c30b1e04d42c842c38bee24ea09ac061108a24dc037858d05860cbc8a7407180c219d49e28933293216f4af994be804701840388023096e24fa06cc2bb104d035e2f9827a8167178c26e4071802e132c18440238f9e005e00b802300e203644304071896a035a011c0d7004612d42379392804701c406b8017096a12b443d89050165005e0ad8023002e036409a93e681b3129c06bc0d7023e01c4a4d8023002e0dd449380d90269) (q (ReplayFast.packedGroup 6 0x112c0ed941b24be2b545708b170aee192c2f486d125160bcc1b8815708a6008422380e30d12053c044893502d227fc2da821903712c5e0ab84530042111c071844b00be0be40a786d10bd219e42bc864b0ab61574a0d82f324be51c449a862323ee3d5256acafd0a1e16d465a4935852e0c448a1462b80be034417c85e90896111c1b0854b25920efc85892c285f31564403867705f217a4010844b08a60d840ed80e3077614ca0dcc1b9102619fc87b862b16c242f2269c021127627142bc42fd9a0216dc58441b98f661ff423d8b5281a306e422280d085e7088ca7d8c3a81a3034449a867900be06e401082910bd219dc18882fd02aa1ffc22883d90af2157426985d505e62ec253ad2bb08e5034649a805f037217a49bc92a300420a4433c80d0926b12d40dc4861837e071453a41db8bd24fcc918857a837306e40ed89a310c222d60df8ad490c3170445541db895619e449a8311126a06e40ed8ae100be17a41b086530cf205c433b8b17171a192c2ad855d24aa536c2908831065e21848a7869d2b1a4c5498788b5019a2f1ea8c8276971b19e402f85e906c24fcc945805d074207fc1ae832d29b61484418832f08752c5e33c805f0bd20d84329857b0c96156c92a94db0a4220c4197914f2b1a0334a7f49358cf224d42664ad5a7ca2ae249ac05f037217a40a78b8d0f9a0b142bd88e9126a05e2567c99926b121862f4864b10c11f3632587cc93ff1a245658ad515ae2a0c56746b38c961aca179d4fb05e50226044957b0b01268e4d185b70b82291a4d1c9f30b6a27fa430c55d060653ec98786228f9b190c17e46fd87124fca359d3670af5076e0ed81b90cf2017c2f48653004213341cb845d25a219dcad1857900b2434c4e281550e090bf617f87cd05f90b96010956d072e4b442bc855d0df9076e255802100be076c1c4839b133206e433b85e90ca62b8458b8577134643dc40987b3178e259ca9c832f0d662184ab481c505ca312a5e3c99912592e36a9b896722052c5e0dc802100be076c1c4839b1332053c2f4857b128609f43248b1690c317042da886115d12c16226844301c5076e02f85e90af2008458289c50ab6192c32495a303b606e40a78b17aa6e05d408e81b90cf2110c92a94db036222cc2a24b0580be17a42bc855b0c961924ad181db0372053c33b81fd15c222d4a9c832f1062148492a92c8916b017c2f49535262a53ec45a832295d317042da8b0495c3553c63b47cd92ce54d20dcc67900be15640dc84df099906e6255814f00be2b8433a855916ba4a8c02e865300420e8432b893503721f340bc40d18ab219d4329802124d653740688bdf1fed2b860108b5d254601741c489990ab219d4329802129ba100406893c2957f43a40884a838bbe0f8c9674a7d8bea510221dc2c10875216628986aa887710ec8a7405f80be2164256841490b3017c42c881f94fa207c2c881c714b929f62d785bd286227fc0e38ac294bb30a42db8ac092ff00cc00f820290c30714561485980be12d420a47818a22320a3bbc7770f0116462c88b02903f27f42db8a7c8f3b11742514781962216dc68547778b5e16f458b45918b6e33d220ac4150b22105452e8ad28c1717ac311454d89220c0a17cc60b230d0bbe2ee8aa0857b032c06785448493195422f864e8263111417c405f80be12d402f84450eee0af4124805f077204c41778bd50eea17d4290854d147504c602f8777043e0af433a8679004211440718157036e04c23bbc2bd0cea017c33c83b90f3a12447fb46ad8d4e55522eac33d1505134e16082fb05fe0cf492542bd80be092422282c1077241a433c8311057a134c2fa85d5065e1acc51d45d5843e0b0401092b502ae0be2269c21f0772008470f864929b20be622880e2857b19e418886750042169c17d82ff0c1a11449254249895a017a0a5cc2310c231b2045c27311ae09da02fc05f0956017c25282bc80bf052c290805f0bea18242a6821680bf052c290808b0cf2008402f82170d9215c409282bf0bd617042dd8b0315de2b841248afa80bf052c02f848d17a9017e0a5852110620cbc32c86ad0d1219d42d184d3029e0be410f808b00420bf4246817702ea387c31e81b500be275c45985cd8866151202fc59d036a006c02f8537030d017e2908021036a038c226839f2a364a544bf80a900be079c87185cd0e65168e32484990b45134e045867909990be6ad7814a85e71a9c45a42bd8ea622ac2de85c110b231820a5c2c10295085e17982168297052c2fa9069011619e415e859f29b6119417c90f7102242344098b3f1f661ff4a6684d30e661774ad28cb285f32f1c5c682f318be31ec63885dd0ba90bce2e082f8857b052c2fa9069011619d433c94eb06060cbc35982f2829741a404586750cf213340a782bd0b32168c24483bd02961ddc38c82b905c20bcc87b881321f652440bc477780421a7c34b8623028e471215ed06905e6022c33c84cd029e19d42d394a30b4a0c0c1de8c3f02ea1d4c40f8489004243dc40e878521f22fb415e95c50eee3ecc18f81af062a249c9e780f7089a176c13b897e857b006c61f808b0cf213340a786750b4e169418183bd02ea1d4c40f832f02ee12245f695c5157e032c07280f7089a061c1cf805f03ce080412a90f7102643ec3598659295a0b2c3c082bd1f7a3b7255fc6750b4a) (ReplayFast.packedGroup 6 0x14fc0c084fa8f033b7479745b58d92150c4d481de8b23143c3c0404b868a012a2c3d51d0b690bbe10b84ad05de16440e282fc84d7085c2278217094e09aa17eca5d0b5e16f456142e5866252142c391b084d70bbc10b82e505fa142c224826a85cb017c17787d305ca112410b48b3830a2dea44ec185285509ae5b0805f0fa6547c13594f51269220e16488b285cb546c9e782e50b6e09ac57285e715410b96172826b194d1646a1885908fa3143c2888c8a8f2b143c2858bba8eff14442858ade876f0edc5eb8c2a8ea7178468745b596d62d9c2f08cc885df085c8b282ee88e7143c3e842f98ce64daa177c21705de0be423985bd0a1e142c5b384b916f111ce287850b153212e454e42f9842e0be42de85b508e51c162888bfc8a7b142c2878cbc88e7017c287850b08e612e45e742f9842e0be48cf850f0a162bbc25c8b028983143c2858aec85f3085c02f850f0a1611cc25c8aac85df085c29e82f90e0a197417785bd299a22745b384c114290bbe1778a9e85f317842f282f9161a16d60f691688a7b16d4382853d152e1d4c2de8b85166e57dc15d87710efe204c8bb832f06621dd45c447538e0a2a8434592f08e0b017c59385bd152116d633c805f06120804842876d0b6a197494a868b1b2e07d485f45b5842e017c382453d804217ac2b8853d00be4f3c94a865d0b6a2ada382c5b50e0a1e544f74705aa3a130423945b580be565c64d453d8d121a2ca448b5a88e7017ca1c8bbc85f3017c5ec85bd15650b962f385df1715085e2da8753042e1c1429e82e505f2220c2ef851108e5220e10b8ad70b6e31ca239caa908e50b962f682e5116a268a39fc65d11391c1639f87050a2216d410b82f88e0b1cfc38285b516e62aa2382c5b5118a16dc382473f8e7e231432d8a628e7f23142d785b506ea017c39f8ba51556220c9784aab88962aaa462c5b5042e2314621851100be2e9c1388aa986ea4bc2462c05f042e16d44628ba70cba298a462cb4b174e467c63545b58b6a17043a9821700be2aa42258b1315622b8c345865d0bbe2312554c217082a2aa42da85c100be2ba45898ab115c6142c345865d2a292aa62da85c100be4b4408f8f77156109ae33f826b1025298e3a9839725a2047c56a4753842e547490c46f78a1e04a47b8453d842e1052239c05f155216dc5d342178a7a11cc10b80210be255b42ac8f6b0ded11ce29e8473042e17b419681cd0ea514f623982170a7a100c95181e716ba0dc45c684a516e623b45314b8d80be0dd45909391173d2dce5b98b410bbe2d325b9c5e10bce3112531c375132d14f62398b73042e14f425e8a6296e711cc3a9c753155616f4570c1c515a12aae5b98c608e7f1bd439f4a758be622623b3d325236111ce10b84a5042e17043b3421588e608523b2c50f2991085e10b8021136a4a8c0f3876500be2ec455590f70b82204c87d8b8c93931d8c3b790de8ecb017c10b8ba12546079c5ae8371004226d44e4805f14ea17045348765175929d602f8a751765272623b92a316ba01742f486d1089627245704bb3a2d22ada53ac50f0ecb196487b8a75102618dc3b24bb1a2d22f12555d169155511ce317847293af11944eb4ba1842e4a8c5ae805d0bd21564329936703fe07542008e42971b4a445d04ae18cae0e824e4d1112b6a08824b4c32d0bda20765e382728e0b017c554453d8b7a16ec3824217842e01842dd805f00421b242b886090a62176c2f582bf1e8e4ea49788bbd17b22ecc29e8bc8842f085c2c189690ea643dc409881d21f61e144e4833115c24a4411c834e95c343dc408908d2502225c2168331103a1e143b7881321f6228c94882dd23620d3c0cd8bdc9393017c55785c1174925a6344805f0b7616f45548acd15ae0aec2ee84ea8e0b1c14569919f15291c1602f8aa90b762aba178c341116d055e98a815683b7122c17840d185460c0a02fc05f01a200841a483470261017e57080d100be194c33c80210bd2076c22e84ab2ada25a41ce899926b227140aa870492d3017c57081db0956117406886530cf24fcc325870502aa25a2382c6710e0925a6068805f0ca6076c22e8671186a42ec2f483492ada12ac01083a3006a009402a81870cf20c442b541db81a2520457080d10d92076c398805f0bd219e45c6928b06c24374a6d89c924da192c4b449c981a219c402f865300420b044e44b8d81a2008458bc34706922c120edc0d115c20d241a38b1724322e3425889a303b62e0a5c6c05f15c217a4068861b06920d1c9f9855b162e0efc2ae864b0c9219e4a6d8969899a1b24179861b069200848a786bb12d224943114b1780422c121a3c3470c225102570c02101a226d402f4ad597ee568a4ffc46b09e524d6344868b1a291f462888adc89a700cc269479f8be21f42315c577125914ce3458b1a89a700c400f910b0be2134a0abc223052a09ca068c0d1095a0344252815685f32b2c2db8c4284e331cc2f08b4a84d71a2c3fe95f70bc22a5a0abc0d102ae017c22582710bd21b44229844704d6188c146951923b61e7a146c28d0b0109ae068815700be17a432982f904d6107217cc0d1088e00840ab892500be112c13885e906c21604858853284e30be402f41db95fa16d413841b988a6111c925415780be034431585e908962c5c9458157003e07fcab541578cf2017c068862b05f2)))) (q (q (ReplayFast.packedGroup 6 0x8aca58832f0dc5064632e811d0cf6204c87d88c70625054e252806b802a01fc035865d023a19ec40990fb0956231ca1d407f802a01aca8e84ab181d01163198478802b01fc0358015008a04744bc4045895612c432e811d0cf6204c87d868b008a06449a540458cfa1784a08401580d6011400a807f023a25e40a941df8136025c13c41538ca60cb40e784ab0cba19ec408908d038a25c44e581e7254632fc0a995071989054e19685eb0cde186c0259473124a573407141378556398200ac06b09620474035807f0cba19ec40990fb09560054463811d0d160cd40e28732802b005429e407f80d6047403f84ab09621cd4345865d0cf6204c87d88dd0bc245ea03fc06b096218e403584ab0cba04743b3813702a619ec409881121f642343148c07181201fcad241378956197408e888503be04dc32e8c0d157619ec2ab830a83bf17d40ef832f128e25e632e8136928f19746068abb0cf6084453588108ecf18e419680450a2e083c08e806b0cba12ac33d8813102243ec84681530a2e11944a38767280d251e463807e82a7054c613407f982601fc39747678a420dcc279463980d612c44e7811d0e6a1a2c32e867b0cfa204c2ee90fb0ecd011603584b10089164e2f69354861725e440c41e986f20c2a090c4b100d5011632e89a30d1601ac0ad811d139e546c33e85df210e204440c87ed102643ec32e89cb2696079c02292a32a3a0aec3b7868b128e2b746428993024207a42ab86390b260d6c5ac49cf895601aa4d1c65d00d60474255868b2a36242c33e44bfa67212fa4c9cc8504222b72485d51d223523764638b308ecf231c60547498d16268a371d24719ad1b6e2f085df14191346285850f14bd04de15d890a80d704dc0358a27037e2e62222c3711e3d01ae09b811d0cba19ec40990fb0e7e280403588c1142d01ae09b873f023a197433d881321f601ac4638a6480d70cb432a81370e7e28dc500811d0cba19ec408876f102643ec11582630662264c54685f100d604dc270431399922bcc131c1f1252104de08e868b026e0c4c50d89ef0d02204c3a78445140e1784154917b0327064c0f68262888b047409b831314361a0440995f7143e111451286532a3a288428e8897038a288a222c44513dd0c4e0df84d1026e04745538b1f024607b418944d1837e04dc08e870d154e11145cb85f10e9207045ca44458aaa17740f88bae848f070459a422b8cba4a44371822b236104de36d811d13ae04dc123865d0cf6204c87d934b088a23042528082888b43ec94881e72696047c9a688c72bee27dc3eb89f4826f091c268865d0cf620643f6881321f64a449a581e725461d9c25282190aae4e9c22285f5269a46bc09b4767a1f612949a688c713ed134632e867b102643ec2f484d10e930cb40e644d18e364d2a123c65d0cf6204c3a4824709a2197433d881321f64a440f392a30ecd134633c84cd21f64a449a581e7023e1f5c9a695f713e9091e32e867b102643ec26888c1048d1d264e792a30e9222ac3b3c65d0cf620643f688610aae111410893a7147623743b34749a546197433d881321f619e418784d108ee08943a449d7823a1b6c4d689cf83ce272a4d6c3d918691d2661a90a912111b6e32e811d0cf6204c87d86db0e924e549a54749894a263a36dc11d002b197433d88130d161774acc801489a34d2c09189f088b71a2c8bd4357a1d252ba16fc6c911010056345811d066a197433d88110ede204c3f990fb0fbe4e0c83d94210029091e9a581231411005602489590aaa1a2c32e82bb269607ac7a482df06ae041400a86db0e92116c2689495251a0a2c12349a38bc257c24c9d34d14fd263e5399413183d06d619f81b48b33190c2cc45a38ce6168a20ac415132509f6015827c92871b144a140c38ac2030a2a0c66f0a811bf60308c708d8b156c37e446188c21b1215bc50f056d249e345932891f3018c88a48f38d9e23ca250c2950941072e34581ca84fb007413e419d81e2067245fc8bf2b3921fe43f89ce918b433c8b646038bba180a2e8c50d0ba122d686789ac8e1f13842ee8a7328261c3a44bc6d11101207e2f681cc8fa7007c056805b19f901be08e917b00de477a3bbd07320fe0f14756469986f60de4527467fa642275a309c50b19810d0e1a28343124d16f61a186128a670be495592ac88db1a6434e8272888b17dc44b43938a0a31fa17ec50f2a590bbe28794f885cb1a24299426d85761bda10bc3931869047608e84a7042d047610b8451042e111408e426b8306060427b864d1fb106060c184f882ff2494132826c82a7142ca668c12823b09ac2f6821700420cb408e8571095a054c236881f00421ffc107844900620fcc0c0851e82a71b242f68021124a26a4311411d84d60cb42f6821700be19e401082e50ffe11dc00d82ef044a113c2368133061a44b408e89250e010476164846902a605fc08e42ef88ee0be45e894cf22fa4a9a172c26b042e017c23682e500be0cb41dc82ef05fa16d6320898e85fb19cc7ec826d049e23e425181b32a7e0c92172c7d30eee0bf402f867f102242343b785b50b6e16bc1728aae8b6b2d142de951d15e10bbe2f68021124a038c3068e1f0b4e1584a67808a84d7085c177826b00be11442f486c9004219bc2da92490c4647dc1ec83d324ca14fea2393f288db12d410b418188da) (q (ReplayFast.packedGroup 6 0x49407a806b00be129456a8c82824b01ac07a8279023a04942528bc10e3a048c22d868b095629fa22dc279024a129407a811d00d62f048bd4125824a09e403580f50bbe1294a6b4279823a01ac07a859104f2116c37f427980d603d42394125824a03d40358705023a30ac2ef84ab0f6228ca092c0f500d61c14a668c0a80df144c44b406b80de049400a82790fa2555c3bf805f00d61c741b8811f004a32448bd47d184f204942ee94de84f31294037c125002a017c037951b04f21a2c2ee917a84f35474643406f802a017c13c88010d261f44106806e90030054092805f1002555c38e812915b9200602f85dd15aa321a13cc125002a017c400869304f120068bc88130f6643eca0f85dd190e1f3609482d10ada45fa130c1ef04c1049628887cd01ea19e42f1801500be01ac1bc8125094e144400a805f0bc6555c035837d15e61a2c50b47cd8a221f3400a805f0bc61c74035811f06e2009459f917a8f9b005402f85e3283e555c035837d15ed01ae03586270c4a3cc2052c0a507c63c623d8c1230e391cdea0f88010e391a6634c87b08e3f04a438ecf810c4a18c487e440d8b661032372c0cb12d10a362f8828c8a5b15643e644e18cea1c72239c90b0dfd09e6aab8473283d09d618d899c842f39441e28ff0842b07c413a41b98132027427b40f5a5460022054c9a713fd002607a80a90012129408e84ab037208543408ab1102508563408ac309c106e629c888e81eb02a425584a50372085400a80a9094a19e454b8c3501ea137a10acbfb038228aa0dcc5df09c1002605484a5095628ec00a80a9042e12ac936855d0bd204743298215065a055c8bc881b0dca129433b867903720c4409d847b00120cbc401934104f213842fb886084f355a44e7812302ca01d445540f5865a19dc2f48653073a03d404d830b095605540dc4215802a04748bc881324da02a425286770ca619e410a84ab037209e423dc491111d09e613c847b0d262ac223dc689153909e63448511153908568bc88131646507c6008b3b2bee2cba0dcc3110e6d05b61b88c34815302a40b69561042a0cb42f881570cf20c4400a8677058224e417f81550ffe13320b6c215065a17c4ab080a902ae19e41888653065a17c442c80150cee0b0449c850705fe0cf40dc414988f646143c340a9842a005429683410962546c08e816d023a0854258951b04f2558405481488a5b0cb421d41498d1e546c56a81c5198a32fc6408cc1150632c2054c32d0be2055c00a832d0be2047432982c11272557c21d9389065e0cfc2ad886f283605d4153814904f609cc4e280a9063e24cc29b95fc84f31c7c2ef8ad5181d085613c8215002a0474a8d8ae315d2507c51d42798a5a0474572806f8d0209e4037452d8a5a009c92f4ae58d262b8a10ac11d09622b94a8d8215002a2ba6364806f15cf14e46b64ae5aa362b8a037c06f22f604a48ef4ae395aa2d4a0b6c16d0cfa2b54a3c4215986a12c41b8811d0d02204c3d9821507ae2d4a10ad51b283e08546b047378c921cda185c39d07160c2a474c11111d12b7e21a91da95ab04a49bf946d0cf503e607c827a959f17c413d4ac3abee204a558cc9113de1ff2556d1890f212aae354827a8817144420541b18362038a554c67313852a6654c85e715b92a9e12e8f088a0f141c9dd48598da22162550cf531c3a08b47a249bf813626fa54fc9c5122926fe0108097137d2a768bd8a97838a2d5a4dfc00502d226fa546ca6f07c6296253cc171094529ae57380a515451f763ee907a94cb2dec471908a94c7300c61b83e31835297e85d9258903b540c655441b8bda0334159829d103a106c13b4a5d8a2214146494a3983de52f251bc0fd08a928d623294ae9463031c04244e786ee139a513c3e30c0d0d5e2348356944b49148b086c085df33f4029915284f30bbc28782791025288e3918f40944300b4abc8a1b88920e9250bc05f22f51d6e287875a8457143c1154a0da2e61ba2471c0dd04a6238a4bdd53f254a06cc192495d86460d2c471c323035e0ca2448cc3706622f8a2d6c14d02be16b23b3c8e30ece389a43cc45325e91ec651f889114891d0e3a187b088e31ebc4bd8f350fc611c227ac8791882179c5a440f581ea09ca1bbc4f506ee332a461c50f0a0a32e227dc95d23da230a1bbc37706f6328a27ac37906f63222208c4f5082213ea503c1c1037e30924f8ca79038a28e24f7c5050a1632324ebc3ff1451273e51785251461268e4308a349327143c788449b89360bfa4bcc3bb0b69251e5208a4d0a4a290a371c6e327f115be2b78b1891c7058c0b08f2a91bb238c9fc83c51dca3cdc000478ba8962c5401a478180620e923b3c15d1c751c362f4855d0afd1b8e4a7822d0f011b2e28e841e8c73016c1d240678336019a314c3c520451046208941a8c27099467c43d187a241ea2b7cae707c62bfa1c9d061203a16248324335aa6a0bfa189c7af0fc60dec2b786331e690c2e4e28ace84f357dc1c9422b8a0a32ea106c3410d95064e28785051965064634982a90325054e3389458824308dc47c401582420052095c78b0fae4b2c095812d138900564e7801502a654745dd4153802a273c0e2870c80ff143c309406b8cf6204c40a87df0419005632e807f023a19ec408876f102643ec00a82bb1396079c03581530322231c9518af3199e) (ReplayFast.packedGroup 6 0x1cc19c815b2a7e14e20c5c07302c63d4402983390216056c09740e583163bda053c269253901ee07e80f701f6402c77b8e6100f6029c3698790814f029c80e80fb1cc203dc77b80c71b5203941e0818f1ea207941568373a0260d461e4901a855b120c858835d00b6166c2ca8945091213820f2ce61202a076e1e3901a81cb03f407d807b09a203941e988d313e612ac25b80eb959a547456c40e5a02a1bac384807b014e4074072842315ee405c2488f97241245747e480ff10990396375878d075e48cc4c583512026405c20788ac80f703ec730806301ee3bdc01c808f01fa402c06580c71b52056c19c816306e63d4408584950922405457b9019033e039403d86eb0dde1e340ce80eb24660ebc808900520260d440ed81e500b600d2072c0fb1cc20ce40ad81631ea21254085910f26dd01ee07286d300f5029e07d8e6101ee3bdc01c80e5079a0ab480c83b526de029c03c819989220ce2053c3b5202a10ac156901901fa402c14280fb1cc2018c07b8ef7011e039437580a70fb606647e443b5855a123480c42ad81ee3bdc260819f01ee3bdc04780fb1cc210b407280fd20160a141e6901300c64e3c37785f522aa0ed49b7853d055a031c6d48059092a3e5c244849308fa42ec07f803506ca405c9398255221514f607d849506710ed673086b7067212541da90148a73062c7e440a78dda1be437583cd202603f4805828501f6398403180f71dee00e404780e50a7206743ed901103363e5c05383fd12da405a053c0a704b20c7c80245398856109c80a894d202d138608883a2855b023c73080630fb61d6401c900b1cfe3f5c15688f8879b0f34268c19f033640642488f96879b0f3480a842b01fa402c14280fb1cc2018c07b8ef70072023c07280cb271e1bbc26888f900ee056c19c83731ea2055488744d181f6398407e86d3201513060c78f50879b03f4805828501f6398407b8ef70072023c07280cf018e36a41e6835d218e123424a848920323e5c19c842d033e23e423e8e7f01fe42ec54143739cc20ce40b1920b1ea10bf66b986aa8487325c2d2849509c108fe29c9068841f0aa40f686930e9e204a03fc34701c5003e107807f002a003a03fc07f0eb6083c3ca873506620aec11f84c10daa2daa11fd51b09fa4ff203fc4c10d9213f403f853d075221a44da82fd2a361124534820f0f2a08442dc832d139e08fc39a407faa36083c00a800f09fa4ff45b5820f0f2a0aeca8d85eb10d215c417e807f0b0a16cc260420faa3613f412193fd001e017c26889cf06e61d6c10785d286e7546c27e824327fa003c02f84d1139e0dcc2e9d4150a790dce1b982c12a3613f412193fd001e196402f91791022423429090f1065e0c94779926b00fe48dc17e43739f6613f403f837324cd1346a8d85d30a7a13f412193fd09a2003a2e9cfb32a3621a4329807f0ba60bf45ae85590d8a11dc1cd846b13a5174ea8d84fd04864ff4007805f041e1d6c8bc88130fe61a4c2ab85f715e6174c1978c3889a357cc260424396d62d8417e8735098207b4154951b089229a42dc8b6f0e7a204c121880d00ea003c489830509a12dbe260873503da0aa4349874f8e9e43eca974b6196c21cd25b5c32d139d2d86260869d16c20b043518fb30ab24e225b0c6930a7a555c0078893037e13424d1cf4d1c4e08b47ac486190c2268a0afc15f15592a1e61981bf150e07142588cfe8c5f18bc318933e8aeb093413b42cf859e4e743b58575008b1ee40224b598d122dba5abc6630cbe2f92511c12917851c8e2198b7c8b5b16b43918a22876b48cc1da905b0b1a404a5a2c18b1e152c3e6178b0f03da2e1a3a9c75317112cfe00a8af511162a8a4bcc02d12f21e2a59dc695210619f211fc8c1055208fa59bc7b321f656643e6c50f0f99115e02f8456966b0474a0c4a31803228c2597c1fd03f600d2593c8cf06552c8e5918b271d4a08cc7334b27847a08c48114b23a08a3a1411a900c963f31d463e85f718f12a4e9f9855b283525ce151958d0c1e0b842da489b80d202542119156855b03c412e81bf055921ee549889b03da2cda430c15b10c20704610439d83e221ea15bc37d056d0e2e22e838b073a25ca0f7c1ef1569126624e8499217503ae075885c96334e94a0d478180361e0258ac50f13ed2c4e471818716f52c3603180691d1d26c630e89b0842f085c7f740098fae002257bd01508524062579c05f10052b767b289e6872b0aa41d84385872a0e1456e893a95d3145c20791e895cb4c54a9a832295c711dc01a81fd12852b760aa87e50f36088a231c6491ed6118a3f2c6770fc902be057801b00aa250a561c2c5287d2ac67e89182953b04ac07a4a9788be19543e08bb49507017401a492d8af215ec02e892c94731bf42928c5894570e241cd8998942f04a466a49ff82522bd24fcc12916d927be0f894be939f142c2878b6488e30dec238472380021c8c12e8f5a934f27d41be89f68fcb0b14aba413d827a11821fbd3a507ed18b602a915288e311c4316862f0fca15d24b4d1530d95242e28889ee900314144fc44d781f6135a3e8c37b06f22fe23d8c019005a0e94abc477f81ba037c30a4705a17600d22c8c033286511ce2f28a3888b73bec2c68f1484f30cb453a412580d6178c0f38c9a80d703d4035812517fa534c07a806b04f212942c84279802a))) (q (ReplayFast.packedGroup 6 0x2eec576806516ca25c400785ed01d232f40798571198a07c4399888681e703a465e8bbb15da32fc2d981f10afa3302074c0f303ce03a403e81078d9a0406333873881e701f4366806516ca17b45dd906b2a76407c16b800681d3302465f8aed00fa2eec331953b01d20aec94887690ec61fb43b782db29620cbc66287150bea132c6258cc10b722022074cbbb1f6e54ec183800680fb01f4050ccc3001e017c660868b014233148bd806516ca0cb4594824f068219c41608cc112e21ccc2ef865319020b7c4da94410a2e53ec28340a1858201945b2832d1982330c02f800f22f2507c40c85db0e661fb40508cbf0bee0ecc579820b065e19dc21d831105f5028632982c100ca2d944b892a30ab207ec496406580ca302203ec015198501960328aed014201f45dd800f017102863458cc080fb33043a3868b0bc212dc0078cc3276e0474662867d06821dd432d8cbe80cb178466040398a3601aa01bc1c5160d004e07482f9135a0194259865307820b4c3f2800701e600e4009805f09a62a1c2c48107026e028477e8e0b1e124464080912f006a1bac01b805900fa129c000812715e904de00980e9000e12cc17c805f150e162407980650cee08d4747829102dd041e07487e5135a03cc00984d3165e19dc86b9052814303a4032801300be001c16985650782028473991190e761fbc2e240a18026017c2b283c10141040633b81d9093642ea009c03901d2001c169806507823a5408080131e1603fc817403981d226b407987e50cee194c02a89c50f3e442c4cc951305fd004e08080651d2a03a417c89ad01e6001c16985650782075c8c683851e16416401c86b50c264fc437586ed207a418c89787890502084c009838107f62a4a080c101029e03a403288d3135a1f9425392ed224a23c2080c0e901e619dc14882fe81e703a400382d300ca0f0404c809b011a025c04e80211e163a5481790631f9e039c14380ff11a603cc30e8fad20ca0684083877c81ff484435a40f380ca03a417c80f3000e234c30e849500f103ce04e8021013622a44ed88d30c3a3d92074c9ad00ca0f040ea80e90b060ee429982d3161a03cc04c809b012e02740108f0b1d2a40bc831905f1f9e039caa384230f26455486191231f5a0bd482881a3051103ce32980e90ab226b40ea853329ba24ec5ae40e9935a3edc98380d303aa0e149f989ad03aa4c3c32594fb0d5a2b92072c12912f902ee0b483370176039475682372005039611e82391cb502ee8248e8904763faa03dc32d159d019603283dd186901e67d5839280e341348284065896a013c8b14047819a0a64af3401188821aeca99400781ca067c01d901700223d44003819d2026011c03d806507820f7c1e98e61202a03b403c86ef113501960088f51033201ec0ce80e5033e00ec80b80111ea2019480a80e9113603fc8a3807126dd019603d803b202e0394212819f012a12540798f972186019405d91d881ff01ec072819f0076405c07483e7113501c67508070817703b409b407b817600447a8819d2026011c01d9017000e03fc7cb807b1cc2125480a936f027d01ee07f8f9700f6402c0809005051624aa080c0ff1f2e01ec80580111ea2063caf78ef680f701ec141827f050a4044802901d013647da07fc19d202600447a880e51ec6062c73080ff1dee0aac0088f51020200ec80b8425000e0f041ea81732029062e86186f1017606748098007031506760088f510c2e0662084c82b033a1d62072c0e52032042424680111ea2076c9b7818f05563bda0edd019086604242a5807b08aa00447a884190333063c77b40e581ca4062074c0e901da04dc77b40e5891a405401d9017002203947a84109891a405401d901700223d441e080e58922262c0848f9680770394209803a821343147b1403b8212404c0088f51000e01ec01d83d321664514912802516ba12c434c93948317465c80d41739e4e1c4c3cb923282130424072413fabaa01e2079c0111ea2001c24a80f2821301ec91640e581fe3bda038cf631f2d00ee01d8e6101fe01c201dc0e5202a00447a8807300761bac3c6818f1dee0fc430b84ef20264dbc0c5403b81da00447a8803b202a001c0ed807881cb00440728f5081ff004426040f393723e5a072c1891f91004600884b1018901c60798ef68023004425a807102650046008807128cd0046072901300e2001c266817302d639847cb80ed007e066403c80110dd61c2437d813f05a603fc0848dab002a3da46298fd70ada1d920ccc071099a05cc73080e506e5004601f80ed000e01ec03c86eb0dda1e343848789027e00441c083fb244a53fc80a818b95ee48ca0acc2bb13924d2a072c0e500e22012072c10d1f9201c486e841901c901c6003807b00e2120c0ac84a7244a1154a7f90190c8a074c9b784ab0c36251a0acc07100f610bc253845482170974556407187f611bc241901303a639841a880ed007e001c03c86eb0dda1c243c4807106fe40540088495027e3e5a062c4a5026502c614f8252800f056c003925d1cc1001e0398339092a01cc0b18f510672042c0ad80071f9204bc02980e4800f01cc0cc8af7031640640cf81631ea20ce408580ed00c6056c03d8099035a54fc0ac80071dee023c0e09471063e133c80280c5051647dc80e40078132001c2ea874b0161062e160818b1dee) (q (ReplayFast.packedGroup 6 0x15fa006c03500ce005c0ec800c815b2ad456383311639013608d804d0582005c01a80250d3a019c2f5888f015a00740298b7b09de1b2a08dc0170a2e00d422f80250d3a019c2f5888f015a007400f84dd00a6192c365852316f5013600b86d1006a009403386cd015a01343e08621049d02b601a80670bd607644b440358a2e005c36886c90b9e02b41cc838700ce1a741cb838d04fa00d44aa86cd111e08047ec874b089a17244528621049e094465240ad82360684056801d003e01740288941002e1b3403386d10a2e1b242e7869d0d2e09ac91f8619160a068c652801503de0c2415088d3006d068ea2e83ab05360c840b485a70ac64e240ce40ad834202b40198a1a815b019c00b869d04fa068408d83ab0a2e1b4436485cf0d9a00d4054820307060d8c05682c10b6a068a056c517002e1a74033827d0da21b2436686970a4219fc9c48015106602b213ec02f1139068608d83ab00ce005c36885170d92173c34e838f07120e6c4aa81a104fa22cc4a141a18a2e005c36886c90b9e0e6c1c4895500ce1b3434e85eb21b2061401a918b12ce22d4221844d0c3217542d38015061206820ecc0170da21b2434e869700ce076208dd0ad0235076601385170b9e076208dc067002e1b24366869d117a148408d801d003e0e6c02e839100ae0a641568ae52a62105414890231d4a3ffc78a830906222c3c43d821b01ce0b4c0ad93410666493a156c74b0a76019c00b86d10a2e1b242e786cd0d3a1a5c339923f089a2c14127821f0baa5542127c309033a093c7f18ff5047a394214cc2c106120a4424685b4852354c420a905e823717ac03380170d9a1b2436885170b9e1a5c08d864b05820b1c4aa88cf061225e411289090339046e00b88bd0d2e046c24791b48237145c00b86d10d92173c033869d0d9a22f4232869703b23ec40c2803505320a4424e811b247e2c8c0ce42918a2e005c36886c90b9e3ec40c280350d2e2e3c14842998a2e005c36886c90b9e11947d88185006a1a5c9c486770aba0a4622482f683b3119429d83ef0a462554a92930a823717ac01989671435005e28b88a7002e019c28b85eb03b2046c02e81ff0402194c232952283b3005c03385eb22160274291895303b100ee00a8fb7033a0c245438285042200ea0ecc201119e0604593828b00220762145c653296d0a1e2ea8aea8303075c4c2411b8c5a107a00bc01702360602142c015173607145e9419d802a00de01b8ac680f301e40034181802e2ba461a411b830a02644a14101838a2cc200bc19d02020fb40c08017238a17ac311844d0235076eacb8a9103ea2aba00bc06703b6005c00a81e5161d093e225821283cb19a439c4017802e040401383ef0a460fb40ce81e4843716ac58881ed1711076e00b8101004e0fbc29183ed033a076c0f2caeb089a17520edc1810bd6005c080802707de148c0ce8449160a076c19586470c960b5c7fa86872b7210520edd26503b3246c3114181820214ec0134101802e067428b8101089a03740c181810e4613da0cec5eb0a2e0672080c01700ce145c2258b0503b2076c2de91e9062e0c54080821f0cea0792080c60d020207be00a8309161e3fb47ee88911809076e00b85170bd6019c9fe86ab194a0c2400a8b0f1b29076628b85eb23d2076432083170d5507662f58067089a110c28b8449160a07640ed85d503de0792109cc99038a21ea0f2c1e5060507be10d82f283cb124493141db80ce11240ec801503b61ce420a41db83b60b5c7fa41db8e722c3a0ecc6690cee068e1848415002a2c3c7fa419d80324ce45104181830625bc0c0419983de2f6a056d2c5001e208c84691a30e41022e2878ad4802f019c00b85eb004e2614128809b03b5005e2f58517002e1aac18c91e8802f18fc28b84f30302110c2268937002e182a033c5eb0a2e0cb4045826b015a0ea435585930086019c055827280cf022c2f58517065a02b435583a90b2601b413588bd27fa079c03380ab849a2c12033c0430c7a190419685930a4217ac13b892f01560cbc490844b0892110c58285d506860a84109858329060c2424f8d7d1b86001c6eb8db900ce3772056c517065a022c13586970d921b442e78199015a06740c281a303ca24948f881d90d8a2cba0ecc32d03461a5c04585170d921b442e7819904d622f40f2892523e202b40ce8ef30bd60764339883e8427003c00a8a8716ae4b141098d111a2e336463e85b10bba0c4a109c605107620d43d18bd283b3145c19693fd0da21b240d186970116173c0cc80ab04d622f40f288a5194a0054543892523e202b418482051f6e001c0ec8499037a01e20f2c517011649a20d1c08b0a2e1b2436885cf0d2e0664196826b0156093493480e2833b0cb47d8864d087211aa045c8bd065a17ac28b84ef07da067404586aa833b0cb43208fd9033a4eea045c3ed117a0274045853b124906860038079150d022e0d083ef117a13bc04e832d0bd6068c86d8b2f011609340edc53b1609068e196827b08da02b41278034834322f41f783ed09de0cb4017801b059221fc7ec819d8652113449941998a2e0cb413585eb247e15d4582418b86820b0445b41738422001a0b7d01f11a504fe7a58f57045a389209bc6490aee1212079cb83148901f628d948c80cb019403e8c090d9a20ba074d37920d610f402e922080cb) (ReplayFast.packedGroup 6 0x463413388be86870ce42ef85dd04f243ec08e86db00d6295442f81e703f645e4a8e89cb059620445278a1f05724234231926b14ae17dc91b95a50a42223c5284339823a1a2c32c893084f3196494742438e9228420d2c50f009f04a4022c1f105a20694022876a808f29241a185ed04f228a40238651083a0ffa023c04f0bea09e4366885b0d4e0cb450585e10672018452685f7148e199c31182a701fa28a44b591ab2382492414a80470c9212bc2548243001e2d6450e4339865a1a9c02785f504f21b3442d89af0c4629342fb8a4712d646ac8e086670ab2011a027c9d7068609e43668651110213f419683390bda019c42c81cf009e4e621a1c3391416019c1a18a4304f20dd425d888b147d0d0e2a389d684f3292c08e885b06ea0d0c52680610d9226d401a8a471486196ca8e8931147e17842ef8a0b04f228f21a1c11d22f2204cafb8a3d06ea005c5208505276e17740338339806a275a19bc337024b049458a8a030672281487b88130fbe049419a89fd094e0bec500937b13ea005c4004339824a0ce4106850b13f50ce64008125824a0d0c2548988824b280c19c833513fa04944fa434386860cd44fe833913ea178c3d684a914050d0e19a89fd067227d42f189f7134e25f219cc33911561a7434b81ce86730cdc501833513fa005402f941513da17cc1968899011627da19bc337095e27ea19bc54711550cd601a88aa86671a34468432b83ce047c3eb80f483df07bca0d43138a060c4a087c10f1ed108762b0821c86531404ab24321897e003a090ca79099900f601e8120862f193453241b98ca62a7a054c1b901510c4e2ef840485ff156432985f108ee0144554878b058225e217dcab915c212bc075c37515b203ac5658ad7023a177c035851103ce2cea075cad901d62b4417f8adb05f62b6408e8312862b00d4033431395b20bfc56d9179102617cc0758ad106ea0cb401a8067166e073456642ff81d62b4401a806085f72a5401a806708ae0052075c54701d62b4455c81c7095627ca0f9c69b2a862fb2079c06701e6287401a81c1174503ce25b80151755019e5f7831505f631340338b490dfa0dd41898ba5062e0fec00b80f318b20bfc637865900be0c6433e8e871026178487d87b30f7e494476c842705a245fc0f983e8862f0c4c5d280670dfa0c541ba84f50ffa204c18c8c6f062e1b344f08690862f0c4c5d286fd062a019c1ba84f50ffa204c18c8c6f0dba43ac264831714890c6602f9178862f019c5a482fb189a049c7b782d081e70c5417d8c4d002e28e463084af096203cc637431585f6143c62643138dfa0cc417d8c4d00ce2d241ba850f062613d48378ad28627112c26c42fb97de129426c406797de0bec033801518dd019e189814b065a57e427e86cd0dfa0bec5d283310cc217b41ba806686270cb42f6807d09b10bee5f782c1065a1bf41898c6b0cbe0becafc831509fa31b42fb8557062e0cbc1918245124d0c5e37e83750dd10c5619685ed038a318403e814a86270beca1289e285f70bec63742ff837e12dc52242fb80be2fbc0e28c61065a17b40e68c4d0dfa196433d881306ea5664225814a85f3099456f8622814b2c9419681bd2ab2029217bd4ab17a50b6e0078ad500c90b1e00786dc858712cc1aa8012855b205434042a1865a0acc2ba429b80b630d214cc3ad00490a463628ae2850f003ca668064841b14bc83484b1041a14bc28984ad058509f622d8f1a84d737cc1e28dea84a30c4419a419983322caa0f7c01711c9060628d843082c7117c1b040358896194c2f4803510b2497c19684472a9103160628425085a41e2062d075084e41f2052c17f0c45013e5208a4907c628f201ac4af096200d4225804f010e06fc531404f8bd2112ca6a80350962013c05284a502661de471140a5889612b42588035014a17a4a6a80c502c6058452d83c7094a04cc7ba84951e51031652e8a4b1516296453783c90bbe10143d387b507ae129453340a5aab6013c2f4844b29aa00d42588e9520c6021c0b180c51ed9021e5468a8a806b12c422580f5023a021c0fe83112a1e25247b6812f021a00d2043c44b01ea12c4558844b01ea12b404381ef16b9021e00a85e90da2112c07a8181009e04740f3844708a65354052876728e20a1c9ab8086814b12b436884b1089603d42f4854b002a114c223818103ce129416085e929aa194c1b089930cee193c2ad9255288653640c38287010f025c27d8c9b01490146aa0857a809f12b422585e90ca60944027857b186a192c3218051097a495a027c4ad009e114c0434251895a21e48548c34849f08bc70242039dea3bec1168e1483df129488441a18342442c92a41d9977e2bc44608b68814b008446d89e712c602944d041a1a4aa42c40d041a38cbe32a20d0c3690afd046e28885e70db902bea748a5880cf2834852404d83ce01aa01acb451f9d005e006801d002e1a7403380350582238c28b86d10d92173c08d86cd08862c142ea8ca51d0600ee33b9550806b013400b86cd00ce1b4401a85170d92173c2f58015258a003400e811b0076107c30c86210dc202bc02a81a102d22cfca5341a19d064b940f7403b802e1b443648035001a007c00e86cd002a4b14033869d009a003c013852316f60ae4325803b10661b748758b0f0595046e06680cb160900ee2f58b5d0076))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c475428b8122023c36c88fe826b13240ab40b5816a04d4037828b00ca12a40ab428b931a05ce048809502e504d60ab86cf00de26940488095012604d43fc87c5053600d414585050c0e4f442ef844b12ad0a2e03781570ca20254049899127a213f42888431129504d60ab806f026a0a6c01a828a8537024404a899b251212944c0428b812202544ac8991251212ec4ba413580de055c048808f0f8e1f143958035026a25644c88505032a12ec2649394826b01bc0ab8651133627342828825065a178c0e7895a816b02d40e28922816b07140378157012202540478903257e1f1c395828a80df055c048808f026a01bc36380b505360cb416188ff0db204a4385429b838a02d60ab806f0d8e083409a8091011e0cb405a876b0e521b64032829b14ea3bb40ca40b5841a4d2c463829b00c901be0378157124607144e086cf016904d60ab86cd00de04d449180b504a307144e040b580de0cb40ab86510a26094421880b50a22259209ac157041a0b14477834102690b1628580b502ae1b1c328832d25620b140e288de858b2ce42728d6c858756a428580b48537083409184c310d90a2e36c81c111fe130c42b42518a2652320efc4af02ad01be12881df065a055c03795f90a2609860e289b280df0cb434481570ca2071403785df04c101be037895084c3055c048808f2bf2144c28a85cb00c909460ef832d0d12055c048808f123223f42ef86cd0bda56a42e588fe83bf0cb40ab851727f9055e48e8157038a26ea0abc03513a209444cf851302ae261c32a89e503be225c46c415784a2267c10689e90d12055a128c91d0122023c12887c70e5606fc43e84bd0db2261a128c091012a4a242528986843f413c1a6903a83f743ac460888c816f104c05b41e1836e22920bec87702fa21c20efc9590ff61d5c2ee88af011e024c130417d811e024c4ac874d0ae505ce94487c70e56023c36c41578122023c2e5801712c2177c4f24155802a017ca0a412f8caa1332092c8e117e902fe25480a38026005425584a501f9021604d802115b9014e8c7827a8053004c00a4023916205cc47b40138caa117433b82c10026008c014859114bd00a6255802303ce004c25482c126b200a425285510622162c248906901fa263c3878b35147500a622e86770026008c25582c10caa4d64014880f0d4a183c029821f2176081400c80550ae2146425584a9062214541608677014602143ce82f528e23b847b3408589220af439192b48053195433b802308ba42ec00984750409008e25584a70bda12a401184a500523c7c0fd402988fe0cb40ef80850582004c33b845d0caa02fc13d8057005224fa05fc655065a48fa05dc67702aa2b0c18f8302810b008c252801309520b04196845d017617cc0be8461010a4d642b181e10622242445540bb894a12a40fd40238bda008a029c367220a1c642b14023802612a4160845d0caa008c05d801d003e137c2b180530e3204ba029c0bb065a014c13d8841049a008c0ef86770f3a06d448840bb80460cb40ef80bb02ae19dc22e82c10caa4d6400991050ac6166429084a5095215c41888125017d055e1609359004612a4097c3110b1502ee160935900460cb432a84810d5602ec342858a81770cb416093590abe00cc0ab4023894a12a423d8bf303f614743e940138956008c00982c126b2156c2ae845d051612a433b8655067654dc0aa80bb0a32147407c8b2f03f503e606380d508a902ee32a867705821174145833b02aa4d642f8832d0176121409b81df061502ee32a867705821174145833b02aa4d642ae9537025e016414d4085a76a03e404240298952006c01884ab094a3f940aa82c50caa00bc18880bb0f364ad4a21802903f701ac07e4029836e00a45824125865e0492017c155058a00bc33b82511305049651d883101fb281c4f840bb88d20b1438c87e480ff194c515862a80f71b2457383630586040c1b986c90bd201fc07e80f700f607ec07a80fb136a0d2433886530c4617d493686490c96439c05d82f109520c2c2558aa302aa049424185ac83f701748858fd106160e8203dc65300f607ec2bb82c112590bc686e82f086e70d1c08189b506fe0dca1b7c55b06dd0dfe11193070e190dce338837f06e615340a94373820601fc07e80fb06e6053c0aa91610e010dce08183730ce226d41c180110a7d0e0e081807f01fa17a41c0c6c90c450dfe32593f286e7040c4da861b0d920b0c39883bf0ab64fca1b1c103162d0d860e3806485df154c2d98472849f359c35541d583aa235a101c203049e380c11a8eea849f08ec12740d7873e0e9402b80d6859f178c1be82ce81b71a4c06d413d827a0bba123c5411a5108be1238360845b0d8c117822d1cf90d8e804823b1cb90d8650481c51425091e0df82468203040403243518d8a16421a1c50d0ff901fe30d834900fd0ce602f867a84f3017c34042678aa6098c0f885b326a1090e1a18017067217742ed82790e921ecc1338a1504860a3c50780830fa90a3e00b851d027a4b441cb82ee84cf0d0c00b83390bba0474196826714da14948bc8e87102a171c00a82c109e1099e00a893905fe04748bc8811211a0ce42ed834304ce005c13c90fb051e079c16882190bee56943c3428f8cf2151c14784cc84cf0cb400b851d027a4b441cb8403002a2e0467e9315066e) (ReplayFast.packedGroup 6 0x97412c8fdf0746063c7ae40339aa636f412c8dc8801b0a7c129801d00660fe400688ac80df095481c806f0a12000c5538ff080df40e412a902d11ea095c0578ff08037417424a904300de006c08a8117092e37bc12a864f21ce40cc12c91531e2501be24a9043016201bc24a90431bde09542458497016640cc12c82571e263ff404b80550e0902ce24b848b02e212546f790e7132a3f4c09981891ee901be24a817104aa122c24b84a9016640cc873806e816737bc12a825904ae3c4c7fe809723ae53041d18f1e816300cc24a82550916125c05980b1206502ce00f8def04aa096412b8f131ffa475c1b79214812b000424a800101660954290842d085202dc0018f17206a096412d9047085a10a4800894120da187c83f83c9012a51f44bf409588420fcc224809505f502ce290842d085202dc059842104aa125483080b507f2005c1f940b5806600c41b6825301ba050a059c4951be900062128429085a00047e28fbf21a2005ca624001800209542908917084a18747d38fc3047a02d2000c429000202cc30e8fa48167095405940018562122412a80010b3e166c2c180c51f320304118861d1f51031612a80c1046a08f430e8f94818301dc0c786eb225e000c6a28ecd227a031476740018b2a166c1b2809d04aa00046be8f250222568424483a3018a2252000c36507a603042e1861d1e4603fc00080f70826489207fc25504b2097479085091e39030624485950b360d9404e82552b42030432a8111074618740a680c5853e078a060c2552b4205d41e9836501825314afd80ff018a0a7c9cb825281ff480497640c58c3a0532060c40f2af902de24a80c4816b02d476b91d71f6a0f4c7e183c905f502d612a825d04b23e4c2848fa2816702cc7d0850900063e4412e8ed48167095412c82571daa3e44057c055016d029e1e480fe812b10a421684212aa646ac04a8235238a3e6c24a9024812b3f1c24a907e812306b40898142811f19cc9e1408d886606c2043ca8b01222a042ee8087011a29bc34685050dba1ed404a808f14b1025607e86d1011a29bc3468a8b01222a042ee85050dba1ed404380950faa0cb40368a66812b12943bc408795160234537868d1432178404a8a59293a021c3d787a9015e102204ac09501222a0204aca8b143217840468a6f0d1a15540fa8505111627749018a67023e1112049c5b313bd02360468a8f041a03f2046c08d012300d407e408d802e29643448a810bc6023450c85110dba1ed4047c2b70146299a046ca81002e296434481f5011a0b440fa85e30ef2046c28a82e2811b005c52c90eb023501fe344839480df137c187404d80fe0234026895b02fa204c3d2806f02ae2602037c7a500de01fc046804d12b6178c04a808f097224f41bc840a80df01fc046804d12b601bc00a811d02aa26cc46a80b301250136046807f00de047402680c0811b01fc037811d012202344ac409180fe01bc00a815511aa024c037811d0d02204c3df8091012a4a2400b899a8127004c4c0407f816a01fc4e6803504c101fe037811d00fe023615687f480ff01bc00a81df045a101c33a868b01220254049807f011a27544ab83190bbe204c2eb87bf0aa218cc84a8991058209241a18974811b01bc00a8675023a025404780930ca615649518807058202341fb9037014e3c62046c5e90ab201445ae92a30ca601bc00a8675023a023404a8093058246d448a941b03ae40da03fc06f002a077c116840700fe154431386350672204c87d87bf039a539495141cd8122025400b89912512137c4ba407f80de00540ef822d080e025404985d70bb217842fa807f13aa23340e68813063107362f58091012a1efc196801713224a2495f8975039a26aa03fc5eb00de0054046855925462d7402880c300fd08b605a8095012650a44ea803504a1077e0ef806f042f00540fdc03500f5077e0ef840702fa204c3f9806f002a025404989cd0aae0d0453e85d883bf01bca45801482fb01bc08e868082e70b8496c4157812a023c2f187c2826b138c01340c98a9e07ba060d07b13b2256205ac919026a22e406080b5002e240c282868d00de032402f85e1167504d60608017120605cc47f8013019102d605a8907006a04d205ac1e7016a04d648681f1111902d6037951d11fe2a7405a40c9802a01ba060c06f00d6079c064881300de45a406040c991fa57dc48c40c18d02017c46f40b58382215a037c0b500de215c0ab84af0382241a037c0b500de12ac145406f816a030446f806f117207ec39340c182ae0c144898156816b02d403780c1038a2322060c0b500de055c0df84c9109d02d605a81c5037e227c09a8848816b07b415480c10122023c049825f0eaa1ca40e281bf0db202d44778853097a239a060c0c103ce055c03780930d9a032448985e9254649b461a83050aba42a44c282f3045a0cd2064c0c103ea07b445140c180de030410080c9037e05f2064c15700de025404784c3060a50942658d971fe63bc48a2835f0dc2085c494888b00cd030606081570552244c01a830511550306048808f0126097c06087510eaa18c4875872901920b440e286d9023e410401a92d100c902d615d808f01260aa40f680c080df055c25481df00de02d4a5c8173131a240c0e38866816b055c05a86c71126077c03794b90122023c36c81730e4e)) (q (ReplayFast.packedGroup 6 0x8c32586432ab20214360834500a1021619695590ca60b7c2f8803f006a3f64028cb05038d008e09a81fb002a17c401f86c9065a00d4a7182d70096186c870947f004601443048f7b219e24948568b0502de06c2028d0e1010a1682011c6c903f60b5c870861b0cde012c2f8803f08ee088402894e3065a194c3609069150e008c0dc8925138646d407b831b04ed04d632982df0d9204d40e6865305be1b24325864303ae4eec27286c083af17c4321832d0c9655640eb843f0ab2156c3248345002224942088185165e0a320ebc6c90c461afc48d86bc83a31a2ca8b41cd8fe228d418e9318838f02fc28f4007800e071c01b413f801e0cbc196852902f60c7c8f882a7039a2a1c09f8521180a197c8788835107a1c943c28195069e05120e6c68110261c944378195025201d209fc00f150e00dc602865f027e051465481c529e104fe0ca813f0e521e0ca6841c7950e0bdc10881c5173506c6563856f043d06362ef80e481ff5214940842d06620aec3c2876d0dce0d3c94890df01e2067c07f411780be045a08ac6cd03c9032e0e28074817300d4057c11500e901ee0fa80ae80eb01d455d80cb1816063403d8015182101ee03a80b91576032c03d8c0a80eb06c460880b91826019403a8c0d038e14946038abb101a204c00b8bf92bee303a0e3c1b11822304c03a8c0d157616dc3978e86819707c406541b1817220b403240cb80ea303406585b31575032e607907b0fc2177434582c701732aec01a8c0b03e212bc60880b9172609e440987df006a302c03a8c0d0b5e032a05cc4af182200d46058075042a303203ac075182202e401a8820819741ec6074075817213245168667098a2fa4607803518162aec47980750b7e07c483d87e70e82090410581b0817302e43ba8341120202e44da8c0b1726005415d8c110ae2303c2f585ed17f22cc406581f5099607a497540b9981e304c344800f038e2cc42f080b9276e30420e3cc13039a074460585550172071c0eb40b981722aea0ebcb351821074648082fe839b24042ee82ff1815071e0f88aba8173304c344800f2c06071c59881ed0bc2277405c871b060a2e4a0e3c4b317d2240417f8c0b0b7e071a0d8cc0f0cd619444808be90362302c0e3844b0fa21c6c66941c7801e27ba0d8c5e90ab24f0c02883bb133210020c6c035096e01eca1641898b6627ba065c68b16a6032c0078361141e1b74875942100b22982065c2bb05a600546088bf91662016460581f525d612cc0f4405983f6055c364805906e2005433782d70d0e032c57a826d1569032e0fd80150cde1b2416b8687031a06245438007006a01641b881b102ae003c484821103ce2f0c5119404810304742dc8a8680b306c40fd85e90ca616042bc93370c92190cae0805901021b2406e80cb0a86492c00a82d70d0e02d2040c5e90b024cdc2bc8fd1138a015432986490c860164ae081fb038e061c0648080838f0b5c2b541b9ab821b2407189a90c460a5c35f41b18bd219bc85686530b0215e43249594835b25ac311418d8bd2259c36482f3031306344da417d819646aca844081806a1b242f4866f00f6119499387f1057e4c644da8611035e0c740718b8f030a06e400a866f0d920b5c34380fd010200dc4b5816e82af00d403d8015095612a407e414da16a212c2c0405980b22ed2099d0210c5239b200dc0170035046e13c881300be1ff4a0f868d0005045e59d86250c62456a08ac1c500c9042632988e8809b01340844111809a48a201ec04d0079038602680e081ff013413740db809a11f2062c04d25f103060268706817b01348ab40b7809a445a05ace1b02f2021a059c9eb008d02c61178155131d02be2f282ea814f1b1c3328651048d027687086650ca241a43ba86090b464eaa04ac1d120d101be03781c1037e3052037c829145d011622a94ff28910036001800d008a018403784b319d217b45bb81f50bd6324c67784a70ba232e2037c003001a011403084b319d2129c25689a10ae22a1c67785dd2136003c3d787e301262bfa022c035008a31745f58c57038e12dc0234045806a12cc850403f8d921844159862280675474659400d801a00cc08e801506821dd401f86d701b65054a5f8b74807f2dc460b8ce519ce4ea457d865b0bc22034107867c806700cc2248035104d00ce006821700370804035400d8cf200541968b2902060b041a086710f6e4c54aa84003801a000c679400d801a547465d400d801a129c62f400d9602000c67985c10d02204c3ef800d19d607c483d8cf0801b307401a81c519c5000e00184b7006a338c53881c71839000e6758003095232ea001c46f000608ac006400388de000a006cb010d9a12cc62f837b0b7e01140938a71001a224c5e6400d960216fc0f8857d19e1000e65d8129045633cc00a890500be050438e867b0d1e2cdc40940018002025430e849708521084212801b092a0954037800d000600cc01f848b12e500fe29084210852109400d849500de09540068003006605c401f85a90c320274a898115028628943bf409d85ce08240a9877f028500fe21485210842109400d849504aa01bc006800310ca01cc5918941017a0dac38182d3007e02748149045014e40fa01fcf151dfe3c3c01f83c92425027629084210852109400d836b02260db4324849504aa00340018033013a) (q (ReplayFast.packedGroup 6 0x1954958407980b601e4040806680f300d4004c05b023a02140338009001e022403c801311f501e604280670012003c02d809104f2204c87d88ed00fe4b4408f807905a102264e5832b01b1002602d8089010a019c1ba809104f207ec409881121f61ff48468b73011e027c2f0951d1686100c13892370a42223c004409f80ce2d34a8e82fb18a207b488692d08123005402d408f98f617845a84089810a001c033408580b60dd400a82791026205404286dd0dea177459b801318a1021602d8081abe603aa03fc50b168d01e60f680ea80e3143c072405b80b631741ba8125006a019c0388b4f0bca07d4282888b13ba314c09184bd010d01c602d8c5d024a0cb440f8c5308b200d4033837518f217743b2405b80b62d3c1ba8079006a319c0388bab0576005c62385e70382021c27584ab18a501c65fa805b169e01e40fd82fb03da31f403f807080f3016c5a7837500ce222c629845f0a2a4fb42888071802e311a02dcc79000e019c00b8c470bbe0dd428886dd0f6a0adc0518c5280a3547402880ae80af09e4409800f0ffa1a3c08b4055942a178453f4051a902005201fc8450d1e099a018c68d09b5002696884ab156217bc21b812b0a3a00241cb813c805f4af406b402d800e1b342f48059022a00bc01680dd035a00c43bf402d805e001c02c8017005900be08a86cd0966001c2f486b300b200d40be802f005a47040b1926b007d00b601680350b9900fe36680350bd2115451b9544805b1b3401a8115112622ac08a86cd0966224c01a80b3022a1b342f480070cd612cc0168059007e470444989130d660224aa9805100ae4954a21805b138a00d451b894300aa12a4976839b248201c42dc8777026609f42c6885080e300d4430405b807e001c2f486cd022a224c335955312261acc028805900ae00d4254800f054e194c2bc938906e2544c181832f052e06b42fa88611476068c03a87430291015e3298559080216a2028c65305d212844b38599125900fe259800700b217a43668623086a00d401f805100ae105c23f923d01d2185202bc4b7007e014400380590bd21b34311858116ba15e47e881a10c92190c3bf945480a31aa400385e90d661b3402c8623086a00bc01881bc807f17a4003802d0d661b3402c862326ca1a0c08a802f00620fac0d0803f0b0215e47e889c500aa07bc20f403f87d610d4329839b288654cc3bf8615138a050c0684031800e17a4359865326f24a8c2ac839b03fe100410e402f800e17a40179379254612a4884402f800e01642f486cd0c4610d401a923d0c2900b600f910b2ada1b14ab5400788ee00d4329832d004600b401780070c8e192c16082c929c60c1c3ff838b02721332003c007065a3f640178653006a11dc011802d0be20bfc57284330a8a24940de801708ca2fb4a6a84f9138e061418887ff01121c02017c023005e194c23b832d005a00c4325855915c900c619684770be215ec17f9315044632947db402d8136006401680d31a4202a2017c007004600bc25b85f1091a12d40bb808f2abe0054543807907d61dfca77844101c60aac150402f896e001c01180350be200bc247848d0922121c25a84ab011e00c40ba830912720b040da914f002200fc2c08169032e0ad4492853700a2015c14881871f121b8a02bc2c1229e02ec86e8841013e04fa028c11d01022c7a01fc65308ee17c41608939125a156c19e8007004600d45978883057a1c8a018c32d1212234c0bc81fd021e4fec782402f896e001c01a85f1091e1244255802f021205d4296819c805f001c2488179000e12340478023096e001c290832d006a0c2421d832f006e20c458481c51591001e23b85f10ca6001c49c82c1125a156c2ac8031165e510c01784b524a900be01784b324a900c623b832d0ca617c400382c1127224b42ac8ae50ab6192401a8013001e19dc01189ad0b020dc4018814d00a2015c1cd805b017201c496694d90946536c492813b12260b9c0428335014a10d40cb8091008e00fc49a8a5715122a142ef875e814b024453b818d14a5024609393ef13461eec38b8165046a08ec79f4085935a00d445580b3154200fc10c4071935a4952028c5f1000e26b449c865308ee0b0449685590ab6271492a9442806317c42c085590ab609ec92a805728862712003c32d08ee001c9728225219e0bfa003c01500460cb423b85f1000e4a8c4d690670b02192432586430ab600c4159814d24aa128c70b897b096e05c45438909015a01c2018c32d04e609ec92a824d00ae128c70b88c4800f005401185f1000e1f2c17f8031019a037412682a100a2156c1a88f8929c501463e581fd002a008c19685f112aa2cbc45a886b014a044c08686cd2a320c2422484d7016900c60118015000e1f2c17f80270be2014417c82690d361b341848a870062186416c807880630c2401a85f1006255b423387ff09e63da4042856a80a31f2c17f81fd00460cb423b80350be2194c4ae80a90c9a191c32582c92ada0d44a7187ff244207cc25180511c2e51c4193400783fa0cb423b80350ca60acc132895d0c9a191c32594e3026a02a41ae84a31c2e0c9c048953f096e001a054c95d0c96191c05489c2826b0cb432b82ff0153232c45a408580620d449b1818680a3509c054403f840616e40c789a280470cb401a85f10ca61b2401f82df026a) (ReplayFast.packedGroup 6 0x2402d83fb0002009432986510caa00bc6e4854b083213346a9815b007a2ab412a825d079e366a01ec0251b9208dc0298d9a805f112c32886550ca61a7c35087b100120f1c266815b000212440128697089a103c20c80670c4637346c28df71242108c6f28283034e00f40298da08003000402680250d42194c31d86410d46194432a863f00860e7c3c0840f089613cc090835d237200bc00e8b1280870134000805d00c2010c32a86530012112c1e483c5004a1a5c34f80630c4637cc1148231046e36ccaf58da080c700946e640438002002402e804d00c218ec32886550c7e048426681750086489407b83c90e89010e02680010ca2195426681750012017403083c90d421a8c34b869f05fa010c0cf80010ca21954266815b009a18fc31d8121092a002402e80610792018c03b86eb0e123d846c24063809a000431f863b0ca2195409084950012017403083c91b0a0004026800900ba01841e48f63228e063c6ab802508263734021819f00ba03b40318231046e3684329918d03aa36946d8842510b9018601286530c76194432a863f1b8e01842258121099a12540ad81751b0235ac7b190c30de2063c0a891591aa236640ea8dac80c318ec32886550c7e018409084cd244a05d407b95e11ad50186328955a80870004004804d00ba194c31d86510caa18fc0218d83092a04840348df0808737e40128dcb0012194c32a83c7079208f46f88de9121e0d741cf8d55257a0fec0b080728003013402e80250d2e1a7c22883d307b2188c0008dcb1bd237e493b823d0de61d8442180251b9601844158de28003009434f86970c460f641e984510782210c09d80610002371c6e48dc506a610a41d7915501da06ac0318025051201b46db82e9299d000603180ef000210a403c8deb1bca48cc0d58283008501e6214823d00f2377c91991d324ed01e621480ef03560a0c070400181de018c6f38df31bc249dc0d582830dde228400080bc80c356ec8fb404d80ba01e46ec806108a200946e180630d2e1a7c1e986231bb63754010823d085247dc0268dd080c301e402e86530caa0024030844b073e374c1e284951ba9018600486a10ca61a8c34b86510caa1a7c097816b092a093c6ea83c51ba60e7c0c7806080f3210c1e9800900ba25dc42183d300ba009435086530d461a5c32a869f1afa370c6e9890f06ba0e7c95e8d4d0c720fec6ca824f046e09740af40738216367a034c3c508960e7c6f4405d80d234ec32986510caa210c1d583d30012017422584b1073e34d469784e7061a017c13c8799079501761e98d1f0ca219542668d2f02b60f4c0d480251a5a05d468e80f11ec21c443b0911d004a34b434b869f0c4634f403985830c1a167c693805d0502574c89e82af1a4a34ac12a929c80e734f43298651082901a669d80251a5a1a5c32886550d3e07e424a8d3700d210a403984cd078211441ec86231a7a34d4010923323ee1e5c6988283035603c406040738ca61954227844b00120e7c023c0471a7901b601281ab018a02f41418da680cf009407780e71a9501760128235046634b2029c05d004a194c35186550d3e08042c89279074e106402940619ba610646a6405b80e609ac023c0471c4234da023c3c3078e34d2021c797018100960128043028e194418486530caa08046ca8b0f10f6076c028948f04360cc46e840258c7619043288025052e0a54aa84025808625aa004c009095e002402d8025060a02ca012c025008e580c004405b8012041c012804797e20714631403f8ffa1a5441a80fe804b0bec01280610b06002403f82bb007e1dc43f494b12ad2103402d403f804a01fc00490fb04c6016a012c0610cbe00fc03c8009005a019c17d85b3008e002417d802d00ce1b340128375060227bc0a5832d002e01f40368c5b18ca31442928b370d61011e004802d00ce0bec2d986cd00c200fc03c802506ea17dc180814b065a01f40238c6480ff01e45d4818901e50186004805b00c231ec03c83750bba1ebc3f1809305f5011e0e0807e807f0024016806100f2019c042837505f60bbc5a888bb0b66002418081f10402205c366803f1642020402381231e9900fe0f8803f04220244838929701120562048c3310576197c2a992f721de20d441b81f703d615a487d880b0ee61fac2c7934b020a0b741ad815d03360442047c6950eda1ff441a87710cbe154c396948526960b745ac8089820a17fc2fe815d01b5021603c8375165a021403382ef05f5021601680088103224c004407f9126011a030c009005a018203cc07909fa002432886cd110229ec00b8b0a80f30bec004802d00ce40c43f387570a2206442828be7002e2faa02dc02d00cd009635386a5001201e4012807f0d4a002435393fd168207d42ed837500b6222c4ee8c3d0246130c023402581020bec03f839d0aca080435386a50bb6002432883750dba0c044ee90eb0b66047c13182cb0c6a0ae4901837106fa02240428293076201fc35386a50bb62c845a18b4b01864ffc012831681130df403f82fb001212a45a182a900e902161fd8009010a3f9c1fe8f831ddd02163528651163210bc93786670cd60762040c3fb00b501fe35380090d4a57e203cccd100cd016e0048afd097623b2004c05b001201e418a83750aca005413c88130ffa176c37a814b0bba1b4428d8b3718a2)))) (q (q (ReplayFast.packedGroup 6 0x2960088854814300443bc409f80220512049c011258902460088a9a811f00445ff408d80222e72045c01112c5022600888f6810b00444db4083802226f2040c011123d01fe0088c2480fb0044644407980222eda03bc01116bd01ce0088c0280df004464e406d8022257a035c011186d017e0088d0280af00445e1405580222db2028c01116fd010e0088b3c807300445c840338022236a017c01117a500a60088cae804f0044683401d80222f9200dc01119b100560088af48027004461b8011294252040088be30026335450b88c70ed61ee40e28d03041a1f54001401380221294a504011aa3a004c00d8011008602ba008c0150582004c003801104f2204c87d80f516a6079c168811f26b23f44321855d026e2a5c3548b128023005400d8013023a001c00880f503ce4cdc7e88057022e242c18582988023004400a801d002e046a00ec0130036010c007401b806a004e00d8029002600440138014803700a400e8013023a006ca0f802f0066048c25580548067004c00e811d22f2204c87d82d1094a3262017c1c5076d00a600e801b0a0a000c00b84a51781009e13c881500362d6c3a986dc803b0474008802700a2004c045811d003633348bc801d283d009e0098586803b006c5b3820f00e9004e08e80110026006c014808b1999004e00d8013003a00a4664401d8026006c23786fe8027004c368811d22f2204c87d832d008200f440f84fd0072079c00a811705a204a488d4013803a005408e801305b5007608e91791022423440a86590022006c5ad832d002a0b0400e80032b4a13c42e38930803b0054285811d00da007419782c1065a45e440d87d90876453c019814f0b3214842a4401d802a017c036801700d60b0449c811d22f2204484690ff0a4219dc2328033005e4b34013801d077a13cc0bf8bec80bf0054160832d023a45e4408908d0bea200cad2832f000600cc02f806d8382090a02fc2c10876165c8a7405180be085c0378051023a01b41728b1b154a17843a489311026197413c8ab680db017c003806c80df001c02f406d8cb2017c036807301ea079ca8e94ad00de2a62039c051002e13fc001406d8eba014202fc01b15820714028c051002a017c01a82db002a09e440990fb00da01ac0f382d100df048c255833680db010c028c01b16062b0400a805f037e27f425e808b15dd006e00a8073002a01b402f827910261f7c02881e720f6006c643805f2bd10146035801b803619e400a827910261ecc0288009065a01bc01f801700064f7406580a080e7004c00d406f8052006a028c4b50896129c028800f002a017c39b85650e1d006e00d856500de02c200dc4a50036000c282868d002a09e4409806f283a005413c881301061dec03a81bf141d01be258806f09560554080401b8aca006a037c01500db09e440987b321f6017c3e6850f0e3d01a60348087037e30b2034c4b1294d00be017820480cf14ac03a4063a0ae415426a8fcc80c31a9455540018002073202ec001157d016e000824a80a70004496404d80022162023c00105bd01060008896807f00040e7403380024e22017c0012175007e000864e803b007400f8562801b1a2401f4003808e00d40068003005e1324674402f808e0034001802f09922bfa017c04d03e200bc0068003008e12f426388c3197211c4004402f8006013402e8040801b000c0068047095e021a012c37b0011000e01780510006005402e80530326339c08d85e100660092029c01504f200bc028800310261a240238b37196e4adc27e8052806700bc00a805d008e146c0198053800209e4409805100061a2422b8b3700a500be02384bd000200bc00a805f04f2204c17680470a32003444b8a10805f011c01a8047001a12f4536400d837e00bc006805b0246017460b94531579016e0178009008e131402d405d806a011a017c02f094a011a017c04d005e016e0df8c1a805f00040ad8787008e151c0a0805100061a2487b94ad1026079c01c802f0b762cdc1768053912e2d8a017c73f008e00bc02f808b006a32ca026c4af008f011c037403f811e00fa023c4b7008e305460d951d00ea005460c827910261d240098b32808f07146708287002a337c13c88132bee32340218cdb0bba555c57c4011842e0042021c007019217a4147839725a204b44b4404199d21774677403d80020602017d51d1771009608e941f0bbe2d540038c8e8023000402886c9002a0d040a982c1288219c43ba81b506c601ac008835709be02fc873818a8023000428a888107b5000600881c90001004600083df00021a8435186970d3e074c127818f05563532000c011005e000401286a10d2e1a7c3118433089e114402040118c82004435183248023004404c802f0002009434b869f0c46114414f808c8023000401e863d0c76010c2d486410d46011c0088322808f009434b869f0c45010e012869f0d2e188c017844f08a2000421986a10c820a8c020804301360774046878e80871a840008433005e113c22880410c821a8c19140418d760a940f0402f805e00f400480470ca6195401780430082344c0128d2d1a4a08e469e40438ca6195420c839e80831954329839f07f600bc6898d1b004a34b4351869f1a4a09ec020828104fe349c7418d2a807b1234000402f8002123401780090ca619541cf805a805f) (q (ReplayFast.packedGroup 6 0x1b740e5872b0f6a17e42fd80a300da0014015807d065206544ee80490376070c0b340138bba004a006c01d02f6001c034805f0bba024c002832d00460034010803f003e1a5400d85250eda4f3401840218aaa177434a86dd00361db49e68889004100760118005000e01a402f85dd00224ef419683250572024c34a876d059a003600280d7013e0034013401ba846007200ac02f089600bc01a8069000200540028023014a00cc00d80d700ae0074066837d0d120b3c31a92028037001415d803b001a00e400d8027006d00ee0028043013e01d401bc1f5059d00ce03c8029007a221a017c015050a000401182bb005e02f404f802706621b54069402f8002031401d80050d1200bca114015806600dc01a80050002024c00a805f0bc200ee02181c500a100560118825217a27743dc863703ce00540b68478806f001406080370162277201bc001012500ce0028023017a02840698001004e1a24019806900f612d400440338582008c05e809f01a600040138033065e00ec05092c70bd205cc2ce869d0132259c179855900a500ce344800520de00be2f0805e805704a403e40278252006a011c4a9094a01aa010c6df00f1007e013807f001a00ba00ac05503da005200cc1f100d100262df80088007060c00140178a26000a009c503144d001600984a50009004e0548017016500160468017011d000600286c900020064338834703f60d041608d6d0b3a06d400984ed00b500660008005003251cc113401980020014840864700321a9c1ac401980020014364901e8003012c000866f28e5000600280370d9200640988b05001200042f68023008e007ca84862301ee03ec2fa87a100c209140f3802b0042030c02f80690b621f72010c0050d921994343949f091a008427280128057011c2f686c9006e542407b80610f42188c07d8023000a1ae4008831f06361a1c0538021801200841cf88dd00ba4682010c48108fe237200fc6c9122218744d880110d8500060108019160a00dc7c18131005626c402280cf005a19943648687006e00140198003000208040b4821309520024114839f003e394a000c3bf228a0da400040338cca133c10081690426004c019894e8027061c8458119002500ce0ba88aa805700dc00c813100122c1400280c300be016404680690b620304a5f4021806e006458281310d9203ec4d494ff2419006601b86c9004200640158083038a0202015c6650d0e0f7c0bb8a308043008c4314019820625ac00c802b006e26fc0f38207005a055c02f80330112003c34585e1132d007e00f83c7078a3fea00fcff907923ffa009d0e9003d0016364860900ee1f2400285ed0c450016009802b0032081c01080d5018e025c04d807700c600dc22a80050066132c11740138cda025400994730261004e00980092c0603040348063040241a401b94ff01ee3bc47fa85bf017d004e0318037013a030400983110956013203bc07709660a9c0318775065e00dc04383210116017c34585df214a0202043c07700be018c4da87b70c121dd48348297047e4aa499e856104a6080406083551fb901de03b8775123641a203bc063006e03e2031c77500c60a5c04a8077065a22142c98b0480ef1b242f5877500c60a5c30481ac80c717ac3048380806f112c25284af006a01a4031803700ee07d4257820d00fa017c2ee8333000500de257803680c712bc106800300be0f8c257805f006a01a42568531235e002403180c30bea16c41e8406380be00242b2820d235e14c425280030bea030c2d88037089602b4274803d83ea01da01bd2470023028c19685ed0022018c13982a7006e00f4197805f000e02ec0484063806e00f40f3805f000e013603480d10ba202ba01bc449001200f40314011807a017c0268017011e000c043800700d202bc22c80b9001200dc3018011016902e6224804c816b01a41bd80370c01021e2538086809b001c05d804d054e017c01e832f01231a2c04680d100d21b7485287b5056e028c03a4037806e01a2026c05f063e091401e804d000e01a40488003011a072c9e885f507c22fb48f44091809a001c034803d00be0914267809110e60342026c03d009a021e0048063802e000c047805f0d16001c03580690bba1b7487587b500c60194008837b22fd018e03493dd01950136224805f000e01a42aa85dd063e0a7404d8245007a023402f8927253617d45f684510e46211c00183e301a100f6031804d0bda0cb43688041083600f413a9510809b018c2f6832d009a000c01a8069103e0104368803d068a0cfc372824500be113c05c8bed0bea4f843fc87f70f5620e4189807300f2521401440638bda0cb40268003103e1b4401e8035010e037c19f81b3035e06dc18480c901b2018c8f1880505aa02d206cc4ad017103262f6832d009a1b4401e83f4810f021c196804108360d2c160899c810f00d41968345010e164c49240878cde14d2035c4ab019100de2df803680bf01ac02f81bf0962021a02fc05f038a01aa008c0112b7d01a60088068816b004405a40d78022288a069c01113fd021e008808681a30044a7040cd80220662064c01101f900de0088036818b004460240c380222a1a060c011161d02fe0088a6a817b00444fc40bb8022207205cc01109cd02ce00888c28163004441940ad80220dda054c01110e9) (ReplayFast.packedGroup 3 0x1625980008007159ca024001802a0004003806900be177404980050016003436e87b50046004474b8013003e019416093bd056e24bc00180ab00dd004e034805f0bba07140028075013e4f62006c0170081002e1968013007e003400580c4801b0cb4009803f00d5002e0098005000e01a402f85dd003a05ec196803f0126208c3de801b015e004c008800d058224bc1228005000e01a402f85dd003a05ec196803f039617ec2aa929b07ca024c41187bd04aa002c29585270d5e021485280f1016e0064468401b80ce01fa009c011001a0b044978245003a05ec003806900be1774049800504aa004c01480730d2a))) (q (ReplayFast.packedGroup 2 0x8c03a8ac50bba143c0948012802f00240274015802a00345194015802a112c0ad898e802b008c6158075024e2ff428681d0802718bc9ec40018002005c00a801280030c1400040178cd2000200ac6cd0001004e3438000800715a400140118002032c2578064801b12dc000400b805a0002003c4af0001) (q (ReplayFast.packedGroup 1 0x9400980010252000c03840018046003c9c280710dee0aec38780011565004e0118025001e005a004c02300ea00540098005004a00240d24013802a) (ReplayFast.packedGroup 0 0xa002c0008009000e00345394001800e008c0088023001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36415 : (runProg 6 (evenMask 217) (s36415,get4 s36415 0) p36415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7551,(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4764 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1942,(R (R Z5604 u96 96) u117 117),Z1942,Z1942⟩,⟨(R Z2848 u56 56),Z6715,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z178,Z4046,Z178,Z178⟩,⟨(R u7 Z1135 7),Z4892,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2175 108),Z5710,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6830,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4432 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5171 u84 84),Z1392,Z1392⟩,⟨(R u62 Z2354 62),Z5846,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z6979,Z3385,Z3385⟩⟩,⟨⟨Z638,(R Z4575 u117 117),Z638,Z638⟩,⟨Z1735,Z5297,Z1735,Z1735⟩,⟨(R Z2612 u116 116),Z6202,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3616,(R Z7170 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7610 u116 116),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z4803,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z5633 u96 96),Z1977,Z1977⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6741,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4164 u84 84),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u71 Z1172 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2234 107),(R Z5739 u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3205 126),(R Z6861 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4466 u96 96),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u93 Z1490 93),Z5210,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2401,Z5963,Z2401,Z2401⟩,⟨Z3447,Z7041,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1760,Z5444,Z1760,Z1760⟩,⟨Z2659,(R Z6394 u116 116),Z2659,Z2659⟩,⟨Z3668,Z7231,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,(R Z7710 u116 116),(R u1 Z41 1)⟩,⟨(R Z994 u28 28),Z4841,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2023 71),Z5657,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6768,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4211,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5121 u84 84) u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2283 108),(R Z5770 u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3260 u125 125),Z6894,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z518 u43 43),Z4508,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1592 93),Z5247,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2444 107),Z6030,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3515,Z7083,Z3515,Z3515⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4671,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1818,(R Z5469 u117 117),Z1818,Z1818⟩,⟨Z2686,Z6490,Z2686,Z2686⟩,⟨Z3737,Z7280,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,Z4010,(R Z7753 u28 28),Z88⟩,⟨(R Z1101 u30 30),Z4862,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),Z5687,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z6808 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4322,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R Z5142 u84 84),Z1369,Z1369⟩,⟨Z2322,Z5821,Z2322,Z2322⟩,⟨Z3328,(R Z6922 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z551 16),Z4547,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1694 65),Z5267,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6115,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7116 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6574,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R Z7510 u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R Z7576 u116 116),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4771 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),(R Z5610 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2856 120),Z6720,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4132 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1143 7),Z4897,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5715,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6838,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4444 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5177 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2362 62),Z5855,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,(R Z6994 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4584,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1744,Z5302,Z1744,Z1744⟩,⟨Z2623,(R Z6254 u28 28),Z2623,Z2623⟩,⟨Z3633,Z7185,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7636,(R u65 Z28 65)⟩,⟨Z969,(R Z4826 u96 96),Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z5638 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6748,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z285,(R Z4172 u84 84),Z285,Z285⟩,⟨Z1193,(R Z5090 u84 84),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5746,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3209 126),Z6871,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4475,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5218 u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2423 u43 43),Z5979,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3456,Z7047,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),Z4650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,(R Z5450 u117 117),Z1764,Z1764⟩,⟨(R Z2663 u116 116),(R Z6410 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3675,(R Z7246 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3979 u84 84),(R Z7732 u116 116),(R u1 Z45 1)⟩,⟨Z1046,(R Z4845 u117 117),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5662,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2961 121),Z6773,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5126 u84 84) u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2287 108),(R Z5775 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6900,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4516,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1598,Z5252,Z1598,Z1598⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6046,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3524,Z7088,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z778 16),Z4676,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1834,Z5482,Z1834,Z1834⟩,⟨Z2729,Z6506,Z2729,Z2729⟩,⟨Z3752,(R Z7322 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,Z7797,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z4867,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5692,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6812,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4332,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1375,(R Z5147 u84 84),Z1375,Z1375⟩,⟨Z2330,Z5826,Z2330,Z2330⟩,⟨Z3341,Z6926,Z3341,Z3341⟩⟩,⟨⟨Z575,Z4560,Z575,Z575⟩,⟨(R u65 Z1701 65),Z5272,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2573,Z6134,Z2573,Z2573⟩,⟨Z3568,(R Z7130 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u26 Z866 26),Z4731,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1894,(R Z5588 u96 96),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6618,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3786,(R Z7520 u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7588 u28 28),(R u1 Z16 1)⟩,⟨Z926,Z4776,Z926,Z926⟩,⟨(R u104 Z1952 104),(R Z5615 u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2860 120),Z6725,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5058 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5728 u117 117),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3182 62),(R Z6842 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4450 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5182 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5862,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3428,(R Z7014 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4627,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1751,Z5312,Z1751,Z1751⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,⟨Z3645,Z7208,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7665 u116 116),(R u65 Z32 65)⟩,⟨Z976,(R Z4831 u96 96),Z976,Z976⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5643 u96 96) u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2944 57),Z6755,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4184 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1207 u56 56),(R Z5097 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5761,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3232 u64 64),Z6885,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4488,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1560,(R Z5237 u96 96),Z1560,Z1560⟩,⟨(R u107 Z2433 107),Z5994,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),(R Z4658 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5457,Z1788,Z1788⟩,⟨Z2669,Z6426,Z2669,Z2669⟩,⟨Z3707,Z7262,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R (R Z7739 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R u93 Z1060 93),Z4851,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5668 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4235,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5131 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2300,Z5781,Z2300,Z2300⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6906,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z531,Z4527,Z531,Z531⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨Z2507,Z6070,Z2507,Z2507⟩,⟨Z3530,(R Z7097 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),Z4687,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,(R Z5490 u117 117),Z1848,Z1848⟩,⟨Z2740,(R Z6534 u28 28),Z2740,Z2740⟩,⟨Z3757,Z7367,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4027,(R Z7815 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,Z4882,Z1123,Z1123⟩,⟨Z2145,Z5697,Z2145,Z2145⟩,⟨(R u121 Z3057 121),Z6818,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4351,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1379,(R Z5152 u84 84),Z1379,Z1379⟩,⟨Z2339,(R Z5834 u117 117),Z2339,Z2339⟩,⟨Z3355,(R Z6949 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u108 Z582 108),Z4564,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1712,Z5286,Z1712,Z1712⟩,⟨(R Z2582 u58 58),Z6158,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3574,Z7145,Z3574,Z3574⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4755 u84 84) u96 96),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1919,(R Z5593 u96 96),Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z6642,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,(R Z7524 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7594 u28 28),(R u65 Z20 65)⟩,⟨Z943,Z4782,Z943,Z943⟩,⟨(R u104 Z1963 104),(R (R Z5628 u96 96) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6735,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5063 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2226 107),Z5733,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3201 126),Z6848,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4455 u96 96) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1481 93),(R (R Z5188 u84 84) u117 117),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2386 126),(R Z5947 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7025 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4632,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1756,(R (R Z5439 u96 96) u117 117),Z1756,Z1756⟩,⟨Z2655,Z6370,Z2655,Z2655⟩,⟨Z3658,(R Z7225 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7690 u28 28),(R u1 Z36 1)⟩,⟨Z983,(R Z4836 u96 96),Z983,Z983⟩,⟨(R u71 Z2018 71),(R (R Z5649 u96 96) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6761,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4203 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R (R Z5115 u84 84) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2279 108),Z5766,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3255,Z6890,Z3255,Z3255⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4496,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1578,(R Z5242 u96 96),Z1578,Z1578⟩,⟨(R u107 Z2439 107),Z6006,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩,⟨⟨(R Z754 u80 80),Z4666,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1799 107),Z5465,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2676,(R Z6454 u28 28),Z2676,Z2676⟩,⟨Z3713,Z7272,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R (R Z7746 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1079,Z4857,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5681,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),(R Z6804 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4247,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1359,(R Z5136 u84 84),Z1359,Z1359⟩,⟨Z2316,Z5788,Z2316,Z2316⟩,⟨Z3322,(R Z6915 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z540,Z4535,Z540,Z540⟩,⟨(R u1 Z1672 1),Z5262,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6098,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R Z7105 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R Z4695 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5495 u117 117),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2745,(R Z6558 u28 28),Z2745,Z2745⟩,⟨Z3762,(R Z7499 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4036 u117 117),Z7822,Z163⟩,⟨Z1127,Z4887,Z1127,Z1127⟩,⟨(R Z2161 u58 58),(R Z5703 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4422 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,(R Z5165 u84 84),Z1388,Z1388⟩,⟨(R Z2346 u125 125),Z5841,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,Z6964,Z3373,Z3373⟩⟩,⟨⟨(R Z593 u80 80),Z4570,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1724,Z5292,Z1724,Z1724⟩,⟨(R Z2607 u116 116),Z6182,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3610,(R Z7156 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z887,(R Z4760 u84 84),Z887,Z887⟩,⟨(R Z1923 u117 117),(R Z5598 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2839,(R Z6702 u116 116),Z2839,Z2839⟩,⟨Z3808,Z7539,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R Z7566 u116 116),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z4766 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1943,(R Z5606 u96 96),Z1943,Z1943⟩,⟨(R Z2849 u56 56),Z6717,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4123 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1137 7),Z4893,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2177 108),Z5711,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3107 108),Z6831,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4439 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5172 u84 84),Z1393,Z1393⟩,⟨(R u62 Z2356 62),(R Z5848 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,(R Z6980 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u93 Z641 93),(R Z4576 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1739,Z5298,Z1739,Z1739⟩,⟨Z2613,Z6222,Z2613,Z2613⟩,⟨Z3618,(R Z7172 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7616 u116 116),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4806,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5634 u96 96) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6742,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4167 u84 84),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u71 Z1174 71),(R Z5071 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2241 107),Z5741,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3206 126),Z6862,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4467 u96 96),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5212,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2403,Z5966,Z2403,Z2403⟩,⟨Z3449,Z7042,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),Z4646,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,Z5447,Z1761,Z1761⟩,⟨(R Z2660 u116 116),Z6398,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3670,Z7232,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3935,Z7712,(R u1 Z42 1)⟩,⟨(R Z996 u28 28),Z4842,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5658,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2955 121),(R Z6769 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4212,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R (R Z5122 u84 84) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2284 108),Z5772,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3261 u125 125),Z6895,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z519 u43 43),Z4510,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1594 93),Z5248,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2446 107),Z6031,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3517,Z7084,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4672,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R Z2689 u56 56),(R Z6494 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3738,(R Z7281 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),Z4863,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),Z5688,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6809,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4324,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,(R Z5143 u84 84),Z1370,Z1370⟩,⟨Z2323,Z5822,Z2323,Z2323⟩,⟨Z3333,Z6923,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z557 16),Z4548,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1695 65),Z5269,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z6118,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3563,Z7121,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),Z4707,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5504 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2789 62),Z6590,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3780,(R Z7512 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨Z917,Z4772,Z917,Z917⟩,⟨Z1949,(R Z5611 u96 96),Z1949,Z1949⟩,⟨(R u120 Z2857 120),(R Z6721 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4138 u84 84) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1145 7),(R Z4899 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5716,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4446 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5178 u84 84),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5856,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3424,(R (R Z6999 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4622,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1746,(R Z5303 u117 117),Z1746,Z1746⟩,⟨Z2629,Z6262,Z2629,Z2629⟩,⟨Z3635,Z7203,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7641 u116 116),(R u65 Z29 65)⟩,⟨Z971,(R Z4827 u96 96),Z971,Z971⟩,⟨(R u7 Z1996 7),(R (R Z5639 u96 96) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,(R (R Z4176 u84 84) u117 117),Z289,Z289⟩,⟨Z1194,(R Z5092 u84 84),Z1194,Z1194⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5748 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6872 u116 116),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z470,Z4476,Z470,Z470⟩,⟨(R (R u93 Z1499 93) u125 125),Z5220,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2427 u43 43),Z5982,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3458,(R Z7051 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),Z4651,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨(R Z2664 u116 116),(R Z6411 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3677,(R Z7249 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u84 84),(R Z7733 u28 28),(R u65 Z62 65)⟩,⟨(R Z1049 u29 29),Z4847,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5665,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2962 121),Z6793,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4228,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5127 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2288 108),Z5777,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3293 126),Z6903,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z525,Z4523,Z525,Z525⟩,⟨(R Z1604 u96 96),Z5253,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6058,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3525,Z7092,Z3525,Z3525⟩⟩,⟨⟨(R u16 Z783 16),(R Z4678 u117 117),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5483,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2731,Z6522,Z2731,Z2731⟩,⟨Z3753,Z7340,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,Z7800,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,Z4876,Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z6815,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4339,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,(R Z5149 u84 84),Z1376,Z1376⟩,⟨Z2332,Z5827,Z2332,Z2332⟩,⟨Z3351,Z6946,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z576 108),Z4561,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1703 65),(R Z5273 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6138,Z2576,Z2576⟩,⟨Z3569,(R Z7134 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z873 26),Z4732,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1897,(R Z5590 u96 96),Z1897,Z1897⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6622 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3787,Z7521,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7589 u28 28),(R u1 Z17 1)⟩,⟨Z938,Z4777,Z938,Z938⟩,⟨(R u104 Z1954 104),(R Z5616 u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2869,Z6728,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5060 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5730,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4451 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1474 93),(R (R Z5183 u84 84) u117 117),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u126 Z2377 126),(R Z5864 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,Z7016,Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4628,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1752,(R Z5433 u96 96),Z1752,Z1752⟩,⟨Z2637,Z6354,Z2637,Z2637⟩,⟨Z3647,Z7209,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7667,(R u65 Z33 65)⟩,⟨Z977,(R Z4832 u96 96),Z977,Z977⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5645 u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2945 57),Z6756,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R Z4185 u84 84),Z296,Z296⟩,⟨(R u120 Z1212 120),(R (R Z5098 u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5762,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3233 u64 64),Z6887,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4490,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1562,(R Z5239 u96 96),Z1562,Z1562⟩,⟨(R u107 Z2434 107),Z5995,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3500,(R Z7058 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),Z5458,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2670,(R Z6442 u116 116),Z2670,Z2670⟩,⟨Z3708,Z7265,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R Z7741 u28 28),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z4852,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5670,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6798,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4236,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5132 u84 84),Z1341,Z1341⟩,⟨Z2304,Z5782,Z2304,Z2304⟩,⟨Z3318,(R Z6907 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z532 107),Z4528,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u1 Z1663 1),Z5258,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6074,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7098,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5492,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2741,(R Z6538 u28 28),Z2741,Z2741⟩,⟨Z3758,Z7377,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4028,(R Z7817 u116 116),Z141⟩,⟨Z1124,Z4883,Z1124,Z1124⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z5698 u117 117),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6819 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4352,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R (R Z5153 u84 84) u117 117),Z1381,Z1381⟩,⟨(R Z2342 u125 125),Z5837,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z6953,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z587 108),Z4566,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1715,Z5287,Z1715,Z1715⟩,⟨(R Z2584 u58 58),(R Z6162 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3575,(R Z7150 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z881 26),(R Z4756 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1920 u117 117),(R (R Z5594 u96 96) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6646 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3803,(R Z7525 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R Z7595 u28 28) u116 116),(R u65 Z21 65)⟩,⟨Z954,(R Z4800 u96 96),Z954,Z954⟩,⟨(R u104 Z1965 104),(R Z5630 u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 Z2913 120),(R Z6738 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5065 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2230 107),(R Z5734 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3202 126),Z6850,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4462 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1484 93),(R (R Z5189 u84 84) u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2388 126),Z5954,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7036 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4635 u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1757,(R Z5441 u96 96),Z1757,Z1757⟩,⟨Z2656,Z6374,Z2656,Z2656⟩,⟨Z3663,Z7226,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7691 u28 28),(R u1 Z37 1)⟩,⟨Z986,(R Z4837 u96 96),Z986,Z986⟩,⟨(R u71 Z2019 71),(R Z5652 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R Z6762 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4205,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5117 u84 84) u96 96),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2280 108),Z5767,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3257,(R Z6891 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z493,(R Z4498 u117 117),Z493,Z493⟩,⟨(R Z1579 u29 29),(R (R Z5243 u96 96) u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2440 107),Z6018,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,Z7062,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4667,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u107 Z1805 107),Z5466,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2680,Z6462,Z2680,Z2680⟩,⟨Z3715,Z7275,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨Z1082,Z4858,Z1082,Z1082⟩,⟨(R Z2105 u43 43),(R Z5683 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3020 57),Z6805,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4248,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5137 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,Z5817,Z2318,Z2318⟩,⟨Z3323,Z6918,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4539 u117 117),Z546,Z546⟩,⟨(R u1 Z1674 1),Z5263,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z6102,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7107,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),(R Z4696 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1857 104),Z5497,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2772,(R (R Z6562 u28 28) u116 116),Z2772,Z2772⟩,⟨Z3763,Z7500,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,Z4042,(R Z7830 u116 116),Z164⟩,⟨Z1128,Z4888,Z1128,Z1128⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z5704 u117 117),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6826,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4424 u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1389,(R Z5166 u84 84),Z1389,Z1389⟩,⟨(R Z2347 u125 125),Z5842,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,(R Z6969 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨Z1726,Z5293,Z1726,Z1726⟩,⟨(R Z2608 u116 116),Z6186,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3611,Z7157,Z3611,Z3611⟩⟩,⟨⟨Z897,(R Z4761 u84 84),Z897,Z897⟩,⟨Z1924,(R Z5601 u96 96),Z1924,Z1924⟩,⟨Z2840,(R Z6710 u116 116),Z2840,Z2840⟩,⟨Z3809,(R Z7544 u116 116),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z7568 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4767 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),(R Z5607 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2850 u56 56),Z6718,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z189,(R Z4124 u84 84),Z189,Z189⟩,⟨(R u7 Z1139 7),(R Z4894 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z5712,Z2187,Z2187⟩,⟨(R u108 Z3116 108),Z6832,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4442 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1430,(R Z5173 u84 84),Z1430,Z1430⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5849 u117 117),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3388,Z6985,Z3388,Z3388⟩⟩,⟨⟨(R u93 Z644 93),Z4582,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1741,(R Z5299 u117 117),Z1741,Z1741⟩,⟨Z2619,(R Z6226 u116 116),Z2619,Z2619⟩,⟨Z3619,Z7179,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,Z7617,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z4807,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5636 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),Z6745,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4168 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1175 71),(R Z5072 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5742,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6867 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4470,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5215,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2404,Z5974,Z2404,Z2404⟩,⟨Z3452,(R Z7043 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),Z4647,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z6402,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3672,Z7241,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R Z7716 u116 116),(R u1 Z43 1)⟩,⟨Z1023,Z4843,Z1023,Z1023⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5659 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2956 121),Z6770,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4225,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2285 108),Z5773,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3263 u125 125),Z6898,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z520,Z4514,Z520,Z520⟩,⟨(R u93 Z1595 93),Z5250,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2451,Z6034,Z2451,Z2451⟩,⟨Z3519,Z7086,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4674,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R Z2692 u56 56),Z6498,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3739,Z7282,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4018,(R (R Z7768 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z4864 u117 117),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5689 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3045 121),Z6810,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,Z4330,Z334,Z334⟩,⟨Z1372,(R (R Z5144 u84 84) u117 117),Z1372,Z1372⟩,⟨Z2325,Z5823,Z2325,Z2325⟩,⟨Z3337,Z6924,Z3337,Z3337⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4551,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z5270,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6122,Z2560,Z2560⟩,⟨Z3564,(R Z7126 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R Z4715 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5508,Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R Z6594 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3782,Z7515,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z7581,(R u1 Z14 1)⟩,⟨Z919,Z4773,Z919,Z919⟩,⟨(R Z1950 u40 40),(R Z5612 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 Z2858 120),Z6723,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z194,(R (R Z4139 u84 84) u96 96),Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z4900 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5725,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4447 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2365 62),(R Z5858 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,Z7002,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z657 14),Z4623,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1749,(R Z5308 u117 117),Z1749,Z1749⟩,⟨Z2632,Z6266,Z2632,Z2632⟩,⟨Z3642,Z7204,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7645 u28 28),(R u65 Z30 65)⟩,⟨Z973,(R Z4828 u96 96),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z5641 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),Z6752,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z292,(R Z4182 u84 84),Z292,Z292⟩,⟨Z1203,(R Z5095 u84 84),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5749 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3211,(R Z6883 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z481,Z4484,Z481,Z481⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5235 u96 96),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u107 Z2428 107),Z5986,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z5453,Z1771,Z1771⟩,⟨Z2665,Z6418,Z2665,Z2665⟩,⟨Z3679,(R (R Z7255 u28 28) u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R Z7734 u28 28),(R u65 Z63 65)⟩,⟨(R u93 Z1051 93),Z4848,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5666,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2963 121),Z6794,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5128 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2294 108),Z5778,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6904,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4524,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u16 Z1614 16),(R Z5254 u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6062 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3527,(R Z7093 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z811,(R Z4679 u117 117),Z811,Z811⟩,⟨(R u104 Z1845 104),Z5487,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2735,(R Z6526 u116 116),Z2735,Z2735⟩,⟨Z3754,(R Z7354 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4023,Z7802,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z4877,Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z5694 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),(R Z6816 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4342,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1377,(R Z5150 u84 84),Z1377,Z1377⟩,⟨Z2334,Z5831,Z2334,Z2334⟩,⟨Z3352,Z6947,Z3352,Z3352⟩⟩,⟨⟨Z580,Z4562,Z580,Z580⟩,⟨(R u65 Z1704 65),Z5275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6139,Z2579,Z2579⟩,⟨Z3570,(R (R Z7135 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u26 Z875 26),(R Z4751 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1899,(R Z5591 u96 96),Z1899,Z1899⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6626,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3789,(R Z7522 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7590 u28 28),(R u1 Z18 1)⟩,⟨Z940,Z4778,Z940,Z940⟩,⟨Z1957,(R Z5625 u96 96),Z1957,Z1957⟩,⟨(R Z2877 u117 117),(R Z6729 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4148 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5061 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5731,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6846 u28 28) u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4452 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1476 93),(R Z5185 u84 84),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2380 126),(R Z5865 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R Z7020 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4630,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1754,(R Z5436 u96 96),Z1754,Z1754⟩,⟨Z2651,(R Z6362 u28 28),Z2651,Z2651⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z7672,(R u65 Z34 65)⟩,⟨Z980,(R Z4833 u96 96),Z980,Z980⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5646 u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2946 57),Z6757,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4187 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1224 120),(R Z5100 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5763,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3234 u64 64),Z6888,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z490 u90 90),Z4491,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1563,(R Z5240 u96 96),Z1563,Z1563⟩,⟨Z2435,Z5998,Z2435,Z2435⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),(R Z4660 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R Z5460 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2674,Z6446,Z2674,Z2674⟩,⟨Z3710,Z7266,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3998 u96 96),(R Z7742 u28 28),(R u65 Z67 65)⟩,⟨Z1076,Z4853,Z1076,Z1076⟩,⟨(R u104 Z2078 104),Z5671,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6799,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4239 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,(R Z5133 u84 84),Z1352,Z1352⟩,⟨Z2310,(R Z5784 u117 117),Z2310,Z2310⟩,⟨Z3319,Z6910,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z535 107),Z4530,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1666 1),Z5260,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3533,Z7100,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),Z4691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1851 104),Z5493,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2743,(R Z6542 u28 28),Z2743,Z2743⟩,⟨Z3759,Z7490,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,Z4030,Z7820,Z161⟩,⟨Z1125,Z4884,Z1125,Z1125⟩,⟨(R (R Z2159 u44 44) u58 58),Z5700,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u121 Z3059 121),Z6821,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4356 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R Z5155 u84 84),Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z5838,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,(R Z6957 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z588 108),Z4567,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1717,(R Z5288 u117 117),Z1717,Z1717⟩,⟨(R Z2585 u58 58),Z6166,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3579,Z7152,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z882 26),(R Z4757 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1921 u117 117),(R Z5596 u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,Z6650,Z2825,Z2825⟩,⟨Z3805,(R (R Z7529 u28 28) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7596 u28 28),(R u65 Z22 65)⟩,⟨Z958,Z4801,Z958,Z958⟩,⟨(R u104 Z1966 104),(R Z5631 u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6739,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5066 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2232 107),Z5736,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3203 126),Z6853,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,(R Z4463 u96 96),Z436,Z436⟩,⟨(R u93 Z1485 93),(R Z5192 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2391 126),Z5958,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7039,Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4636 u117 117),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1758,(R Z5442 u96 96),Z1758,Z1758⟩,⟨Z2657,Z6378,Z2657,Z2657⟩,⟨Z3665,Z7227,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R (R Z7695 u28 28) u116 116),(R u1 Z38 1)⟩,⟨Z989,Z4838,Z989,Z989⟩,⟨(R u71 Z2021 71),Z5653,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),Z6766,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4206,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5119 u84 84) u96 96),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u108 Z2281 108),Z5768,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3258 u125 125),Z6892,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z514,(R Z4499 u117 117),Z514,Z514⟩,⟨(R u93 Z1590 93),(R Z5245 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2441,(R Z6022 u116 116),Z2441,Z2441⟩,⟨Z3509,Z7067,Z3509,Z3509⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4668,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u107 Z1808 107),Z5467,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2681,Z6466,Z2681,Z2681⟩,⟨Z3733,(R Z7276 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R Z7748 u28 28),(R u65 Z71 65)⟩,⟨Z1088,Z4860,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5685,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4318 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5138 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,Z5818,Z2319,Z2319⟩,⟨Z3325,Z6919,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z547 16),(R Z4540 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1689 65),(R Z5264 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6106,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7111,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1859 108),Z5498,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2777 62),(R Z6566 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,(R Z7502 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z165,Z4043,Z7831,Z165⟩,⟨Z1129,Z4889,Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z5707,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6827 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4427 u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1390,(R Z5167 u84 84),Z1390,Z1390⟩,⟨Z2348,(R Z5843 u117 117),Z2348,Z2348⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z625 u29 29),Z4572,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1729,(R Z5294 u117 117),Z1729,Z1729⟩,⟨(R Z2610 u116 116),(R Z6194 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3613,Z7160,Z3613,Z3613⟩⟩,⟨⟨Z909,(R Z4762 u84 84),Z909,Z909⟩,⟨Z1931,(R Z5602 u96 96),Z1931,Z1931⟩,⟨Z2842,Z6713,Z2842,Z2842⟩,⟨Z3818,Z7546,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z7571,(R u1 Z7 1)⟩,⟨(R Z915 u90 90),Z4769,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1946 u40 40),(R Z5609 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2851,Z6719,Z2851,Z2851⟩⟩,⟨⟨(R Z190 u84 84),(R Z4131 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z4896,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5713 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R Z3119 u116 116),(R Z6837 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4443 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5176 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2360 62),Z5852,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,(R Z6990 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z647 u78 78),Z4583,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1743,Z5301,Z1743,Z1743⟩,⟨Z2620,Z6230,Z2620,Z2620⟩,⟨Z3620,Z7181,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7632 u116 116),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z4809 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5637 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R Z6746 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R Z4170 u84 84),Z270,Z270⟩,⟨Z1182,(R (R Z5089 u84 84) u96 96),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5743 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3208 126),Z6868,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4474,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5216,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2417,Z5978,Z2417,Z2417⟩,⟨Z3454,Z7046,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),Z4648,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,Z5449,Z1763,Z1763⟩,⟨(R Z2662 u116 116),Z6406,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3674,Z7242,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,Z7717,(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),Z4844,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5661,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4226,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5125 u84 84) u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2286 108),Z5774,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3291 126),(R Z6899 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z522,Z4515,Z522,Z522⟩,⟨Z1597,Z5251,Z1597,Z1597⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3521,Z7087,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z777 16),Z4675,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1828,Z5481,Z1828,Z1828⟩,⟨Z2722,Z6502,Z2722,Z2722⟩,⟨Z3741,(R Z7292 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4019,(R Z7774 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z4866,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5691,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),Z6811,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4331,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5146 u84 84),Z1373,Z1373⟩,⟨Z2326,(R Z5824 u117 117),Z2326,Z2326⟩,⟨Z3339,Z6925,Z3339,Z3339⟩⟩,⟨⟨Z574,Z4552,Z574,Z574⟩,⟨(R u65 Z1700 65),Z5271,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,(R Z6130 u28 28),Z2572,Z2572⟩,⟨Z3566,(R Z7128 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z864,(R Z4716 u117 117),Z864,Z864⟩,⟨Z1893,(R Z5587 u96 96),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z6602,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3783,Z7516,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7586 u116 116),(R u1 Z15 1)⟩,⟨Z922,Z4774,Z922,Z922⟩,⟨(R u104 Z1951 104),(R (R Z5613 u96 96) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2859 120),Z6724,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4140 u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z4903,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5726,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3181 62),(R Z6841 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4448 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5181 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5859 u117 117),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3427,Z7009,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4624,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1750,(R Z5309 u117 117),Z1750,Z1750⟩,⟨Z2634,(R Z6286 u116 116),Z2634,Z2634⟩,⟨Z3644,(R Z7205 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R (R Z7650 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z974,(R Z4830 u96 96),Z974,Z974⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5642 u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2943 57),(R Z6754 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4183 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1205 u56 56),(R Z5096 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5752,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3231,Z6884,Z3231,Z3231⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4486,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,(R Z5236 u96 96),Z1553,Z1553⟩,⟨Z2430,(R Z5990 u28 28),Z2430,Z2430⟩,⟨Z3489,Z7055,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z4655,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),Z5454,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,Z6422,Z2668,Z2668⟩,⟨Z3703,Z7258,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R Z7735 u28 28),(R u65 Z64 65)⟩,⟨(R u93 Z1054 93),Z4849,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5667,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6795,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4232,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5130 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2295,(R Z5779 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z6905,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4526,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5256,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6066,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3528,Z7096,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R Z4680 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1846 108),Z5488,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2738,(R Z6527 u116 116),Z2738,Z2738⟩,⟨Z3756,(R (R Z7360 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R Z7806 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,Z4881,Z1116,Z1116⟩,⟨Z2136,Z5696,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6817,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4343,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R Z5151 u84 84),Z1378,Z1378⟩,⟨Z2336,(R Z5833 u117 117),Z2336,Z2336⟩,⟨Z3353,Z6948,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z581 108),Z4563,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1706,Z5276,Z1706,Z1706⟩,⟨(R Z2581 u58 58),Z6146,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3572,(R Z7136 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z877,(R Z4753 u84 84),Z877,Z877⟩,⟨Z1902,(R Z5592 u96 96),Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z6630,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3800,(R Z7523 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7591 u28 28),(R u65 Z19 65)⟩,⟨Z942,(R Z4780 u117 117),Z942,Z942⟩,⟨(R u104 Z1961 104),(R Z5626 u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2908 120),Z6732,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5062 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5732,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3200 126),(R Z6847 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4454 u96 96) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1479 93),(R Z5186 u84 84),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u126 Z2382 126),(R Z5871 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,Z7021,Z3439,Z3439⟩⟩,⟨⟨Z705,Z4631,Z705,Z705⟩,⟨Z1755,(R Z5437 u96 96),Z1755,Z1755⟩,⟨Z2652,(R Z6363 u28 28),Z2652,Z2652⟩,⟨Z3651,(R Z7217 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7676 u116 116),Z35⟩,⟨Z982,(R (R Z4834 u96 96) u117 117),Z982,Z982⟩,⟨(R u71 Z2016 71),(R (R Z5648 u96 96) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6758,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4188 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5101 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5764 u117 117),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3254,Z6889,Z3254,Z3254⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4494,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1574 u29 29),(R Z5241 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2438 107),Z6002,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z7060,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),Z4665,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),Z5462,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2675,Z6450,Z2675,Z2675⟩,⟨Z3712,(R Z7270 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3999 u96 96),(R Z7745 u28 28),(R u65 Z68 65)⟩,⟨Z1077,Z4854,Z1077,Z1077⟩,⟨Z2083,Z5680,Z2083,Z2083⟩,⟨Z3018,Z6800,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),(R Z4240 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R (R Z5134 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2313,(R Z5785 u117 117),Z2313,Z2313⟩,⟨Z3321,Z6911,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z538 107),Z4531,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1668 1),Z5261,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R Z6094 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7104,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),Z4692,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1853 108),Z5494,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2744,(R Z6546 u28 28),Z2744,Z2744⟩,⟨Z3760,(R Z7491 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z162,(R Z4035 u117 117),(R Z7821 u116 116),Z162⟩,⟨Z1126,(R Z4885 u117 117),Z1126,Z1126⟩,⟨(R (R Z2160 u44 44) u58 58),Z5701,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6822,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4364,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1386,(R Z5156 u84 84),Z1386,Z1386⟩,⟨(R Z2345 u125 125),(R Z5839 u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u108 Z592 108),Z4568,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1723,Z5290,Z1723,Z1723⟩,⟨Z2596,Z6178,Z2596,Z2596⟩,⟨Z3609,Z7155,Z3609,Z3609⟩⟩,⟨⟨(R u26 Z884 26),(R Z4758 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1922 u117 117),(R Z5597 u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2836,(R Z6666 u116 116),Z2836,Z2836⟩,⟨Z3806,(R Z7530 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,Z7605,(R u65 Z23 65)⟩,⟨Z961,Z4802,Z961,Z961⟩,⟨Z1975,(R Z5632 u96 96),Z1975,Z1975⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6740,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z247,(R Z4163 u84 84),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5067 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2233 107),Z5737,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3204 126),Z6857,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,(R Z4464 u96 96),Z440,Z440⟩,⟨(R u93 Z1487 93),(R Z5209 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2396 u78 78),Z5962,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3446,Z7040,Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4643,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1759,Z5443,Z1759,Z1759⟩,⟨Z2658,Z6390,Z2658,Z2658⟩,⟨Z3666,(R Z7228 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,Z7705,(R u1 Z39 1)⟩,⟨(R Z992 u28 28),Z4839,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2022 71),Z5656,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),Z6767,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4208,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5120 u84 84) u96 96),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u108 Z2282 108),Z5769,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3259 u125 125),Z6893,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z515 u43 43),Z4506,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1591 93),(R Z5246 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2443,Z6026,Z2443,Z2443⟩,⟨Z3512,Z7082,Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4670,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1814,Z5468,Z1814,Z1814⟩,⟨Z2682,(R Z6486 u116 116),Z2682,Z2682⟩,⟨Z3735,Z7277,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,Z4008,(R (R Z7752 u28 28) u116 116),Z87⟩,⟨(R Z1097 u30 30),Z4861,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),Z5686,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z6807,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4319 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5141 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2320,(R Z5819 u117 117),Z2320,Z2320⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨Z548,Z4545,Z548,Z548⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6114,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,Z7115,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z851 65),Z4703,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5501,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u62 Z2780 62),Z6570,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,Z7505,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z166,Z4044,(R Z7832 u116 116),Z166⟩,⟨(R u7 Z1132 7),(R Z4890 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2173 108),Z5709,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6829 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4431 u96 96),Z387,Z387⟩,⟨Z1391,(R Z5170 u84 84),Z1391,Z1391⟩,⟨(R u62 Z2351 62),Z5845,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z6975,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z637 93),(R Z4574 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨Z2611,Z6198,Z2611,Z2611⟩,⟨Z3615,(R Z7161 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4763 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1933,(R Z5603 u96 96),Z1933,Z1933⟩,⟨Z2843,Z6714,Z2843,Z2843⟩,⟨Z3821,(R Z7550 u116 116),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36415 ok36415)
