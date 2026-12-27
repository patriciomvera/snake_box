import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 8191291225207982391364) (lf 57349)) (node (lf 15369281699) (lf 10469507100) (lf 15369281699) (lf 15369281699)) (node (lf 57730333810761) (lf 112157300195392) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 8781325793804024987656) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1269899) (lf 119856096297000) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 117653516058664) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1035940071595622476) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 6272568601973985820684) (lf 2056371) (lf 2056371))) (node (node (lf 1466515) (lf 1138794) (lf 1466515) (lf 1466515)) (node (lf 11437260579116744491030) (lf 11543248940) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748119) (lf 1130494775330652172) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 8781415875692177211418) (lf 3318163) (lf 3318163))) (node (node (lf 10805813389) (lf 1117004865827602456) (lf 10805813389) (lf 10805813389)) (node (lf 1441187619047604256) (lf 8043699250522946633782) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853149) (lf 1130517866820010022) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 855785095410728998) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 8412670146501176623132) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 15435874368) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742797) (lf 6493992579054663139336) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046280383705464964) (lf 11543085063) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 14362165334) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 7453250294686092181516) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 94560953106456) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 8412634126500250615852) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 1130507970141470742) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 828753601639006240) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 125351439925272) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 1130514568956166192) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522875) (lf 999890383721447462) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3506557) (lf 1155205) (lf 1155205)) (node (lf 10920940892388331929636) (lf 954857684640038952) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679437) (lf 9150539933640156676168) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 7674611221371986198536) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433759) (lf 116557561364538) (lf 1433759) (lf 1433759)) (node (lf 35737416622125) (lf 15435874344) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 137997837049864) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315055288) (lf 6493974572352735019030) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48930482233353) (lf 94565113888792) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584834534455804051498) (lf 8486529189186280128556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117012018962530504) (lf 1130517866014703642) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522841) (lf 8191327234213792120864) (lf 3522841) (lf 3522841))) (node (node (lf 10625473221738958618640) (lf 774704902110019612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377215173) (lf 1117002666804314170) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678058756990325784612) (lf 138001460822078) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293515) (lf 972878686393663536) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605864921497911300) (lf 196619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668988559498) (lf 1035927976698888232) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886871693) (lf 8043735291414593568844) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753461969072) (lf 7453367386077380771848) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10805715085) (lf 1026932874555457612) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 94562295431212) (lf 1499315) (lf 1499315)) (node (lf 12544308438262509879364) (lf 1130496974085505032) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986864191) (lf 855785094336987158) (lf 7986864191) (lf 7986864191))) (node (node (lf 981871590655615114) (lf 112155286831128) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362592287) (lf 900819985864589366) (lf 4362592287) (lf 4362592287)) (node (lf 120410684874907) (lf 137999447556128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 792723701350400036) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 8412535038512355262492) (lf 11476967587) (lf 11476967587)) (node (lf 15503909065) (lf 15435874362) (lf 15503909065) (lf 15503909065)) (node (lf 13208400238713586335782) (lf 1130534363252768862) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342681) (lf 111063023288394) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548869) (lf 3457383) (lf 972885278631592004) (lf 548869)) (node (lf 15369281669) (lf 1116978477548437532) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 1026937269984591936) (lf 14027399365) (lf 14027399365)) (node (lf 61030211084331) (lf 6051252706886319079432) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 24740152582149) (lf 9329000488) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062946280693907620) (lf 126450682822696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712335) (lf 125358553464916) (lf 1712335) (lf 1712335)) (node (lf 1126035161941164210) (lf 6272586616372495335436) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161207443) (lf 125353654567012) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 1116987273641459756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564384919) (lf 1130514566540247052) (lf 14564384919) (lf 14564384919)) (node (lf 3547567) (lf 7453340374375221149722) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1035944469373550616) (lf 1302559) (lf 1302559)) (node (lf 5570601027) (lf 8043735279319965663286) (lf 5570601027) (lf 5570601027)) (node (lf 995415378645057692) (lf 1130534359494672422) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3260721) (lf 972878685722574886) (lf 3260721) (lf 3260721)))) (node (node (node (lf 873787397950750852) (lf 3424633) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052433063) (lf 8412697168098940895260) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979639883) (lf 125351439925312) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 8191093033839028895752) (lf 7315497005) (lf 7315497005))) (node (node (lf 385035) (lf 1116987274916986924) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1026937269984591912) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 126458467762266) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781975) (lf 792710507210866700) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279848181766) (lf 327704) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 7896161321232462676012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 1130525562327777302) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 7969759139746015428640) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 85766202261532) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 112155286831162) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 138000521297968) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 792726999885283370) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 58827831877675) (lf 1026915279751708712) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 119860189937736) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 7969786148149640167432) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 125353654517818) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 125351439925288) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916739) (lf 137999716098084) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 720658410730946582) (lf 893021) (lf 893021))) (node (node (lf 50029725442067) (lf 900819985864507416) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124077) (lf 9150620983040286703660) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189259) (lf 1130534358689366042) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277083) (lf 6494001601647080685604) (lf 3277083) (lf 3277083))) (node (node (lf 88521290514576) (lf 8043555121041219354652) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311429) (lf 1035940071326974010) (lf 125907840311429) (lf 125907840311429)) (node (lf 129757741859012) (lf 1130534361507938372) (lf 129757741859012) (lf 129757741859012)) (node (lf 3260753) (lf 972874283515314224) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9664798852) (lf 85771235426332) (lf 9664798852) (lf 9664798852)) (node (lf 26941055131661) (lf 112155286781992) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 954875278302806092) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 882780300735184904) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 1026937272601968724) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 963864884029112364) (lf 12282388627) (lf 12282388627)) (node (lf 14832804051) (lf 1130511267736879112) (lf 14832804051) (lf 14832804051)) (node (lf 210014640652350) (lf 855766399552307222) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888236557) (lf 524312) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 981884780365217846) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224362949183415074970) (lf 1130500274499485732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 7969849213937586257956) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 918820090991296540) (lf 12013854883) (lf 12013854883)) (node (lf 117661570236610) (lf 126450951569466) (lf 117661570236610) (lf 117661570236610)) (node (lf 15504007335) (lf 6493884492663606050824) (lf 15504007335) (lf 15504007335)) (node (lf 3162463) (lf 118759604682840) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 8191327257303536304202) (lf 548899)) (node (lf 30239724216359) (lf 109961632350236) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399305) (lf 981902372551442496) (lf 14027399305) (lf 14027399305)) (node (lf 58830516477995) (lf 7010483398720960593928) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 94561892663303) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 963880277192015912) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 8486529211176512684116) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 8191048000041778364428) (lf 991351) (lf 991351))) (node (node (lf 14295474323) (lf 85766202163224) (lf 14295474323) (lf 14295474323)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 1130534357749841932) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 972862188887408666) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 14630469656) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 117659958689846) (lf 13624713411) (lf 13624713411)) (node (lf 6376087583) (lf 1130514568553513002) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 7231979452087373643814) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 10469851164) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385855918090) (lf 112163608428616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 828753600028393480) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 100059853537291) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 14362001448) (lf 12819226795) (lf 12819226795)) (node (lf 114912724066449) (lf 1026940568922259546) (lf 114912724066449) (lf 114912724066449)) (node (lf 13872496543863466164312) (lf 972878683977744396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 118209782210711) (lf 94562295316504) (lf 118209782210711) (lf 118209782210711)) (node (lf 16644513974) (lf 117659287601196) (lf 16644513974) (lf 16644513974)) (node (lf 12691900403601495359512) (lf 1130493676758532122) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162391) (lf 936849888300892192) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 963856087935942684) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 524346) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 138003608961118) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 101166479114282) (lf 3506497) (lf 3506497)))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 100059450884136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 126457259802696) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936113) (lf 882806691161735176) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957261) (lf 136348770959418) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 819749694074175532) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134419) (lf 138002266234954) (lf 14430134419) (lf 14430134419)) (node (lf 2105595) (lf 7010501420816051503126) (lf 2105595) (lf 2105595))) (node (node (lf 85231410240267290920763402) (lf 4295442456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 954863182198292534) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 1130500274231050272) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490077) (lf 8191102056431446442020) (lf 3490077) (lf 3490077))) (node (node (lf 10805805200) (lf 9150359765465805717532) (lf 10805805200) (lf 10805805200)) (node (lf 8412634141899923931268) (lf 1035944469373550650) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 138002266128458) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 936853188446388286) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13422952585) (lf 1116978478823964700) (lf 13422952585) (lf 13422952585)) (node (lf 26941055082509) (lf 475176) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 981896876067078220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 8191291192222633558024) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1026940571136852058) (lf 14027202705) (lf 14027202705)) (node (lf 1515685) (lf 1035922479140782124) (lf 1515685) (lf 1515685)) (node (lf 14832804037) (lf 1130525561388253192) (lf 14832804037) (lf 14832804037)) (node (lf 3187075) (lf 936831192845123606) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 136347495432216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015575691422) (lf 100062672191542) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869901) (lf 1130525563267301412) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 972867686445547556) (lf 3522857) (lf 3522857))) (node (node (lf 8338730055520019054755) (lf 1026906483658801180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200178882) (lf 13422362688) (lf 126458200178882) (lf 126458200178882)) (node (lf 1108016365720846502) (lf 630578721601978376) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 7969876249829001691198) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1071971067906293840) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8412634117704157593628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 14630469696) (lf 119310502109321) (lf 119310502109321)) (node (lf 13355929156955920744490) (lf 720650714149552136) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552835717) (lf 900814492802809900) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 1117002666804314152) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8412697199984778100822) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 828753600296828940) (lf 974951) (lf 974951))) (node (node (lf 1745053) (lf 963856087935844376) (lf 1745053) (lf 1745053)) (node (lf 135802102669463) (lf 9150485875051465343020) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1130494776001740822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 7969732118148251156512) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 15435874328) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 8486484158687564480566) (lf 1728707) (lf 1728707)) (node (lf 1004422578034032798) (lf 138000118644778) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391803) (lf 7674728331454972461094) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 94561892663336) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 116561655005256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 8191102041038283653128) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 981884783653765174) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1026940568519524392) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 15435907174) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 936825695286984716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117659959279767) (lf 963864884028997656) (lf 117659959279767) (lf 117659959279767)) (node (lf 34638576115755) (lf 125355869110316) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762026697) (lf 138001058578458) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293463) (lf 7231979448788838760480) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 1035913683047612444) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907840311491) (lf 136347495432250) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930430971973) (lf 1130514569895690302) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342661) (lf 936842187961401386) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 4295163911) (lf 40133852274697) (lf 40133852274697)) (node (lf 783720904639398026) (lf 963870381587218472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301387) (lf 1026930673317609544) (lf 121510062301387) (lf 121510062301387)) (node (lf 140753462198480) (lf 7231979435594699227144) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 3288604689) (lf 13422362631) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8043600165833586163756) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1130488177992351752) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 747680008495218710) (lf 2105565) (lf 2105565))) (node (node (lf 120407194837147) (lf 475160) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592315) (lf 1026920777309962294) (lf 4362592315) (lf 4362592315)) (node (lf 12765570287955625000986) (lf 1130514567882424352) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277089) (lf 765702103586127908) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 14430052547) (lf 14630469690) (lf 14430052547) (lf 14430052547)) (node (lf 61029808365607) (lf 1130534362313244752) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 1071961177267748926) (lf 3539285) (lf 3539285)))) (node (node (node (lf 221195) (lf 3892641803) (lf 221195) (lf 221195)) (node (lf 90673421238057828838834188) (lf 136347495383080) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 8781623031379431981064) (lf 2023635) (lf 2023635))) (node (node (lf 3422773267) (lf 15301959780) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 918828887084367916) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856315822162) (lf 1130488178260787212) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 981896874993221656) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221944865) (lf 109963377180726) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241755165) (lf 1130500274633703462) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 828759099599880230) (lf 3260715) (lf 3260715))) (node (node (lf 88255274378863047984037892) (lf 918820090991345692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 981896874993221696) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 828744803935240200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 972881980096708670) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 936856481612562500) (lf 90117)) (node (lf 11611185285) (lf 1026906483658850332) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852041) (lf 963886874261880896) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 7231817306008113594376) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1400971) (lf 327687) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 119852807749672) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 117661971955796) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795))) (node (node (lf 1728659) (lf 16643981319) (lf 1728659) (lf 1728659)) (node (lf 11437512784544503578662) (lf 1026915279751872556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054551) (lf 1130496974353940492) (lf 14967054551) (lf 14967054551)) (node (lf 3326211) (lf 909828290133966874) (lf 3326211) (lf 3326211))) (node (node (lf 14832378013) (lf 981901273039798296) (lf 14832378013) (lf 14832378013)) (node (lf 1441187618913386528) (lf 112162400469046) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832804045) (lf 1130522264866586662) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 882806693175001126) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 100067236438178) (lf 954848890023739420) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829174317131) (lf 868416) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742765) (lf 828752500516749320) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980976582794) (lf 11543085067) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 1035940071326973992) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252525584) (lf 136353804124246) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712130791) (lf 7969759128750899150860) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447000599) (lf 3892641816) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 8486421102795223040044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 1130514567211335702) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 774704900767809564) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 8486529194683838267446) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 1130517867491098672) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 1071947978162110502) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 10920940888539839889416) (lf 963864884028997672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388921925) (lf 117661166649416) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 8781415865796572561416) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 119856096297018) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 868392) (lf 35737416622121) (lf 35737416622121)) (node (lf 102157552558725185994768402) (lf 137998105485324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905708208312) (lf 828750302432985110) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1261056276323049480) (lf 1116987273641295896) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 11584834534455804051482) (lf 1026915280154820652) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136354006221000) (lf 1130522264061280282) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162395) (lf 972865487422292000) (lf 3162395) (lf 3162395))) (node (node (lf 10625612834976808796176) (lf 7379472334386467536924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 954875276826345530) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076771388835266596) (lf 1130534361105285182) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 101166881767472) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869319544422404) (lf 1138712) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 100062672109608) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 140753327751344) (lf 7674728314962298044424) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 11879456909) (lf 112159515033676) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 900814488306401324) (lf 1466531) (lf 1466531)) (node (lf 12544308438262711230532) (lf 1130500272620437512) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7986733119) (lf 972878684648833046) (lf 7986733119) (lf 7986733119))) (node (node (lf 981870491076804746) (lf 116553870213144) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576148527) (lf 918834384642506806) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 1130534359092019232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162407) (lf 8781442902787499622436) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 819740901202378780) (lf 12013838499) (lf 12013838499)) (node (lf 14430101699) (lf 868410) (lf 14430101699) (lf 14430101699)) (node (lf 13208400242012188368934) (lf 138004682096744) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3391835) (lf 972891881070067792) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3539303) (lf 8781623064364780814404) (lf 286731)) (node (lf 1026915284114751620) (lf 7527172387765978988572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1035944469373550656) (lf 14564270277) (lf 14564270277)) (node (lf 59930564976683) (lf 6125039683181291503624) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 42334217805837) (lf 136348770959400) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 7114063912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 126458065109076) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 828747003226963980) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 136348770959466) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 7527172396562072010796) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1130517865075179532) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 7674728324857902694426) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 116555346771992) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 116560447045686) (lf 5570650179) (lf 5570650179)) (node (lf 1826911) (lf 1130500274902138922) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 981870487788011548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979607107) (lf 126450951569472) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941733) (lf 738665112659066888) (lf 1941733) (lf 1941733))) (node (node (lf 385055) (lf 100059450884103) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1035944469373550632) (lf 12819243183) (lf 12819243183)) (node (lf 14027448525) (lf 14630600794) (lf 14027448525) (lf 14027448525)) (node (lf 16577781943) (lf 855785093665898508) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 125351036780568) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 137998776467478) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260687) (lf 7969786161343779700768) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 900805692213231644) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 116553870213178) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1130534360165761072) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 855785095679164458) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 1035922479140667432) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458688581) (lf 981894677043822664) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960209) (lf 792708308187611144) (lf 16040960209) (lf 16040960209))) (node (node (lf 1140957193) (lf 7114014727) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 1117018059967332392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 138000118751274) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 8781370837496880168982) (lf 892989) (lf 892989))) (node (node (lf 50031738724379) (lf 12214255640) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 100059853570102) (lf 4094124061) (lf 4094124061)) (node (lf 52233044189211) (lf 1130493677161185312) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293467) (lf 828753601907441700) (lf 3293467) (lf 3293467))) (node (node (lf 10805821596) (lf 94568469331996) (lf 10805821596) (lf 10805821596)) (node (lf 125908377182341) (lf 112157300195386) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741858980) (lf 1130517869235929162) (lf 129757741858980) (lf 129757741858980)) (node (lf 3342673) (lf 1071953475720249392) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960827576452) (lf 10469212171) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926672416811) (lf 116553870164008) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 9150539935839179931724) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7674755336560062316552) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 14362001415) (lf 14026940553) (lf 14026940553)) (node (lf 12416606373) (lf 981879282807029804) (lf 12416606373) (lf 12416606373)) (node (lf 14295916741) (lf 1130514566271811592) (lf 14295916741) (lf 14295916741)) (node (lf 210014640521278) (lf 7674728322658879438870) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 51129505521691) (lf 125351036977176) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819284142) (lf 12214337590) (lf 12819284142) (lf 12819284142)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 855774096133701668) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 954848888547131420) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258818) (lf 1117019159478976570) (lf 126457663258818) (lf 126457663258818)) (node (lf 16577847527) (lf 7231754255613330292744) (lf 16577847527) (lf 16577847527)) (node (lf 3211615) (lf 1071975470918910040) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 8191327260602071187536) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 7822338307344378200092) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270217) (lf 14362001472) (lf 14564270217) (lf 14564270217)) (node (lf 13355938164705535475786) (lf 7231844327605877866504) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 81000834017453136398098442) (lf 94561892663307) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 13422362664) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1026937270387376212) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 8781343810401557757964) (lf 8121147495) (lf 8121147495))) (node (node (lf 1745043) (lf 900805692213133336) (lf 1745043) (lf 1745043)) (node (lf 135802505339063) (lf 8412616112101741101100) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716439) (lf 1130488178931875862) (lf 16577716439) (lf 16577716439)) (node (lf 3260681) (lf 6125057710773940551712) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1026940568519524376) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8412679167994082541622) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 1130517867088445482) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473719) (lf 7969849215037097885734) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 136349911810076) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 8412634141893413404744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 7010510420318724866056) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 100064886784054) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1026938369496236072) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 126459138850916) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264583272) (lf 101164465848332) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100066162565266) (lf 900814488306286616) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638710399019) (lf 9150548925446248644652) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311441764553) (lf 1130494776270176282) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211543) (lf 972878685319921696) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104918) (lf 981870486713860124) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 125351036977210) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 16845832296) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 855777394668585002) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 9328459800) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 100059853537320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 13422641224) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 936849886690279432) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214731785) (lf 524299) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 819749694476828716) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 138003608412254) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 7969732112650693017622) (lf 2056429) (lf 2056429))) (node (node (lf 85232590831888008332066826) (lf 116553870163992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 963870381587251254) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 138001058627616) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 747687705076613156) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 819740897981153308) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 116555346772026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273482279) (lf 1130534361910591562) (lf 57731273482279) (lf 57731273482279)) (node (lf 3424597) (lf 972881985465417790) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960827576452) (lf 94560953106439) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926672416805) (lf 125351036928040) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 125358016593996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103079349665842) (lf 936823496263729160) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 119856096428122) (lf 1204243) (lf 1204243)) (node (lf 12349489316) (lf 94565114003500) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573217476) (lf 137997836943368) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195139) (lf 972859989864153110) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606860) (lf 918844280247222296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105015575691422) (lf 1116992771199598646) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869853) (lf 137999715991588) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 999889284209819684) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 85769020981276) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1026930672914726976) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 6051207670890045292552) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342687) (lf 882809987549134910) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 999917871512141912) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 918820093004709916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013001) (lf 1026940568519524416) (lf 119311039013001) (lf 119311039013001)) (node (lf 13355938164155175485482) (lf 8781370829800298774536) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552966797) (lf 981879282806915079) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 954875276826345512) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 981902373625217110) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 747674510937079820) (lf 974935) (lf 974935))) (node (node (lf 1745029) (lf 981870486713761816) (lf 1745029) (lf 1745029)) (node (lf 105015642841255) (lf 7822338316140471222316) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1130496975025029142) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 8191093047033168429088) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 868376) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 125356540198966) (lf 1859779) (lf 1859779)) (node (lf 122610177982622) (lf 1130534359763107882) (lf 122610177982622) (lf 122610177982622)) (node (lf 3440955) (lf 936839988938145830) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 94562295316520) (lf 57727649128485) (lf 57727649128485)) (node (lf 927853687049044106) (lf 8412670170690432434248) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833871) (lf 747672311913824264) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 100064887128118) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 119853881704488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 136354877866086) (lf 5839167571) (lf 5839167571)) (node (lf 141303956054201) (lf 972854492306014220) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143619768329) (lf 11543085080) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115739) (lf 126455380754476) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117012018962530504) (lf 1130507970409906202) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326231) (lf 7969849211738563002400) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 85769020833820) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182403) (lf 13422362682) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 1130517868430622782) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 8191327239711350259754) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926082057) (lf 9328656408) (lf 40134926082057) (lf 40134926082057)) (node (lf 783720904639398026) (lf 981884780365135912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 9150611991234194735176) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753462198448) (lf 7674701293364533772296) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 5436088337) (lf 13422911560) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 100067101294636) (lf 3959873587) (lf 3959873587)) (node (lf 51132995625029) (lf 1130491476527284232) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941725) (lf 6494019608349008805910) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 125351036928024) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 1035927976698921014) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765561280206010400794) (lf 1130517866417356832) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326241) (lf 828759099465662500) (lf 3326241) (lf 3326241))) (node (node (lf 3422904355) (lf 7896026204447548293148) (lf 3422904355) (lf 3422904355)) (node (lf 15503794371) (lf 1026940568519524410) (lf 15503794371) (lf 15503794371)) (node (lf 65428391780391) (lf 1130525566756962392) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359063) (lf 936856486981271620) (lf 3359063) (lf 3359063)))) (node (node (node (lf 352267) (lf 9328607272) (lf 352267) (lf 352267)) (node (lf 90673421238059478307602444) (lf 109955995140136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 8486529206778466173004) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 999873891047030792) (lf 2023603) (lf 2023603))) (node (node (lf 5570256915) (lf 15435874315) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 954857684640202796) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 720652914045222924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 828755800259641370) (lf 3260675) (lf 3260675))) (node (node (lf 10537361549) (lf 13690830872) (lf 10537361549) (lf 10537361549)) (node (lf 11806208975238779502624) (lf 8412616117599299239990) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12839352759550854397980) (lf 138001058676774) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3309867) (lf 7010555472807673069606) (lf 3309867) (lf 3309867))) (node (node (lf 10773348921001831055364) (lf 954848888547180572) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57730333745221) (lf 13690830912) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 7010438362724686807048) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 7674755369545411149892) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 8781587035567761784900) (lf 155653)) (node (lf 15369347237) (lf 1035913683047809052) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 981901273039798336) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 7674539163777948139528) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1663115) (lf 327691) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 524328) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 119860995244116) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7231799293808627335180) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 16643981323) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1035922479140831276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881943) (lf 1130500272888872972) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 972878684917268506) (lf 3449251) (lf 3449251))) (node (node (lf 14832345229) (lf 14227767320) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 8412634131997808754742) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 1130525563401519142) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 117658213859356) (lf 126455515504802) (lf 126455515504802)) (node (lf 50032947060803) (lf 16643981376) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693645) (lf 7010501413119470108680) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980775231620) (lf 11543863340) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 981901273039798312) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010252492816) (lf 1026938369899003990) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130775) (lf 765688909446594572) (lf 16712130775) (lf 16712130775))) (node (node (lf 84022336846697872777953286) (lf 4295295000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 918828889097732140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1130517865746268182) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 7969741125347505913888) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 819740897712603164) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1026920777712959542) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 1130522265537675312) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 7010555475006696325162) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331913224) (lf 981879282806915112) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 51132727140427) (lf 8412679177889687191624) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911055) (lf 828759097586614280) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 1138746) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 16643981352) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 137998776573974) (lf 14430150867) (lf 14430150867)) (node (lf 140754200232120) (lf 7010483406417541988374) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1269787) (lf 100059450884120) (lf 1269787) (lf 1269787)) (node (lf 11584834534455803985946) (lf 9150611975841031946284) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136354006204616) (lf 1130525562596212762) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 8781623044573571514400) (lf 3195163) (lf 3195163))) (node (node (lf 10625612834976808763408) (lf 7527046286976412385308) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907571875973) (lf 981896874993221690) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304034852) (lf 1130514570298343492) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211601) (lf 7969849220534656024624) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014209030) (lf 125353654517784) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 4295442472) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8412670172889455689804) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 7969876220142187741192) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 1117004867103031372) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 918828887084318764) (lf 1466515) (lf 1466515)) (node (lf 121510599237843) (lf 138001058430984) (lf 121510599237843) (lf 121510599237843)) (node (lf 7449862207) (lf 7231979443291280621590) (lf 7449862207) (lf 7449862207))) (node (node (lf 981871590588432522) (lf 117653516058648) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4228341815) (lf 954863182198341686) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 855785095276511268) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 85766202408988) (lf 15235063971) (lf 15235063971)) (node (lf 15503909059) (lf 16643981370) (lf 15503909059) (lf 15503909059)) (node (lf 16040911075) (lf 6051162634893771505672) (lf 16040911075) (lf 16040911075)) (node (lf 3490139) (lf 114361558171728) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 999906876395864132) (lf 286739)) (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 116555346772032) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801099) (lf 6493974564656153624584) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 819749693805658123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 918844280247222312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730831) (lf 14227947604) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 7010456379322219577356) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 774704900767711256) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 7822320301741961707564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038163) (lf 1130525561656688652) (lf 14967038163) (lf 14967038163)) (node (lf 3178761) (lf 882790196339834906) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 14362001432) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 8412670160794827784246) (lf 6644392003) (lf 6644392003)) (node (lf 6376087639) (lf 138001058709546) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 101166210678822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 125354795368476) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1117019159478976576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941709) (lf 8781388844198808289288) (lf 1941709) (lf 1941709))) (node (node (lf 647199) (lf 100059450884107) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 116555346772008) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 136354072559706) (lf 14027448521) (lf 14027448521)) (node (lf 16577650871) (lf 909828289194442764) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985488019) (lf 7113867288) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 954857686116761644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1130534358420930582) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293455) (lf 855785095008075808) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 918820090991149084) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 117653516058682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 138001461477438) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 909828291207708714) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 94565113888808) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 9150566955237920948296) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960177) (lf 8781442887394336833544) (lf 16040960177) (lf 16040960177))) (node (node (lf 2214731789) (lf 7114014731) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 126450951569448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 138000521404464) (lf 14698602707) (lf 14698602707)) (node (lf 761917) (lf 6272631657866327261206) (lf 761917) (lf 761917))) (node (node (lf 50031738740763) (lf 1026920777309929496) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575917) (lf 900819985864540214) (lf 4362575917) (lf 4362575917)) (node (lf 51133398278171) (lf 1130494776672829472) (lf 51133398278171) (lf 51133398278171)) (node (lf 3375389) (lf 7010510435711887654948) (lf 3375389) (lf 3375389))) (node (node (lf 88521290514576) (lf 8412490002516081475612) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172896167502018) (lf 981901273039798330) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062975421309026468) (lf 1130522267282505802) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342675) (lf 882809992917844030) (lf 3342675) (lf 3342675)))) (node (node (node (lf 109960827576452) (lf 10470121500) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538124898341) (lf 117653516009512) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 117661435084876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 909801898499457032) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 14630469643) (lf 11879587985) (lf 11879587985)) (node (lf 1515699) (lf 11543199788) (lf 1515699) (lf 1515699)) (node (lf 14832836821) (lf 1130517864806744072) (lf 14832836821) (lf 14832836821)) (node (lf 210014103650366) (lf 7969876227838769135638) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 51129505521677) (lf 126450682822680) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819284126) (lf 1026920777310011446) (lf 12819284126) (lf 12819284126)) (node (lf 1810525) (lf 1130514568150859812) (lf 1810525) (lf 1810525)) (node (lf 3408169) (lf 936838889426518052) (lf 3408169) (lf 3408169))) (node (node (lf 12013887651) (lf 981870486714007580) (lf 12013887651) (lf 12013887651)) (node (lf 126458200129730) (lf 918844280247222336) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040911015) (lf 7453115184498247565320) (lf 16040911015) (lf 16040911015)) (node (lf 3244383) (lf 122058139566174) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 972891875701358672) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 8043699236229295472668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013061) (lf 1026938369496236096) (lf 119311039013061) (lf 119311039013061)) (node (lf 13355938164705535475754) (lf 7969714090555602108424) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95118293082253) (lf 94567328596012) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 1026930672914726952) (lf 3288719399) (lf 3288719399)) (node (lf 1827023) (lf 9150611997831264501844) (lf 1827023) (lf 1827023)) (node (lf 8121147479) (lf 7969732107153134878732) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286277) (lf 918820090991050776) (lf 1286277) (lf 1286277)) (node (lf 101717107859607) (lf 8486403088396713525292) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 1130491477466808342) (lf 14967038103) (lf 14967038103)) (node (lf 3293449) (lf 6493992592248802672672) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 119853881704472) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 119858981978166) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099679) (lf 1130522265135022122) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522871) (lf 8191210143922015158310) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 1026906484061798428) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 8486421118188385828936) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 7674593206973476683784) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 918834388870463542) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 117654858416168) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 15301689444) (lf 14027399313) (lf 14027399313)) (node (lf 1693419988264583256) (lf 7453340366678639755276) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117658348609682) (lf 918828887084204056) (lf 117658348609682) (lf 117658348609682)) (node (lf 34638710399003) (lf 119858310889516) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043093) (lf 1130496975293464602) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 999900283084193824) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 10469310492) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 126450682822714) (lf 117111478853827) (lf 117111478853827)) (node (lf 1035953273856082082) (lf 138004682702958) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 7453367404769078444074) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 94567328481304) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884532267569981440010) (lf 900819985864507432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 136352864600136) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906513073) (lf 972878683709308936) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288473609) (lf 125353654517824) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 7527091331768779194412) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1130480481410842632) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 738672809240461334) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897477251082) (lf 117653516009496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 981884780365168694) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 1130507970812559392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 8781397866791225835556) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 819740898383806492) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 14362001466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 1130525566220091472) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 999903583229689918) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1138699) (lf 94560953106443) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 126450682773544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 126457528238156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 8191327221019652587528) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 1117012563684425818) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1116987273641410604) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 8781623039076013375510) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020239958028) (lf 13422362648) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 35738356260913) (lf 7822320307239519846454) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241820749) (lf 1130534359360454692) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 1071946878650482724) (lf 3195179) (lf 3195179))) (node (node (lf 55528357437477) (lf 1116978477548388380) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 109958276907072) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 6124994647185017716744) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 8781532989073698357310) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1071975465952804952) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8043735265026314502172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211803272) (lf 119853881704512) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 981879282806915083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 981896874993221672) (lf 4228243499) (lf 4228243499)) (node (lf 44535523156041) (lf 125358687682646) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 828755799320117260) (lf 974903) (lf 974903))) (node (node (lf 116558702723204) (lf 10469212184) (lf 116558702723204) (lf 116558702723204)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 1130500273559961622) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 738678306798600224) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 16643981336) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 126456051843126) (lf 14161633475) (lf 14161633475)) (node (lf 122610177917086) (lf 138001058758704) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473723) (lf 8191327237512327004198) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 900814488306286632) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982156300426) (lf 8486457146985404858440) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960527) (lf 8781397851398063046664) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433739) (lf 4295442443) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1117012562409111592) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 16643981418) (lf 6107603027) (lf 6107603027)) (node (lf 140754200477912) (lf 6051252714582900473878) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48930482233367) (lf 1026915279751708696) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 11543593004) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311374647496) (lf 1130511268944838682) (lf 119311374647496) (lf 119311374647496)) (node (lf 3424537) (lf 7969876233336327274528) (lf 3424537) (lf 3424537))) (node (node (lf 35736342732817) (lf 6715389547731715719196) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747322053) (lf 1026930672914726970) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 1130522266477199422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 972870984980430890) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79790579942186610048679940) (lf 116557561364504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95669055742090) (lf 12214255656) (lf 95669055742090) (lf 95669055742090)) (node (lf 112713566560397) (lf 9150620998433449492552) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723101360) (lf 7969849198544423469064) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5436219409) (lf 981896878281670732) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 8412535047308448284716) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632900) (lf 1130493675550572552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754267504860) (lf 7010555464011580047382) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 711654513434574986) (lf 7114014744) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592311) (lf 100062672142390) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287405265141786) (lf 1130522264463933472) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178789) (lf 7010555471708161441828) (lf 3178789) (lf 3178789))) (node (node (lf 6644129827) (lf 8043600157037493141532) (lf 6644129827) (lf 6644129827)) (node (lf 14430101705) (lf 119853881704506) (lf 14430101705) (lf 14430101705)) (node (lf 13208400242012188368994) (lf 1130534362850115672) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424599) (lf 972885284000301124) (lf 3424599) (lf 3424599)))) (node (node (node (lf 614411) (lf 9328656424) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 112155286831144) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1026932872340865100) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1071931485487693832) (lf 2056419) (lf 2056419))) (node (node (lf 1237139) (lf 868359) (lf 1237139) (lf 1237139)) (node (lf 65425170161703) (lf 963864884029161516) (lf 65425170161703) (lf 65425170161703)) (node (lf 12618104419557713788950) (lf 1130491476795719692) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3285391) (lf 7010528444612839030810) (lf 3285391) (lf 3285391))) (node (node (lf 14832345243) (lf 1026932871938015256) (lf 14832345243) (lf 14832345243)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853205) (lf 1130507971215212582) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 7969786164642314584102) (lf 3391789) (lf 3391789))) (node (node (lf 11611185315) (lf 963856087936139292) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 1026932871938015296) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273269289) (lf 7674521149379438624776) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457381) (lf 909834883848290372) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 8191327254005001420868) (lf 286725)) (node (lf 125905692565637) (lf 85769021030428) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 14227767360) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084363) (lf 693629116385280008) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1155085) (lf 1138728) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 125351036977192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 8412697198885266473044) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7674521151578461880332) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 16644137080) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 94565114052652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577667287) (lf 1130507969470382092) (lf 16577667287) (lf 16577667287)) (node (lf 3514795) (lf 101165405372442) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 1026937269984591896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 8486421108292781178934) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 137999850209318) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 936849888703545382) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 119857237147676) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979623499) (lf 1035953265466703936) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 7969732104954111623176) (lf 7315693613) (lf 7315693613))) (node (node (lf 385041) (lf 94567328989228) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 14227767336) (lf 11879702699) (lf 11879702699)) (node (lf 1513254010118275088) (lf 125358956118106) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16712130743) (lf 7969786150348663422988) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517438318590189256710) (lf 109955994943512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 9150503889449974857772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 1130522263792844822) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 747685506053357600) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 85765799608348) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 109955995140154) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 1130525564072607792) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7969786166841337839658) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 11543085096) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 963880278534307912) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 7010555456314998652936) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837191354318986) (lf 125351036928011) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 35737416605713) (lf 1035953265466703912) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698586323) (lf 137999447662624) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 7231844335302459260950) (lf 2056411) (lf 2056411))) (node (node (lf 50029859676187) (lf 100059853537304) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362575931) (lf 1035922479409578028) (lf 4362575931) (lf 4362575931)) (node (lf 1794139) (lf 137999044902938) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 999887085186564128) (lf 3244315) (lf 3244315))) (node (node (lf 88521290514576) (lf 7895981168451274506268) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377247941) (lf 13690830906) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 1130525565414785092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 855780693203468336) (lf 3244369) (lf 3244369)))) (node (node (node (lf 110510650499205) (lf 136348770959384) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538393350187) (lf 109955995090984) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510062301325) (lf 8486457149184428113996) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 8191237149027105013768) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 14228217940) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 954857684640153644) (lf 12282388643) (lf 12282388643)) (node (lf 14564368595) (lf 1130507969201946632) (lf 14564368595) (lf 14564368595)) (node (lf 210014640652382) (lf 7969849206241004863510) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1286173) (lf 119852807749656) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 963870381587300406) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956933029609626) (lf 1130496975964553252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 101166076461092) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 900805692213379100) (lf 11476983971) (lf 11476983971)) (node (lf 15503909071) (lf 125351439925306) (lf 15503909071) (lf 15503909071)) (node (lf 131407143526567) (lf 6272523563778688778248) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178845) (lf 999917876880851032) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 936859780147445834) (lf 548883)) (node (lf 30239321546787) (lf 8043681221830785957916) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335817) (lf 1117009263874179136) (lf 14564335817) (lf 14564335817)) (node (lf 61030076604459) (lf 828750301493461000) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 819749699509993516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 954873077803057192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 136353669906516) (lf 1695947) (lf 1695947)) (node (lf 958549) (lf 7453178237092054122508) (lf 958549) (lf 958549))) (node (node (lf 1286291) (lf 85765799510040) (lf 1286291) (lf 1286291)) (node (lf 105015777091751) (lf 7896107278036934131756) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 137998105378828) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211529) (lf 936833391868379162) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1026938369496236056) (lf 4228128799) (lf 4228128799)) (node (lf 1614019) (lf 8043744286519220420662) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 1130507971483648042) (lf 6376087631) (lf 6376087631)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 126454307012636) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941677) (lf 6494001586253917896712) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 100064886734902) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 981902372551442472) (lf 11745452199) (lf 11745452199)) (node (lf 14027432137) (lf 8486529214475047567450) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 936849886958714892) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 94561892663320) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 66526426767385) (lf 1130491477735243802) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 882806692772347936) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 954848888546983964) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 119852807749690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 972878685991010346) (lf 3473729) (lf 3473729)))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458688525) (lf 125357748158536) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248936145) (lf 855785093397463048) (lf 17248936145) (lf 17248936145))) (node (node (lf 3288473613) (lf 9329000506) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1117019159478976552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 138001460928574) (lf 14430134467) (lf 14430134467)) (node (lf 1711431637323710524) (lf 6493992586751244533782) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 50031738707987) (lf 1035927976698888216) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575901) (lf 918834384642457654) (lf 4362575901) (lf 4362575901)) (node (lf 51133398212635) (lf 1130496975696117792) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391773) (lf 7969741127546529169444) (lf 3391773) (lf 3391773))) (node (node (lf 10805821584) (lf 774704904928591900) (lf 10805821584) (lf 10805821584)) (node (lf 7822338331541218279556) (lf 14227767354) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129757741613220) (lf 1130525565817438282) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375445) (lf 909831590682116158) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13422895236) (lf 1026906486276390940) (lf 13422895236) (lf 13422895236)) (node (lf 24741897609229) (lf 119852807700520) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 119860458373196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 7969930263337716285448) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 14630871130) (lf 14027071633) (lf 14027071633)) (node (lf 1466533) (lf 1026915279751823404) (lf 1466533) (lf 1466533)) (node (lf 14564368581) (lf 1130522262853320712) (lf 14564368581) (lf 14564368581)) (node (lf 2105593) (lf 882787997316579350) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958042) (lf 7114063896) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819218590) (lf 1035927976698970166) (lf 12819218590) (lf 12819218590)) (node (lf 6241869909) (lf 1130517866685792292) (lf 6241869909) (lf 6241869909)) (node (lf 3457321) (lf 8191327236412815376420) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 10469457948) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178888) (lf 954873077803057216) (lf 126458200178888) (lf 126458200178888)) (node (lf 16577781927) (lf 7674476113383164837896) (lf 16577781927) (lf 16577781927)) (node (lf 3277151) (lf 7674728344649111994430) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 999913473465630800) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 112160655638556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 1117010363385823296) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535279146) (lf 8191075019440519381000) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552868493) (lf 94562295316491) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 1035937872303685672) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 119861129461846) (lf 1958095) (lf 1958095)) (node (lf 8121147447) (lf 738667311682322444) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474309) (lf 954848888546885656) (lf 14295474309) (lf 14295474309)) (node (lf 135802102669479) (lf 900814490588217388) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 1130493676490096662) (lf 16577650839) (lf 16577650839)) (node (lf 3326217) (lf 828752502127362080) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 15301640216) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 8412697182392592056374) (lf 1663171) (lf 1663171)) (node (lf 122610177982670) (lf 1130525563669954602) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359035) (lf 855775195645329446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 819749693805658152) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221763) (lf 9150503904843137646664) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 981884780365135883) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 14630469672) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 136354743648356) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988130267224) (lf 855760901994168332) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117659959222418) (lf 954857684640038936) (lf 117659959222418) (lf 117659959222418)) (node (lf 33539064422427) (lf 981879283881033772) (lf 33539064422427) (lf 33539064422427)) (node (lf 136903762043081) (lf 1130500273828397082) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277079) (lf 101165808025632) (lf 3277079) (lf 3277079))) (node (node (lf 35736342749213) (lf 1026906483658653724) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571876035) (lf 7114063930) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 1130511271360757822) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 909820590197129258) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 9328607256) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664867) (lf 954863182198259752) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 8486529204579442917448) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248690353) (lf 101164197412872) (lf 17248690353) (lf 17248690353))) (node (node (lf 5435957257) (lf 136348770959424) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 7822239236948668891180) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 1130485978969063432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897410068490) (lf 119852807700504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 12214288438) (lf 35738356244527) (lf 35738356244527)) (node (lf 50033349713947) (lf 1130511269347491872) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 7969759141945038684196) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 7527091322972686172188) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1026938369496236090) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 65427989127207) (lf 138002668781648) (lf 65427989127207) (lf 65427989127207)) (node (lf 3490133) (lf 104465953521726) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106507) (lf 94567328481320) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651596) (lf 7114014760) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 13691076684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023651) (lf 972852293282758664) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 15301640203) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680295) (lf 900814488306450476) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 1130485979237498892) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 7453205266386399789082) (lf 3227907) (lf 3227907))) (node (node (lf 10805813403) (lf 963882476215304216) (lf 10805813403) (lf 10805813403)) (node (lf 35738356162593) (lf 7896107283534492270646) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820701) (lf 1130496976098770982) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331))) (node (node (lf 10773096719422698307588) (lf 900805692213428252) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874309) (lf 1117002666804314176) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 6493929528659879837704) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375461) (lf 936853183077679166) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 116558702215196) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 15301640256) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 6272631650169745866760) (lf 7315742821) (lf 7315742821))) (node (node (lf 7526974222789667537028) (lf 981879286095626284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 13690830888) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 126458199326806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 7010528436916257636364) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1026906483658555416) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 112161729380396) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 138001058545686) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 6494001599448057430048) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 1035953265466703896) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 12214681654) (lf 15235375299) (lf 15235375299)) (node (lf 122609909481630) (lf 1130507971886301232) (lf 122609909481630) (lf 122609909481630)) (node (lf 3506491) (lf 972868785957175334) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 918828887084204072) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982089117834) (lf 954873079279550536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960495) (lf 6494019600652427411464) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695883) (lf 112159514787898) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 15301640232) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933395) (lf 9150621013826612281444) (lf 5704933395) (lf 5704933395)) (node (lf 140754200477880) (lf 6125039690877872898070) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945346057) (lf 1035922479140667416) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 136350985551916) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354006221012) (lf 1130514567479771162) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490073) (lf 8191237162221244547104) (lf 3490073) (lf 3490073))) (node (node (lf 87045020344130017658339344) (lf 774704901707366428) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840344261) (lf 109958276907066) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1130525565012131902) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260747) (lf 855785096081817648) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79791760533807327459983364) (lf 117653515730951) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 94569476931722) (lf 1026920777309929512) (lf 94569476931722) (lf 94569476931722)) (node (lf 121509793849485) (lf 1117002666804592712) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153052362329948336) (lf 855758702970912776) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 9731940489) (lf 13691347020) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 819749697295401004) (lf 3959840787) (lf 3959840787)) (node (lf 12544308438262711230546) (lf 1130494775062216712) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7986864223) (lf 7969786155846221561878) (lf 7986864223) (lf 7986864223))) (node (node (lf 8043492070650799079562) (lf 109955995140120) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 1116992771199549494) (lf 4362592303) (lf 4362592303)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 7969786163542802956324) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 100066027552796) (lf 11208532131) (lf 11208532131)) (node (lf 15503843529) (lf 15301640250) (lf 15503843529) (lf 15503843529)) (node (lf 108203214782563847118798886) (lf 138003608305758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 107764488405060) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155211) (lf 112159514787880) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 116553870213160) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 9150611993433217990732) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 6051207673089068548108) (lf 2056403) (lf 2056403))) (node (node (lf 1269907) (lf 868363) (lf 1269907) (lf 1269907)) (node (lf 65424633159703) (lf 981879282807078956) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384979) (lf 1130493675819008012) (lf 14564384979) (lf 14564384979)) (node (lf 3293443) (lf 8191120065332397817882) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 1035940071326973976) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047702560) (lf 7896125297933001785398) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832853197) (lf 1130514568285077542) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 792724800862027814) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 981870486714056732) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 1035940071326974016) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 675614717875765256) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 7969930296323065118788) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p36319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x358a886c2b10de201fc868847921c2031c0d88de0a18b0a5402880b10e521be41b5876705ea0852861c6f121a2092c14082850086366c6d5807b0526430c0c481b1035a068c6f08d2d1ac6438402780d901621ca437c8767218a3624886912fa1da448617a836aa22f0ad41b746fd8dfa1d8a886c2332219431615a81df218a088a887c193024943de15a8328a1871bc48618d6321a206040e3417982f2445a861d0c3221e33d2861c36f056a36241b586f104960a146d582330502366c0ec829305ea43dc861510f8de2010c8688068a21b01a467a46f18de202ec89846f19a22092c894911d1ac6033415580770da61bc46cd828d224244c40d881ad035237846968d4902d2443409d912ea21b03d402790e121e2443c058829b1b12088c17a8125221a1cc2898c24b223644a2897ccf5225b011c8445121849644a4155836f1a22092c894911d1ac6008c8858d4902d21bc46cd86d3051a077c6c4829b00a2009c06690f100ee1b1c06181b1035a10fc6f08d2d1ba6438407a8555224144ae41a87448de334441259129223a358c06690f1055601dc13186c704fa09846ba8023004e00cc8858d4902d2023438c86f10e860dbc06181b1035a10fc6f08d2d1ba603d42aa8152a2531b4c145828f01060ac489250d1816a4342893c28f224b078413051238f86127a890c15301621d1488fc8350e4d44760d1911b85560dba125c24b1b6944663df8752a22f1b1c0b0c08102c14396872816900fe344288ac0b505ad444e0d1836ea22302c4887c725221b1bc43a981c0a21706a4865510981fa04ca87bc051042a1d8c378870d01aa43c487b813b000a017287bc051027608cc0928215113f1cdc40b87689137049402e88758e621bf6419870c849721d412590fb1b360dbc05a82d70df921d612590fb1b360aac37ecdab04ca0bc46ba424b8dfa092c1b746fd90ea1bf2125c24b016e0ad41558d891b5608cc1168cf51aea00f403446fd8d8e227c44d90f721f6366c05a81b1035a06a40d18de11a5a352407a86fd21bd43ee04190faa207116c21e506f810a41ba863c7010ed521d6363887484971b1c522824b10eb06c40d48de11a9221ce2aa90de8497293451c887721f6366c125824d218e2ce430f85a710e621d43638a4521ee0d4c1b5836f05ea02dc15a82ab1b1236ac10a87670df21ca488180b1019e0354688910799ea441601c8068a207438421486ed0c264406424880f9076203a87fc311026543f63b580b10e021cb2875c6c721d543ee158825ca1ef43dc6a481931a5a36d487cc31106d543de8788d6303121b1c04090f582ee0582879c41900dd43c60c486c7031606346a48d2d21df020487550ed83b20852861d0c31a5943ae0828164a1d30b2c873c0b10f061efe41987248dfb35246b190e521c201e436a86c70aaa2cdc575824b1392054c0c387450e92010405086f50dfa110439387bf085a02c41c380db1b9211946ec50e582ce05a468890e380820272870c6c70902437e8428dd2a18f431c1b550dda1b235d286dc0b5016e0dca86cc1df0445435e19786bea1ab0ad4869c1df0449434605b836ea19f1a44374902b0d61433601f8416a1971b1c864c08102c9431e86286d30da219f433a85c90be2166c32c502f8d2240ba862c30f1b69430e1888db486db03142ce436b86da03041b550c181860dba85fc3bd0f2b160c27947098e121e520f4c1e903d61a2285ec5390d791ad626f87d70d6a1c1e383882ea1771ea41bf50b9829605ba385c8250e16211485bc6910dd5425e84b87968e0b20a438287ad06f942d635386ef065e1b02859c7b106fd42c637786bca15f078c01450ad8e161ea2855c7a90e16211485350a983c2010c10550a78d3a1baa852c37f060a428e3d4878d908e1e32850c68b0d69427e2bf86dca13b048c182509b8b0e18b436e47d390561f4a39fc7070e7d42663f287f50f3d425e4238824a12b03b416b50938e0a1e4418247db908e1f6a848c689004600942da425985620962847c5c90db613ca846c69d06ba0c0a845c017004a0f3a844c0e900d1421e1cb904ea10b02142478397087d319654d8c6b0c023192841c2cd21031d8c4198782a0ff02d405c859ca0fb41b4361507b892a06bc2ccc5150b3141e61f586a907d141de073806aa0eb205c39b5073817e00a20f2c6cf0ff620ac41e41e383c607943445071891e0fa2837c491087d41b63528596a0d71af435186a507e141a6077841b00d5419e32c8663055a419624c80c6a0c7040c26b50618cee1a0c28c505f891606942cc505d8d461b0a82dc47b094541660d081c8a0af039c034505581ce106403547e990661fa20e8c0fd0239072e0e880b50395073606081cca0a703a4036505190661f0a827c085091e10e2826cceb0aaa33c2825c1a50391166e2448409071e0faa2cbc59b0186165a824c1a509161672823c48908220faa20bc0eb082e01aa822c48908220fa2821c6cf06fa20e441d87aaa08308241008028a07f161c36e503d908e20da81dc2b304b940e60f38258a06f1a2c35985bf206b209c3fcc83b0ff140ce367877f103220fa818c6870cf2069c0d48326a05f1acc816c6e920572094814c8471089409e34586950a4e1ad2812c10d02bd408e34586970d69132e26484cb0051408616d8355203f0d1c1a0424184260902358c68b0d61) (ReplayFast.packedGroup 6 0x47de07681cea3eb25741ac896ea3e7079c1578260a3e31dec00987f10dfd47be3728d2ca3db0aa411151eb8d6647a63678827107620e23b7c8190edd35766ae8d150282335a6aec13f027a336a693cd271aba04ec67751e785e234c28e7c0b5226942ee5f191cf21751ad634584bd0a5a15bc35a47078e0e1f5a8f0c2a921b142ee85d82f106d647828f2c6910d65478e27b858b0a32328237cc6f91af1478656186c71a7635ac04080ff02c6432c08a80b500d2339c11e8dc0a3b721243f1c83b0fc542ee8ed8dac8f2f45043cb8847217520a64158828a3bf34ec8758d20a3bb46bc689484f8fbe1fd442747d190761f428edd1af1a7147660749134a3af09846c751cda39e47328eacaf306b22c1a8e9d1cf176d47463728d44a39f0d941ac8b70a15b0df48568796a39b0d745ae478584aa1ddc3ba8823106a1d9c3c291cba1da0d7416851c99b72120c6e151c78102097c12e80230182432a8e2c3ff006201828e1c19f02f147062f99036a1d7069c875515f81021b1c8af51bf81021b1c0168d0722bf03fc0bd8162a2830b6c1b28342a20f03848a04db3857a19f433a915f1b6a36746d985f1220d420e69a860f1a7d36ce15e915f1b3a420c6bd82351b6541368268cd88b2305342c88d44a2bf0ae41b782b92106030c0d686490bda457a8dec48d018d46ee14982951aed46e624c859ca1070af48418a4706d60c3c8628cdf04720bc46b251b78902466a8dac2b9236706a41b7516981be45a28d7c0ff2215438e05a80bb21c544ce06c8cfca107420c15e90c580761b44369806901d6198a841d1af23320ae488990fb231644cc00b910b228a43fc8629083008e4692899d133236643fe0d690fea36743ec899910b228a466415c9113231646bc862908322df0bc48d250c599c2353c68d823302762482841c2b9052a01440ec90c508f219242e8908322c144ce8cc82b92226462c8d78295041a014487d86c7003a00948d980b5018606c4324843f0ba2043c0d4809d228a0bc48d291330d8e291452690e7085245ba8d9d19923630ae41b751afa3320ae40c4836ea3134624689818b1a2946b6842916ea3330af48c34cffa33233fc68151ab8d8e42146c8512f80a20a6489751a9805a023a8d3c8230ecd4696116823319b9466613882691acd46563ab918f90461c428adc6c7210a33aa37cd0f91b3a456c8c786d30da21b1c68c86f9031a066c8cc8d4ca2b701d403c807b1a6635dc0d4915aa31f03248ca46f99b3a34640278db5233a0a6405887290df21cd48c78d4d0346444c05b81cea31f463c09d813d19be360c8d1c03b082601ba8c7d18f009e448409251a18c1e35fa8cfc0df00d146763638483233742146bf5199a29236128cbc04f0162453c095519581aa033c66f91051a01463e07980f5231d464e4238796a32303bc0e7518fa21634ca8c6c6c72109462e06c80d519b546260c681931a5d461e36986d10cb5326e27b8c9a99ff099467f5077807641da8c2c8350e35439e87382cca07b19cc367903d1035460e37591818d9e40f4422517fa2ba37528bec0e522f7010c04e517980fa45e402881ad22ba365c0cb80b10e521be41b5876705ea086a8bcc0c901ba03546c98ce122ef10448b346f584c601f402887270e521bd437c87450f7a1d9c10d821705ea003400890db06e6054c21680bd02ce110404580a31a0545d641a8774a2e71044035514da29a1d9a8b8c05122c1457624a915ca2df35fc675916101aa420a8b6c18b02d202c4047916b8e4a20cc38c516980fe00e404e5167807601aa881c4872205459639480b0a2c7074c130516183b2085a881c07f0d8e440a8afc6810cea0ca41b5515d8d8e16628add0cb0562455e0118260a21b1b1c24190851b4143ae04090ea9b3b443489490fb0de236746c651378e6a04926cecdb50de20ad403d8d9d22ae0dac1b782f5064202d40c481b10352347c89a9136a2b3421469f5157856a444a8aac05d000a04928a5c0dd08fe0b3a6cec6f11b3944d601d8068a2671b540c386c71a06359c69a8d4f1b22365c13881690aaa2722886c2b52266077c89a9133056a36d48869117031206c40d681a903460dac17a914aa2a7453c058478b8f1602c28a8c8230e69452e03f90f11b3a452c0218068a29f1cd48a6c8230e51452e8a28d1f226f3394027829901aa354c69c9137027603d43c5c72b20ea0492167c0b10e5a0b3c380c7010f154526824865ea28f183c691514580f201ec69a51439a6a064c68d514180fe0604871513f90661cc289ec04f222144ee027802f01a604ec89cc05d0f7f02c43df870ca26f347c6d8804f090a02c289ac30f04451d2640b8748a2671a041b5830f05e5443605a836ea20f293431c8a4aa1e3079c1304db584961bc46da50c383ae01ec232845b1b92374c01b838700251bc6187836a8497430c6ba86f121a23624125822f220d092e861824b0da644340c490f11ac64474144913185620dba886d0c31aea36240ea80510de201fc868824b221a36ac155827f1b3601ec14d913122660dcc17a82150ece208c39480c708f202c2899c24b0de209fc6cd829b00f601440d88de121c244be05887290df21d9c89751318de244346d5911d1ac643440699106a21b430c6ba8d8903aa1bc403f824b0da60af414482b104c2008c8858d4900f2443486280d92226)) (q (ReplayFast.packedGroup 6 0x183c6e7422ba3de002c0cf81a90312030c06080bb009a1b1c11591c31afa353409d91b724e249cc6bb91c704c2098c011802703c2058c21f8d6502ce35fc03e9275106a1c6c0468d01244e35e41bb8297047243a293ac7270eaa02c41ad81bea4e7002c93891b723de067c6a6813b035235f48e18145218a0624026807b053a02c439288330e1a46346bf860f1b12361c02e805f047e10146bc86531b0149c6016915f1a0149be026803107fe017a8dbc6c7236d08ae06180c1045649b624280a921c149ae1528d9aa4d3183c3298d62a4cf0ddc168524b8d8e42146b6422b8456492a931d0851b71492e6ae82f523de067c0d481890186030405d804d0d8e088c011802702c610fc0b38d591b723644069813b00f60a74058872510661d4c1ae81be8457357417a91ef028a43140cf81a9031201f4115860f1b1e353c1528de32483359c89d823d1b31378e06090d884570bd46f19241045617b486ec2f501824372115c0c3018208ac32481df1ae9490603e8d5d23de067c0d48189018603040548dc31ac6366c14e913a9bc70304111822903be17b46ba823d1bc547be87581ab1a5206a4690800b1a3247bc900c0c3018202a62f686488017067c0d581a921d6062406180c1009a02a40058d151a4234a406982a1247a480492080b10e52208c3b39163045e345c13e8d1b03b208742e8864923dd458e06080bb21da08548b18d1aa40343ac0d4800b1a420a840cf8d1501a602a43408675041a0cb40268d1d04660ddc458924a8017067c029800b24024956069918b1aa1480600580a9028a43140cf81ab0312030c060804d240208cc1178d51245a48d440b9256a40302a40cf81ab0312013492a82a1113604ec6af915f19fa01dc923876b0fe24802923c0c1017643b410a91631a9d226e02691550fe21dac10a800d000e226a005c0a9033e06ac0c480c10176013492392550542498c0058d5f027645543f8876b21da0854932d1631b2d455602687150e724552931c19f01a6032c92fd15f19f9002e9239255054202a40c480c30182013492f88170e561da410a821b00161744058864924c31214870525fa48e4954054925f24ae49828a6d14d0435498605490eb03521a0433a820d065a067c06180c10dca16346b186490ca635846ad840517220f845bc525fa48e02a487581a90d0219d4106832d0d8e296a92ac0a90352067c0c480bb009a1b1c8df8d5501a604ec02e870d0e2220cc41187310eae4952923c0c1033e08bc11b92470152051486281ab0312030c0269253246a205c0cf92571ac14976363925b86b22d5292cd0851ab1495e3ac8737031202ec02686c70276495609280f302c6059c0e052539ae6494613e8d98a48f034c6b0523f831202ec02686c7027604940df80f3247d02a60d4924705f602a4927c2371b81446605891190389491e0cf81a921d6013468a8d2101a60a84923923704660ddc925924d86ca22f2925d0eb033e34540d48d2106ee06ac694923d03124926058872510661e0c1685247a1d606ac694923d03523484150819f1a2a034c0a290c50312030c06080bb009a1b1c92080b10e4a20cc38c915f19ee00b407f816302ce023c046844104c610f48e38d231a36112430792459a4a194c696524384c60b5a920c07b00ee346c9138cf6a47b1b1c24090851a4502a60cf81a9018202ec02686c705f646fc6aa80d302760174386870f106620d4392871b247a02a414a829b1b3e363c8e3922704c2098c6838023011a48fe0b38162a47b06a40cf8d5501a606ac6df8189009a1b1c8428db900fa48ee24080b0a47312048c68db8a46f367c17d8d1ca46b0a6c0ec807b0e561da4058821d0ba218ec32490e11bc148ce07a819300f60cf417d8151242e45443a35231a39a2eda88fc0130162447c379522f8e5a093c3f8877aa45b35a46c5912581064492915c2ad0c9109f60f0827ca4531f0c252522780fe09fc12e516ba2d602c2912c7270161488e23e92218162414625290510e49470e06980cb1a9a470c680521f9b160cf46cf4d5d810647ca13ec08304fa097a693cd5d1a4d486e02680cb2435487606980cb1aa2352c8bd8cfca437023402f9219a31e1c7290bc0f5024948460769210a42b06a488d5211833e432c01190eb01021a0433a911d24220cb2909c07b049d484615480c7241608928f2c68b23c9482e32286d10da6482a907c2a905ae02d487850f581021b1c87a520d869a0b141c1520b89121962904c34706b20df2862cd3901021b1c86290f5833e43d2903c6d3051e0a34902c2a704c1480639680b1090246346ac51f58336066485b834323bb21243ccc83b0f31445e02680d3031a06fc09291510ead43c607f90caa18b34e487590bb0d0219d48628327065206a488b50c59a7242ec561899b21d6020436386810cea1b4c86291f5027647748788d1ca3eb43ac04086c70d0219d43698d51235e43c68af80ff065a059415480b521e20b5c178828ca18b08e486291e785e2352a862c13b05e2345a69cd0bb1586480469b91e71a5e431466c82331a7234cc18783151a76344c09d91f4a18b480486251e7a3ce3364901c03b20ad48068ec9200a3c719d433f91e2a403479c66c51ff8f961e9c39151e7a3ce351a8fecd3123f7038c14282d6a3cf2b0c11e91e71a7145ee03f80e3050a45ea8fcc8290f59) (q (ReplayFast.packedGroup 6 0x3d41ab816722a606fa1abc00b05f634ec03c80d3023e062405a80bb009a46a48f38dbb227600ac016802f0062341c6b58db7013a027c8bd826308ba48dc6dc8233052a11ec874422b8276034c08f800b031202d405d804d04560bd41b5835705f634ec03c91c32352479c6dd913b005600b401780311a0e35ac6db809f22f6117491b8db904660a5423d87bf00c944ee0058d3b01ea06d408f81b30276034c0c4804d0d8e44ea8f3d1a9001634ec07a81b5023e06cc09d80d30312013436391d72277017c38688330e6244ea8ebc0b5017600ac01680311a0e47bc6db51bf818202ec0e981d923ad46a60da811f001606cc36383f3237e36ec8d48db707fa36f42818596a37f100c8df85031b7946a60058d3b01ea01e40da811f036604ec0698189018602d402691e7024e1cc4419871923fa12dc22084652352341a8fec0b5017605a4683804123df119404f51e78d8e359a8e1c00b05ea0dac17d8d3b01ea06d408f81b30276034c0c4804d0d8e059c0e09153a2a61d5a8dfc3f301860fe46db91bb871e0fa28aac6c70e8e454e41187352277049c6b3c4f50b2d0d5e11582f506d60d746be422b8276034c08f800b0312013411582191a6601e490b87310e6e20cc40b87190e1a1cac1ab80b11ace3594017805d047a361a6b3c0d3016a02ec0268d6700ba00ac0168d0122f602746bc82812375359e0058d3300f2034c05a80c1058635e48bd82d71a02098c38dc02d22750d5e36386810cea46dc6c281b1065a35f492e91cd0852466a10cc13b01a6002c0c4915306ae34dc10c8d3104fa34d414d889b046e351a10cc13b01a6002c0c480c30182013411781d51136455415187f11a921dac10c43578312454c38d813b01a6013403c92170e621cdc41988170e1a1cac3b48d671a0a0d5c016822f00b9454e09d80d304660a5444d4d67809a04ec0c492170e6e205c3b4873110661c3406980c30182359c8a9889b00ba0a8c003802f1bc6086610c85d10c91454e117823724a544ee0b4808c9bc7366c13e8d749acf013409d8189242e1cdc40b87790ed21cac03c80d3018602d406081d9053602c410e85d105ae19241318251049e48d431d833d0362370a38dc13b01a60624060804d0e3601e490b87310e6e20cc40b870d0e561da46f18233045e08dc1ab91fb1ae50d5e0c480c3018248b40ec829b0162087488685d10c9236aa115c1b500161b540c3822b0e3601e436a81b50016061c026813b03121c6c90b873110661c3439b88170ed2378c11782330e6a208c3a380f502ce03041ab815302a215546b3922d1b4e091c0d8921e9acf030491391fb1ae2359c0d892331ad5378e09d80d30312030c060804d1136017414a829b0546001c017922d0432489c2e886491b351c6e09d80d300160624060871b11360a5414d8d37244e34d238dc00b018208cc1178de286af04ec0058189009a1b1c1ab88170e6e485c8ac4357836a04ec069871306ae1c6a6f1d1fd1a6d0d5e3b486d5036a002c0c386c7210a00bc00380c11ada378c11983569bc704ec069818901860304026889b04320a8415185d11b721924125471b8daa002c0c380c1009a0174119822f231a35b41abd1fb1b4108ae00581670276034c08f8189009a1b1c699807901ea485c39b8735102e208c395874702a2054c8cd807903121a0433a85551b0a06c41968d7d239a0d5c21480b08017062406180c101761b1c0d481ab033e002c8f7822b0e36470c6be8d851a9a49c49398d77238e09841318023004e058c21f81671afe01f46f183771af2495c91388171a021c7c0464de3827649c48e181bf0eb2205c38f915f011a340238dc0c3018235746f1913724da1c6a89bc07b00fa46aa38dcd5d045647bc0cf81a90312013438d8d8f1a9e034c09d915301621ca489d8823000a44da8a9cd5d0186030415280a91b3544ee8f7819f1aba353c09d80d30352363c1158189016a030405d804d0d8e1c94394883310461c643a98735024a48fc079837702c6362c0b382d724d2098c046471ba3de067c0d4818901760134363913b0e3604ec6a98d5524be0a7401680ff0162058c392816710661c64046826f23cd1c6e89d822b23de06a40c4804d0e3600148df8125053a454a38dd13b045647bc0d48189018202ec02686c70e36058c01180f3024a1cdc40b872b01620a7414f82250bda370a89dc19f00a6034c8c580cb2436354238dc19f00a644ec92a81a9227649f40b3819f03120134058872524d220cc38d875304d207046a8527d853a0a4c6cf513b82ce06a40c480c30182013489d921b24d202c493bc29d053e02a46e15269833e062439288330ea6070492f521b828a43140cf80d301ae356c67e910324d2356289dc1670e36098c907471b819608ac8f781a90312030c026808d24361c7438d83f3104620d439a8727025202c427a829d053e370c2f683ee9bc7357411591ef033e06ac0d48189016a030405d804d0d8e36fc6af8d9701a604ec03d829d1bc602c439287291066208c38c87530e6a48fc092837701e600146d3816305ae059c8af8263011a34326f1c1ab0d8e49e2115d1ef0016067c0d581a903121b1c17a822b1b0a36fc6af8d5d1b2e01ec14e8de31ae249dc89d9279a4f249ee8428dcea4f3030c06084830152378293bc22b03560bd40058d851bc635c411e8ddea4eb) (ReplayFast.packedGroup 6 0x9c0e98cf91a6201dc016822f06f702c48b187250ba220cc386837a8e370d9c0d081ad0e361b946aa471b890a47f40c4804d00f202c431d872510661c641b381ad0dca01e406080bb1b1e097491382630e36341a91ec6e51b1d18ee24291fd0312013403c80b10e4e20d43de87750e8a0d9c0d081ad0d8e421403c848503121b1c8e686e51afa46fc6678db90aaa183c5ee8251086210cc19b833f0dbe18ea17ec2fd05ee40f28e6c6c7239a355290ec60f17b947f61b381a1035a0d5c00580c10d8e034c06a80cb01ae34bc6aa8d5f1ac6354467e8d5b244e440c6a791cd9ab20cf4307855517b90d9e02a800b1a260d5c69480bb01861b1c06083671a360984013843f1a46155468c81e11a2e08bc55b5163a1fa085a1b3c05506ae34a491e8d190e42002c68980790312030c060804d0536458c69686490ba20d9c10b876b0fe21cb405880d501ae34743298d24a2c7015468c829b06ae34a491e87210016344c03c8cc50312030402686c7231a348c2aa860f17ba1b7c3728337067e34848898d1501a602c439388350e8a1dd43de8251086210cc31dc629001e0e2c1c6903d02d6054a1abc055035e34641ab8367846e34aa1abc055035e34640d88d21034a34543408675065a0d5c8e691e70e42002c68980790542034c0c4804d06ce1dac3f8872d016210a48c68d2286cf0a841ae821486af01540d78d190e42002c68980790362348415081a51a2a034c3408675065a062406180c1009a1b1c1ab82170ba218ec3248d1d1a5a4214691848301621c943938833106a1c643ba83671a360cf430782548c771c840058d1300f234540698d21031201348e98d611a5a18ec8404721818202ec0e981d904c2346a1abc04d00aa06bc0d88d210016344c68c81a51a2a034c1ab82a10ec620cc3c1872105a248da390c1af00aa069468a80d30016344c03c8d19036234841508189009a1dac3f8872d01621d9c41187770e421b1c1b38d1b03b20cf412a863d1a5a194c692908508f6348a1b3c00b035e344c03c81a51a2a034c06080bb04ba489c131871b19ed0d5e03c82a10312030c06080bb0d8e458c3b587630ece1fc441988230e5a1e0c3d180b106ce0cf468d826104ba009c131843f0596348c68e848308f6491217cc1890d8e1dac3f88739025616345ca42198d8e120c92c405586ae0be402a811f0d0219d41a9832d0431466e131825c953b030c06086490ba22a7410d421985f62daa02ac35700aa493c00580551a76086406082ff247e0be48cd51d78c1e363a8cdc6c7210a36e42aa8a82a1030a8c02680d52491358614a80c3018219242e88217153b420416840558182086417f923f06ae002c8898d2f23fa015237fc2611a9d0be610c800b0182466c17f82f91a76444c69742ff834a06c46aa42f9a3360d5c10c80c105f208dc6e091131ac10be6060811f0432466c91f8357018602ec36a86c70d0219d43698055065a487417c829505360a8c91b8d8f1b86098491380271a0e194c21f8dbb08e636e4224855515390be68df80f500f20624061804d0d8e0be46dd80d708fa02c439287270e5220cc41a88230e1a1bcc3a287bd0ece085c2e890851b7215540a9816705fe0e14004837b87d60fcc03042ff816a02ec0268013085a00ac0168441013e341a17cd21d05fe0be48df80f5009a1bfc10b876b0fe246346dc84810aaa0dea37fc0c3018217443248dc30baa37021bdcccf00f20624026872d0dfe1d2c058815301aa059c1a791d706f6004c3d5838b071a491e41d881d0ce5487636390851b7215545ca405586ae086406086d50d8e1b4c889836b05ea46346ac855500aa0a5414d82a31aa2353c6b1922719fa194c6ad847308922a7202ac04d01ea46346ac8555090201e408f81890186014c923876b0fe21cb437f87390e9602c490b812b02a6462c06b80551a4e13d40b38d5b243a103c0ea83e9070a004a91fcdbf2226357a8cdc357023e1a0433a8353065a466a91ac35914a148ce11b8ddea437098c12751fd846e35828f7cd45034a34ba8cdc2fb06b22d5a1abc219023e002c06086c70d0219d46998d4d222606941968d7d1b0a466c1ab91e786ba49728cdc2191a9a06946c280c1023e444c6be86810cea0cb40058d33018602ec363919b1aee0984013843f1afe15545b4c6c716d20d945d7519b843235340d28d850182444c6be800b1a661b1c19e8baf06af15548cd422b8dca35f210cc357224208ac1ab8219001634cc09d80d30312013490b873110661d4c0e251c3a31a36828a9c233227708dc6d44219a242086288bc71110461d5c0e24357a22e0d5c10c511786ae06d408f800b036608ac09d80d3031203040268d331afa03d490b913b222e1cd4680816710461e8c87191531aee0a743c4c33d06cd0d5e0da811f001606cc115813b01a603041ab8d331afa44ec680878902ce438c8a98d77067a25428aac2f10511454e131804d244e0a046bc8d65052e08e401782cb00ba1e1e8c787868f1344ec680800b1a6608ac09d80d30312030405d804d037e1efc3ac8363067a205c6bb878904c2097491381e104c635e46b28239059544ee0058d3300f208ac09d80d30312030405d804d02d206fc3df8759067a205c6bb871f04ba098c016808c8f7f03d403c915502a10d5e0da811f001606cc09d80d30312013436382fb1a76)))) (q (q (ReplayFast.packedGroup 6 0xa1631d81af05fe08ac14282198432358a142c0551aba486c05781490296059c37f800b228a062406180b5009a05a41428483231a348c684813b22f6438c6b68263005e075c127877710461bdc38887350026017c939838507e613d41f4428582d202bc0a4814b21be4394688847b0852108413182851bb22f2c1298d7521861ddc41186f6a43746ac2418d9a85ff18ec0d880551aba08ac17f8d67a4ba4a0a17fc63b036206bc115814b02ce002c02a8d5d228a062405a80bb009a1b1c05887270e5220d441187450eea1ef439a87bf210a359c6b182ff1ab24924307842f04a611040458263014633f26b3c1490296059c0d786ff001601546ae914503121b1c0b48d6719ee45ec90d47bf801601546ae914503120134058872910461cd439288330ea61bfc6c78d4f1a36366c3df917b248118ee00580551aba45140c4804d250e49e431d81b3045636d414f80b10e52208c39a924b1a524a046af524ba49601546ae9287001618ec0d9822b1b6a0a7c93c914503121b1c2aa90851ab2348c09d913ca497002c02a8d5d228a49e40c4804d250e18ec0d9822b1b6a0a7c0588727106a1dd4363816702964a3c0a58167001601546ae91450dfe49e40c4804d250e18ec0d9822b1b6a0a7c0588727106a1dd43638555210a35640b48d0922f6438c131924a8c77015493c8d5d250e002c8a28189009a1b1c0d69289067a0a74058928d0e4e20d43a28775045605440068255251618ec6f052798186030436380a924c249e2946c16700aa357494381ad25120a7419e800b228a062402686c701621c9c41a877504564a346f0928f9abe42140b48dcf1a1a183c871826304a54a36944928b8aaa1b9486fc6c721bd4a263638dbf210a15546dc5287a35615546cb528581ea346a941cd8f053e370a8fed1fd1acf359c93952818276448490b524b801601546ae9145049e094c0eb8d750c1e492a93fd22d1b3547868f082f1064d49ee2778544a437346c67b8d1721c6075c90d5273809a04ec093527183ba076c936c629207949ae02a8d5d001649a68629083a1063522932c60f0865497e19d8335207906fe00580551aba34d40c4804d037d1efe02a8d5d1a9e002c69a8189009a340c0b486e51b2e06fe0d78d1b0276485c3df8355037d497614e926aa4b304ec3df5257853a48826d8c6f11b6149568c787c6a4a70d4481e5249853a0cf4007801102ae10ac12a52458dca369a10cc48304314806363927a84331b1c10c8485240148b63728d96a403069493d51fd9b7e06bc69048738e4a02c238dc377067a2b8237fc6d10da608ac32d4367a4fa0a5c6c743578162439c39288330f06499c6c782651ad508ae900805580160624026835706ce06b40d0871b00aa34cc6a68d7d1b0a46dc03c80d301621c944198783045635e4933823f1b0d08ae1b381a100aa3534069800b1a6601e438d8189009a0d5c6c291b701621c9441987c30456194c6c38d81080a129202ac71b0186030411586490ba20d9c0d08357001602ec02680550dfe35146af807901a648b48fe923f1b4e0ddc6b081d303b221ca91fc6c70ca63754919d08508f6373a916c6ff06ae48ca8fec18901621ca44118767018202ec8b1916124c921ce1308d968dff1c6c06180c1045619242e883670342002c0c480bb009a1b1c43986ff1a5e034c87091df04c2009c0e9843f22c601f469f51dfa28a34d40ec9162a1c31b1c24091588dff21cc38d80c3018208ac32485d106ce06840c4804d0d8e01e487086ff237e458c2409258a37f035406b8d510ca6356a37fc0c10176074c0ec86fea1c301e443980550e36030c060822b0c9217440c480bb009a1b1c069908521c2074c00681d904c246ac240855501621c9c394883510461d143b3815706ca086a870d163042e11f424087631b9620cc329878324ce3682439c055001608cc11782371a8e36a43638d73210a09f46e88d990aaa1d7619e8bd880ab1c6c06180c1045619242e88367034206b41ab8055031201348ef8d55237e36fc03c80d32472493c8b1471b81820d9c0d081ad00aa002c36a875d05420a5414d91df1aaa363c6cf92271b82061c68382370e351d760608367034206b400586d51a6635346be829d052e35dc6bc922704fa361c0c38d011aca08f438dc169136908ae1b381ad04560dee1bd82a3054a35f21bdcd890542370a115d1fd06ce06840d683570016062406080bb009a08ac6c48d491ac6370c6f090e100f202c439288330eba0dec6cd826104ba074c0f082631aea08bc01781f686f7002c6a480790312013487080b10e4e20d43ba8745016a1b1c19e81d9049e098c872887302a908ae8fe8367035a0d5c00586c7045636146df8d4506f6365c19e871b2103120c93d471b86f6365c0ec800b1a8a01e40c4804d0d8e02c439388350eea095431dc60f24f50dee0058d4500f2062406180c1017601343638261004e074c0f0843f1ae2373c117802f09060dea115d1fd06ce06b438d863b210208ac060923f046608bc916523f890a0624026807901621c944198783035a1b9406080bb1b1e367c12e8263059942061b381ad00161b9469d463b86ce06b40d0871b090a002c0c4807b0c7634cc69d8d2f1a6e08cc1bb90808e3712148fe800b0d8e1c6c8628d33247e4214841523f8016062406180c101760134130922704fa) (ReplayFast.packedGroup 6 0x421437b405580aa02c237bc04d19a2372c6d08d7f01ae11f40ec82330162458c39287270e5220cc41a88230f061dd43b382cd04aa085431182670b520bf20dfc0a705661c42053c5550016029c37b848d037e326a37bc00b0daa1b1c36886d3092e347c04286f69a3f029c68f47bf8da21b4c331471ba23a3682388c5552355029e2aa814d00161b4c053848d0ca6053c0df8d911b421c44063807f1a120a2c13488948e2336846c886d301de03946ac8d0905161bfe134871a837f1b1c388414f8da6020c12e8261018e07840df40a780161b5436386d10da6029c14e814f010a124c37bc43d087e031c1c887bf08ed053e2aa819700f201346e580d708fa02c439488230ece125c32485d1015235fc6e8823722c1029e2aa819700f2029c0a791aa814f364404191f304c2074c0f080a6829b053437f8d5705721bdc6df4d5780161bdc6a9c36f1b7d1c4604287110879347e2aa800b19370dbc6dc4c4b84ca36ca37bc07900161b4c19e8d97010647cc159825d029e09846c28dcf03a607841508d71045e312c37b8dd49897013406b847b22c62efe2e884970c911bfe00586ff23624a223dfc0e30cc51c4625980c68dff15540a6807900161b4c19e9287010647cc159825d04c2074c0f0814f014e1bde24480c70ca606fe072828e829f020c1598261004e1b1c249843e814f01346e58d7f1ada125c06b847d054208bc32485d122c50156394918f00c1002e005814f01aa032c06b80551a6e33e46a091030ca649aa02ac0550186030436380a7034606948c681bf01521bdc37f8dbf1b9e378419e921c8dff06fc3638bd90dee03040618055015206fc8c680a7034a068c0d086c70cea19fc19e8d211b8636e430786ff0a32326c6de46ff814e068c06080c300aa053c06b80a90dee0cf46e180cb231a36e43078d071b7606fc05a86c7081e312c25b84651b6e0ffc6e046f78182030c02a80a9014e06940d18d5d228d06fe061918d014e06940d1805501824a2405482190c76029c0d280c1018601540a780cb01ae02a410c8d5d250e068c944833d034206fc2aa860f0dee376c09f895c8def053c06b81a51baa032c68680c3016a103c5df84b708ca371c1ff8dde884718ec6e941bf850a33dc8818d24814f053c0698055014e1bc46a940a7829e034c0658cfd01ae356c8818d5900aa35746a781bf1ac6183c3638d55014e0cf41c38bdd1aae10942328bca814f053c06980cb19fa035c6ad91031ab201546ae8d4f037e358c30780d51aa2029c00591450d0219d46aa91cd067a357c0d78d1501ea108c8f08d4a8847013401781d723e209520dfc14f01a646fa0a7c05501860304363814f210a02a4935414f801601546ae91450312030c060804d029e06fc0d081a3034a0bfc93c80b10e4e20d43a287750f7a02a421181530dee4a12211c6c7210a451c1158d8d01ea055c1a5833d067e333c6df8db90c1e4994218801107160e342bc86df24da0942115cd2d1b8603d419e8156837f053c00580551aba45140c480c3018201343638d1f036206bc17f822b084642140df86f70e8a20d439380b10e22472419e8bdd0dfe18f46b146f782a6055407a833d1a4106fe06080c300aa06c417f800b1aba45140c4804d243606fc05844238456347c0d781b1029e002c02a8d5d228a062402686c702ce1efc6d790850e22472407a833d17ba055c31e87471ac6437c4118169027611ec21186f70e6a344490b8dd9178a430c86e4daf82ce1efc11580c10186015468f81b105fe06bc0a7800b1aba45140c480b5009a1b1c05887250e4e20cc41a870d0e8a1dd43de90e5210a363407a8157067a35546dc91a902764994004805e9b1b3484691924924c91efe11580c10186015468f81b105fe06bc6ae921b0f7d347e02a8d5d1a3e08ac06080c305fe36d414f86f11b19347e115805524f2053c0058d5d228a062402680b124821bc40d68db5001601546ae9145031201340588727106a1ef40a786c72496421468f800f01ea49946914d1fa496354c3639085001601546ae914503120134058872910461cd439388350f7a1c94419870d029e347c939813b09ea49649328daea4b3030c026838500120fa41f9805ea49701546ae8d8ca4831c9c41a87bd0eea1d148a281890d8e49040aa8153001e451c19e8dc3210a49946dc5241831202d405d86c702ce451c87292411aaa42140b48db91a0e183c02084310882027a920c6c7067a2f7484291fd8dca49d2872cd631b86439419e826302ae00341275147a4fe363a397c72f0161053e00580551aba45140c480c301820134363814f0342068c0d2928905fe4a1c93c833d01621c9c41a87450eea1ef4115908504320a148a380f502a1451e210863b8dca373a210c573067a183c2aa85572492094c12a842f19a61b841a89270850b34a42aa8d22843337842aa90de829f01540c480c301821b1c31d81b1035e0a1417f814f0842421405491c9067a1c4437f82188e2334b42418d228dff013492c44219aba02a490d42ffa4ee35746c780a924b9053e142863b035e002c02a8d5d228a062406180c1009a1b1c0588727106a1d143ba9085015206fc0a78151001a03d412a91471a59053e31d8285037e1ca441187350362162c0c486c7029e0cf48fe8d54837f1ca441187350e4a20cc3a981b100aa35746c781bf1a9d)) (q (ReplayFast.packedGroup 6 0x208c3b38727106a1d1404a8385001e00441f591cd02ad35ce39388350f7a025403c91970bb1343e0ca80790016013436382ad0c9242142e892271ae6361c0ca809500f2002c02686c7054202c439388350f7a48842028dd11b3210b4224833d1a1e230c07180c6a44301349105241809a02c439288330e1a018400391629ae7065403c804d1ae6361e6c3840524ae35da913c08304ba485e16a80c69ae700440ca8079009a0a8405891630e4e08dc11788351ba235cc3a28775249249428a7c09500f2013436380bf018a11e48a78dbf199e065c84284971b720dec13380b10e4a1c9c41988350e321d143ba87bd23e20024007801107160e340ab81530696485c6c7833f0c1e094421886df0c52111481e521786ea09746838263089202428f8d265085a363c22483751a0d46a60268009249e01828a7c479012a01e402686c7032a125c1bd80b10e4e20d43de90852352453c8cb91e1a4ca18ea8cbc6e51b9e365c2168375089234328a7c04d012a125c23c8079032a0dec05891a900161c9c41a8745237e465c20183f30e52208c3b38385001e00440ab833d229e13d41f691cd8ba20d9410e514f88f2031405f81490dca34a46cb8ddb04c214248a751a98e4e20d43ba8745032a01e486f85d9249246a28dfcd850dca36228d4c727106a1ef43a2819508f202e405f809500f2437c2ec842d067a1104221844902aa37246888167008a027a8cbc72510661f0c23c84a4a2ff0254363875d0bb1454e68383751b1d453e0118134a25f112463750e581ea49ca6e3c0b1229e049a04ac0950d8e002c6e3859ca1bb1b44369865ea1871b1c6dd90491aa9378e0a2818b23123554190c32106e5360e0718d829baf1b1c21fc085087d371e04a84990916370e36886d30cb136c614c82a31af136be17d8da58c1e2d726c1c2a9018d355e3638d512092368a6a9c6c71a3e41246a7837519f9347e68583751b2533466cd83751a21076e3a287750f7a076a664c3f9093d330e15b80a899371b1c00584790b392fa615480a884a745fc69241dd809a17448a991628293065403c8148828f013432486530ba2051c6eb41db867a0a740ca80790aae153c924860f085e09544678253088218a400681d703ba076c13186e102a2059c1a8808b207a330c664804301491e1600587738d8e167238dc00b009a1b1c8ae84951a32168407a84f50a06049c09f8d828e23013491b8da51a3a04fc09446f98d8e1bde24a859c8bb70a9403c819500161b1c6bb915d092a346c2d080f505f613d48cb45d98e52208c3b38d9b010647cc6c4835306f6002c0268de3054e08bc0ea8261042a008c17a82fb026634b22e9c00b0299164614b82a11af1108636886d30566053c331414d8d8e46e20a4c0f505f6465a04ac6c7210a02540a68de10016373c0a480c901a6035406580d71abe369c6868dd5223a01fc6df83751b2e183c19e84210552109624480c6884337846c284210baa377a210c67d0cea17c45f44375854e489a0a4c095029a37846e78483029236fc1398d970c1e0dd46d88d8486eb02540a68de104e6365c03c814505ee369c119912f0b2229da17bc00b223509ce0059130829302540a68de1090601e40268195054a02c439388350e8a1dd43de81491aba365c307833d084209540068150829302540a68de1090601e40ca804d054a02c439388350eea36140a48d970c1e0cf40ec8254829305346c280951bc2120c03c8195009a0a94058854f0aae05246d3823301060a94058872910461d9c39288330f06334c16890e706ea098c12f81d303c2458c10a8d710bb6176417b8273207905260418727106a1bcc39288330e32053403c804d054e489c12e82611a1a098c0e9802d037e023421281490025154e37c8d7a8a97021424380f1018d053636390850299099e6da8dc2837f00b4048414d8aaa0254930819700f2374c133814d1b22152c6dc82b505560bf40df454b8aaa0254053414d84ce02542aa814c85fb034c06a871b1ab1099e04a85550016029c64d41bf9afe3684119912e829b374c15886e51b71029e3728dd2812b1b1c84280a7029a01e40268dcf012a06fc14882ad056e0ae41598da71b0a36fc6cb80d503b208cc0ca826708521e12133c04d0162458c39285d11066166c3868dc7238a377a0dfc095091a029c6e7814d00f2002c3298da7029e377c11f8d97037e062c6af80ef10f6031a0dfc293047e035432485d1009a02a46c281d922c2458c3b3842910461ddc12a4095814e373c2a7855719a6053403c804d1baa035c23d809505220ab415b82b90566369c6c28dbf1b2e08cc0ec819501621c9c394883510461dd43b390e704aa43b413582670c220bf204ac0a71b9e375423d800b092e02546cb81bf032a354a0dfc6490ba2029c6e7847b01ae01e402680a91b0a377c14d81d9028f08dc8b14095814e375406b814d00f2002c02686d3010647cc12e82611b0a098c0f080c71ae20b541178da7051e0a548738095028e269a053c0a705724a240df80a70a96154c2aa814d00f21b1c84285d28baf03540658d048ba70acc15b82ad052201346688d911b4235fc06a81d90466191c6e8859b1b8a00c41ff80610e1a20cc3b1877322c2085412785d70ba60bdc1358267207906fe05382b92512029c15b82ad0522152c2a98555032e053403c86c7037e) (q (ReplayFast.packedGroup 6 0xdec05887250e4e1ca4419883510461e0c3a287bd0ece001c1158dbb1afa099c84282331b72458493285d1070e0b462cd8db6845702541bd86c7067a2f748c6822b23423622115c8f3227601e404a833d02ae03cc005804d046643b48b082f505a204cc115400791e644ec03c804d03ba0dec0588727106a1ef439288330e1a02a40a3809500161b1c0038dbb0bb235f46c79085029e08cc6dc80b70bb6166c6db8031070e018421683f3088212da2edc0830ba236a2003c8f3227601e402681dd06f602c439488230e6a001c6c4871b2399001e479913b00f201340ee837b01621c9441987830152051c04a823321ba176c04187111b6203142e8800705a31b1c31c8bdd06b20b42003c0a9046601e402680b10e4a20cc38690df000e166c0308dc907e60ff41f791e11bb9176e0ee80951b36176c8bf4db1810602c439288330f0641448b182f503a6479c12f826305951c460418711015136a68b18d6583a6097c13190e68e230984388825c83bb23cc89d80a9028e01e40268da924fa02c439288330e1a36c46b28d7d046607640ee859b1b6e47146e04d6580f201340588727106a1dd43a280a9012a1b1c19e88c302ae05540068167049e098c13482651aca46a602680b10e52208c3b3872510661e0c11991ca9b6323cc89d8079009a051c6d4927d01621ca441187670e4a20cc3c180a9012a36046dd823321da0bd48f382d09b53125c0a3800b1b5210846c74da99b5223cc89d84970152051c03c800b009a0a5c058872510661e0c6d88d770466499c8c88d4ea27706540c590c3237d3596680917d1ac936a605488f31b02364c6dd82a101060acc130825d032a1c460e98263239102a64798147012a002c3638da30e2202a46d58d9d1af2470c666c4890f0a362c307913b15751e16158814e81531c4447981471b4601e4005804d091a0ae46d4814f06e619246c582f50ba202a46bc8785046e0a6c6d3819720a11c460a3871111e6368c6ca848b0f091c460a388f31b46123466188f3028e368c2468d9f032a333404a80790016013436385911af202c43938729106a208c3a287750f7a1cd48e184210e22362c90f91a91b4d47c619e82fb16a9154e1198552a3c313d428481491a59001e03c804d01621c9c41a87bd0e8a02540158009000a001c016842d02a64724688844102ce098c05251d784ba363a8e6c6e51b09472603c804d01621ca44118767012a08cc874821505ea479a388c00b0d8e168428a84f50a061c426d8c00b084136566cf8be9a48a36aa479c49b05ff051c3df424b86f636c41254147812a002c36381471aba0aa417f8479229a02a49308be904ce166407880c70c7a23ca5f4d261012a326c19b45998d8e16746ea42ff828e0aa4005836f05fe051c1548d5d012a002c6f180a91b2a2fa42cc91c89b2b36ec13380f10a96365406345998d8e16628e4d23d1b35378e24a84971bc617648bfc6e5066d378e24b84891bb1166619e88c30dca031c0788dd885ff051c154800b0d8e472417f81950326378c88e91bf0b32348217fc2ff028e002c154836e85ff47240a3800b05fe330c5f486f91b7d36568408db897d3357404a800b0d8e167419b48dd89ea013428a85031a36365407a813f024d0cde3638d971bc2421419e921d1b9d0bfe03c804d2392051c15482ff01621c9c41a87bd1aba02543638be911ba333c6c78267210a0cdc6dc4be9a3922fa40a348dd8dca45fa36fc44911b9111e3638bd8866f183c8f88bdd08620e2c1c6833f066e1b7c22284472079472624b849b1b8546fe0ca81971b7d051e005911b028d453623c87731ae54396345902ea0a345340584d0f853643b20a3c6c71a1e051c6dd90510ca642148e450519a1e051c6dd80790016013436390511b7e430c245818b0ca616841bd84f501621ca48ae88231a421cd487250519a1e051c6dd80f1199e35f404a807900160134363819720a2194c1bd826701621c9c41a87450eea1ef48428db92102031c1538d8f03b2183c9328bdd04a210c4007838b071a0cfc19b86df0c52054c2bc903ca1031b1c04191d711e5414668781470bb312246dd41479a1e002c363814708f2167436385d924c242046f045d98d8e42143298dd50902372a0a3d051032a343c03c91cd028e46fc0ca80791a1e47340a3837b012a1b1c84285d923c20cf48fe8bdca3c3002c6dec6e51baa365c0788dbc8bb3065403c804d01621c9c41a87bd0eea1d1404a86c71bb2176486f80f1067a0764924842d1186055412784410116059c13180a31a21051e00582ad0ca6489c6c08d93054207640a351cd9a1e125c2448dd50dca37628d4c1d924922f740aa8157049e453e216860b0c221b8c2bc80fb01f2494a828c00b0df1361e41a87bc9a1f343c00586c71b0e16726dec083054e031a21ec0850879361e24a8d0f812a01e402686c7229e35cc6878dbf1afa065c8428db91b0e0dec13380b10e4a1c9c3948833106a208c38687bd0e6a47c41c2800f002246a41f9840307d20fac6de84f50ba214248b18d2100b6049a6c3c00b055a489c6e08d8f080a0a6c9104d738d8e11f49194d0fa29e343c1bd91bf0d8e421403c8195009a02c439388350f7a025482884031b0e35cc8f0819500f2025439388350e8a0cf40ab80f3001608ac6ee91978a1204d26c3c3f300f2065402680b10e52) (ReplayFast.packedGroup 6 0x99c30782538d8e32aa0eed15d0b3245142ec81dd067a457408f86c70906183c4658bdd0aaa076c6af88350e4e02c406680db1a1a094c20882728bb3457410c82f68baf05a46884599a10634e20abc0070d8e339c6758cf5067a183c5ee915d209905563de87750e8a15540038cdf19ce33040ec833d249209540058157229e05522a8c653055a001c36a86d30aa234e469f8cd91a8203a424b80c700fe0b44239842711bd15460a3849722ba0ab40038551209a4a24074833d118a031a2a8c2ad000e1b1c223833d19ce03a447780c68a97372c06d8d588843155417bc6c70eb908ae0038cdb01b633b20a3c147045509ce01c9052845745748a34073807e01ca0a3c00719c203a415684970c92031c00a801d00d60f8409a40a98072467a006c00d053a0a6c6be400d84e6363a005c24f001a07640ab8d7f0aaa3612003c6c7210a051c003800b2262001c00591b10455001e00380a9028e34ea054c6c7210a0bdc0548d5d028e08aa1b3c0c507d102a605482f706f6051c003800b1a9208ac69b8d3f1a6601f42418367012b066404a915d1a250d9e11980d50106001c02680b10e52208c3b383671a260bec6b2821486cf001c005915d23a105e60bc8d2c85ff36846c5860f1b550bde24b8cc305ed0bf651d835914710bde0548497028e1644003800b0d8e34dc69f8d3301aa08cc17b85a10a2a140c6898d4303320bec09f889a85ef001c00584211a6a01f469b80d5012a351487091a8833b15442a4903c828f1b1c040800b033902a600390c50d8e051c17b82670152183c93140a985ee02a41538d8e85ef051c00590f1000e002c6a486f923a108ae003926883bb1b9490041798c1e346a0a3c00700161b1c0ee8653000e002c363822b092e002c661914d055a125c32485d1028e194c0bc80070016013434086750df2489c04a8431065a43ac6998d47054208dc8ef42d18daa1b1c369808100fe021467c84730dbe34fa139c2a11aed051e003800b0d8e051c0eec1dd1a75051e329800700161b1c0a3822b83ba35020a3c6c70ca605e48428147053a01ec003800b009a1be404a8d7301621c9441987c30456374420292208457194c0bc8007218a109c82d4179800e002c06980cb01ae356c68581791a81051e329800700161b1c0a38d5d1a6a0776040819d81fe0592054c00700161b1c69d8d8f010202a20a3c147055a001c0058497244e46ac6c98d771b3201f423d82a1080a1be404a9220828f032c06b8d1e8153455c0b240958332067469490eb1a89015e6c8827d1ad9001e00586c7012a001c06480d501ae015c05485d71b4601fc88182fd028e36d46ce8ccd1af1051e15c91bc81530bdc02bc00701ae035406980a904e608ac0058095000e035406580d70152077436382d10552152c0a382671b72183c55d8095000e08ac054814704ce035c00582d10552035406581dd0a9636e430786c700ae2652168c22b0016025400380d50196035c05481dd0d8e051c68382671afa440c6dc860f249e2aea0a3c6c7012a051c115c00701aa035c05480d3045609ce6ab8d948457001c0659153000e032c06980d71aa602a4668800b1b7a002c04a800701aa032c06b80a9091207763638da31b76376468f833d0dca2f746ea860f1b9612442cc40a983ba1234329800701aa002c363809501ae02a40a38d9e83bb001c06b80cb01aa02543638da31b76347c0a3c33d14de001c04a86c700ae255a003c0950016051c0038479015e08ac0ee8db51b3a092c139919d0f0a486c119836683bb0774115c007028e0254363822b05a24984125827305fe0cf45ee863d1bc241246b185d386ee2eba17fc00705a2498464d8dbe85a3001c23c8cc305fe17641158007015a02bc23c88f30016013402986c70ba648e46be8dbf0466168486190490a2a140c27a8d211a4e03d493987310e6e20cc40b870d0ed201748b080310ba20b422e9c09500161a0433a85d30dea1b1c04a822b067a17646c2823314dd1bd600385d9236e08cc115833d012a1b1c53745db84d22baa2ecc00708f2330c0a38d9f000e025400586810cea470c2408da70ba745741968431a3ce2da2115c007028e02541159261049609cc2188483193648022a9c37716d110c636382671b36378404191f3209236246b1823306ee2a0a139c00724c223cc64d8dd4849744346d5422b800e051c005814f235612042e98d96829f11e421040a99b46362c159814e800f051c04a80a9000e08ac6da8d9d049609cc2a98367809a014c3638a6f157618e4124860f235909ce0a38007045636741258db5015223cc04a8079028a002c02686c704e60d9c3c28d7704662aec31c91ab22f2450c05886f521cd0d9e00388f3091209ce1398d928457001c0eec00b2361001e05488f3028e025403c800b009a1b1c89d80071aba0d9c0588727106a1d143ba87bd03ba08ac2ec8dbb04ce42146dc90810c1e4994218800f002211040a9825102ce098c1348d0701ca028a2ecc367227601e4363833d1186055c0aa90dd001a03d40b3824f04c609a4132918d0bb23634372915d066d1766688917d1ae908ae0ee88f3227601e402680a9028e001c6ae836701621ca44118735012a002c3638d9b1b1e378c11585a122fd08ae6cd809511ba45fa0eec007028e1efc2468cc2800f23cc89d80a9012a01e402686c703ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15a0a8cd3f0ca6350423d80c1018619242e88d471a66001c66c818902a203440068cf882a30a84028800719b2477c118912d1a61015e0689162801700ac0058007239e339a006c0392111002e3408675001600346bf8151065a348c17d821900ae374210ccdd30cfa19d419e8b5d0c7217c45ad4151801600346e9842500550036005837b0056030405d86d50d0219f433a800d065a05440d282f704fa0dd41308187004e0ccc10c8079000e1b1c66f8cd719ea336c66e8cd500a20bec241803302d203344f1916d084e2772199c00b1b850bde015800d00161a0433a832d239e0ce2168c16913a505463408675001a0cb4005802b018202ec33e815104c2009c6e186fb043317c48234151a4fe0cf42158150801b002c01580b5035e00348bb86fa82af1b1c93f833d02ae0cdc37289ed0bae358a0abc5550432357c686860f02d227ca0a8c6c716ba2d543078218801b00ac0d781a100160dec0c480c101761bec006815700f218ec19e84211bc20cdc6af8dd50906183c0ed80db106a1c9c46580b0801b030c05a81310cfa19d4034801b0be20fc2005c0790056062406180c10d0219d432986490ba2002c6bf8dd100a20a84006832d1a4603d417d8057067a0764044821d1b9e1dac3b381a50fe2208c6ac87390e961e8c092815103761e2202bc0570462051e91a8a5281130bec07a82a100a21b1c19e81d916aa08742c685d90ed500366e58189018606840d7854b1ae602c439288330f8612941f983f7080237146e6838f0a120fa2005c02b0182194c05a80bb000e1b5434086750da6002c196800d04fa0dd41308473003210c404481a5030e051c168806919bd0b4617d8d151a5633dc68b873502d208c41aa89a8828f10c417b814b0e3502262aa80c1018619242e8865300f206246b883331a1a022491f8d851baa377c118804f05420344828400d8d0219d4005832d0056194c03c8189016a02ec00386d50da600340a381a5088e1b8c19e87371a32337c6c08d4d009e03d401c847b01b602c439388350e8a05440b382d1013d1cde0d280b5000e1cdc17d910519ad1cde0ec80510182030c32485d10ca6062436a86c70da60bdc5ae8b55043a11b4214876b008a1fc439680b10456103482946e3816a001c8828ce0888f1b543698473030e111c19e82f70e6a0bec6c08d4d0dc6340239acd151a4a1b8c67b44479b26353c6bb8d031a3611240b482fb13ad051e340867500160cb4329802b0186001c36a86d30cfe06cc0a38431209a4a1c0448039067a0bdc236840d071e415428c83e8828f1b54369833308e6051c19e842b05ed051e3638d931aee340c943844905f62e02005c02b0182194c05a80bb034206bc005827d06ea098400c806900f2001c66f8cd519e233b466d822b19ba014415084810892051a005c02b035e002c223863b067a1b8405a91048c771b1c9438b9506ca2f62223c1af0ca61b540d086d308e6061c31d833d088e1cc66868d5f1baa1b8e0b4844913d11b8600386c7209a2f6217bc6c716ba2d542138b4e8017003401581af0ca61b5406080c30c9217440c480b50da60bd417b910508e6002c31d84211b09111e2aa844685ef001c82682f719c1002e02880790daa1b4c239863b067a076410e876b0ece1fc4411874b0eee490c005463b8d8e364c6819287225d10960d7863a86770cf46d24339800e338419e8338828f00cc8b6402b8056001c19d8cd8805700ac003833b19cd00ae03c86e30056020c153825d04c60dd413e8195084a0cec003814719d510960788424867700ac04182a702af055c1304147800e33d42418cdf00a2051a19ac33b066a1b8481e471b93a60d644ea471181e2122c063415781d2055a37dc00719ea1bd63728cf08dc700ac24b82a7244d0cce36986d508e61b1c1428d2519ee11245e283651701055e00c8068828f001c66f8ced19ba335415080330892034404ad16b012100ae0158147012a34ea0a3c195032646fc8ae8d2080574514003814702ae1664199802b0dbf4764673402b8d0219d4196800d0d8e0cf40158d7f1a46374c02881d901ea0bec5ae86e50c72373c10e84950b421dac27a85d98fe21ce4095402b867a1a0433a832d001a1b1c19c80e90056176436f8bdd02f2183c17d8d888dbf0cf419c80e900561b1c2ce80888bb31a0433a832d092a10ae21880898aaa0a1417d8d8480570cf436388ab115e2d545ae84290aaa05e4307842b01ea36246f0849503b2168427a814902561cdc39a881710461bec3bc87470026093c0a8802b0112098c0b3809d1a2115464e9835d13c90ce60038cdf19ae36bc67a433382ae363c6cd86f924590b46236840d00d9077619d83350aae153c370860d0c0e40f20abc6810cea051c19680070daa1b4c156865303ba34e469d8d3f19b234cc6898d4101d20bec24b80c700fe055c168419d8dc60ccc19c819c83bb051c0ee84970df2194c15686810cea0cb436a86c70da609cc07480c700fe11cc2a88db9251236ec36f8d068aa31b1c19e88af1186233c45f8285084e0bec6bf42738d0219d419680070d8e337c66b8ce7209a47c20eec653055a1a0433a832d000e1b5436386d319c2363c6c88d771a3603a417d8497018e01fc45d88b902af11cc21388b4828f051c2a8859902ae03a40e781470aa216648ae8157001a07746dc8267a512) (ReplayFast.packedGroup 6 0x36846e98d5900a20ddc06c80a71b9e06bc1968d2323a60bec5a5833d0c7a36448cd82ce8293015c05a80c10176002c01586810cea05540d7832d02920974130814f050205446a68cc71aa2358c68a8d4b05f608b491a818882a3098c3408675065a10c42c8819500f205441bb80d923a610a40ee8d19009e0b3a0eec051059d0626218854f0aae09548e941498d0219d41968591031205246a68d4f1ac6345417d833a829310c42a78557032a01e41bb80d923a610a40bc804f01621cac40b87a503ba183c3068607199635dc17d814916961a6c92f41dd832a36246cd82fb0f11062617f921f24610556005802b03ba2fa202bc00b005616440ca80790d8e015c6bf8da11ba635641bb80d902aa029c6e7821b0b3a11e41254057801600ac02b8189049e077212ac60d0c0e0cd45a5424f8d8e167436886d30111092e0288083018a122c12e82630502452c874822d1add086e363836d029d077601581dd01521bea0eec6d5030e07746b186e51abd0776363837704361b946698d0d02d227fc4f281dd140d086e3638de11a2215540b489fe831316446bc8d51049636ac3728da706721b1c68280cd029e03142d084f50292457468e414f81061b4c893825c8113122c32f40578df2015a015c14f0da6002c01580830566097413081e1051e022407081d3004e00642c886810cea1b4433f80c303420694324832d0ba205440c4866320d214648224189834a06840038cdf19e2469466b8051042e03d417d82f8829f1b4c005802b01060acc12e826103c20a3c04480e1092e031a044c02b0566020c13081e103a60974131800b0b22065403c80891afe36846b68d5900a208b41bb80d921d235840a740898da2002c369802b01060acc13081e103a6006404480b502a20b440038cdf19b6462c8d2805106ee35820a8c019000e1b4436982d119c5022636980830566097413081e1051e00641318591032a01e4003814f0112126406380df02a2338a044c591032a01e4044919f02a3001c66f8cdb23164694028837721d102263638da70aaa30641ac8bd88057065400586810cea00ac06080c30c9217440a88d7f1b2206240d081a5065a348c0448dce831336440ec80511b4235641bb80d91ac208d46e841518056030c0608649016a002c34086750da21b4c12781a1034a0cb40a8818906f609ca0c4c1a5034217442c88d8b1aee365c68d805101ea0bec6cc82f9046a086a0a8c00b02a20bdc139842103110546369828b0d0219d419680070d8e33846c58d771b2e346c2aa82fb02a22b62127c02b016a002c34086750da21b4c02b81af065a093c371833d04aa0dee01c82d1a2e6198a12ac00719be338c66d8cd706ee0bec5a5424f80161a0433a802b018603043248057035e0cb421885d10b22065403c86d50da60a2c0c3837b067a0b441278d4d0dfe3402127c05103b2093c8b0821d046a0bec695424f83b201443b587670fe2208c396877704aa093c2148269226602c2168c6810cea0cb46bc8d51246e0b44682437b8b22362c6bb8d4f1a363664028837701b20bec11a8a9c8057002c2c8819500f2001c0158ceb1afe364402881d9067a055410c8d911b42001c67586d50d8e1b4c1458d0904d2033c575824f0eea20d439380b10b1e373c8248dcb08e62b9424e845315c610346e241559b220cf46d08d5906ee2ec2015c00b0d8e00ac1bd9049082e108417b8219067a1b1c824800b0b22065403c800719be413467880510902055441a87270eca02c42188baf05ea0b2487642f7867a002c2c8819500f21b1c369828b084a0bdc13480cf15d6224457985550852361405881d9245d109600386c7209a176c66a4421867a1b1c82480070da6338c6d38555012a0a246b48aeb04de441c6824417800e480c670437b80561234363859d00ad0ce600380a919c50cde20b8474829b1cac05840578016015c05486d50da60a2c0c3814d067a0cdc19c85551abe1bfc68643398d8e2ebc575837704d233f219bc6c71aa234146d381690aaa27b20a6c6c71b16340c6a78d9702d20ddc2aa89fe80af001c3638ce119c6336c826833d0ba500ae005802b00ae35dc19e814d043235e46bb8d810daa1b4c14584731a0211241348ae4829b015c6bb833d001635e43638d4d06ee2ebc2aa91b91b09015e005802b00ae0534199c189043300e482b41898daa1b1c369828b08e6062419e82f70432368c6ea82690aaa2baa17bc6d305161b1c6828d0d0aaa054457542198d8e11245728bc504d215546d341898da60a2c3638d8b1a06365c6c9855508922c740a8ccff012b00f482b4057801600ac2c886c700ae46e4028819500f2025419e81d903121c9c41a8775049e098c0a841898312368c6ad8dd501b248ea0c4c47b0162037406d8d5082a300e406f807f0daa1b4c0509167081a11b204ac6c71b16353c6cb83770aaa306202bc00b0daa1b1c3698473030e46e43638057067a1cc42aa8bd880af362c6818d4f1b2611241bb8bfa8057001c670833d0d8e46e4370400b805602ec0608189001634ec69f8d3300fa014415080570b32352413e837504ba09842418d3119f2098c00c803302a2025406686e523dd05460038cd9089a112469e84171a81015e69982a100a234fc03e81890186030405d86530c92351c6a085d108f6054413e837504c234c467c81d30462)) (q (ReplayFast.packedGroup 6 0x2040af415d810205720b1c08102c50cde363856a801b107c0064335800e456a199c6a321610bfe1cb907085fb001c67842fb800e33ba17cc00719d50bde0038ce885a3001c67142cf800e3382142c00719bd09ce0038cdc84cf001c66d4255800e335a129c00719a9093e0038cd88497001c673422b800e33ca10dc141038108661788fac842f20643bf41dd834244220edc0e10391067631a8288831314dc35286bc82f303f48e7813282a318d4236406b8f86128a006c00b242a0034008c36b001500368ec815705ea002c88e82ab00fa43e41b79189017602d40d8801102a2002c155836f016a0034882806a82cb12bc236406b80160aac1b780b500d60b5a006c2f5001a002c155836f036244740038cdf209a059400386c7157647ec66e823119e505960038cdb1a721b54363818719aa05a4515400d8022002c155836f036202d405d911d21f2462403e800d02a309f41ba90fb240a098c00c8069000e336466d904d19ba335407a803302d2033404681530e3220cc3a1400d80160aac1b780b5223a43e48c480bb001a0b5c882806b8da644b4146400d800e337c670829b0c1e003467a401180160aac1b781b1018602d488e90f9231201ac15e807d06a61b1c68c8d131a2a33143908d29050a120416b826302a2346c008829b183a09445ee83470eee1dec19f837d10461fc43d587670f8220ec10e8433103a1a641c5838d0ce50546003800b21f2335c155836f0362344c1428cc5223a345405d82bd06a61b543638375240a061c67b801902d205944ff89ed142a0d1c228844f2085004603e8d1b02f20a6c32986491a4a174406d90fd0439002e005801102a2055a0b2c6d50da60cdc239402b80ee033c13880330119004600590f50016001c0c4800b000e0594008802b1aba002c0a8800719c6336c1bb800719c2338c66086c70da6457c07f8cd50516432c13491d515fe06ac570860b0c220674678402b8016001c015818982a2339a0b2c15119d500ae00590eb0d0219d419680110056054607f91cf219500ae875800719be338c66b8cdb05f60ddc8b78a52802300ac00580810d8e00440cf8165004648448f6401182a2476400840b1884e31b2008c02b0552002c0038ceb00ae33d400886f5010206ac3884011800e3574670860f09060a748758cd7009e336c0c7807d055233b411580b10e4e20d43ba87bd241e098c128801103ae10bc66e844923f63352015c00b21ea00aa0abc00719c900ae0158151800e1b7a04ac0ff005100ae00590eb0d0219d419691d9005501ae02780511a3100ae0a290bb21d602040038cdf19d6336c66b82a1031e0bec0068cf50c1e338415382610046432c0d586f4801b01f40288007055a194c676822b08f602c439488230ece003410e81d303b20984670400d855a2efa005c00b1aba003402b8598801b00ac00680072406339a015c00d240600ac006800b00ae001c36386d10da633d48a48150805700340058d5d0da603b40358157012a00ac07682a905ad055e00386c719ea05448248dc2829f0684063400d8016003402b91868293077c105400d800e00340a4814f19cd052600680070292053c6754149801635748a2800d00d605240a7c14f091603a436a86d3082201b401c803f08ea12da0a7c06b1b8505260ca8d5d1ace0aa400386c70cfa1b4c67a8ce10906183c19e8bdd1196076c41a8727102a02c4115864319e61744112859b03be33a42e48cdd0b762f9a006c00b1aba00346dc8d8f00ae099a006c00d000e4764675400d801601ac37d8d5d0daa00340c3815680d7002c02bc497198500ae882828c8017015c015800b1a7634cc69b800719b21b4c04a81491a6234d4144822d04ca0bf202bc02b1a66014469f807d001634ec2c88d371a5e063c06c814f00ae3524241806a80af036469d83771a66014469c86810cea0624214855300ae0bd41968a9d22b9062603e80d9031e0144035416b810640ea0a7c00b005634ec69985911a6e34bc06c8d3f00fa063c0288d4521c201ae058872510661e0c9338057846a351a015c00b0d8e1b44369802b1b72015c0a7914900d5053e363806b034a46e2035cd7d1b7e15546cf800719ce02546b5822d0292367c6b586c70da6363c14482651489015e015800b1b72461c6cf8d5501b235f414a8051000e339c02b84990f7e03ac208806b014e35ac0ea87730176030432485d1042e1d8c4198783059a098c13291d6814f00f4036406b800e339c116806d007a35aa02bcd550316001c67380791b7e120402b80eb014e020c15982610822006403540a7800e339c0758d9f01b2014414a8dc1046a0d5c01e917280af35540c580791b3e036402882951b7e1204058872b102e1fbc39288330fce155431b800719ce333c3638dbb04a623bc60c8bd90b260de434d86e9108a2124423883b106e207402b8d8f056609840a78019233d015e3058611067e1b3c339816b088a12ec2bd402b801600ac02b80a70da21b4c3639148814f00ac21180570056001c0c480a70dca33c40a4c0e7010602540a480688313001c340867519ea3784073855508620cb40aac1a1039d054600386f48293006401c920704bd029e0158057014e086437d40a78016015c053802b05ee451a053c00719c6362c210833280af00ac0058591032a01e4340867500ae02ec06081491afe) (q (ReplayFast.packedGroup 6 0x34b6350909c9a5712ec29084de9a53007400a811c9a4b169c12484270c31348e263833e9a431b6c0c3405d805a017268fc5670f39347621985630b79346e102828c9a3346043744cfd869233f268ac6971a29345e849884a9a2b0c1485087091061344e0428081099a0cfa688c02d00be48640df4d0f868e1a5c16d835521491b0635286c09a1b007405d8132908b211421849d393a6137241bc68b106d342e15781e70449341e1ff823d0b762a52092d26f10ea0492682c2a921a534065548a9b074e2a3a67fc6230c7210ec4248cea99fb188c124843923260d0267cc1ed03de1a2267bc0f519ad330e1bc843f0afe330a67ac23f1f1933ce18e813299e314441cc83f099df04fc0944ced83520572675c6990dd133a607681a5018d339e24b83ee99cb009466884cb0239338e81a86b299c30d341bf4cdf8b4e170a335c04b0ee115663459023069a47a2184d1db0ab10c06180866b061133760168449011d336e2aa842c99b30aac16b437185560dc2234c4690c5e028266bc04f1b8d3356025802899a7075c137921299a316c4667c6ab0d112d562478b5486d306a41588368999b0d94811902b0dd5332e81486e693d727ac1a78baa999316942df45538aa61fda663c6ef0d7d331634886b4998713341b64cc181fe057264dc6750db92fa62798bbf8d0617225c0c4c7217d2da626384f291bb0d1c46e4b55872e0faa1ebc62f0db90f361e6801b07ad2d2e37786dc953b03940504a2b87220f3a4f1c6bd0cee172a4ebc6850b99274e2b584449057187c41549578fa21fe42de866d09b923ce31586dc91bb0d641a248cb840a172a45dc6ad064d22e634185cb0b92012c1c983ce916b0f1c2e648af8ad21112455c5ad0b91226e1e0908e912316bc01448738ad6211e41790a0908b1f4c26f48438d224282420c5af0b5a00a241fc557087120f6263833a90770b4c90b481d8ade207241cd1f906fd1d368c9874c906f47a435848358a7242c2419c1e104b520ae03e807b103d208e4148810904320a4850481f8b4e186240ec4bd0ab5206e03f80e1018d20662bf833e902f0e3c20583e8902b011404f48138062035411f83ff00c12036067844d006a0242404c1a7020a0572403c63508e9200e085815c8ffb03fc0cf817702b91d861c785150ec11fee068803508a602423fac64d0db91fce20d80708fe306c42cf47ef805e01823f3c4f50a8e165a3e0c0fd0f811f9628481368fc30094080810307e21f7e2f285eb0d111f762da86888faf03040e747cd8b0a1b723e5c0fd035e1f0628a8134861b0c3418c87bf87360e6434447bd8302072a3ddc48907d51ee620783ee8dfb1bf410a47b785c20bca3dac41300d91ece23e85da8f4f00b41fc84530f4b017c90c808e8f47100c02f87a18e2e130c2524791835e04ca3c4c16903811e16851837c8f070ab416b4781808202723bfc6570caa1b7214fc29f22c91df616b877b818a12da3bcc5830db91dde317828c8e230aac0d887108ecf06c43b34775823a040417947738a66131485f47718e4e0f4a3b5c575088d1d9e15c90648ec703f48cb4761892a0fa23afc453011d1d763bc847903811d6624483e88ea3122425b474f81ca0614233809e8e970e3c1e74747804e0f423a2c1e304151d0e1c783f08e83463c03046ff8dfe1dda035c5db00d51cf62eb84468e6f068c0e34735895e198a398c1a3039d1cb60f285c288571c24215472b81ca11940504729888e175c1bf4727872a0e4c3444725832e176a390c47f09411c6e15c83708e331bbc362470381de12da37fd1a7082d0cae356832483b706040ed4323864619ec19546fb832e44f237cc05122c51bd602890508de7064c8fa46e38a36478a370c0d719911b7e23e84a48d9f063493941bf80ee06fa030c04d00c10176026805c80c70134031405f809a017a032c04d00c9170634685c08b871a342e1421580a20852048c0770121094603d825082a701e40a9408d80ee0232217c07d085d0876028821c8257013c0954127809e049a094c04f025104960278124885b01f4216408f80ee023a049c0770125138e34784e289c31a3c27044df8d1e137a359c68b0d651ade34586b689bb1a3c26e45c58d1a17122dec68d0b7916fe34685be8ce720ac403464390561f7231ec82b0f2118ee415873c8c2320ac3fd443b907610ea306c83b0ef9182e41d874e8c0f208c3b045db906621ca2ecc8330f75175e3da87b28ba71ed43d045a18f6a1e022ccc7b50ee116463da87408b1f1fd43f2457b8fea1f7a2b5c7f50fad15a63fa87508acf20644094565903220222b1c8190ff9109642384248aaf211c4064553908e200a211c7a70845153e3d387f28a971e9c3f044c38f4e1f2a251c7a70f71127640b87ee88f3205c3ac4421906a1082228c8350f6d113e41a875e888f210c367444590821b3a21dc8390d9d10e641b86ce886720fc3674431907a1b3a215c8210ce510a640f8672884b206c33944238f9a130a009c703002510863798012882f0144687438d81ea013c887438b8d4642f212cc08304b10dee0428438814b01fc05240a180fe02821bcc08508750986041826084b7020c12d425d810609721bac0832071097e041825e86db1b1c2b243578d8e159a19fc6c70ad10cee3638562813f01fc04f409d80fe0272051c07f01450ce6040902482bf) (ReplayFast.packedGroup 6 0x35961d48d651a87350c3ff51c38aee470a8e2c56f1955470e2b78a26a38318443d651bf8c721a6437351bd897a274a8dcc3ab12ad46de0fa9036a363180455b51ad895e36fa8d5c56f0aea31ba8d4c623160546962498658a2af455c3ff51a18aea10ca8cfc5a50d2647022eec5a90c721772448c5cf0b960f24448519d8c6e45fa8cdd22b0cc5465e3558328a31b14f435e518b8d4a42c28c4c7ad0c76050a0e6c0ed039a0b5a4e9c68f13a51f66071865c8b231f642c88142a30f17fc6b25181895e19628bfc2bd0cb936061ce8d80a2fb1bbc32c517983e6372a8b9c51f19392c8630f8b20a2e316a431c8612a2df03c416b516d8c22414a63ecc7d0c4e18945924c7d968618a463e4b218c461884590516ba2d6287c2bc8c62a2d715d42bb8a16a2cb010c04f516386ba0dfa8b0c2bd05114576310861f18e5456e072809ea2b340d435b51578ad6138a8a9c48706f1453e043828ea29b0e5c2478378a297182c3d5514983ca16fa8a3c6050bf22b1a8a2c1bb132d450e0888028a27b184466f4095810a13cc1c88094a2770d54874513386ba43a2897c023004a0984062843ea1fb030406190fca24f12c4063511f899e00a240fc61f103d426634e835d0dd1207684c881ca21f15ac3ff510d89260acc87e5105873e0e442e4510383de07842e550fd84c2009c21f50e1a1c2212a87cc52918a543d61df8d5ea1e7069c082815ea1271a448498810915f22bc0ba50f1845a177a867c4d10d1128265048a050c72433a876c61f183d1c2e38590a0a1d716a431c861aa1d320e481150e19052479286fc43b104e47926b7c8231add43763489036a18b209c35850c38c722f8285ec365228247743744ccd8d3a3332823c0d7208d181e2f986069b1301dc6c44d518bf6354210dc0d304351f8624b87e08dc7047c37150538c3e414a828c69520a140e61a590389bbb00cc6ee4d658c3e3592234c0e508d11d7e068875ea17706942cf47358c5a1cd23d3c0d10f4d1b7e06d86de885b11ec2164dc38356370a85cc1ab19ad36fe2c38dbea16f068409a4cdf8c3e337a190c1ad0641365e0828d96a14b0d74853471b83621c6a0dfc0cb037d427603c86c700fa4562453c6c702c600940b080c3087e06a4005474f8c52229a230c0410e9d0dd6157837485071184141909d0142006400d825b018a0de284ec0b70172096c0138378a04f125428188168e0f1c1c813509390521aca847c69b0dcd420e29984f2a10317dc0fa8627199141c61548228a0d3077c11350658196023c90c8060a0b703940515057893241560d8859c8cc3076433049eb93d60d1c1a589fa942b15bc50a50538756337a828c51f097613f250ac5770aea285248bc9830ae6245a826c6ad0d560fb2824c6ad0a2a0ca2546c3ab07522a32823c403094941160f0820aa07b131c1b6503b8356330281cc573217140be2d9802899971a446655025871e1d62216c387088610b27d6c10d0ac243226e1c4911b853a1e08290fe9d0b18bc16b41fb83aa08540fd844f0ec9392e022809c9bf314842938c8e9bdf01c403780b900360fa26b8c6250b79181e34985a51ae21aca0fcc71d0c0e07e26f1c56f097a13726f0c6e720564282382c7050d6d335e2af815e908f063406c8cd68af71a5427c857b108d377e356832c9bbb09c40484dd98c56357a6eac24920411be60ec86f89ba70a6c8b84dd18e164792625cc4b059d0be600682f89b9f39ac2268dee9a5f15bc6974ccb8d62332c4124dcd8b4e187c2df4dcb8b56172a6cecd9d1c7537262d285bc9b8f193c36e4dc58d221b9a6e1c55f0b3936fe31a809b08ed36f61ac90b699ef064c67b4dbb8afa1b726dcc62d06f136de31585c89b6300c402f83af875e11443874d4d8c4e35321d1c3a3223d36be25d84dc8f0f08b41178e48859b1e1c1664dab86a60cb26d4c4510759369e72a813d1bf1331e3518cc69b4b0d748538da386fa36862eb88509b3b08b47254d9b846608bc7ad49d78c6608144eb82f2832b064c0ca90a49b331a0c34381f09b2f069c8cb4d7d8b0a13ca3a0c7410f8d00e601c8d7c9b2b00fc8794d93a0e60faa6c8c49707d5363e06180b9039d0c8615a83209b1b02e405b86489b170e441bd4d898532033c8b24d8583d2088a095c19301ea04aa6c0c39f0d11198614d821c8cbb197436b86609aff05ec6604d7d81be01b26bcc8390d6d1f4e3e987ac9aef1a246bac493073e0de26b9c225003e031a6b8c8270ff216f26b7c6930d6135b62628d6b8d5a1a226b4c03b00dd359e29c90be9acb0ea46b1c5a70b79358636d8187008202826afc5ab0b9128ae2e585c9009628aa6adc63501360a2a6acc3b7078a00a26abc627069a07d4162827a99c30d746704d558c72177a6a9cf771f0a183c7c74d5184263e32695c5771a55353e2e5868505e535360fa85c49a97187481f88e29a4b188469246c18a6e1b026a4cd491d0e110c7424d49889211347754d478d461afa6a2d0290dd110a62148d438ad613726a0c58708e5238e31488e29a7f10ec69ec8270d6d34ee22385d32281229e31088a69a7301fc0418d1b8c66346a69bc68b06ca40ba69aceb704de3daa410c8210861344e05f80bb010a0204689859f06ad34ce2d385be86e702f405d808506e6002a698c4311052210a471c62311c534be25e84de9a470214040857d1a45)))) (q (q (ReplayFast.packedGroup 6 0x32b43149250a4cb4bc49325239869a48e2919c2b5044922ae919833e8a1722ac285862b0b9e01fc97742b985721922986c49507d54c2e5da85f9174d4c2607193079b1a197269fc68b1a7d4c161a3835906fd22ae285862b11554c0e1a39140a6030b846b552ff886e11b297ec62b25f708142e752f98f76364432e52f78b0213540ad92f325eb496419f52f38b024b141b6837902b641ca51ecb4914792c562fd8b14a5cf198c973865a8a17142c3158dcb00fe0e3c977c10f20814b7e355872b0d112dce31582051b952d7e5af8b72969b0d645a64e4585c24bc48204b71871e4b920a3d2df028d2d765ae8b709b3739147118d9b1e954b7619481090d11142e02292dd0a16038c05082d7077203141f54b499692181497752f18d5a433a977c5f91495142e96e850b0cba01146c680a1077236425a4cb490bfa293a976c5cb0b5a16bc975c10f00514b9617182e500511cae17392e48a17011439545018a16140434452d7a1f248f2722d2d71c894ba680e8ff90dca406a973c48d096d4b961748028a5bb081496e52e38c921972970cfc71cbe08cc7cb52df86ba0d945325243856e0892816d243187130b6348902c97d73ef47fc833d1e211bb637386ed0d322fac1ac8c2c9bc31a446f052dd82324b725b9cbb906ca2dca96ec045013618ac1e792db8b5a172a91ed23d191d46fe1ac83470dd647741a24b71999637445b88365237d2dc65b8863916dd46fe5db863917692d768f28dd1104a0d641ae902916ba46fc5ad52d989ba378c25d8c96a5af08e41168e30a1d30d541a390e8a5ab440c1304971982e25c2969ce571f8608cc7c650578d5a134417486889bbf0d945d8459da0ae16742cb81af1bbd4b4604d8d40a59f3094966cc070a522fc280fc359203d3216641858d19094b2e4c8858d131939167bc8d9b1c894b265d5836516c92d7e1ae835916bd4b1e2c08159067d040608081030d1143868708f79046e3912403c587100d4b162c0833aa58749e45a5858106f5423616d821321194b0626a836ca1c308d411f8e30981f43846e2497192e2303a60bcc170a3e305c2968964982f300c293896292e3305c2908970a1f343e4294852d126543e6586852f126d30fe87c8c3f0a5e262a49cd2c10a3e14b449c52c19652149c49b52bf875249c295ec6a90be12cce5978b330a42250a95cc24725714aee33c84f2a573107c30c52b7871e0fb2309c5a70c2513ee34d84faa56b048c77152b38d5617c2608c4bd09763042303c3a10c0d4ab61d592aca50b4a146f152b186620bca6d0cda10dd14abe6c387c4a55b0ea461b52ab87560ea461752a9932e149c64e52a787c21512952cb8b0ade2e52951c6a90d1240be2d8902e82cb18b41de81649b57483c01444fb8fb640a4260858d09f61bac08f8daaa54314b4494529f8d2e46da94ec02704154a6e34d8123214a213e42784faa36f169c30f91b68e171a443855159a2b216fa92ec34d24b940d630f9034a533012c3a251b78c0246da94bc62d08ed4a5630687aaa5270eac8ab9052a52347fc24f528f8c02295a699c1f51a661ada946c5f30c022b0263ec68d18f940d63588d33a06a34ca945c52d0a3e2632944c7d109bd4a1e1d583a918614a168878cdea5070d741be414d829a12742c95281865e4172184c69b0982163418486eaa4ff0b14553473d869a1cf4670527d8d4a14dc85850d78dde1a9c86b52798b0e49d293bc5370d8549d63168b4aa4e7169c30a527183ca358a893c2130bbd12a625491268c7718ec3d6516d8a6a0cca63ed16d08612c865908c7ca4df2bfc0fa8a829a870eac6a1526d8dee146228ec51d188614844ba526b8fa6138a934c0b90b3d40b681690a0a4cf030c25b5265899e4102931c7ab241935166a287cea127133c34445498a92424a28ec51d0a562632930c6bf0d8a1a9429e525f9ab21722163c679067d0b0616382c1029949761628da4a4b312441bc5257899a4882929c62b1b95492e31585cea35746ac9255251874a46f28bcc62b22f12c6e58d86290c422cb258dcc690c462c6a927c019004e0f3a925cc630ae23212667c5ab199d492692486210c462c7a924cc770c522cf291fd23f0bf217ec547523da47a2672922c529248714b44ba523f987a1814555523d8a56315291dc56f195948e6162837ca46f15bc60c5235886a11b2919c4910b3d48c691a9233246148d66418c8f0a4630e2919c51f0a52310a918cc550a3a328a410c68b104148be91785270a5e310a917c9750a4626325b3c6970d2a2d9a916c1cf030d48ae1c88378a44f18ac5a54da39b461ba2847c58d211d15262fc91e521be20948148549237d48862f8921f892e0fa287ac63121e9487684c835d1b45486e1cf85c8a42f0e4482752138c6e196a908ca350c4e273a880c61f2201483e35585b30d11481e2c68ca2a40b32b42b98a32a40317fc53d51fd8b1a32728fac4f323e70e8467151f1a06a1ac2849c5f9212645c2698c68b1a6147be3548688a3d3187c31189cca353187c8d450b38ad242ca8f3ca330af231e28f1c4930cb942ae855837ea3c32fec2bc8a00a3bf15e44da51db98e615e451651d786ba410a8eac2c52085440631c9171220233aa8bec62b22f947466428573143d473632c91cb9d0a1972671c61f19c6358a6b7c61f22e217cc6b751c98c4e10ea6a1cd431ac5) (q (ReplayFast.packedGroup 6 0x40841aa90ac9eb73d6c7b38fc3045a3e327adcf5b047608c47bc4f5b9eb608d47a546438c7a190c182867109f93b7e347857708753b4e00d806c83f300cc13881f9019d3926017805e9b4f369c0a0813b1dc537de6fb814102763b7a6fbce491bed37ce6f981411da5392609e8e489be7389c09e8df2862f08a4112831703d14e1e016808ca70b00b40198e2aa70703d4093538199f2096a6c5c4910abe362a676c16719d940962049024a6ff00b402f522b890e48aa9bec41f06754dee16d8342a6f306ac0ae537780f601e474447f381d61fca9bac6330b914dce06d81c0855f277c4da8213145d079e0f382af04454dc635186a526df08a40608138a6630414998536d891e0e5c1f8536b87224962183c04f00a20c1a166c0fd026d0ade15b822881ab03541668060894311ec25052778d4a49da9b4c57709c51b9e34986390dcd4d9e341836d067e0e7c92c53658d8e16045a545918b22138a8b1c34f22c54d8e49d852d16552cce49c8b328fd7164c0a9912b0fd54d865ef836517354d7e2c18476a6bb132c279484d8aca21329adc34b0875427e363909ea693147c9a488429a2f1a7468b90a6a6b303742504055809a015243bc08300fe0a1c43b535781060abc06347a587fa11343d253558322086a81ec57d20793b4e09d8ed2a6a70cb41a9870aa6a30b6c181534f878236da0f2c1e51ae14d3616d835506054d2e2738688a693209c3e88daea68f18ac9a2c3c11abd4d0e3178651051d49ce67c8260a3a317b492148078136201a309c61f0c25470e30f927282cb160c0b24ddda386474239ac6ef0e69358e30f8d62916b18c445a40cf819e37720adc58102b507fe31981fe96d315f45b44db581fa42da672c6c71b6a4c8a3c5c02719c91bee027878a832b062c0ca447180f21bea237c4710db611ba99ec3f90062017a67bc07919ed4cee01e90aea3931a348e453218d1a10ea98fc5710861422e024908b023920e641c86b2855b0ab4674519ba33619627d3c08100fe3e9a23ac07f010a11d2985c081010a0cfa978c12f261a146296dc12f06514b5e39592f0a59f0c4c34452518b5a0eec2e451bd8ade46f26c6c8630a5e236a4a2c35912891df60d8836e8a17142c3be82051b19481e89881a30352061a0ffc5af03fe172a8f1cd5d0be2440e32382608faf02dc3eb5093a40e32b2722c43d00153636315828d22061ea261fc5af264d2266356909290ab3dc473b822f1f3d197e6c6865e8f530a3414782d304c11df608c8855247a18ac8f18dcb0a161df442a8dd90b5608040259231259e1a4492883b91132097c98e847306b212cc8668eb1036a4c143d490290dd218dc95e923104024b5c61f81cf049202ec0608223059e3912758c187021e3ac2928c62b1b963764025923f87ca0f3a916c2e119a1478e08c8855247a21543be850b259e48fc8f2882710621e642eb91e3036a4c1498e51e3830e051496b9245187e2f3c867c24911b936ce124827484a70b446d98252a00f18a42ba91d490ab046442a4fc18c52188c5e54ea3a1f6197251ec6290c46300245cc6a9219d21563be850b0c5628f442a933b08e9215651e88550efa18ac2e485cf117216b42d782091d46401c087833f1d6302040144a3d90aa1df4285862b167e3f041e48eb104024c9444c8473219a151417d877f05e228f2758d2ed01064cfc7584fc18c564c847e05007a4a230927e0d2db26793ac62a28e9496bb323c2ba8c78962b401c7f84a3d9f5e3f041348eb090ab142c2a28b5d10aa4c941788d691fd23ebc7e08eb11caa09a411f8a46913318ac99d8a2b0b5a3a8a42ac62b1b96172c2d685af022a151458a810f1ad228f40148e7710aa21dc02d88989f4f02cc05d922c9d470de408790729693021498f4b159d46172a51ecb49162a28f27abc4ab23c53a9e363930a9d4716bc12f8e959d2a3e9c753826f1ebd3a5674a826504e23a8a74ace9504d23d5a9a0c35d06b22b4299cc35906854c2e3958d6aa58b0b440058c4b989609ca805c48b0b3d2d763be850b0c564cb487d900b00161dfc239933f16ba37646e5908b071e41025aed11526864cfc23988b9265a002c87d88430d2220948149341004a16b486492c50b16167c375930116ba4c2c852835926714c2e985836516d54d0e8fb8186a6834bbc99e533f816602f416b533d8b9e04541e7500b8c56402c99dd33b0b5a0ee42e4533b810a043c8208890a0170de42d68a2aa00f401c372900aa67329442fd8b5aa4af19e492b415b82b64b0299bc2a704b935ae2668d6aa1f7031487d532f807e01ba3bec62b0efa161c99b82090b0a1b649979332a66f1df42c386d90c56372c99953358a8a0cc47e95267816a499a999d2e71b1a196a998c1a7026948fe91f8529263731442fd8a928efb161c2c286d9263608243be932f8e9637623bec77d0c564cac32c51158182445298dc58526354cb68688cd88efb03c43be532b9b1a1e0a994c04b0b914c9e31585caa1f702e416b4db3a1f636cc13482ce8ebf00d43af532583c2097a991d08500154c86104874aa63f0e44014531d977614a45e7531b8b0e18ac2e585cf0b5a4c6602483cea62f2a9c1098c8aa62b0ac41304c4ba1f6312a885c02700461b1c864910b01864c4e6eb800aa6230ca419281ad0269494659f834d24a14c3e9329300a4a346ac63c8c55191e) (ReplayFast.packedGroup 6 0x323a7b0c63525a13d6634286770649237e46f835d06ca25423dac03b0f6909be7ac8fa904de3d827acc27104d23d623d9c0db0f654a4e2378635210a15fc23b525583be3a0a922c03107f238ba920c5150b3d48f61758e82894300c41fc84a0a45707a4112517781d645da911c3ff124d0436085810d0bdd459e21f83790afe0db22f7c5e90bde1a22870d25501b940b60c89222a043034c7e1c14100bd3ed638b8f6789861b7a77bc87500c93b3e1a38fc29d871b6c3314eb1880a035c23e80549d43035c02a414f81da053a44fc5032175087610e889f02553a260c782970bb53a0e3938cd49cff06bc09a4e2f81ae018206ec0dd0949388e20680728df301ec37c4e2188ae48aa70fc07d08f6490270ec495217535863168d609bbf48f46ced02d248a14bc4c24d5785e6352e023811c9a5313149d34d258a5a3222690c23f04723dc241fd38f06ba20fa283c50709fe1a22688d34115a60d945704b5b9e66383c09f8ec2969b22946ef8b6a940b072c0b181b293cf279c13782651d05279e73f82691d9d270e39588ba928b04c4484c6ad0a311d062c3846c8943035c3a084a091f304ec09448f1892e47442f6802707e123be0658d108943110c25047a381ae1e8a474c8e91ece3e341178e5691d323a411b82311c4523a67a5823d1c61239e87092d291bf25144a348db846208dc71648d5869e0d1c4f748c990fe24a2460c8c11e2608dc70448c1847a08c470548a586b20d745ab487f950a06ec4da487d9b3a21fc70f887d1b3a21fc70f8e20912b0894196488981d6459a440c35d169921fe6ce823b047a08c4717487d846a387243dcbff01162812436cbf1069e0d1c4f3486582da355a42bc6251615214e1a6834f138520fe1ac8b5a8c3313148f744458d16410a1eac4bb0a3e137a136c631279108664808853002a235403f801f00423ac42c386d50db204649e1886f1a52086413683d51a960d2434584330ace237c4778d2511f10f5610c8853002a235403f801f00423ac42c3886f1a52219443f93c311de188403f93c30232005400f80211d62161c136834702321a2c222856b11ce046425e84df09c223a429693a526c509b600a802107aa021404188c110ae230c45f88c90a5a12f41d586252526109c7da89d303e609b43bb88948433231469c88a510a6005446a807f003e00847588587278623bc46f82490692214c00a88d500fe007c0108eb10b0e34e43a7886f1a521a2c41f88d5010a020c213807f10a6005400f80211d62161c69c874f0102348430c85a30432172a429c8d52786214a434d023212e4082429c86d10a6219643e8d2890a7236c4368d2910fe21a446a8d29010a020443286011102222443d8e8910a52196042808111e2232443289091d13052c0dd84271ded233e12488ce90db236c69c88ef10da229474488c504922402744c8df119f021403f80830102022c7508e89084e052c4674e85895e3a1246dc62d010a01fc00e801511b611cc2c1811c91b712bc69488db0c0a221a437c07f0042005400f856d278621bc758886ca79721b42bb88e690df15cc477486990de180443448e990ca14b447453c98b060f1c23a53c78782420a471c8c3117e109c46748e191be15c4477487f9a522384300887e8eef01fc04187768e9f238c3a78b1e91ab02ec05981ce90fb2354300887ca78b111c2eb93049a5334a448353c39a4601fc010801d002a007c08e85811d613a16042807f077e11ba6c9c62d230134a605f8021003a005400f8d291b2649f41f84d298d4634a49e286bf1d0a02cc6948015017600840e7807f003e02049e28eb10b0e1d4469080bd01064f0a9e2c6d91f4d34a605f80211d0a0fa435180bb003a34a46918535098a49b409986a305c20cbc6f383270a124172742c6a3017a02cc03f80830666103c74286db0db21afc9e1c2f1051a0b5c3314e858666005400e8539017602cc0e7807f003e0084758811c86e70cbc1b980bd01663a145a54f498c6a40fa71fcf2d02763b8270fc237047e08f47a44de9849223426f3c0bd01760dba6f2cde71c3e37941328de89c3f09a41378e209bcf379c70f82711c7d22463188890a78318c42e453bf8c5e2d2a9dec6210af210ea9bcc9ef0aee2f3a40cc02509a620649bc833aa3e347c46b153918bfe4e429ddcbd90ae627ba9dcca010ae630629dbc57913dd4ed614693b381c6027a6d0c3591b424c129d8c3ab1ac5202e384880aa75f108c009446588ca20529d6c5a51a394cf606b933ca4e3187c93848398d2e20e29d5c52d13314ea6355832ca74f14642998d90a74b0e8408c898507560ea44bd91ad12e9449e34f9126a7470adc838865aa2c30d1c1aa902106fa091c8b053a1868e410a9cfc1f51b994e760808028a737206481d833a9b670d246d9474780321d1a9ccc04101494e5e17182f2a72b160c1e384f2a5af4b5c01442ad89320ab29a8c21326a13d4e2c3858118dd30ae5828c2b04922ed26cecf531b3a38aa7a9cf53046608bc7b04f539ea608e47bf52c58da60a249624dbb8d8e36ea427c69b109e1baa9c9d3130722002a9c8d1870a5247c23b2c04909e5113e1b282db068107de3b2844f03ed2a7631885ce88b7116c0208a9ca58303fc9605083898a420a9c7cbb506ca2dba1d7c031070e11341d7938d819601829c5c2b304c14e2624483ee9f87))) (q (ReplayFast.packedGroup 6 0x1a405b90d30bda00f403480eb225a1972a2ac9bf0875514e28f8ab0a8a30d741a78728a89f03f48e781349def04fc77b544d827e3d12792c13f1e493bde77b8126a3d71a2c8f5449389260de2a25d06125791c9603c872498cf13dc0c94c35986a319c1d48c7a9c3f08dc2028e1ea057408c8159098a8934c34830539d80764e72a23c4c709aa0472967c72b259d51161d992fea88748bc62a544183763682103c633040e07fc6ac51578aea0eac8ab8d709c9719ec34285f0968b11cc725846c964f2c9c63f862916892c9e3138625164d50fe9ca868311695016a02837ea11b091c1a2478586aa1e1484652718d1a49c23cbc3550f2d497e2fd8a84a16728442b98c48a07342cc81c520186b247e61bf90f7a3f24792103c2070b912fce87b86010c0a2fca87bd201150d081e42082070b9d42ae0ff925e938702f439589c293ab0d7485545518aa20d644ea49c38d5a43dc4e149d586ca275202ec0cb00b950f63e88d2ea87750e41ac937899d740a46755439980e15dc50054378a5a318aa1ac9970c3e266aa19cc890c3e3232605cc0b0c72303253bca730c3e29daa0ad415108543b68768c22a86306ec4f7542f85420a747bb542d984628c40dd899aa82f0d6438553f18cf61a043439272a3c71a1433d86810d0e33e48f1415d82ba0cfa27cc4c10b1a13e29c6c365214d1e260c58788a6ff15f4a0b51b98c4a46e22d4c6990b514dde01893f091f3063447c4819886e20629b8c6a726e136ce3118db2a6b306940e752f788fe4d6292bc02325ed4606341925699eb08cc67a5129881e1c0a017c405005d427e31a909ea1530a04854489f892a227a129d12904a5360e03f8d82a1df032c9bf4ce5805a4e3241ec62d23011b8e2be883c82bf05dc0af460f80ee4dda232c1a721dd0c86072846485fb19f433a86d30da2196420885f124161b1c6c9843d00160c841f0859705fa0cd46728d5d059e183c20782fb0dc609523c5c0210f15499617092648a931a2c2a446ed9b8a1bb2214c68f08514b7617492dca85718bc3d452c39b724b0a2cec4990b39350e30f8d4298fb189463e53838d4617c297bc01725ed495e2699256a6730d1c99c52ff8afe4bfa6b5c6c71ad5483e173920ea3031bbc8c051478bfe451a381c4890e054abe2048750a15f011c8574789819a1e220c9c193270512062408443085a4abc370538784d24e1a649c1e104b10116022839108ba0f42017c02f047a38ba159c2b31065045e33b86850cfa4faa088c117022240ba556caad0c02324aa04c535281150a635285350d791f3631787cca84f0d546964d679ace19e441a5143a4a236dc2d781172285509631e8302a84710e48c9937a9a0b089468285af0b9550862c29082a83f1d0c20e51c1a102470490641f1843e07c2a0ec66f060534b616d8d2c908b1a3c422541b83764c128dcc57523713aa63478ea8a1bf1a2c86f54198bae4a0aa0bcb691c4220f2893c5a5224d4ad629392b48e0f15dc38383d4a82b47e49824e3f878e37620fbce3f1c9d00ce11681d504e200cc0fb4d558c3e189c58345a98b523552819c351011615e4819827a9d9b1a343478c3a9d0316cc1304c83877e36da28ec51d187226142928c8293cf3b344f38e80a3df16ac8f742b5864e0ca415a922aa82708ac1398231050950462b69274a81f0dac7e9540d9e423b5c09d8e30a8170cbc3db474d82960d2c0dd835520721d349bd44e989d21b72a04c4c509e6501e024838f07a14c3e170930ea80b428c181540385b6491aa00c673224d4ffe0d7859ea7fb0bc419453fb831a07023fac6510fe94afe6ac8db6953b187c95f49e5877e2a724dfc9e513820d1c4df49e5869a0d244f24edb86a20d3c5804d0186a20d2c57a415d82ba058c0d5833a9543398c2248e60951b2a346808aa09d9b021c4f38ecd04e23b6a9fcc7bf07d14fde00c8023023934066808a8d074a2a529fac115021e40ba9f9c0490ee12a365468d00887f11dc2bf843f08dd4fc61fe9195a6aa46548104cdb8902336a9a8c041030d447e081911e90174d444059126a7df0b846d5d22d1b554dd64209374a2b701048ad415f81fe067c0af53ed8082027a9f5c7bf07d94fa626a84d320813c7e9728f15a6261a22789cf131e2a38341178f1e9e2b08e41168e0a9e273c5470482331e2535863178d60a7cf008c00b820aa7cb00f403753e3869620827aacf190b763cf27a8c58324e938f6312861f18e1236e46d8fa31eea08bc73e48db91b638f411e8f549c533d4411b8e289ae30eac6b853e18db211da9efc1bb06fe175c2bc84469af306ec6bc53dd8cd23aa29edc60103ea189c16285bf22b220042eb8599241a05041224f079fae3ec419e8f06a7b30b842d5930f24a54f5e0f99158a7570d3c1a389ec9d5315dc4224df99bf24f5c2968c829d4b4eac645426f84de3aa474b82651d494f5e6fc8ca2a5174a2c4ce412581a60492945d28b13094f5606082249b4f39d473c86e51cb933ee0cf81c8915f33ec45746f985361be25adcda716b54f4e2629394a7a30c1427b90a6a79f0d9416d81230a4e34529e6c24905b60d941a48340a7931804558517f8c6e45fc1be53c386ba48e29d3c51f25a54e961a98c2ca71f2e6c3008a5ca6c743d4285534195b60d245ab52d389760eac2ba84dca5a30d348e4523b946615dc6474fa9a476) (q (ReplayFast.packedGroup 6 0xb5c21d93cf26a225144f5905106bd2aa61f0809495031f448d58b2108764bac26f89ea94db0d3457647978c5e0a3a3c5c01b0f1515ee2ce87970c0215ec60a47978af62a022cec57b0b3a1804a0b8bd68b3b505c536435f9502180460a40958b3a1abc2a1922f012a12543cb40958b3a48bc357854306be2aa431b8de118761b1c263903d0dc615f4907876501292aa62ce922f0d5e150c1af82e10d5617b410f8797241608642f7811b09951e5e3558def05f651d22f6c2190be20d862d985b11e890d7e1af859d06c21aac322947486c31b1c2cb836086bf16741af858b15522fcca0b947c86bf2fcc357859d0a762aa435588431062175c1af86db0db24f3c32c85ed057a03c43cb920900e2161c2c08b1518760c3c7f3435f8b3a0d8455482e10d560d7c10f879704321c2e3df92ea86c31abc29d8aa90d8e30ec6ed435f97e61abc2ce853b15521aac2e885f105fe37bc341867d0b620ceca3a87591876363c809870b1f3a404473a8f4101b60d841af8e1e9e8b046c99a4da783560cfa622c9a70c0227c261dc471177b18142ff8abe962b369c1e68b15151a0ffc3008bbc95532aa47a28601188a147c61d4f459522147c54745ed9c9617c433e85b127f21d6406280b9239916762f686370b3a2fcc616835928c22eea539c5ff14e53cee1a789be8bdb51ec2f64f15a1a201c22f6c59d0bda3cec355850d05c2162c38583531e293cee17086ab26a53c561f283e71e2917b62ce8f3b0bda191431b82e107ca30b41a993a9262614443ef4f3b8b3a3ceca2587978d5e15140e594811e663d147a0830f0f2d512e10f83e528fd3cee1f2859d0d5e4af42d98545289651fc0e594811e8a3d043728f3306223ceaa40c8c90c021814627547f84324baaa3eca710c022f7aa2ac56f17b150569bc8a771a61251659086af0d16209c414894518ca2ab44f58a1da77a4c7c50e4945942a282ca2a459d8432146ca0a947d0c8a191c26282e1128a17b42ce857d1ad61d94089902e928b13144a283e50fbe031c8689312a8fb5054a3dc3e50432046c089902f256600a278ac5e91e2950565549405989e18045494aa98c0a17fc2948aa8a79f1b6c36c865aa6a7162c28a9352a6f712249fc416381fe058a819c62920654cd60898028a5bb0b1490452a389763aa2184c573061113f635584b90d0e0cb408f84fc9ba704549fa92b32459345631b8c2c9a1f40bc9164ccd89a64fba621c0fd065130be96e9310941f15dc5164a0b869e3b7a267c4cf254521b607f811c8fdb30bc5058a0e8f2f1b9479d46f3824231520a5d47b18710486090888110da1e5c5bc814b17762fc46278a110de606ec4ba414b90da210c5dd8827104a1e64853937b1422052c62447979bbe310a379c2db0d2e0dfc8fc89d51b42343c3cb94050f5617cc300848509ee1bcc0a587990b26113c3f691a71ba5310e440836b2669048608c812088e331242c68c4282432de44408bbb28fa2fc461c81671bbe0b6c34b9023199a40aca0a8d1508e2209c2428191279e04843cc86b50fd64ce2a3ec34717e111c616d9023199a40aca0a8d15104e20c424287990bae113c99c9209052611c289ec09b0b0e061a84dc6c72135429e1b290292326429c2c5913d26f54f7e4ea87970b1644f60a2903c88e303642384d3b829615cc69d513b86ca0b6c348902b204644ec4138825106233340c887990f1a175c242844f0606482406c86f896c31a7421d91830f1e21242c58303060a1ba4106811f0c6e512a440c88116c222041b28ba69dcf3b9c72e813b1e75420667c825e9a3b1a3468e4c578bf6315a78bc4c525453c3636d828e985f15cc2bc8c2e941715c45054ebd942215e46184ded9be637b478c813f1d7937b66f98e089b9f04ec1178f1695432a846e7844308a637b23cdd13d0f352b8e7868ba7069a2b8a400c68727f1166607180a2848307d484082c51002166412051c1837647021c1c34f03760e0a4fbc34f27bd214e42989f706a22bda42bc62710ad51ee2bb8a10a8f311f424f547793a619a4410547585c24fe2862d1b9218934f62968d3ca8e7189c30f8b16a55b18d404d828c9ffb1a5c8f54a978c0217cc54b4d3da37234f2786c349068e2bda62dd00d1ffa15547864c4198824ab462d510f9ae2443c96952eb822a4baa959c21f256537ae07e813495432a846f5547189762112a37c2050c66353aa36c625263d51ae25d94029edf3dbc73a822f1f3951a67c08e4f046e3f5a108c2db04220d8c18154678d2647aaa32c57923d53c4e2fb8dc89d83175c91c4df59e2637dc0a0813d1be608b46fa4e0d9c1a3b0409f8f2aa8c7379474a813f13cd4ebe4608f1d1c3208bc7934e378a9a4eba65fc09b0c6a0a3a43ac8750325079631285a503c92b3e11c8e3693a30d241a589d095972b2c5678cbf0c063172567c5fd0bee316a565ca99159617d456754618bfe18145394be9878214e435e86d70db22fa271dc2130bfa38ea120c5f70481226e33b86790a72226aa2fc5af03be172aa2ec449037d516e6ae8286a5af289c2c68a248b4307d42d08db2879f0f4c1e786311b953a3e03b807d1d1d0c260a58308a3ff11ec224849f23fe0242945c6af1bf1226644c92d69bf337e494544c189823012a2cc167217148b6363868909a713542698028873b0e74916410d87b604340145457807a) (ReplayFast.packedGroup 6 0x3082325c057014e18ac10c8bf30412080464c802525d6015c32580a717e6081460a8aaf177e35664a28c569933086464c4bf38432015c31580a70b9e0f149768aaf187e192c6ac942b22b62fca6acc057014e192c34882190c56173c1e292ed155e30545df89452492208264ccd59108217225dfcbbf021a15d42fd8c7498af49246984c3b8fa210ec2718b1a982b3a942fd92a1177d2fce9848814977f322c2fd8aa68c971abc02b80a7043218ac6af9253076e4104206934707c214fc6fc85ab0d56192a5dac6ab0c8e08842f8415ba10a140c0ad4aaf990616bc2d683bf095e279487a82190c560824102843f25d62ab221fc46f087e43ec7ab4aad813a45ec9834aa98d5a4bc254bca2f03762662053c0a70a764c6a540c2f1249529ce8b2828a94cf044c820437b8d0a0dea506d349136127369f2932f0b9d26fe1e38bbf27290dee33b837a9257283430289ae91e310fc8d2846e8fe316bc7a2437b86520dec19347db8b5a512218bc2a9062d1bee25984ab018d14ee30285f915810deea2f9232814f1abc02b862b04321aac6ec92530b56012c0538543245e0dec9289221043e515c17d82b086f7015c6ec92530c9e029c357853b00ad029e35780571bb2494c02585ab0c5608641f380a7247e49442628ea706f64b7c368939321a24b9c25b806d05f2196410f91d0814f0f9c6ec9253078e15146ef86fb27260bec86880a68df716ac10c930e8c9f012c3a5453b9bb2494c02585ab0d5608641e383b90a7648c4910821f28ae00a4325c2fb0201179e09a83268b630d341a789cc8b3b2c0c1a48bb28b132c141a48bb48417009c00d820a80af015c27dd28d09f62afa2bdd03d09220d8227ec575191113ee2fd8cb289d33a942fd85f31a4a24aa272d147152e451c62b8a9487bf29cc5334361898e15f40d6c15d01fe0cfa086c575153d025605a926880af043404a805705c2086408d8113205e1aac27283e10b2d015e170810d012a1aac10c81ad00ae12bc25a811b022604648ad8069205e13f4327864b0ca6094c2744057812a04340d683610d560b8410c811b022640bc272811907be42140b2805687bf43440d64057a7da01a420e84e70d120bf402b835e86c31aac17082190236044c81784e5076a0ef42758f45242e1a2410f86d30da24344331806905f10c6e68a865c835b0b8408686ab035a0c6c27284e726461a220d6c1ad012a04341f0831b05c21aac10c811b06c213ac265841d043e513c196436189ca42fc34483df1c890c6e086821906c106b6170810d012a1aac25784ad0af6193c3258589035a0c6c272c6c7098e1a2218dc43d00161a2427286dc835b043404a85890a661a4428d857b0c6e12bc17086ab0bce35d437181ad2142209427d831a8b13086404a857b0c96193c25684af05c20434355937f087a002c1b084e989d21a222bdc095021a13f610c86ab0bda087c27cc3db1e890d7e17c8252863f1a2c374884910a210ec2eb837d21d90c6e8d88ca686170f0c01d841c8563132c96f42ab869e4ef2152cc990c022aba08fc11f154e1804644415985623a02092cc851b89047e8b9851f2791043604a83df021a025435782f50432047c5548df90a7e056418f830b06363b8c2cf81a503563c1403c80f5024a3f8c1858f3301b60c6c7e9831f1dc6066417a83db11e21cac7f5847f054a1bec01d8b5a824b3f4c77181991e663b8c20884091caa2d6c0928fdc82b31abc5548df9023e04342c585970d8e17bc25c857a823f043455487f105c21aac9ff832c821b02541ef86af155214fc086811f043e17a447880950d56086417e83db02024e740ac8028825b00645f9411f8d5e2aa46fc811f0c6e17949d2812c82b3012420e412d812a0f6c17086910d564c4c27e8688823f1aac170810d15521a44357853f1bf2025410c85f10cba1a0c2d985b1057a047c9d4835321a20aac8d9932d22ce0cdc5f98069083a4fd41d08ddd0d16428441388310fa2175c2718aad13d60df421d861f1811047e2d98deb222a04b45f9902e821b025425a84af1552086408f85890442031c478821f04420b8455480950d56086417e868907b6453408691b302b22fcc975944720c5056616b93cf06ae418a086c6ab229a02541ed82e105fa1a2410f8221155208640869031064e042426b802906ae2fcc16b93ce821b1aac170809505fa1a2425c914d07b6087c1108aa90d221abc6fc8219062a428441288310fb6175c0ac8bf3021a48b40d981b50b3a0d7c27c8c188b3b4c142ce8bd90b1a2f520acd0a1104e1a2c10c8b2105ae4f3c540835702b245ac41089bf069e0d449f18ae0950312e45404589823e0b8404a86af155214fc6fc86ab0be218dc20882fb0d121abc5548df9274a2aa434886af1bf213f685088250fb613f40d6c35f185a0d645ea411f95521aac08f85e905c23d6419481ad1bd5047e2f485e515521a443578df92142086404a84af096a16c48a985b30cfa1a0c08f8c3b018206a47408337182a376c3bf92eb0b11376e317821905160a24975916498771a443578df92142446c89893cf067630543179154982b46ac413868b04322c8421d92eb128b3b6c4df411f812a086455484af096a16c48a985b30d060b84355832d023e4cc419b91ab1bd603040d0812d205e25145f9c203162b0104a154945904a1f6c413868b1642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1a21fc43f0086279251bc121095e45ac6ac4a218d1621cc0a38a6319fe28da325c94500ae1a445568a210c952ab64a28121095e45ac5908d308087010c5564b039a4a265a566c26b09f52a6e012801b023929263578057066114ee1a48bb084d709ac08c8a4924a604846ec83b704d643d429d82192356495c8204a4994922d6409049c19382251a539c57516c529465c185751715292629d8121190229442578843104e20c43cc85d71492311c91c810d821a2a9a528c53b19021b346168843104e20c43cc85d722fe292602b8d4b188e2dac9e68c2294330d2449847d985e60454972453b84d6048410c853b1bb2494c1db92ee8a7704845ac8c4714721f6450c86972142209c3e8853b06922f1c5ea8bcf274e2f7a51cc3e102412866566834914a11f6629d8b211779192e4108b47063d1116345843920521a445a68445233a1ba229dc12121ea14ec3258d4b06922c0a325c34d068e28e229dc12121ea14ec62386230c4e32d2300c9df0af22e0a135c26b0ada048430093471432086431684af077a059423b841f22d20f6c8428335098e046c972809d0fbe1f62300c26b0242180487a916a8c0309ac3578a49153618043254a4984d604842578a490a362886366943915fe2882524c121161e18045914a2180ae40c45394a19a3b6180449cd1df153d192e3258c650af22882325c5770aea2862135c94504d6015c524812121ea4d1c02b8c570c9624e460b9249169a3a025a3caff136234c24d2c9a515f52bfe81188310bae40ac8ce928295bf408ca0c8830938325bc49893cd12a126c64d88add0c3e2b7a4d8c6230c4e2e924d2cbab279a30323c7cba9279a3002135c0570d5e0cc4135453b96b234c218fcd55235230a2152c047005109ae1358c59054a269434b80570d1625142a88c4506d6208421d8fbf05b6146c3c7884906062d849e8823513610a9602b826b18b20af44a28551188a4cdc1b584451f56281c12489c084d709ac18f8945168e015c1b58121190236bc7d5853b054a2c842578ab50cba146c68a42a585b61a44345843b087234c469d878f1092429c9e883e10549214e1248a3a863f015c1b58945057a1a4464088530c6e0c7a429d3371f5614ec4a2911521f60af413581211fb22f24429861d164212bc2c183bd08ee45ec6c18e4b05e5214e34584390866111469d90a7042e214c9378aff1b6630725e4c68b1472352c82186270c122f9a29dc53b14a109ae5e4894504d62d1e99291e305e509ae640805706d636bc5a38fbf1f560b6c6f0826b188d3786348868b1042146c5b0811e9b5f28e46a58fbf058a29c229dc53b04922b32640c0571902051a6a5ca650c022eca5e4d33700ae0dac0e58bc9168e0d947d58f2d119218048a2885297932514090805717920b8c8f68e4b16b218dc6a54bc997920bca6a5c057282a30b4640c60126c131668f49210934b015c4d2860113c1311e523860116712ffe5ea852712b12fbe17184f897934f9c6a54a39947218045774bbd968e1a5c0908b5910412dd629f841c96b30f8408f4b4780ae4e3a528c05714a218045ac4a9b953615dc6f04b23956a283e5078c88961f2ad4586d0ab154d2c0e581860114752b3602b8add0c0228da55ac16517024212539c057251e2e3229dc057174a180453141218a76048498d4a6b8af228ba533c6290c422d1a525cc8114962e1a29dc1210a75292e5918bff20262f22439cacd14c2292c53a901315110f7e53982888243048443983df2809297ea398b130c4631623bcc6350ef128361dd892b85c63d121efc3df16e62ef21efc3df024221ce315925124a608645334853960630a41248bb28bff0d4458143df90a617fc3028a5f2046425c1ef48538a5e17fc4cb412182422dcc09086af00ae214c524923090a7048443986af0a1617444958691214220c42eb8a0d10a618148314a0d80ae28343028bef16ea2c3452bc2c52505283653f8a57227629aa439c12100ae1abc524923100ae04845248dd907421abc28588730d9a214c3029063141921ce02b812114921a446ec83a10d5e142c43990a10c0a209c0a58feb0fa236bc5878623188d292692982011bb2012c10c85ab0d523f8c1f3836b27261a242688e8290e71abc090850b215637641d08a490d2221cc55a50ab8aee26d255ad4771b5e290c3118ab49493015c5248a5ca0c70d441a78a3aa0a3051c37450318aee277a524c21902421aa49298dd900960e84357850b0b5608047f1922d1bba2b0c34b8a49206220843118a46a0630d2c1a489a2949328e44d38a6f0c460d448de412180ae1abc52481209fcf0d1c1a68aee949318147f38abe87bf292456493cd07bd404e12488689fd7052c4104fe780ae1abc2ff812096f71abc0904a5f80ae297c3028b7a9fc708641f292e49cff03f473f4f9d8b56086492885c92442087c1584f59965615bc59a4f5787724f0260acd0b18293c16080811c9d030b142224e75898a16ac9804a3d947a2c7c3108b06887f18ac64183bf0b5a10fa72ac4d115510ac61dd82b09c8b31d42ba8c8a9c3f45c42c5937c95372a6c2bc89ae9bc315d44d64ddb8b5a1fc26e2c633215535d606283f0982b0894154828897e714fca0f464ba8a62a9a158c5ab07960ac21afc35f0015029e2cd865c80af015c31580a70c964d3c2d78bbf843249447a24aaf952e) (ReplayFast.packedGroup 6 0x1a0433d868712ca42048f89023104e1a2c2d382d9248e0e241728331074204643e887f9104a187c00984f501ee161c31684750fb203ec8c384251a5e1bcc2ac8ffd095e0d1c97f8aea81f7408c413880f1056047c34b91f1206a00dc2d3861f12a225f407d8bce81ef1a5c8f89023104e1a2c2d392470712209430f80f7218a109460b8ffc81ef408c413880f10561a5c8f89035006e169c30f89511ffa03ec08681f515cd004e08f869723e2408c413868b0b4e491c1c488250f1a0c1c407882b0f3240d401b861f0d5e0cc429f81370d2a3b8c7d78ffd01ee075c21289bf002624dc2a384231baa048c4a949658d5e047c34b878f206a07cc19891f10232408c41885d7104e203c3cc862f180245843bb89650fb21bcc7f483d90a7d1e3e34b86af0662047c3588ba9104e1fe43cc880f1b9a04643c78a7d03ea2bec8628af88f1f047c6e681f30232358c1d086af0882161c3168475134a1f648c386f307b61e3a5d4c11f0d5e0cc434b81190b4e187c35888270ff2203c6e68d6303e60e849588ae905b20b8ca1580a9030229f44b4836b0d2e1ac4412878d188e21bc86283651751311e18183051b9e393a53eca7f218a29f2622c2490c72470a616cae916c51e3e3c7862d095e1d0420f8613103e18e46154c17868e0d34572424d95f20d245d440fba04620943c688270f321a5c34582db260621a41269403060e03ec71b495b87b24b9249ec93d1baa256a600c61f18012f2669c86331791300e56e91b915a9300681a85a723e22fbe0f983a115d12f2608a92ec840f043c1034bc3869e0d344de4bbf837625ea45ac8b504da376a579cfc115e52d1e4fe817495fb044c08d8afc959728b48a28c1e8f4b032c3d2467f8cfe2d1a3edc5ab0fb513962728aca977b032c9c341c381b6070a448cb6711212ece2d992b2975b06a40b048198afe20625d2c0ef26b12e1e012925696cf16b47ab4b6180f23a3a405c69f10152d6602691388ccb19949ee4b5385c2355a321c6a10c851e9601a87a48fd7065c3f54b478d064992154c2a91a092ca606c8e888f6706443d94b238afe4e6a0e1c19103852c3e6eb92c2960f15d46a14aff8aea31f257ecd3926e92bc697787d895d34ab495c880693fb50b430f8a2d228a43b249bcb2915ae4ad449b492f869a0d1c497495192a22bec1a48baa92a30d341a38ae6921f25441a78347121d271e4e389fd0a4e2b86488835112612b6676d8a0093fb2bf41a889fc959b0d1c5f1495192220d2c4a849f194020d2c5d846958d2a1ac4412878d104e4d044a286cd0b4e046456c89f106922eac5668bac93e31a2c4f88afd28d62b8256cc9450d2a046435888250f1a209c9a086cd069a0d1c4f88ae9159b12ec9444aad94ce2c1c1a48bb694cf0d341a38af2914b14bc45249c7869a0d3c4868527138d298e53189f906a22be2531c34d069e27124aac955160e0d445034955869a0d3c4e7451f979e147c29689548d2b1a5434b8b67068e2d4a525ca4b176e0d2c50348018cf22002525c34f068e27ca524d2a720c128e60dd91628af70d841bc80c3198215ea4b2c3a9074e2f0a452c52312c91e3e3c78af890df229496444db816602ec0e7886e884b1a2c2d38ce309b6109251bc57323d527664ec85770ade27724eccb890ae62762510d1c5191915367fe8b9a86871a2c35888270f32491c1a183410a9a092456c4a1b98463284a138be293e32bec5738b29284e24da4dfcf59137e47141249454937f32341248bce89831304601497d823e3ff2323c11f07420ef4323860123b61a5c671891f946215e463b46a9823e437a323c68b086247ac30886670d2a1a5c2de8b928c6318c44f8834f176518c61a3834b140517b61238d9889f718e481544f98c6226fa1efc57318c10bf66458577145d09ae1358a230aea286a135c5770af231a20d9cb930a4e25320b1c91f0af225f208fc11f09f609aa090c3c12495047e08f811900ae0484135811f02c606cc32382fd03fa088c317934507be32041b58a49225a072c7278f2d1f0208dc46443df823e09ac090816305fa07f402b81b30c8e088c31793450d5e0cc40e58c8106d63efc7c08f2d046a232217ec0570d5e08645f792b08367015c357821905fa197416985ed256207f427c4163823e04641358121095a047c317805704320f7c32b83e1107636ec2cb82cd02c60dac0e581b28bdb1a1c33d8d851c950f7e25a84af0c5e0f7c0f3812d013e0a3c0fe91030bda1aa49e78a210cee17b2510c40f0be2409495d49ad83fa4baa27dc4fb00ae1abc4dd4821a2ba32d208fc26b00ae1abc4dd89ad00ae1abc198811f0a7e20824d6c26b00ae1abc4d689bb866251ba4d6ca3909f5208602b8c81281d16262c4834d068e2bc23f8c40b0a3110fe21f88208b3b3f9c2ce426b959a09ac315812104320454976820119320094977464b929614b45c545ff93ca320c2d692ee89fb13f463945b18b6217fc50145fb8ee64db40b244e98c564d3c92887f084d72b34090826b269e16bc3158bbe888b26b431089ba887f299c525426b928a015c13581210c9613a42fd843f22d64924222925f184117ee02b826b169a251434881210d1612bc8b5924908761eac42486e9144217ec61092391675288656086391585192e4a2826b0242192c51b843f22d609ac02b8d31147a2bfc51085fb14ce)) (q (ReplayFast.packedGroup 6 0x149c07d830506862c441728a108687047c3b98b21068616c48ed854c86871a5c359882719c60e84841856d25a23ff41a789ca860b004c28d8b31245e4aa451289c70c464b442b9864716d2325a0cac0130a5e149c07d8697023e1a2c359882717e2304c3b9811917f62b649de8a0081f71abc0ca80fb0662108a07dc30501f60654009811f123a2c0c30f8969069e3ff42bb8984860b1abc18282051a722bf41dd83cb25ca4ac2182c0fb032a1a5c009851b023e25a412884c5123a0d3c18294351ff90c162b691f5132d0aae9de897a84a3146c954861f19c60e845b4891d069e47ac2b9899081f7004c296819501f6301c2968a1f069e06ec08f835d107103ee009852f0a4e065434b811f0d1603ec04986b3104e094410288b5042230c41558a1084a31a5c35988310bae094451c8a1084a31a5c1c48bd50ee645747fe856d23b647cc84140fb802614bc29381950d2e047c60980fb17e108461e08afc81f71dcc8f08bfb0c4203ea107c9770a4625ca103c9190a46244a0cac1950d2e047c3598827101e1abc00981191b3a37e41038b030c3e169c6719037074207cc574897b07562612103cd39040a083c9584195832a047c0098093002614b408c8bce832b004c08f8195040d083e08a895a840f0464966885b12c61a5c8f28827101e083c103896a841f187c2d38ce3206e0eac1d081f315d225820cac6af002604644b892cd0a5a047c5d58d3707c2302a049c6970d6620943c6834705b60d54182813d1071004e0098b9f0026047c34b86b11062175c049896f125a06544a0923906aa25720cac013012625bc496819512ba50b4874419584c6047c34b86b11062175c412878d104e1e640b3895d068e0b6c1aa930321d24d34434821106fa0654107825105921d720dcc0472089024e009811f01261abc198942d03963cda049c0130686024c5338ac315be0b1459e40938686047c34b86b11062175c41387d10f32004c3578331012618cc69c8119040a275c578916107420ee45e98bcb0aea138a049c01304c60d0c0b3811f0d2e1ac441885d7104a40a43578331087e17ec65a862518ee161c04d8ac311fe23f41ae90a520564a0c8998485057a0b0c16481b5037248946ad8187230a0da40498eaa8bf7046421f80130686047c34b86b11062175c412878d205217ec56188ff11fa42948159283106e44cc24282c3059215bc0dc814d09ea286a2fdc013191915663128c76887f004c56683439846004e009894b023e156435b88310bae004c1a18a5d087e0b1491c83830aa110fe08f8013087e0d0c2ac8bc3137a34446bc4343887e004c357833114ba1abc1a186231362188456a87750a150d0e08f86af068604649a08d3f0a161dd45284343823e04641a185fb17350d0e08f86b7104e1fe44478add15ae169c8ac8d631806461c0f9934115a20e843168b7b05e61f6469f8d11095e0b6434892ff068517ee3118d32887f047c2ac843f00261abc19881cb1e6e06ec4ef455980262daa21fc6af1376047c21f80130232156430f8b9a8ab32e6c35b8827101e1fe42d391591ac607cc1d08ae914a234fc1a38b5123722d3a21fc0130d5e0cc408f88b30d6e10fc4138b6d0fa204644eb8af116ca0e841dc8a7309c510fe2d3861f0d6e456441381f30ff2203c08c8d6316ca0e848ab8c2c85cb06ec67040a58b561862009c0a50d5e0cc4009843f0846047c17286970d620d3c41885d70ab217ec52b893a8bf71a5c35888310bae28e22acc6970d6220c42eb88c922c50b9621f80a50d5e0cc40098423023e1a5c35888310bae17ec08f86970d6220c42eb88c919c2268a052c11f0d5e0cc4009843f014a108c17244fb842616a2172c6af06620b9427d89690d2e1ac4542882d0ede2c04311835117e2016c2ac91e11a7d156645a83c703e637641218213184113ee357894509f60f1c6ec8551141102963578331002610fc211811f014a1abc19886970d6220c42eb882703963cdc46485590bf606ec49d89850c46282a2fdd3c31395156646486af066204849a390691aa22a5a052c0130d5e0cc421f8423023e072c79b88c9014a280434b86b1104e2b645808c070c463b7a052c121268e17ec1049069014a3544759887b1609108e69c820513ae0bcc506842289f747844fc86211a7d10fe00986af0a161abc19880130eea04644dd86970ab24c9408f8fe91f6214fc1f090691f1a1a5427d8d51087d1dd65b38e8515e110fe2c48e45087d13ee27d88728d2b30ac109885314c9156631586af0662353a211d3f7162a1dd2183c34f1af10b962a28fe881ef36fc5a48f608027004c3578331023e0dac9b08fd680271a5c08f861f002603dc1729035128a3ff4183842326f10c1e30f82e5023e004c07b86af0d2e40d40f989451ffa136c21193bb060e206449592b08847408c41885d7104a1e3434b835521d24d341be822d11910c1e9db8a6903ea2b92172c0f70d2e047c35888270ff2373458081f5150903de009861f0d2e1abc198811f0c5e0c1c8119035104e20c40f987990bae0bcc8b082e305ca03dca1593ed00fe0104014881927763ff41c4c34f13dd0c1e009861f0d2e1abc198811f0d62209c3fc8dcd03e60bcc17182e5285601fc020802901ee027c40c93b901f727c48f540f78c5e02dc16a93f10511004e357811f0d2e1e3c81a81f32562) (q (ReplayFast.packedGroup 6 0x24720f2c3ab03c92b4617981fd1e89149e2938a24959f080454b4acd9276149c5984aa19f3e3dc442a822d23b23f22325cf1d1daa04ec71545738c9615cc2bb8aa4953b03c425b4a9790824afa53ecb1b0c52188c6f18c7094e73284293899a94db323c1d58c7894d3046c78b4a67a05e4d2a41bc8371849299615e914e942b46cc889818693eb1254a0f48f5816601b2472c68f181106b60d6837924b2030c660836c919f0cfc620472d8d1a1cb2438c90b10e2234445488e5119e23d241bc34f068e27d21a1c029223e03f428c426b8d1620dc358826b142a209c414834285370a7414d8f9294af0d6417249c98226046c0148727139128e6333891a8bbf16942ef4a378aea2f3a0b7c1bb02dd28760dd89ca943706ec5194a13857a484a4bec97d1465282634693ac93f718b425783bd26bd27e662f8c37084e31322e9c3470876111c3d585d322c127a6290834f2545276e4ed8141027a37ea4edce11027e3b124e2c3b51e8926fe4e289be93af339c9c4865893a33fcc7b58ff71d6e3ecc01b80d11a6a47fa4e4c11b26b9271e2a28ddf1ff127161a4834d177127067228639087d26fe57a8347161126f675b8ff708a63fca4d8c28d030a1b72126cc17049926be00d8027010a48b421e49ad8d3a1ba4a12884a90af215c6198629162526969da8288867f26944d68c94836706cc19f49ad874a0ea463f49a5874e0ea463549879bd222a222cc68d0d1e261a19bc36d066e1b6c22c91a522cd25f60dd8c2492e704f477049719fe239741ff8ff892371a348a44917922e15dc2b7891a92cf086497448ab91560db23ecc9ad0fb125969438c3890a71b5436386d300164e4c429496393a234044fa4961823215124aec7bb1b2219624a9c0f1255d250e0fa8b18927f1a1448c49378016107c19a485b8096216a3c3c5551cd90fee49b8787080e0fec2008e6291c323846ff493d8db24cca45ccaa1186d133e45c84cf005124de3c3893707fa0fd473949379cd2100c801493584de101c6f24931a1f22cbc2958942925700941e94925823e2b12491c4f30db6173248cc62b0b991e1e3c3891907ee0fe473b49199cde0ffc80a49158b0a161c1e64913823214f2488c2ed0fbd243631585af0b9923f61a890de91c33bc41fc8eee9033510c917881891673e2409f8ed6914b3a8402a80cb1d5d22467a18e7702763bca3c3d0091ffe1014732423391221e1c71382331ebd22467be8acf1e9d223e0248a9b07a521ee02483d290e7118c1e640cd819a4462434c29b0546390a22cc45922a5216e94e83d290a711dc21e48398f7e41cc9fc41c581a607123aec75d107210141fb8e509073395c1fc8fde903326742928ca28f1f1a3454e4775808e07423aecfe51ca60ffc7ed44238756108a1efc5710af2289a1a1c6cd06860f7c50946978d2e15e42b889c88d2f27142b98b1c8d2b1a542bc857113d91a565e2857313d10b961728bf90ae627e2325c9b30ade26ba19fc9fb0ae63012049c4c701260e4419f46478ae615c450b4607936a15cc55b45fb90321caa2a6ccbf255a0a9c939453b97f60eac603451f92d214b460344f9a6da11b2260cc8d0aee28c221fcc8d0aea31da211c7f90fa216f433684e08713020c03f828c836715dc0d94369898a1e521aac5a719c62fbc6e643438c422872172c5790ae227fa07dc0fb068e29b2155c62115c9094669188e0840f15d458f41b38ade27fa0cacc110981058e5b39041112103ee29d8b008127131c97a903c8027024c5cf80931336004c04980fb0d2e047c35988310bae50b48b18a3081f7024c6114013802614b404981191919024e049894b0126004c3258163002614bc049851b023e03ec5b5819527a6277c5bc860117060d3c31081b2832b149c5c840fb82c6004c29785270126047c5b581951736277c5bc80fb0c3e0d3c2b681b3a3d61a4c1f08b9c832b14bc293851b13b62ddc0ca85790ae62dfc5c08b8e832b0d3c0d9861f21bd058e00980930232192a07dcb9b17222de430f83e12106181c5ce40938126058c07d86970026047c0ca86b3104e209441887992052175c10382511baa237c91c892284a343e484c863907c224fa103c1950d2e047c35988270f32058c07d80130d5e2ccc6ea851e832b024c07d811f23ca209c3cc89c08127047c0ca801302c614b40498bce832b004c296816301f61a5c08f86b3104e1e644d2416381f61a5c009851b023e1a2c0ca8163023209441aa86b3104e081c9e982ab1239083e31186211269081e34b811f0d66209c1aa851b0d160b9410393bd09f2083a172c697023e1acc413882906aa146c34583c116d224ec3118ffd0ada13cc08184c9068609b4820943e84a304640b1819501f61a5c009811f1262244457086230a3609449e9946512c1094628d88a512be0f045b48a3712cd058e0ca80fb0d2e004c28d811f05ca1acc41387f90f320944262811902c61e541d08d631279058e1aa8697023e2c840b18ffc86ab0d3c1a6890c84a3004c0ca82e50232047c34b825082c71acc41488270d16058c67183a116d20d0e1a193bd0ae625e21a1c91b263e2452172c19501f624c44b5929f1249065607d8013023e149c29782e5032a024c08f851b17aa4f4c9248bbb07824f1ca10856d1e763ff2182ca250ae6325a172c01302321a5c08f81950d6620c42eb88270a5e) (ReplayFast.packedGroup 6 0x1de419886ef02960f5c4a482cd1ad2215493c89150b02061428e853d0b2e11c41438f6f0fd921566b487791292223c540477986621bbc0a583d709e2252419886ef02960f5c2be84710b2e16140e587790c5e35a408d89a503ce257c4648af11ee639ec1178fa082974adc198814b1292244c588853d1ea2215c75e89ab17e2313c5088c51238225d20a5c14b023235a44a48a808fdb2a3c4938a5515222a3409185211dd9052e4a48331059a35a458887ed27ee089c28e814b10aa2a5431389aa90ab072c42a88c1159617dc62847ed9ea22da442b87ed0b2e11c40e589ab1266257a4d5ca951356295453d88c90d1a5142540c51d0a7a2a02143c1e720e20a1a495c017125529fe53f8a86964329740918ab0963f1b6435e4b1d815206b40384a8186d622047fc8ff11ed2341c72e4933959624cc0fa8df292bf3cfc78d8e171a0e3d1a4a4d2b7150124ce499894924ba257a57cc0b510051dee05b877a95cb28440dd8bf0930f0fbc1f680b91da5235e174909091a319e457c48a980ae4392445d33f0106222c46b88d11152261c1ac8ae4930f261c4854b1580d2515c868832482930b84353814902262c543db4b1b8782450a26dc6ad0e56136c0144afd8d5a2bf2589d36d0dc5045e08b92b70b912c161dc83c90e5529a60898a6895e71aac57945e78d4e179c29a86c28bcf1a9c2f3414985c2052458281fd0f6d15be553856f156d274e4e9866d1a3915de5958577139529fe53f83a914f50526170814916252c5698890d521a60c9c060813482930b843db8115021e05249884b13a7ee2c16582923318864c42582c327064a4f546f54afd85d24b6a57dcd81209d2be63418687185d0796346857503c9081e1038b2a874f16dc61a83ab074d22ae2be88aa8c8f33e44d243df87be191a455c4c71155191e3238c6e95e7465c07e931095bf48dc60344738efe11ca56cc6c719990a2e041807f051511de07584768bcf0b8400e80bb1bce179a554c10f01ed29962ba8c06946b4db43a04a1386621f62254c0c7095248d24f8d43712f5268656c8bce923f176489147fba5221fea3fbccc919d61fda46ac121089605d463946318c3a1b2c41288312052175c3748a1306f905d60ba81210896476c08f863082eb047c46a844b02421b2c30e86c90c422c8451a91e5104e20c44d0860b0bae06ec1c18a6502e918c631890de91ab048460f844b8896235448f420f841e1ea248fc9f1089513861d584e08897112c48f801300ae437c8f08ae724022efc50b491f8896187c63b444b95be004c170862500ae2aa412883df0d22479436384c7104e203c48f8ce30226046c2258dab22e229aa56fc6250026015c8b590de9553004c3128a9780ae437a53ec5790af5295e4ef834b16ad28e60fa8a38874f0e9c61e4a3981163a5a490c5f7224d024e2be80929233009472a41f18b6607c245ac2051791226e44d8be88e9f1b1c842800b092a415234bd3451f391a561a590388bbb471c9c0459981b640b22bdca3923d5147e1d585c48147166482d93070145136e09782b4876f03448ff420f8082083a1bdc67d0b990b9e31c942c85cb0314860426f843e0cb2135c36116d20e442bd41f185ce07c2132c37b0b9508965ec8de3179d06b6074828e8243048469c81250242494c3578265116a279409680131536047408181ad024204b413288b5023a4fdca15863324a6279454d811f0b9e479441387d10206004c35783a108ba2c8c93d8ddd1552138c642822484cb0484319812d03fe50ac107c9a527da02dc13041ad8a362aa49184125824a4c9a090d253024104962d685af25d5048609086af022a043c2859327187e2a5c99f826f10810486929924b024a0484357811f078a0efc0d6851b264e37e408e80fd20c2162c8f28c0f104a2704814851f124236f415541ad824a047c09083bf264e1a0c1db83a1128a1a2c34886b1104e1f4410781ad1875089666586b7105a15943488c0b282e2f4c2ee8bd0824b492c092801302421abc84583b90792047408185451551083e1358a7d1636378c58e8621166d04964a286af0742048408f85412462422c1e493f710da047412f8103024a15fc1b688ab012a03041128264824b072c35b88252052209c3e885971bba437c2718c85024a3d047dd860928590486090820f0236044c45a86af023e2464420874f1a4625146c684da841f083c08f91e51062175c4a283bb116a1a5486f857b05c91a5645a9248888b044c420420f823e479441885d7128a22d449c90df15be111415593050376083a172c2e50d2a48e434b469594ae1a52155caf31f820aaa578ce29047a08c471c41ad8ada06b2573d3b7178d2b961628fa495c3043c17081fd25d63a0c1ce88069243047c07d89211a7d09be05d8083016602f405f8d7300d209ba56fca3b0c462a2a56ec7270fb92b3659e861f1671290e0f58841017a0892520c08304dd24b603f942a84df086403f826e841f083c4964921a8ce3a9243bc6d926cd099629f82d7226a0992137c26f10fa21da383cacd167d136e26d8d3f10e109966fc81cb046623243838f191e52099479547079482268c52189210e0e293a19cc33921e61462467c8cf1fb909d61a68275252a48e23eec1e30fb92b662968958934f0d1c1a789a6938b348c4e28b6895af4fdc12d4ad5844e41a49cb45278a4e)))) (q (q (ReplayFast.packedGroup 6 0x10960f981fd088a2b6465d4341a55a32fc12382bd215a0d021d1c2d5040e0b7c0ae82c90d920e8c34891e5104e1fe4407835518450e8e16a820705be0574164856d0d9213341e488c50d8e043c53889a1074614fc21281f3040607f48cf8ad917c1133616a82070d9a057416482dc884b0f5c04d92ad197e4d0c3bf8aa1022a2aa45d98d0a87471b1c35684cd2602168c9eb854c85bb47949008359104e20c40da87990bae44f416e837c85bf057445a82c90d9a307c65b8bdf160647949008359104e06d43828799227a0b7615e8145211a356a164c15d023e22d465b815d023e2d747d486c7043215b416483d705c2043c56285f719761aac16e820303fa343a16ec6ab05c2026c9a18dd28593047c0ae88b504322b142fb860319761bcc1ed8a12840f0b5459f815d040e2bb458086cd06b21a442d485ed15b622a402b848523ca47e441388251062064459e87f90bae291c45188a1165618fc31c837d16760b249b18b39084a338c6e682df05ba00dc1d145ed85ea004a2d4c2d5167e2bb45808359002615de02b8dd0898329945fd42fd946e2f1a16ac56d0dde0bf49df86c705aa0f26a2a8bce85ab15b49df86c715be46ac1ac812d06360dac1258d6900d20b5439a431b8d0219d4197940b162a055a17ec15d1eb2426c103415d82ba0bf4009923a85fb3774363941122d505766ee86c722d615b493a923b00ae479441885d702ba15dc9bc943925ba2c320aec3c9141e13042d38ddd0d8e45ac2b692752476015c31686c90d220c6c67181f3074205742fd8099051e1dfc94b415d8792283c6ee86c722d615b493a923b00ae1a4467183a123ca2094814882d0aca209c40785a70d92057417e85a90c721b9c10685ed0c290576011862d0d8e15b40f88247103e107c236815d095e12ac26688008bf745ac6ee93cb0d8e15b493a923b00ae47944129029104e203c34884d30dce0bf42fd902f137a162ca1d86ea937b37742b692c08dcf15b43648e1f0dcd17ee8b58ddd279617ec355922c87933774363916b279613044de82fd1bb216ac5b381ff0792134c96f49bd9bba1b1c8b5856d24ea48ec31c943b1151261e353918c92e743dc96e49378d461af2195c72b0655238633e88e091eb43f486548e1840a4c9a43bcb1b0a151fde1ac82748fcf0fcc4c392b707da4e24012813711c10a7e03d829e8d731d54895875722a203d40c987e702a5135600d86b9007201b405c80eb21b6214a1b3c5ab0d4648841b390d88923081409044458c72187c3fb4379865e052a19bc6a321ae0c3218dc11f21b90c66351830d8dde052c35f426f8d0e19e41374015802a23d216bcbf706b22f02049c62b220a413c315830d01260b5c32e40938c5644140498379040a43ea049c62b010a4c9c2e7809307961112049c62b264e44141bc85af0b9e024c2b08dc3263202e42e783c525e620543d490fa8127024c31591050d06496443b83368117277c0458ada8127024c31582d7a20a124a049c62b220a36dc18680850cb20de436c80c501721244049836d145613546e282d6861b18ac8a98e21243508b60698064842b4b8410a823f046e3dea10ace47046a38ca0fccc5d0c72317a019cb1d150200cc0fc8d6916922bc42098a7a83f32c74019823504762a046b482f1082624da019d17700662a444b982151fed00ce0198b1d15222a044b980a9093608547f98dc11d6e26f41168ff91ad200ec89a813d07ea2a5405980b91dd20c34678831901fa00a499d81d319f22b0c7b581f913a24404560422d92e62c7424d8ac50a360af418d421580ae2b12019cd95163a2a445408973169200cc02b8ac5047608d449b40339b2a2c7454882f5150202a47b58eb714f607541168033052a0852578c22d15e129ee53d8f96926f24dc7a64b4985e22a02599c727215d2c768ec91a315222a044b98d9f163a0c6418a8f7b226a03f4a2780b30a220c347e390af00ae2b141188f5c965f1b5c9f04b1d9f8a04f476e4af1846a3daa548ca8112e60cc2540d1a301523f4c09e8ee11ad2473c884944f226a1ab405b80b901d203ac7e883f31b5a0f8428a8cf124562a424b9ca81234625cc6b49277289d2a467df8eab1f023f5403b8a9092e725cc7e94a959ff20f8409e944f1dd12a4602882950b3124de7b48937027a0c547684a7b9ff229ec09e83151dd124de49b8f68950306d48d18333150244d48ec8a8f816e02e407592e295030cbc42a918b059929ee7fc8141027a397c0bc8ee894cf0d348ea457b80ae15ea52ac13d027e386250dc3bf0a15276e34791a088ab1a3431487f90c1a10ec6a6845504f526ae9e98cb70ee631545628603133a35a402d81190396309450d8e1892bf17dc2d285e09293144c28681e2926f04f40a08ed102f23892499c6a50d85249e3779260922711ec22186e090af00c402f933d01a63c8a09cc1370272005c05a806890ab276c77342339bea08ca0a5c14b06d60bfc00547ed86e63dac7e382391cbd0dce1b98e47047a3d723bcd37b07f509d616282748297052c489877886e708ec11f8e24829735a4178814b06621fb400f8015003a02f408e8223066613b41b98a408fdb0bb4198814b0d461de429e81130236299a3bcc3310666052e0a58d690d730dac49b414b85e237bc198814b0d720bb49f5414ba712052c143d2b707f506163178b1c8297) (q (ReplayFast.packedGroup 6 0x361c8c2802f1ef2038c07680e91d323c84718802d02bb43bc810815c805f01ac02e8f871af60a5c14c82931f023e3c7bb802f1d3211240678f4b03c20b047c1804b02f20a9c71842c1885a1d7c2a3855502ce2eb477c42a7817202cc1c7840d00520fac83c85e5020105e667a8ce4805f3ddc02e8f8701be38c47c6802f1e960a0464940dd80d601747c380c9093e112474c80e301ba3de20a7c05d1f0e3e2c23e80011d32037c07080671c620134790805d1f0e11f403580c90f8603ac3928141281a3be46cb8f8881d701343e387c3231e1ecc001805e80cf01ac02e8f8701921292000c05d1f0e3e2c23e806b019202e403b80011dae013c0cd85db0e5e1f0c2a7849f0882114c2248f831f0a421c2a3859300c313d427b88171f11000602e8f871f1611f403580c9017202dc05980011e42039c0a78e311ef200b403390e100c1019e1538e30800301dc02e8f871f1611f403580b700ce13d407587b3009a000471880e91ef205e47c283b70373098c13882691e9620cc7bb4179809a38c417f936d082604e47c6905d00ae240a075c06b00ba3e1c06480b90e1a1f0c24f845308923e0c7c2881705fe3e242068e31005a3f0a033cf8b032201dc02e8f8708fa01ac06480670bb605343e18547093e110422480ea80cf01ac0598d7b009a38c407488d900ce220c4758f5b07c20f6428b851103c6136c0bc406b80ba3e1c0358f8908023e32046c0ff1f0901ae1f9805d1f0e02e40598d7b1f1a10141fb8e311f0603a406f80e7007e0e3c40b90271ef23a6479083eb09ea142427f8f8b03223b5c027806b05323e3c2f292df011901ae02e8f8708fa01dc064806b029a1104224854701d7421c7c2408d852e436c7c0405d81e203940758f791d3238c4160808d19ea0172046c08d1f1e03ac71880b31af606e41f982cb1f120b7c277859b071e409402485eb0bca0f3c27f82c885bf3e0c16ac3ff1f190b2e2038f8c83730b2c0dc40ff82ce05a477c80ff19ad0b2e07580f10596239c54942cb872e02347c784b1092506e6387918501d638c40728e9901e23de47c282cb0812239c7c1844d101a0ebc067826304d216dc7a581b91eed0b2e0758e3101e23de467a8a92858303ac71880ef1e4202d40a0815da81a1d8c7c44105a81a141473f408d811a3e240828f8b0a060252082c15d1f0603c47bc80eb1c6201340728e9901de3c8424281911b12463c4098f8c811b05747c180f11ef20a640758e31009a039474c802d00ee03bc79080c907fa4084386808d1f1612140c885da811b032407880eb01ca3a640778f2102ba3e0c718802d07fa4084160870f230a3de405b81051df205a45de808d1eee098c41941058e1e4614386815d1f0603c47bc829901d638c402680e51d3200b403b80ef1e4203241658b290bb63e040c68ed7020a0b542268f850abe119216acced011d0b2e2418f850abe41fa164c101215d0b0638a87010e1e46148c78f79053238c40268d9b1e96033c0158271089a059c0b482cb1f0a3be40db80ff1b1242e42428f8a854f33d47bc415d81e23de414c80eb1c62039474c802d00ee03bc79080c9017202cc6bd8409071e409483c84f502ba409c28484ff1f163b5ca06848503222d644238d9b01e6078c66a415da04a102405c838f20f203c47bc829901d638c40728e99005a01dc0778f211af63e240a0815d0ec23b5c15384831c423e12153c18d09ea0e3c06480b316b2211c6cd80f3129233520aec0eb1c6203bc7908f89028213d40788f79053201340728e9900ee032405a8f8b090a0644888814d02ce05a42a383391df10436884940c81f31f0c82340f781ee03e417a8013021a057456f82a7184903de16080f70592092407c8ecf058a0b5407c82f500262b1216ac10d0c5a03dc16080f90592092476782c502ba4d942b742c981f20bd4009810d02ba28841538cbc8583057407c82f5002604341e482a717c903e607c810d254a1b1c2b6927504eb004c5d040f98592435c0ae810d01ee03e402b82d517ca15b41608ac504ea092465e40f9821a05742b680f90583344c2ff850a81f303e416080f717c632f44b98c22858303dc16082d50d2247948db8831183e2f7c2eb92dc85ab2f941ac8c24858303dc1608be5049209d2160c0f70d2247948db88311d82307a13ac0f70d92309465b81f504e903e60ae80f70a8e059c3668ac514e22a141ac91e5240215dc4548827106212140c887990bae2214441920915860b0412490cf0e92407c07c81528593435c2b782c91f52479441885d715be03dc96e83c88593015c86b8fa8821b130408682c916ba03dc16282d514a2015c8f288310bae482417e42d5859217b45ae42c981ee04348d586c70ada0b240fa922709f90b2607b84c1021a0b1421f82fd1b66085c3d79208854f1b1c93c4207895e2aa207bc2d5040e0b2407b82a7098246ac5ae815d0ada0bf45c38d1306b2439431b89c1025a2ecc56c42a781ee0b540098b5c81ef0b5410382a7002605742b686cd1f5230944838ba10d8e2f945af82db07ae043c562836b0682080c0fe802901ee134c21b8657095e12ac25992c71ab64d5c0368214854f0b5410383a3120e32f45f28fa90d8e309416f815d013618d4164856d06b20f5c087812d084a4ab465f942b26860a9c239877f004e07bc8ec8a15138e2ecc21a8ea717e5) (ReplayFast.packedGroup 6 0x6d40a08f89281a03f417087e4800302d4017800100c23a6406f808d00c23a6406f8e3101c63de40018f8b00023c8402e8f8700d602447bb803f0502366c7da822c8123013403d8292807f00bc05b803e811b0b8408640618006037202ad291011d00fe0f6825a800300040018f8b005e057c77c819705de02d405b80b910363a6403b80e71c6200b40768f7900ba3e1c0018f8b08fa01ac0648d9b1e96339445282710e1e0a648c28f8f28ba02441528f848003000c017868700ba3e1c2a38001007e3be41b686db0afe015474c81691e42039c0768f7900c2011c0248d9b1e960a3c7c1827108a628fa030c02f0a8e000401f8003207a059c342867b1af63c1202ac003005e1a1c2a3803f06da15fc36d800102ce4e6417782e3041d00fe017800102ce2be2000c03f1d32000c02a80ab00010156064805d1f0e01ac0018f8b08fa00fc74c80551e4202340578f83005e164c27a80611dae041c85b408d893a1f242524055807e3a6402e8f8700063e2c23e802f00d6032405a81b5032202347c080551dae02bc7c180610b26153c3ad81c1281a04f407f406180063e2c05c8060815f114c056d2910ebd02360018f8b032201747c381b5005e032405a808d0382070c1bb8f7901d238c4a069355020e04d42848f88811b000c7c5805d1f0e01ac033cf670eb500fe02e8f8700063e2c23e802f019202d406f80e301c238c47bc8f21009a064401f80551f020ddc14b81c30ea61fa43928593029e3be202ac10719e500fe0708f2101be032476b940d27f61d5c8c7806680070254017805d1f0e13d40018f83007e0234718933d0e1a1c4c38b913f0bb211e426185030a2a3e2476b805503263e0477c8199021602b4790815f0a8e157c2168f84815b086c489816721723e12046c03f00063e0c27a802f019202d406f80e71d323c8428a8ed7011a1c7438f915108f2064c9fd8ef902ce200a046c05d1f0e1d7c0b3816920763be201fc03f01ce3c8428185151f1204f476b403f9c62140c28a88b2800713d402e8f87000602bc056847b1f0a409c28a8f891dae00fc19180cd1c6222cc04640cd9f0201ac2068880811b00bc33d868700d6032405c80b5016e02cc718808d1e42206c6748e991ef2239c0168ef701aa03d413182691df217747bb408d9c62019c3868713227e11e43678193043603cca2c8ef880cf38c403590ef045a3a6407188e6807f01747c380030a2a3b5c8138f8908fe3e3c7c684f500d600fc71888b300aa1cec2a5853100ae1c6a001c0030a063e22001c003005e146c01f8e3100ce05044598f21063a077201fc02f016600fc1c7872b21b5019e001802f1c62019c76b831d21b5019e02e8f8700aa058439d405580aa3c8427a912111f1015627a806b017202d405b881b1d3243bc386913f00aa3b5c0c991b31df10156017831d020e1e42001c0b9016e02cc7c080031d32019c79080e719d23de414b80550332033202ace31005a01dc017806b019201541778d9a80cf3e040338e31011a03fe6ca8f88811b019c71880e91ef20ddc14b818f00063a64046813d019b145476b408d80ee21640664067831e000c74c807709ea01ac064804d005a140c7c4814100ce40843868713227e176c23c835b0f12086c6778ef902ce202476b400380d601747c380c901be038c0708e311ef23c841bb818f0a063e24033800301f1019e0a09117204100be02e8f87005e023474c80671f060afc07f8d7b08fe11ec7c78f850a1a144c22e8d7681ff023474c82c11f1203fc71880e11e42050402e8f870f46001415f84f5011a3a640708f2101c603fc71882c11f1200bc03580c90a2a3b5c473818d1ded03e60268b2901f10586261904680cf0b047c480ff1c62023474c80e11e42050402e8f8701c63de4017806b0742215c389871708f2130c4898f8500ce02b40e283771f02436c824841d05fd02360b080b3017200bc05b808d1e4233a47bc80ff1c6201ac16481b911dd0b2601780ff1c620b0405a87c111650586017805d1f0e110422484531f0a4dac7c1408d81fe38c401682c11f1200bc035805d1f0e40840a0870f0e261c5c8c2847909861e2477c81611f060234220844905910236035805d1f0e032405a808f093e11ec046416181fe38c41608f89005a01ac810871709861c3c8c2805d1f0e00bc05a875f1226023207fc02f00d601747c380c9016a037c0738e991e420b7c7c1845305fa059c0b48ef901fe05847c2854708f6247c21642fd81be3a6402e8f8705be3e0c229806b01921d7c39184c3094d0b7e074802f00ba02e46bd838f081a4c341f4850d0fbe1972165cef90593362c7c242c1805e140c15fc095005d0a9e8c78178854b1104229849307223e0a149c2930b31053e27a9330805f01747c38f8b08fa053c0178f85072e037474c80df01c638c47bc82990526019c7c78f770f8e124c8c7809708ba0acc7c18d9b248903767c5805d1f0e11f406e87230986019a06ecf8b029e00bc7c283970166037471880e91ef20a641498f8f1eee124c2209085019e15fc7a592c103c20a9206ec02f1f0a01747c3847d054e3de407680dc854f0e5c035829900ce3e3c3e38493231e110467282bf037d037602e8f8708fa01ac06487a101b905760b48ef881bb3c84016805300d602d40ae402f80ba3e1c23e806b016a03743e387c5231e))) (q (ReplayFast.packedGroup 6 0x401a8167226a38c402f80611e41017e000805f02aa3b5a030c3f300ce4d5202fc03502ce3e1c23e804d1f1200ac1f98003033613dc0328e3100be44fc03081271e4200148ca4065805e01aa01acf8708fa01347c4802f1f060124015800f006a3c840e88ed700c2017c2068e3080bf0fcc02f406189ee066c001913f0fd2319c2c98ef90a8e057a02fc0d708fa48a201fc00f000621b40ae891c806b3e1c01583f3000244d471886df0322036c00187c70f9203ac8c7847921de019472481c51d320b0c7a5917b1ef100be0268f891f0e000c000803f1f1611f40178f21226a38c499e93770e2e059c26180ab0dc100be0008035007e3e2c0268f891f0e00bc76b84f708fa000c0cb8c670e76153c2c985470aaa42147c2402f8002068489a802e807f00fc7909203000200fc79081a51f0e00be718802f039100fe01f87cb1dad00fe01f8f8701b600ac1f98003267a1c4c38b847909864fec0b380ab094d01367c38001009a018402f8f831e42036c01583f300064cf438b84c300e602ac04694791f1502ae000844108a64fb474c408d80063e0c99e87170986036c01583f3000202340558e9927da110425340ab8a0605a477c84950356167a046c003123901ce001805f1f064cf438984791e42036c0b387a71d3205ec77c818b0381017e205802a809b3e1c015804d08163e0a026c04d240638c2026c0030002013406b933d0e1a44fc017904b03923e2c0d0819f034611f476b8ef91f020e34392836312b100be0018167030200ba01acef902ee33ea015c00f124e00aa017c7a71d3100ae015800f0a8900ae7c4800f1bbe24cc7c4851d001f000c0078f8700563e24017897500020fd42018f8300e638c2017cf8d0056003c001803500be0234206802f023e2672017d05d005e27d4589408d805624cc007803500be0f047c6800307c2265c4cc85f31339017e7c380031f062da48438f85088625ea01ac02b0ee62e04017402b801e3e1c26c800109de139c7c1805f0a6600ac220803500c344d47184035806a000c6bd80d700624cf4387871708a2130c1d683b1070a0e1c7c28f8d010a4db439085bb1f1e3d2c3f085eb215d017e0078f8709de3e0c01a800312e900d600083f90f6a38c2015c02b09de3e0c0078f8700060004299897708a63a6408c93ec8057003c7c384f5005614e42778f831f1a00d4221914d1f0900d6001811f130100ae2778f83001e3e1c26c800300021ed417f8e311f0a0fe4018933d08860e1c6d4870e801f0004007875100be01847c2803500562da4017403587e63e0c1c384d90006420c2308e99006a11341d684a30e2e43bc046402b80c2139c2768533005e00ac3714061801e000424384b700c2103c7c4402f8006165c0174061801e017c28d8b69210d017e0078001255d00ae6d3900a801f160c2208d7b00563c8402f8f89001e43341de8e310b360ccc3bf8f8d11ce101c08f8a98801f35ec7c1879516d219e434384c50206234409b8ed700c2003c046c4111c61003e1f98f890882136401890210e1a1c3c89f8451075a003c36784f70b2e3e2a030cd7b26f5017e26c87f309de38c47c182d501a6103c018800300be1c34387913f08a20eb41c2800f09120fa427a85090d9e3b5a015c02b081e1dcc0018b8120be00be9658f8a8057160c001802b08ae3e145d284eb06763e2c0af8ef90aaa2642015c8891c62000c6bd8f830efe3e3447392228007000c79080611c6200ac0008155116500ae0018f21039602340018f2100563e1c0308e311af63e3401783ff1f0644a42c3862d09de2d2c2a2402f82ce000c790802b1f0e00bc74c80611c6200b40658d7b225211042c3808f0e3a463c0bc877f1ef10236015840f1f0d018600192031e4100be00187bd1e4100ae01580a90056000c79081810002416401580031e42441c13181811c6200bc7c1803101ae01340008ed720963e2c7c6847d033607240cf81a31df23e0403c80611ef2239c14b90e680c345ec13f88e9285e3ac2017c02b00063c84000838f0302441c0e481a11166102c277946f10f500ae0018f21005e3e0c030802b0176030c0d1808d1c6222cc02484ef071e102c40b887b20f20fac27f85ab1e3d02460c187f4811b00bc035cf830002388a015c02b000647dc790406180063c846da80031e420684884802f1f0600ac0018f211af63e3410c806107260e54980406180924474195402b800200bc7c18e231c6200ac2028f8c805701840b38e99000200bc7c18e231c6200b47bc806b1e96366c01592191c5d01ae03081671d3200040178f831c4638c47bc808d1f0a02141c881790e1e46145de806b1eed023603081671d3200040178f831c4638c4016844908f60152035c1e125d5018600181cb1e4101560688054805f000401783f307f201c4718402f9d32114c1d0849b00063c84017806b223a0182035c0031e42017422980d100d6098c3fd406b80063c8402e845301a201ac0b380ac80d7000c0e68f2080c33e040408083010a3be47bb846f067a22fa017c02f1c623de474c82a708a61c743e381bf019e4bdc13182691e963e3c1598f7680bb11fc23e8f8f055a3e2a001c003007f38c4017c0012269000e0da8053028250347c480fd020a3e2c00185090fca04d49988af301863be43a1936d07de3e0c7c2840f0aaa12047c3400380a6) (q (ReplayFast.packedGroup 6 0x39c06a40f381e62f945dd89590a4a03e45ea40f3977614bc4ac40eb97762f7c538860312b203cc075810d007a14ac0688bc72372042c5f1410d824e0352079cbbb14e2256402d8bb117be180c5f2852f0d6e20bc079873f023250c40a140ff823227ba079c69117be00f49c88be281d72ec45388bbb065e03ac08c8959039650c402d8d691c1d03ae1978bbb14e22f7c301803d07523f7c19786a705c24cbc0ab93f281ab25645ab86ef17c203545ef942917aa048c53885f701fe2f545ab80eb17750356377862b113650a408b40d196ae004c5f286ef01a22eec5d880d5213e2f6493e8bd51ace00f425d89590a42163494d40d595da2d5c93e8bd50d4220f431b802f14e10346538801317ca0fcc06a8aed03ea034419b916d01e50356538860317c60fcc5ab801317ca1bbc84f8bd9021a4eec06a803d097a036c6b240d5976203545f08127a2da0cda086ca710c062f8c30f8119007a169c08687f9101e4e7c2de85bf27622bb41d081f315d22f1a086c01317ca042c5e39279169a0dac6e0410b900a2d5c0838be10d3e084c86185de820f004c5f285a7007a0ccc28d80f3221e2eec93e8bd4820b004c5f240ff91362f7c29c8a7116ae0ccc41a8be1042617dc5a6836b1f2e4dc477440f98a6a462a079c333007a0ea44ac8a7100b6180c5a6836b1fe6365472f40df8dde0ccc3158dd908160e3c073942901bd03ae09187e681d34e243ae40e786ce372a071c62b13ad038637786a50d7e0cbc93e8bbb14e2256402d93e516ae037c5f090691c75037e8c586a50c5623142d58d5f00ba023c1f383b909fe03761b58f1e81b714ac4ac40d5815a2f8a068cb5717c217f406880d38ff237345f140d18bfa084c3b68243019f016c4ac40cd8b4e1cb2065c44102e9032608c88d4817f483c7a240af9242154c6e440ad8c7213ec4269098815706ec2c840a78cfa23ca047d3290b95023612487f680e7188c86f406b8d32368a033c5ad0b99019657a83591611018e0b183d280c3038c32f405f9bce222a01ec05f007901766af864f1b9500f601e8b2b0c5e01743778b8b180e01843d58849213218dc32d82bd24122f3a030cc0700c2322434680f7179e0d1ca19843a80c300f4595820500ba1bbc01e8b2b0c5e2e2c6e593172746017401e8b2b0c5e1bbc4f1924b180e2a9c45a89851b2a287c0e581bb11823c9a02fd0d700bb323c01a8012808f0d644544035991e301c01e8b2b00ba015c5e78035240203dc86f803d1656189463182dd008e287a02ec4911911013602b803e807b301c93f803d17162f3c7678249191900f601e8c8c808f06ec4c2403f81ee437a01ec34d01ee188c86b86a9191d00ee7928e0a806b0d1c5e7402f869a0b14016c35d1b4500ae002924b264e494c31583c5005600b401788e904ca04bc521402f80564c9c2d7925324960014017887d2486029a017c02b24fa04849298cbb264e19f43418005062e00bc05e80bf1216192431c88da805f494c99386830cfa0c5c016927d024232ec002924b078a00ac33b8685108204bc19683dd0572236c31c8cbc805b001401593270b5e494c11388e924fa0cc2015c12124fa2b12007c00f005639f411c8f74805708fc11d8e2c801f3f2c726823d1ec50016002840d249500265af8f2c800b0f8401e8069225a2a3a001c499057100060158005000212bc8a64001800200d47c4400180123e0c00091351c6200c401583f300063a640079021005e0604790400f80063a64000802d226a38c40048f831f0a0e1c38687130bb211e400781af0342069c7c58f211df24d5466d816708824fb2007c0031d32003c016803b000200140169135001212240018e991c623e0c0b381811e424ddc9208f8a807701040e840039f1a0004007802d226a00240158e311f063e141c383f300061e94065844d02ce36c42dd87751e9500b67c280091f0600ac1f98f8d006a3e2401680410076011c74c8e311e9623a42dd83ae806b0014207802a805b3b5c002802b001e00b427a84f71f16122c20880350a362a6c6fc905d07e100d6718851b1f0a00247c18005001e000c0b387a51d3211840bd8df920fa0b1c361402d800a00ac2088ed71f0a00247c1802b07e6003c0018e31006200b4017870d227e064c4368ef8805f38c4001806321de239c474917b1d3100b60048f83006200ac1f9800302ce1e9474c818102f63c8477c88752041002600284090055001601a8f8b005e3e0c0268f870056000c6bd8005005a3b5c004847b1f0a10340428f8d00ba239c38c8924805b03f40ee8db510c61ab417087b70a1e2cca004c0351f16001400484f51c39002600280351f1606940178f831f0e00ac0018001081a12547c68e310432035c063829119ee1ff477c4005805e3e0c015840d1f0e3c8401a8f8b005e3e0c024804d1f1200ac1f98e31000a002401f8e988013036c001800100fe1e049f6844108ba3e1403e847b093e1f1c3e2918f1b0e408472480091e9610bc8bd82811aa63de43b380f91f0100167188f871e4200d47c5802f1f0600ac1f9800302ce00b474c817b1df2062c9b980050d723b5a016c0db000600b4877870f0e26461423c808f19ba1e2422082ca800b059c71880351f1601347c48f8700560fcc001817b1df2062c9b987570eaa463c8959021000a054c2a3907a806b01347c48f870056) (ReplayFast.packedGroup 6 0x1d941da87b701ea35b404481110b6624b207ac6ad0da61b1c10789a5242e095c005877d06221fc2044c773037e0b8435684c51ada18bc0da404580061dcc35684c50db61b540d640038c5e000a015c7bf03d217bc2da4003823600ac1c48f45008a1ab417080031ada00ac0e184c50b6633e4a248b550f760a3414484ed08da04649d9404fa01a405c1fc8e7a80570b84001839b1ad9000e022802b03860bd427a827305ee095401b804f0006009c1c287a922be4274127812b01ea1ccc21081d503ae0a146ae82ce8007055c36386d103a20774837800b061e415400182f9011107760ab86c70d5a34a4842800b23320c3c0edc2f905a1074612a81570d8e0bd427a85d1210a002c18791af050a0be412781d505a20a5410e41c387120b8426284ef12120e3c24a930d02221b1c82a9312822313146b68dab0222005a022c389037e054c17086ad098a04bc09881dd09de012401581c51ada1c9c6d583d1005233e40f592ad051a076c02287b709ca43fc4048361019e26ac5f581d10386243c4c88999286a15244cd41d183a22a4a0e2c6c7210a07120eec4c503ba1b5428484f283bb046435684c5035a14243ca41d192ea073657293ae835b06b410741c582ae43fc00541bf85c223846b68633040a0e246ed406d82ae43440364153837e0b8429a84c50eca1ab418d832f2816179c0a941bf8a6a1ab458f41b58b6a1f740d6c0190c8d00ae01c81ad00d9005e0df812f0d5a103426883e105d2005c17881d0802f06fc09786ad081a13441f087f10b160ba40e6940b0056232400b81c9036a15dc1a9832d038a48aa0e8c157056907360df86ad081a13441f0802b0396099c46b41c992fa26720e2c025018a088498988d6802f04bc1748025002e270c3be88ba838714bc4d541bf804a06fc089887a826f224452a8136838313441748afd02ae17ba0dfc01700de134409782e9004a1ab40df89c315fa055c8f7922a837f005c26882e9004a007401186ad037e0d0c48c874f199d06fe197927a8373515c0ab41b582c2504a042cb050b8e2262041c2190a8a377c03f40818432021404180811e0e238c7f041af91b641c400741a783ce41c414441a1892a41aa09bcdff02823b2204fcd710cda04da04ec09d033a027a0cfcd6905f5066626a9312832320848ae855882d305a408f86af2516064453992a90232124429387070c4623f20c8ca732516046430f8169023e437c293834b17fd05a60c981910326146c357881902d203da0c9c11901ed064628d83050a4642cc1ef8ab501ed063e43e8928831b14d429c8378807700ec75f413f9e7a384c09f8ec68317386ca268eca8303060449d4185865e20d429a814a8303287458041798d1a23920bbc34d0c4e1834432932080ff3fa427a81771de6020c7de831506220a6c0408beb00fe3aec17a82f11f3e3dc455086ff19a505de03f8ebb01063ef40408f111fd20bd4095873322ea05dc1878ff917d60a7466982f11ee105de0408f1102561ce486380831f7a3e7c20b82f1154105d6067837517d5034e069822a82df18942ba842282db015c3594169898e42fc13541618d8e1bc4991408d8c4602320afc54520350576295803c82930cbc0a441559bb2102c18c4153898a078c4e441179cea045a017c69d005d053e36388f4826f15d4270412784a203da08bc6ab0d2d04361a393de82170d3c0b7410784122b3a082c3f3126103fe98290a3284d03ce30f835481d70bac28340e780ae4792071c2bd0cb503869f2818481b720f425786451ec236fc1d98b0e81ab18ac43b40d3807201c49978476819f033c5d840d185e20002067ca71019e034c5ab80db17be03845f286ef24fa03445ea8bc70c4a03545f083330716146c5f18959007a4b4c08385a702460eac3ea87cf0ac61e342e18231169a0c0206aca7101a22f1c067927d17aa17442d285f701aa00f4887852112b10386069801281bf046401e40db81a604140718aed01b629c416280fb01be034c5ab80e1019d038e0678633040a22d40ff89e5041d038644d803d0d1e475a06fc0d3019e03dc44d810481a729c486b8be500ae479441388310c1a175c0698bdf024212440f98aed01f60b1490680db21be09ec07b816d01fd036e3118be281a729c486b8be500ae479441885d7105e1cfc41387d1019e256406981f515da036c4f7844b28620e0c11c814313421dcc5ff40db92b2033c08c803d01ee268469e80db09c5034e86b8be500ae4794069882681b70e848d68bc6819f29c406d8be5019e4c745dd80df17c217e434986b11062175c0758121040a2ec4576850b12b250c490640df819e036c5f2931d01ee00f407588c51bb20e844219349104e2f543e882250d8e4f6408240db819e03ac37780db17c2494c06f80e1130d036e5dd80e70ba2036c538895901d61bbc31580cf1776016c07189cd01c238aa06dc0db03e603ac462812481b707cc075862b01b62ec453880cf01ee00f45dd80f30742256402d94310b21036e067803d01b62eea079c5cf01d5039e2fe8a70819f039c5f28bbb14e21814079810b17c21a4c358882d0ede03ac248812117622bb40f982c5019e0912085c10b01ce2f945dd8a710c0a03cc07588c5024207cc35b882d0ede1244170820904022ec457684cb058a333c003824482170414073c0eb0dde18aca14925121ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1d64444815701ea379c0e082e1043e17a40148619022a2d4a0a9d04d0f761d64444815701ea379c0e082e1232e144485782f2807341343ae803900e202e41f583e902a6434407ac2e1117603d4192415381724344429414fa0d2069a0a0c3ef2712339c4eb80c50172472a057c61f0c7202ba09ec99103763062099c1ff0c564b549c582d30cb50446a388b8e81a718b42c380d3207d03d628885ee812719c4427408f99662afc1098b9a810b1a7485e407d842204642748d2304da21c203dc68f0ed501e60c5813d0282380203bc4710b2e406c808811f13f101d603a80770026044403c807b11a601dc03e801280eb01dc469801300ea01e403d807d81ce209c3cc813280eb01dc0098075102220a4073407580ee234c009815311f601e403d807500fa039c0a7882680fb01dc00985ab24a62ed403b811f00fa01ec89280931f6d01d603b801302a623ec357807500f201f403d862d02d6168c333866d0cde05b441387990fc605c49b18e3f24a6021407a80f7011e2d9c31b855b25be185c31193e900ee124444e417191a601ec80f88c682d701dc009815311f601f403d861b0c6e02140b5882701cd05ae469807900f6053e3cc88dd118d0216316807700261aac35780750b564d8c9298dd901ea023c5d98b05010a4094916814f04fa19720a9c07d00f643aa0a7c077023e01f403d90851f6d05263558101073a00a2088c0e7104620aa03bc8d30292228c4428111069e01e403b807b058a053c0a982770d9205c42b487b12419053e0a7811082a7085c3d7920c829f06ec4304111822221aa0a4c8d3019e01e403d88dd0f3e15a41a38905022203d403c80770dde21ac1eb856d02e504ce46e88cc82232414099832f022201e403e80771d5a05ec7814133819e0444469836b00f201f403b83591e1205ec75a412b8c3a2d2a088c11100f205242c581530256225c45e88b1069245048ee938c8257054c1b5814f0292370c2c5811100f201f403b807b026604ac46e91bf06b21e7c334869d1d1a163c2ae828326ca22da099c07900f604cc4494153829e05246e186a7213a01d403c8077021e0cbc170940b1d16360482090a8829f05246e1807900f6053c0a9832f1df5054e45e807900f60dac45883651df9053e03d80790292370c307811100ea033c1ac86ef1dfa43440d8845b039e358483341498222228c067814902a623ec03c807700f60d241a2879d042e159c47f8623105609e48bc88f6829305240a7817b02d5054e0a7817b029e05240a986a50ba201dc03d816b1d3e06a47d68e9d1d0e146429b8b5482d705f40b5817682fb0d74926417791620d64456416b80ee01ec1978e9c82a717449b64149829e04448e381490ac205dc840414f8222053c0b58111029e0dd412e825f018a009c0f78cc327064db20a7c07900f63bfc0a7807b00f23c043728efd21ae0daa0a7c1110c6e01e403e807b11a6033c45188ff11ba188c68f8616822304440a78b6100ee01f4684817d277d053e0a7811102a601dc03d8d0324f2421a0bbc6a50d464db20a9c14f221a05fc898814902ee044403c80771d22054c749417f829e43f20bbc14f022205dc0d581a516c244f48434177829e1bda0a9c6e51d19053e3638581277d044631793650222427437787cd00f201f403d88d311da033c01e881d11b904460bf8111277d052687e912f2191044603e807700f61b1c84e81491a0604446844149a13a442c363809b226e4c54130800b018a10f2099c88d0d3a46fa095c8bd115a497443c4111a25e053a07ac8a72139032e86b8cbb0232072c02b8aaf1e6d0226001814881030d1c067406980d2046404040698d2201a404489a9236e281a044c069136a004c07388310bae1a4403492dd236e27ca040c0810692033a040c01300ae03dc31390de80d3004c03481f502ce015c1a888c9150a480406740698026015c8f2882710621fe42eb8dcd1586308c0bb920c8097032c0f9804b0026189402b806901020d4453e408180d2032c0f9804b0026015c4da8a01069a0b140738455104d01a602589cb0026189406581f30af225142bd404b967218a422091db0b62032c0f9868b088e10ec2eb88270096280c4db93c301ce2782025c68b2066307c1628abe808b04640e5402b8662072c79b8013039100767cd8f9907fe38d2004c36b0011005602283c30a66000c2628119002a07f44e2804b003a02cc05d8069026600ac05980bb038e0074099833116b6004c433404b809600563bb801480571a9493640158056000c08c80150a661dcc26283310d4a1af436b81ac80970bbc17883d915a1011600190830db2011402583310a662da43b981fd06d60f640408f4480970bc43604045808a1a9441a40458006420c36d8389066200ae08d895b05e5005600187730d8e1b5484192170021000e17081bf000600543b9802b076a0114363904f00160f8435690d527fa012c356812f038a0c4458a404580060b840df801500561ab426283e115b900ae35684c521061b541f083d90fb9005626286ad05c206fc001801502a600ac6b6839b0fb900ae27293e50455005601584c505c2005466886ad0006044c31790af05e202ec145911b064900ae00a86ad098a06fc170802b1ad900561f2804504320054115404580060b841788ad08007046400185330ee60b84262804509e6) (ReplayFast.packedGroup 6 0x124317838900162dcc62782e11ad2502c3db8975152601440e58ae504ce4ebc3c58315043e3d1443d85451bbe013a028d40b00162a4c08c85451bbe014410f8aa100ae3152028c04916e61aac17081192816377c2a2819f27e618bc1c493f5021e04540058ad9113205244038076809f3d5409b40418016010454940498092002c549940b00a2494c6278041809e0102028c00b152635a443e940b2656236c02881f8809335a4a0587b700162a4c187805917ee2c6416282d700920104627862b24a60aa202cc00b00a30484627804f80d22c42024c3731f8d01064a18bf718be2c640468bc0807325d40e58ae51e6d00864b080210232377a010c2f11fd1007617082f32816007400fc00b12ea0b84a0582f31526000c08c85431032072c5508315026d00760058975152615146ef8e771542348418a830f1f9204dc4e380ed039e0694372815e801b06040348aca8017002c00f801d071e00840068de7009200a2006c01d071e0b84826801f0016010401c83eb00424cbc006832d064e01942f491d10bde0cbc30c850d009e48f4335896716e6017c297852910b9013e1c783eb00920f3a020c021071e4cbc006904d05c2012441c4021871e4cbc006904d05c200848dd92b705ca0cb42f4810080430e3c82682e1004200e606282e507ce2252010c38f265e003482b83eb0b56044c495400da09a0b840ab8161065a0b941f583e909ea0032005c01d071e41341708021007204bc08491bb05fe1a24172800a80734cbc01c8511038a4c02010c01d004203f401c4021803a007c0978021071e0fac2d582e10d0619f42f7932f209a21ec2d5867d0d06000c94c8f45267e2902010c38f009241ca00fc01d071e41341708019003e008c010867d0b6621041f68b5507d61eec3b88747023202e400185830c5a2d12010c023265e0e3c82682e1004200e428881c50d1100e68dd80c302690086011801f00320e3c170802109de0f4c82087b7065e15046b58507210a058400582f905a223846254021807201141c7801f004100e601c8019071e41341708b5b1a4e0cbc34484eb27ee142c1e94039803e00641c7904d05c201041f583e9043e13d4194832d001a00e496740418046007c00c838f209a0b8424782e500160cb41939255043e0cbc1f6899d1ada04841e940398046007c00c838f209a0b841f583e9043e3c5c19483d3065e267433f8120804b37dc706402180460064031924e803b0074013802505c200841cc801b072e00e40058dab073622641f780b900e24e243df86a70a860fea01cc01d07360e6400d80250042009c170806f007201b444c8dab01d100e61cb802705c20c4c18787bf05f24c5417892c4803b020c78a807f0072020c188830f00820cbc17082f505ca0fac1f485d109ea13fc281809d001a4c043ef801d02b202cc0278ef107fe37f2027c05907fe01440cd804e80b321a472081d90cba087490a8e0480a301441ff804f20323ee424286610ed2469c83a829f00b204a2059c07505ea400c8028e6320023bac02b82a3090a08dc0cd899d00b21bd204ec07f01060b941f484ff07d600e4020832f05c202743ef865d265a000c2a2409d85ee0fdc1154083a09a0b8404182ff1bde002c3bc808300720cbc2a14083a09a0b8403f850909fe0cb404183e726260192041cb5507d6002c062922a80ff01046b483fa808300e482682e109121d643dd888909ea003404e808300ca010405e822127521444097920f0fbe00a415d812d2101019617085090a0e17a49d4404180721d643dd80650912222427a800d013a020c020832f0166031c10c807f1b1a222a059c0390eb21eec244888909ea003404e82e1017604c49d4821f0bd217bc82b8d6b099e143408a8a0480831224170862f0516031c09893a9043e17a4267820300821e5a041c0390eb20cbc059933f0006020a059c655013a00e424487bb11121d6427a800d00ca0b84059916f222a194c1108657275214542848889065e12dc0e78369207e02d2059c09d007212243dd88890eb213d400680b32602415c288826f025a00a205acddf25d2015c0e48f3d07fe3852059c7bb0eb2122417085e9275204c441d409d80721eec3ac832f1bce0c3c188809d265a194c388800314924af204ec03900ca02746f387bb01660bc497581f12262481c2c39266816700e417880390912379c3dd88890eb213d400682e1016a29a405940b580ca12246f38039013a1e5c39b8311061e1eec444875909ea003419782e114d24fdc0c7823306a60964a3180b500ae293a05ac23328c604144d18a4f060e28ea059c32f0a8902762448de70f7622243ac84f5001a0b8405980b500820bc497584cf02b2027205acbb30f7502ce020875108d2119c6e3400d8ba20bd419a816126260034142831105a2095414a80b3049e08748cc81d303b2440c16740b3a36a4662032c88909120394078806504a64c4a032c7bb0eb20b8403280b3025e43449d440b381661eec3ac82e1016a00a46d5851121a209ba05ac03905e203bc05a80b701661eec3ac8039065e0b8408a8a691bb21bec46a85450392377c19f8f3c80cb03c407280b5016e02cc44487bb0eb200e4197904d05c2087c2f485ef061e133c30c8d6b0a0e143417881150672516c56b80f51d2a25c4032805702e903d649a8104807300e40a9904d0f76)) (q (ReplayFast.packedGroup 6 0x124404680f3007e04644bc93b113050236656808d132502ce0598cad01ce20c42eb8c1d17ba2cdc96e8aba816702cc08c802c8167033c60c80b3195a039c41380570d1600b41a382dd01ee10ec71e8cb081671244656409d8016052a02ec3a9008100b605a805d013a02ec05980bd01861bbc93e87351b26359c19982bd0c6e146c01689ff13ba4b5c6d2402d805a30646d28b94805b03dc6558c850c3e21140888665005a0652061cc19017a02ec05a805d013a1cd441e82bd0c6e030c90e8b9881871a6405e809d1b4600b492d40bda1ae02d2059c0b3194d02ee0598ca7016a435c1ef868d1832289c6378b95027a02e63129450815b18bc86b8b4b210e004202ec0ad0016017455e833100d9017602e800b008202cc05e80b914522e5c60d8993190e06ec02d852b028618ec8b140b98172027402e8983017a02ec48b80410f1e265205cc05d017a010402d80b913fe06cc01e83a90a5604f42c840b98082017405e805b001602e44ee89d9171206ec1d4852b0b2102e605c81bb144d02e602e804102ba010402e80bd00b602741ae80b8817b002c02080b313662ae45418aa50ae6296c49481bb075214ac93591628177002c02080b3013a180c5148b971836264c643835d037614ac02d80b9a3120dfa02ec041016602ec10c80b90c0617f4657805d198d02e605c800b016626cc5228ab91506296c49486270d1a06ec303873c8177002c377942906f20c3483681cb1e6e3fb409e92d68173002c377862f2852018418684ed19350176005814b00ba0bb453440b5815a32b2059c0ad004232b2021c62b13ca12bc87a83bf16ce010c59788f0815b004c60c80e71062175c513813d260a033a053c5e30bc21b94a0e409da7562ebc1a589fe80e7047c1a48072811b329c01fc61f011a02740538a27023e1a4435988270ff2373430f880f01e604649378347007d029e08f86910d66209c3fc8dcd03e6338c46a8119007a0eac637409d8d22047c35988270ff237340f9861f0fa2027446a8119178a027c5e6409d8d22047c35988270ff237342d3880f013a03cc575926f27b629ba04ec9ed011b1a4408f86b3104e1fe46e681f319c60e8402c868b02ce2354046856d21be4d6c1a78bae811b18b4257908508d9012e0258a62810701f4005407f83aa08bc37e87ee80eb11fc02a4071868e4f12036c99d0082002c6b4805b16be0dac727405da10a0042028c1bb1a561f4c8b1404180162fc402e8a1116f201c4036834f00a20cdc02087ab12ea2b948b1405d96f21a741ae807100da0144351805d00ea064c5498a6716222dcc19993650a3601dc6298c4900a249e46188427189e169c5498119007a038425e8965079a10a4583928505b208f457d8e6080ef004426a920b1bad01d634780de80830144010916d1d9a0102038c07100a2008452f407180da2dcc627861f18a501b60368c5080df1a343138a6680db002c5bc8c5300a22a4c0108c4f0bee02b45f840658c4a3462031c7930aca1782030c6bd0d8a1a941bc405d80ba014436986db277d017636d86d300a249d4549805d189e1a34571861d21ae22041b58063086601842b18065007a01b41628b0b162e4ec411d905280db2bdc5f68bf503ea414a032c0510db61b4c93a9409023225d41bc8ae503963cb2031c1931d79018602e8c4f0d1a2b8c30e9043088e2bdc5fa85a1174d017636d86d3244e014202cc00b00250146005801300a22c6400589bb0de501460058a9317ee2df49e187ab0f322f049e68c5e808303dc21d400986620022010d0d700b2010487d86ef0c5601446ec85c90cee466c35e840f00a201643778dd90041014602c804100ba44541b890fb272601442cd405d80b2010488a837121f64e4c02e80518dde014419992530b5603ac6a3405d80b20104995917c80b318ac377805913c60bc436240598c561bbc331805900ba018420a84ef0a790186377862b014e172202ec62b0dde016432d90d70cc6123429b836b033223ca02cc62b0dde198c02c85370a6a018402e84631abd0186315806108c624f2030c62b0b9216b497c4049809221f202cc6ef0c56198c02c84150b9e172433b82f10d7d016686b938900a3055419940418c66232c37786330b5604cc0288d39040a049497d80411a35014637781330cfa18cc97d83d708d6346a004c1c90011013e2508e4e80830c8403088148073038c8eb40218c5605044ae83e316ce2a748cd401f8776019a00ec0750299002e00f801d0016008400590d718a9008602b82f10071007e86b801d0042010400f801d00162a4c9f2804985e2239a020d0d70a161394355801f0432002c549801d00820b840249181241e1c2a024c01d003e002c5498049046e0342024d0d70a161394024821927e9012686b850b09ca1aac00f805700162a4c00e804127ca2ed42f8908523f61fd432686531a82245445c4041a7ca1b1c1158285046a42140ed401fa1ae00749f2800b003e01440ab401f8016435c2858c4f0082046400e802109ca015c10c89611bbe1aac170866b05e22b84467401d80162a4c024940b1ad20164027862f003e046428585451bbe1394550801d1a16407414486511361007e024862f009e35a4a05800b1526018c60a81ff27ee139400f406392ea072c0e640599ad2502c3db800b1526504c028c22b0de2092c02b82d6809f) (q (ReplayFast.packedGroup 6 0x1e603c818b1dea04ec73c404187f20102075c405008103a6200804080b7016c02040e78bfa0102072c6030081038e1fb804081c30ffc02040df8a56010206dc54709ad00b61ab802c81af160401640d58afa00b2068c6c7005902be2fb80ae81970d1c3c240c989121ee205ac0210a15017e69c805e80fb226c03e4089873e26ba043c08701ee002404480b5001601fc13a80bf0219031e3478ba31682309c63d834d06ba401a062c287008100360068cb681070034041406d801a01b203ec00d00f9030e006899c817f00340e4405f801a017a05ec00d197502ee0068a6c816b00345f240b3801a20da04fc00d137d026e0068962813300345934097801a2d7a044c00d2409021e00691e680ff00346124075801a31e2039c00d146501660068ac480af003459f4055801a29e2023c00d149d00d60068cbc802f17d40204013898e00b2006c013001a124400b86d90ada00d40238a97092203ea023c01301ce28f4348863106b20aaa01ac49100b2161c0214017801a124402c8035008600d4006849100b2005c4a284910026492454b4017824e005a01acfa7001a048402c810f020d00a60ad841c801b00a40068cb4805300a408f91e51062175c41380cf00260164006868b145a0d2c9de8c73095e307c904919d008d00a6014800d023e033c60f834705ba064401a81931a7d00d60068119160500a600981190052039c413800d0d1603dc2ce843a8053039c41885d70052003401a831f001a4b7459c403597ce188c577402980b200345428abf110e1244523834d1586188c354801789d203da006c01300ae039c41387f9002e015446a81f31b9a20a4014800d098e00b401a868b149651b202ac1190051003600980350c4a00a400b800d00ae039c00188270ff20b8408c88d503e616fc66485a300e6032c355805515e501ce0148119002e0bc446a405583721a2201ac11f23ca209c3fc8017005231dc6e681f3019100a6009805701ce209c3fc802903e600f40598dcd002e31da014c00d002e23543bb816701ce209c3e8879900ae045408780f70052151c363803d02de0f544f884df09c612e433884bf27de033c63a853b282e4ce402386410fd500a600b805701ce209c3e887f90d5e00b4014809f006900a607388270fa227c405a401ba3b202a41474017801a016400b801b004e00241038a9a802f004c006805701ce209c3fc80171b9a07cc407861f0b4e358c1d08ae900b200249fb80bb0c6a1ea404c8029020602a404b86af095e015420f845f103e091c0ce82d3210a4b04254859516e9015659180f7005a2a5c4f58cc5121d005e02c801301761abc006805701ce20948148055002e002407b808710521a2c525843101ee039c413860b0b6e01cc518401780b200240068635002602ec357805701ce2094814805527ee1ea400b84af2525005e006820303e6039c41885d7104e1f443fc80570742005c2e085c502d219b436484dd1446262c5e9941b181901563ec811501360bc49568cbf1aba422402a86c701120d7c87e91f680ab01d4956809b0c6a1ea46ae8587240e32fc0b383f305ea11043fa84af176601fc02a847f08fa1bb203fceb91ce63e6c9c2822f20c9015603f938500a901fe75b8df11d360a8406b807e80eb32fc04d858702ce0fcc22082730fea12bc74b8f751eda4e1403a40bb801a039c41387f900ae18d41c481f31b9a240205acd2f0079005e00b811c80d30cec016404ba07a00b2006c00d00d2046405a804b0b6e1a2c07b8acd087502d641380e7002500360098057009616dc0348b01019e0034900404b816a039c413805700b2012c36686cb128a25440b7824d017614b405e89570b120e8431684af0e82107c6b78aac817b012c4a880bb0a5a251405a80e7104e015c0b7824d0b0e1a443e886cd022a043c35a84df005a12e4363930b27dd02ee067892f143102d62f69340809716dc02c80090232012a059c6250a3d02b61428001008218142fe8cbb078e0f2c31580ad066102961dd85ab04324c9c1028b71014a46ec3ac921f1d4502b608b874a811b0e9402040898daa1b4c3d4910b030d0136026800a806f380c2aa8e608013359c01b80130232002401b87730b2e424c19881c903963cd2004c9fb02ca10d401b8773011240f408c90bb001102260bd87fd0013004c0044037895e00da026c2110a724a040444037806e18d41de87730b06013427c40738d962d1a026c0370b060ef40a89085006e18d42c183bd08ea1b1c2639445017d00de01b89fb0ee604648718d7f115500de8428164806300c401b8e08807f15fc016403380663cb2016cc19005a329c010803e805b00fc86b8b95156e013431782f5005a17440a785f704260d741b58f96805b32a40398cab007e0ccc66386a3009a0d7417a85b7005a06140468587015a49f402089150c0600f4955836b1fe502b601f83330d46331c0c2861f0a360134317868d015a07cc2e980ce815b00f40568cdf0ffe15ac96c40ad805a00f41d58f52811b4efc03b80db015901ce039803e809b01340c9802c80e7331c199818d01ed01361ae8b3500de2ada01fccad002632b434880b3011a01348db8cad007e24a2026c0b3011a32b4016804d032601ca026c0b3011a188c656802d175e230c5ed834d01aa0132046cb35016632b40738827101e1fe402b8691005a) (ReplayFast.packedGroup 6 0x2d8c529889b16da000429c800b0dde20d4199867516de0f5c2fb82f1014628e4569401b803600d400e81bb129500d60028539001618743778c9b10690076002834f0a72002c00486ef106a0ccc33a83d7014618045c181cb011622ba00dc005069e14e400e89d51b4a06ec494925d000a0af400082f103020ccc317801b029e21f200ec00506ba226c0048003003a163401a868d131a31b431289f6806b263c3a68bd6803b00142c580030a72002c44d80090096051400e803523b6265c565810b2296458a01ac14506ba0d3c3468035006e1894039403792f606ec07f80ce806b15e44bd81bb01fe2b9a00ecc9d18da15e400280d10d1a04ac34e835d069e51448eb8d19036e06ec0de8299090a217c00e4033a1ae0012018d1c924c500ae0158031006600d407080471c0900d67fd85551e1500ce07580e3006d00c601880eb01c6399a018ce7101c24002015c0fd18b6010402a4001800a435c1b5802b006a08a40008025006600d456080250ba200ec6b4836b1c9e010c95b938900623f32021c03b000a000c493403b800a49f4002871900561744114802506d600042e8803326da102c06484131f9e3f340278fd080673f5c1068231046a51a47b2912d1f7d00c60208fd0805700cc018802b0076000401a8ad48077084c4cc8035998e0012019c02b125100c64a5802b8fae03041b580250066019a012c00521ae2d32010c5210079002e00286d900c21b6c36c800b0cc60c2c84480348017001400580210b0a072c36c86bd0d4e1a8c36280030db64e8c8bb809d095a12d4812906b04160b340128cd90f0600ac494814710a9009600286d90d7a1a9c00182cd0d461b6c9d180210b0a072c36a887d1252232409b8025027e37b401d82950b7600c40fd80f51565002e00286d90d7a19e4278800a806b001436c86bd0d46000c36d8659092e507a006d3610bee051a005c4f30f2a35f4005800d000a0ccc8bb802922b61b6c001804d05e20b340a781cb1e1a194c0158929119237b409b8079027e00ec2dd85d5158d00ae0e593af035e0b9c557402980420012005c4f30016003600286d90d89002e178800509e61b6436d80030d7a1a8c005801b0839002e6b480c4800b002c021800500fa020c0018331103200aa005c00b001a00a4006868d00fe010c0438035019d002e0058005001202e2005c0050012000c005809706d602747eb402b800a000c2a1802a80af004c03440438232001200ac1f5020500160678057002a0034002803c802b26ec45a806d0086002a002c07b00ae03dc00280150742017403f80750d1e12bc6df8035817e01c200ac0b3006a1a3c07b80050876005493887ab00b201fa03dc03500fe015c220806d001a00141a389db00f6158c2eb8aff27620166904823b00b101b6317806c80e7508c067405780ae1a3c01e4057813e03dc067800508761eac02b805925ba01fa036c1ff040a22d410740298c4a01d2002c00500ea188401a4005800a003430f8034800b0014021800b0051017e06580ce805326ec01a862300ad0016036861d00be02d450d8005095e058c014874080db187401a862300da010c00589bb00ad010e1df92fd008501b605a8a1b26c612bc51a402b839602fc799401f81ca49c200ac0cd0069000e00a80f9003e003405680f9000604640154067a21207da02acf0f202e1554807401f802a03e4001801f0a16015427782f1039602fc79b8f33014a03a403340558c5649442858dd90662072c05f8f2f1e6e1eec0718066803f046402a801501f2000c00f8d6901d9007e315801f01f2243402f8f4480cf0cc40e580bf1e61015600180f906620bcc02a80031a1a283202ac93f0006343403384c509e601546ed850080cf000c26286db09e213b4039806d1246019c2d78d0d1e8901b600a80f900d901ce07c801509da1f6c27886db0b9a13b42c282f11ad2072c061406d85e201b402c401580fa0f8407c80150232026c07c800d00e603e400a805903ea015a039c0f90232021c00680bd0b4a002400a809901e6246a023ce6b0aaa39c2001c003008e226c00540558da60dea023c08300071ab400184c5023602ec006800302321314356811b0176026c26280030d5a002c08d80bb0012026401a83e1017a1a3408c80870872155c218861100e6420c1d08f13008e311402a40bb86361d14a0540b3810201fa039c0bd00e602ec02c407380e602cc067807f06b202fc34a40b38166035401e803f00ea02f407981e4817717dc2b685870b0a033c03a862500fe02ec1a38a0881872d6c06140938126345a081c79b279903f673d87871c0d01a606a806881db030c0e5833109de2d6a052c409014a02e600680ad81ca0162052c05901724d1c1e3877b24ce494c1e590cd01da02b411a895305a20292076c0b90432077c86c848905620dbc9c940b9817202f407683c1001a03ce2fb805881db02e405e80e700b102e607680f301fa02e461085f7150902e634684af023204042fb8a9f1272232405c89b482031a3463a8a2f14d62abc05c40fd8042265c079883501da1bbca1486750042327407ac12305ea307c55f808f06ba0c04384863d10a21eb485293c323fa2ce406a83d681e703cc07a8017158103d60108abe81e7008407380e5196503b686b80ed00422e6c2fb8a5c81df29642fb8b9281db2e7485a85390015)))) (q (q (ReplayFast.packedGroup 6 0x1fb486c8214803b009c01980290c5a01dc02f801d0072002c01a814711be000c2a8805b015500d6014800b0d1e017c01980351252269c43f80150e5229dc6d0869d14b900d6014800b0d1e007402f8023121e00d456589fd00ba03944e9403580be50d43944027800a35a40198027006a20fc12580290c5a00e44cc802314c229d44dc80150d3a5102011c029000a35a402d8023039603945658e10806b002c0028d69006618b401a81470d3200ac1259051007221444d385d711920dfa011c0051ad2008a01ac0e7005200146b48033003600d49b08023129900d6073862d0066017401a88df00b6037c02f80ab009a154201ac5a501ce006c0158699000a35a4019824b0dd200e4424884b14ae1fe4339806b21e21702004c02b0011009e00580271ad200cc0149407006a051c00688df0006016c73440358052501c002803501ce00dc02e8ff2806f039c00d9407000a35a4019894d170a016c0468e58806b00a4a038005006601140158ff5056e3fcc7c88017011d009e019883f006a009c5308a75154600a434780150d3a0d1c2ba8065158d00d6019883f000a35a402380370052016c01a940700aa3962023c033107e00146b4868f0052501c0238e5900b6267c4a7897f002a1a74312857500e3033c1a38d18808f023402340038006021a036c003010500860018020809b01340694063800605e202fc00301ed015e0018a7e80ab000c1d3404f80061162025c003111d011e0018c34808b000c546403d809a4e8a01cc04d207d00de0018988806b000c648402d80062e32013c00315550076001851b0a3a015c033401b8056084c1ae9099135a212c33794008027034404c4011800600f42908c128017000c01e40098bee1694405400380662d3400180350006004c609804d00fa01b40278009193e033c64e8b9118da0d1c34686250d3a00440428d19028a15c4005804a80270114009400b80d2002a009c36b000600dc01a82cd0026025408c91350036215448e4013809a000c01a806d006e033c1b58013012e04642c68309055e3e5200ac04d005a00ac00a801d0da618b43178027133e2b1c0638c91000603d464f4027803a0054016802b0d1a009c01c8119003628ba01cc36b01ee00ac02f8c20804f18bc013401d8c6e00ac01680150039009e01a836b1ad2000c41f8ac1007a017407280271cbe3fcc117885b1ed5007665980cf184200e4026801d006e326c0334039868e1a3402680f70072187c65c4015809a00b431b8069006e0dac07b80550d1a00541ae80630cb60af4067803d2742011c30f8ac280c71a3407b805f8c5e18741ae869d005618dc06780fb00e24e8421c918328460af406c878d232612140cb865d269a113c8bb820d042a1be200ac0550c6e0dac0348037005a00f461180cf169a2a1402f862d0c5e2fec58083ab0029017e5428069006e00f4023c04d0cb245dc1258069006e1b7402f887300ba011a02fc40f00d101560348037005a4d8460f80f7009a18dc65a80cf007a0b6c1a3868f19fa2ce4317865b057a475c3048ece805b2e6c52e863700562e745a68069006e03dc026802d0cb60af45b5868d173e033c30f93a0808f03947f9402d81ee18bc5b5806f15b500ae019863900222e7a013cf9720e241a43f6402380b6397a008c0230c7200a46148a8b0b4a084c2fb82f5176e474c16d80108047008c31c8ac30d3249749e182130f5a18f433980a727861eb431e821306ba0c041208029009a039c03980270246265a013c0291949008e040802306ba18e434c8637009a009c317865b057a0df43d686731586084c4af40278c6e293434682f50ba2084c2fb80270c3a18b4592894113ee07944e781191659009e02693a30cb619647cb80f119b1008e0148639168600a431c863715920134317865b057a017a008c69900c60c0a002c03306d500060198069000246440d181cb081e363c0cc80790e0500060008069008e1f5c00890951d8600cc00080691b1e1f5c0e58055000a3e9c045802b0446006401180270b660b8c98980dd0ffa141c6c790bb01b601ec016402b8ffa00040348047005601cc6c790bb0116072c7d3809d07b6022204ec05527ea17c2044c001008e4c4c36e80051b72043c0168089122100ae0008069011600146c78029008e00d483b819907ca1b743fe862d1b720f3444f802a811313fc06d4011800201a40e580551b1e00cc0458047013a00440c183d680231a040448010813b36fc9c98f488083027404f80e30082397a04fce5b01c23fda04ecfef1cb203ac7f9408981124c4a04dc04f007900ae015802c8133035c03f4097844e08a40138d748117436c398408790de01749b04083807a01740468bfc80171254005800307e21d0c26484f2800b0634002407fa77e001203dcb0f000901e693c800480eb1cd4002407383120012036c38b000901a6199800480cf42c400240618a6e001202cc6a70009015e352800480ab1a8c002404f8a720012026c6ef0009011e35d800480870bc4000403ba4fa0012009c00501aa004c27983b5000624dc0d0936d00ad00de00280030a7200d604e8000803b0014000818d0015006e019801b000a000c60985390016226c004801d0dde20d419986790cea13cc1eb83a1063e47845428c21006a03d44b540358d1a3c4c057856312aa10ca00ec0050012) (q (ReplayFast.packedGroup 5 0x327c010800b19663084019801d173a00dc0288a2e803b00a400e40199332003e0078011802224a2007c001005200cc00f803b0032003c2fb80ef16da00b42908024801f0004007803b00660b3400180190056009c01e822f007e010c325403f803200ac0e58003000e010c0c180490fea236a01ec0010076001c7d18f7f007a3b6409d8f270122072a01ec0330599009e15e8048803f000401480330d32000c01d8019003e002c0318c130976307c011c5a5004d007e109802b21320d7400d884b10a208fc31e85d7060204ec1c04019800200ec5428005801a0012007c001007600cc0158d0b20e241a41138229056e00f49b78075003202dc007862f01422c844f38a468007000401d80028023266401189688007000c006c51b00d2002c00680110a4224a40118998802300a400680330a3601a464e8ab1193e007c5c8400d802225a2001c0290002000c0308017001a002c0318c1300661a6c25d8c1f00632dac61185a7004f2d3406782db085634b2006c0010006026c0008029000601840138c9d006600040148027001a000c0308015172200bc84c8b311092328430f8a0b144a50f400940278052005c00680030976009c0198015006e00c402089df253642642c6884901a21f4403f92d3007e285a020c0290006005c006802700be00cc00a8037039612ec1a781bb01563aa42dc8e188063017c0198041069e01440dd803115b501064ef802f139500de0148033006a00dc3138acc806f00d434d868f00be2d3407d8d18806b004c847943d1091009e0008061004b00a425d8033002a2e6c017805125362ce451691fd0025005e00b8968804700a401989971296007e2fb801a803b00cc00a4017805200cc00a804f00be252c46f94350d3a01c2006c003000200265428061000b00a402f80331252002c00a8abf14ba2ac4590835d213201440498849136a16349688013148d000e001806700b201a41b5883f1cb9000e014806700b239dc001800d1cb9000e033805906d500060008033005200740018005125225ac4b680cf0012251a002c0051ad20074001824b0052007c03c940700da396402d8a871512005c7f9401f8016037c00e80030052008c4d48a8900ae4da434c802b1a89000e0148d69006620fc0a3800d11be000c02d8e69280e0134025401d80662d3401980770052002c542801d00ba01b44b5862d0072008a00eca85006601dc01480051ad2007403c94071cb23fcc02d80e512d50076542805f0052008c4b5896f121e007a000c0051ad200cc0138001003a00a4a0380250082499c3bd8489153a00d449480451cb23ce409d91091dc900d60028d690066) (ReplayFast.packedGroup 3 0x1200bc029006632cc5ce8017001e040200bc02900022b0402f8cb3006620fc0378b3b0016004c01d801d006a327a009c00100760032007c0030002476403a400980760002003c0530007002c0008021001e00740048033003e00ec0018007002e2e446509099005e187c4248b31101e282c3178613144a00e40588012802f008400b800f003a00cc00f80690a3600dc0128b9f13be187c4f44025801e01a428d835d02464264321884a8043000400b8033003e1a3401d800b18261a6c25d803080130004034851b0011007e00780170016000401480690a3600ec55f8c1f0033009464e400f800200a400780190076))) (q (ReplayFast.packedGroup 2 0x1a7460f806900463082008c0a90005001e002802900c500160018001000a104c03440058002005c009803b000e0014008800b006600ac00c85f7006e006c5c8400780020014008800b0076004c003801980520062003c007002e004c00780050022002c02f80330bee006c4ef8b83075602aa002c0010076) (q (ReplayFast.packedGroup 1 0x144b48c1f16d600240068c130272048c003841b0832003c00a8bfb25a635243ea85670c26308a003c02900160014003803316d625a40048c130976) (ReplayFast.packedGroup 0 0x1000600a4019800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36319 : (runProg 6 (evenMask 217) (s36319,get4 s36319 0) p36319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h96 h99 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,Z7809,(R u1 Z3 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1835,(R (R Z5604 u96 96) u117 117),Z1835,Z1835⟩,⟨Z2681,Z6763,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5118 u84 84) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5743 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6905,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z4660 u48 48) u112 112) u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1362 u28 28),(R (R (R Z5240 u48 48) u96 96) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2219,Z6052,Z2219,Z2219⟩,⟨Z3326,Z7342,Z3326,Z3326⟩⟩,⟨⟨(R u74 Z689 74),(R Z4857 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5456,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2384 126),Z6432,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3534,(R Z7588 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,Z5015,Z961,Z961⟩,⟨Z1873,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1873,Z1873⟩,⟨(R u62 Z2780 62),Z6795,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z296,(R (R Z4225 u48 48) u112 112),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),(R (R (R Z5798 u48 48) u112 112) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3034 57),Z6976,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z496,(R (R Z4751 u76 76) u84 84),Z496,Z496⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨Z2246,Z6200,Z2246,Z2246⟩,⟨Z3378,(R Z7413 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4890 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R (R Z5492 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2453 u127 127),Z6512,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3596,(R Z7630 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3878,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z992 u28 28),(R Z5063 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨(R u63 Z2842 63),Z6824,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4384 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1184,(R (R (R Z5173 u48 48) u84 84) u112 112),Z1184,Z1184⟩,⟨(R u57 Z2095 57),Z5874,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u122 122),Z7191,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z564,(R (R Z4780 u76 76) u117 117),Z564,Z564⟩,⟨(R Z1469 u61 61),Z5298,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2292 u76 76),Z6276,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3439,Z7483,Z3439,Z3439⟩⟩,⟨⟨(R Z780 u48 48),(R Z4924 u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1752,(R Z5530 u93 93),Z1752,Z1752⟩,⟨Z2584,(R Z6596 u116 116),Z2584,Z2584⟩,⟨Z3668,(R Z7693 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4023 u48 48) u76 76) u112 112),Z164,Z164⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5097 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1960,Z5709,Z1960,Z1960⟩,⟨(R u120 (R Z2929 u116 116) 120),Z6857,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4532,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5222 u93 93) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2161 u10 10),Z5984,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u63 Z3229 63),(R Z7248 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4827 u76 76) u96 96),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 Z1563 63),(R Z5431 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2339,(R Z6344 u116 116),Z2339,Z2339⟩,⟨Z3491,(R Z7520 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),Z4960,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1799 99),(R (R (R Z5567 u48 48) u93 93) u112 112),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2637 u35 35),Z6708,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3732,(R (R Z7757 u28 28) u116 116),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R Z7813 u116 116),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),(R Z4989 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 Z1845 99),(R Z5611 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2723,Z6779,Z2723,Z2723⟩⟩,⟨⟨Z259,(R (R Z4176 u84 84) u117 117),Z259,Z259⟩,⟨(R Z1124 u94 94),(R (R Z5122 u84 84) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5768 u48 48) u112 112),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6920,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4680 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1366 u28 28),(R Z5245 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u99 Z2224 99),Z6080,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3339,Z7364,Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4863 u76 76),Z705,Z705⟩,⟨(R u1 Z1668 1),Z5465,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2396 u112 112),Z6448,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3548,(R Z7593 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3860,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z968 u67 67) u84 84),Z5030,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1885,(R (R Z5639 u96 96) u117 117),Z1885,Z1885⟩,⟨(R u62 Z2792 62),Z6803,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4248,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5151 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,(R (R Z5818 u48 48) u112 112),Z2057,Z2057⟩,⟨(R u121 Z3058 121),(R Z6990 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z518,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z518,Z518⟩,⟨Z1391,Z5268,Z1391,Z1391⟩,⟨Z2256,Z6224,Z2256,Z2256⟩,⟨Z3385,Z7430,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4908 u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5510 u93 93) u96 96),Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z6528 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7641 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3882,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1032,(R Z5067 u84 84),Z1032,Z1032⟩,⟨Z1928,(R (R Z5680 u48 48) u112 112),Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),Z6835,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4400 u93 93),Z334,Z334⟩,⟨Z1199,(R (R Z5179 u84 84) u117 117),Z1199,Z1199⟩,⟨(R u121 Z2117 121),Z5898,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7200 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z606,(R Z4801 u76 76),Z606,Z606⟩,⟨(R u62 Z1509 62),Z5305,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2297,Z6292,Z2297,Z2297⟩,⟨Z3446,Z7490,Z3446,Z3446⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4929,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1757,(R Z5537 u93 93),Z1757,Z1757⟩,⟨(R (R Z2607 u116 116) u122 122),Z6628,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3692,(R Z7728 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4052 u84 84),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1079,(R (R Z5104 u84 84) u93 93),Z1079,Z1079⟩,⟨Z1966,(R Z5713 u117 117),Z1966,Z1966⟩,⟨(R u57 Z2940 57),(R Z6861 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4568,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5226 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2169 74),Z6000,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7263 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),Z654,Z654⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5435 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2346,Z6360,Z2346,Z2346⟩,⟨Z3503,Z7535,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z4968 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5577 u93 93) u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6720,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3750,(R (R Z7764 u28 28) u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,Z7837,(R u1 Z17 1)⟩,⟨Z922,(R (R Z4995 u48 48) u112 112),Z922,Z922⟩,⟨(R u99 Z1851 99),(R Z5617 u96 96),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2738,Z6784,Z2738,Z2738⟩⟩,⟨⟨Z270,(R Z4197 u93 93),Z270,Z270⟩,⟨Z1129,(R Z5129 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5774,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6929,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4738 u76 76) u96 96),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1373,(R (R Z5251 u48 48) u112 112),Z1373,Z1373⟩,⟨(R u99 Z2230 99),Z6100,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3353,(R Z7393 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R Z5474 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2417 63),Z6472,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3575,Z7597,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R (R Z5038 u48 48) u112 112) u117 117),Z974,Z974⟩,⟨Z1895,(R (R Z5656 u48 48) u112 112),Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R Z6808 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4319 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2069,(R Z5824 u117 117),Z2069,Z2069⟩,⟨(R Z3092 u64 64),(R Z6997 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z538,(R (R Z4771 u76 76) u96 96),Z538,Z538⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5278 u48 48) u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2267 u48 48),Z6240,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3422,(R Z7448 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R Z4912 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,(R (R (R (R Z5514 u48 48) u93 93) u96 96) u112 112),Z1738,Z1738⟩,⟨(R u121 Z2547 121),(R Z6560 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R (R Z7650 u28 28) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R (R Z5088 u84 84) u93 93),Z1046,Z1046⟩,⟨Z1934,(R (R Z5688 u48 48) u112 112),Z1934,Z1934⟩,⟨(R u120 Z2913 120),(R Z6840 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4416 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),(R Z5208 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2125 121),Z5930,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3195 126),Z7206,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z620,(R (R (R Z4813 u76 76) u93 93) u96 96),Z620,Z620⟩,⟨(R u62 Z1520 62),(R Z5421 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2306,Z6308,Z2306,Z2306⟩,⟨Z3456,Z7498,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4935,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1761,(R Z5546 u93 93),Z1761,Z1761⟩,⟨Z2613,(R Z6668 u116 116),Z2613,Z2613⟩,⟨Z3708,(R Z7736 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4116,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1088,(R (R (R (R Z5108 u48 48) u84 84) u93 93) u112 112),Z1088,Z1088⟩,⟨Z1973,(R Z5728 u117 117),Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z6875,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4628,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5230 u93 93),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u74 Z2180 74),Z6020,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3318,(R Z7285 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R Z4836 u76 76) u96 96),Z676,Z676⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5439 u96 96) u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z6392,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3515,(R Z7562 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z859,(R Z4973 u93 93),Z859,Z859⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2661 u116 116),(R Z6729 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3756,Z7772,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7848 u116 116),(R u65 Z22 65)⟩,⟨Z941,Z5006,Z941,Z941⟩,⟨Z1859,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1859,Z1859⟩,⟨(R Z2744 u61 61),(R Z6791 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z292,Z4208,Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5790,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6961 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4742 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1377,Z5256,Z1377,Z1377⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨Z3372,Z7407,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5483,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2449 u112 112),(R Z6488 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3591,Z7607,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R Z5059 u84 84) u93 93),Z982,Z982⟩,⟨Z1919,(R (R Z5665 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u63 Z2836 63),Z6815,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4340,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5166 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R (R (R Z5843 u48 48) u112 112) u117 117),Z2083,Z2083⟩,⟨Z3107,(R Z7029 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4775 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1458,(R (R Z5292 u48 48) u112 112),Z1458,Z1458⟩,⟨Z2282,(R Z6256 u28 28),Z2282,Z2282⟩,⟨Z3428,Z7453,Z3428,Z3428⟩⟩,⟨⟨Z764,(R Z4916 u84 84),Z764,Z764⟩,⟨Z1744,(R (R Z5519 u93 93) u96 96),Z1744,Z1744⟩,⟨Z2572,Z6580,Z2572,Z2572⟩,⟨Z3641,(R Z7680 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3997 u76 76) u96 96),Z159,Z159⟩,⟨(R Z1070 u93 93),(R Z5093 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1952,(R Z5694 u117 117),Z1952,Z1952⟩,⟨(R u120 (R Z2925 u116 116) 120),Z6848,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4485 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R u126 Z3202 126),(R Z7225 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z629,(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),Z629,Z629⟩,⟨(R u63 Z1557 63),(R Z5425 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2318 u61 61),Z6328,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3472,(R Z7510 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1793 99),(R (R (R Z5559 u48 48) u93 93) u112 112),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2626,Z6688,Z2626,Z2626⟩,⟨Z3715,(R Z7740 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4135 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,(R (R Z5113 u84 84) u93 93),Z1101,Z1101⟩,⟨Z1977,(R (R Z5736 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6880,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4652 u48 48) u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1355,(R Z5236 u96 96),Z1355,Z1355⟩,⟨(R Z2210 u35 35),Z6040,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z680,(R Z4851 u76 76),Z680,Z680⟩,⟨Z1620,(R (R Z5447 u48 48) u112 112),Z1620,Z1620⟩,⟨(R u62 Z2368 62),Z6408,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3522,(R Z7578 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z887,(R Z4980 u96 96),Z887,Z887⟩,⟨Z1831,(R Z5600 u96 96),Z1831,Z1831⟩,⟨Z2674,(R Z6754 u28 28),Z2674,Z2674⟩,⟨Z3776,(R Z7792 u116 116),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z7810 u116 116),(R u1 Z4 1)⟩,⟨(R u90 Z907 90),(R Z4985 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1836,(R Z5608 u96 96),Z1836,Z1836⟩,⟨Z2682,Z6771,Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R (R Z5119 u84 84) u96 96),Z1112,Z1112⟩,⟨(R u7 Z1993 7),(R (R Z5754 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6906,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4665 u48 48) u112 112),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1363 u28 28),(R Z5241 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2220 99),Z6056,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3327,(R Z7356 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u74 Z691 74),(R Z4860 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5457 u48 48) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z6436,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,(R Z7589 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5017 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1874,(R (R (R (R Z5634 u48 48) u96 96) u112 112) u117 117),Z1874,Z1874⟩,⟨(R u62 Z2781 62),(R Z6796 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z297,(R (R Z4227 u48 48) u112 112),Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5143 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5800 u48 48) u112 112),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z6978,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z503,(R (R (R Z4754 u76 76) u84 84) u93 93),Z503,Z503⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨Z2250,Z6212,Z2250,Z2250⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),(R Z4904 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,Z5494,Z1720,Z1720⟩,⟨Z2507,Z6516,Z2507,Z2507⟩,⟨Z3609,(R Z7632 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z994 u28 28),(R Z5064 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1925,(R (R Z5673 u48 48) u112 112),Z1925,Z1925⟩,⟨(R Z2848 u56 56),Z6828,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4392 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z1187,Z1187⟩,⟨Z2105,Z5878,Z2105,Z2105⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7192 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4782 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1470 u61 61),(R Z5299 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6280,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3441,(R Z7484 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z782 u48 48),Z4925,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1753,(R Z5532 u93 93),Z1753,Z1753⟩,⟨Z2585,Z6600,Z2585,Z2585⟩,⟨Z3689,(R (R Z7695 u28 28) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4024 u48 48) u76 76) u112 112),Z165,Z165⟩,⟨Z1076,(R (R Z5098 u84 84) u117 117),Z1076,Z1076⟩,⟨Z1961,(R (R Z5710 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u120 (R Z2930 u116 116) 120),Z6858,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4540 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5223 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2162 u10 10),Z5988,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3230 63),(R Z7253 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4828 u76 76) u96 96),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1564,(R Z5432 u96 96),Z1564,Z1564⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3498,Z7521,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R Z4962 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1802 99),(R (R (R (R Z5568 u48 48) u93 93) u112 112) u117 117),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2638 u35 35),(R Z6712 u116 116),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3735,(R Z7759 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3792,Z7814,(R u1 Z13 1)⟩,⟨(R Z913 u84 84),Z4991,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1846 99),(R Z5612 u96 96),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2729,Z6780,Z2729,Z2729⟩⟩,⟨⟨Z267,(R Z4184 u84 84),Z267,Z267⟩,⟨(R Z1126 u94 94),(R (R (R Z5123 u84 84) u96 96) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),(R (R Z5769 u48 48) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨Z2225,Z6084,Z2225,Z2225⟩,⟨Z3341,Z7372,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4864 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),(R (R Z5466 u48 48) u112 112),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R Z969 u67 67),(R Z5032 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1888,(R (R Z5643 u96 96) u117 117),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6804 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4313 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5152 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2059 120),(R (R (R Z5819 u48 48) u112 112) u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3059 121),(R Z6992 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R (R Z4762 u76 76) u84 84),Z519,Z519⟩,⟨Z1392,(R (R Z5270 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2257,(R Z6228 u116 116),Z2257,Z2257⟩,⟨Z3386,Z7440,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R Z4909 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R (R Z5511 u93 93) u96 96),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6532,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7643 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z5068 u84 84),Z1038,Z1038⟩,⟨Z1929,(R Z5683 u117 117),Z1929,Z1929⟩,⟨(R u120 Z2907 120),(R Z6837 u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4405 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,(R Z5181 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z5906,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),Z7201,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z609,(R (R (R Z4806 u48 48) u76 76) u112 112),Z609,Z609⟩,⟨(R u62 Z1510 62),(R (R Z5418 u93 93) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2299,Z6296,Z2299,Z2299⟩,⟨Z3447,(R Z7491 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z4930 u48 48) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1758,(R (R Z5538 u93 93) u117 117),Z1758,Z1758⟩,⟨(R (R Z2608 u116 116) u122 122),Z6656,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3696,(R Z7732 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4095 u48 48) u112 112),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1080,(R (R Z5105 u84 84) u93 93),Z1080,Z1080⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z6869,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4593 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1316 90),(R Z5227 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u74 Z2171 74),Z6008,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7267,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z656,(R (R Z4832 u76 76) u96 96),Z656,Z656⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z5436 u48 48) u96 96) u112 112),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2347,Z6368,Z2347,Z2347⟩,⟨Z3505,(R Z7537 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z4969 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5579 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2656 99),Z6723,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3752,(R Z7765 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7843,(R u1 Z18 1)⟩,⟨Z926,Z5002,Z926,Z926⟩,⟨(R u99 Z1853 99),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2740 u61 61),Z6785,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z271,(R Z4199 u93 93),Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z5775 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6931,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4739 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1374,Z5252,Z1374,Z1374⟩,⟨(R u99 Z2232 99),Z6172,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3355,Z7398,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4877 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5475,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u48 48),Z6476,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3577,Z7601,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R (R Z5040 u48 48) u112 112),Z976,Z976⟩,⟨Z1897,Z5657,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6809,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4320 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5159 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2072 120),(R (R Z5838 u48 48) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6999 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4772 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1449,Z5283,Z1449,Z1449⟩,⟨Z2270,Z6244,Z2270,Z2270⟩,⟨Z3424,(R Z7449 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z754,(R Z4913 u84 84),Z754,Z754⟩,⟨Z1739,(R (R Z5515 u93 93) u96 96),Z1739,Z1739⟩,⟨(R u121 Z2548 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7658 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3980 u76 76) u84 84),Z141,Z141⟩,⟨Z1047,(R (R Z5089 u84 84) u96 96),Z1047,Z1047⟩,⟨Z1937,(R (R (R Z5689 u48 48) u112 112) u117 117),Z1937,Z1937⟩,⟨(R u120 Z2914 120),(R Z6843 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1212 120),(R Z5209 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z5942,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z7211,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z621,(R (R Z4816 u76 76) u93 93),Z621,Z621⟩,⟨Z1553,(R Z5422 u93 93),Z1553,Z1553⟩,⟨Z2308,(R Z6312 u28 28),Z2308,Z2308⟩,⟨Z3469,(R Z7499 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z811,(R Z4952 u93 93),Z811,Z811⟩,⟨Z1762,(R (R Z5547 u93 93) u117 117),Z1762,Z1762⟩,⟨Z2617,Z6672,Z2617,Z2617⟩,⟨Z3710,(R Z7737 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4121 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1089,(R (R Z5109 u84 84) u93 93),Z1089,Z1089⟩,⟨Z1974,(R (R Z5732 u48 48) u112 112),Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6876 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,(R Z4636 u117 117),Z387,Z387⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5231 u93 93) u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),(R Z6024 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3319,(R Z7288 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z677 u10 10),(R Z4838 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5441 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2358 62),(R Z6396 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3517,(R Z7564 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z864,(R (R Z4975 u93 93) u117 117),Z864,Z864⟩,⟨Z1818,(R Z5592 u96 96),Z1818,Z1818⟩,⟨Z2668,Z6750,Z2668,Z2668⟩,⟨Z3757,(R Z7774 u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R Z7849 u116 116),(R u65 Z23 65)⟩,⟨Z942,(R Z5008 u117 117),Z942,Z942⟩,⟨Z1862,(R Z5626 u96 96),Z1862,Z1862⟩,⟨(R Z2745 u61 61),Z6792,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z293,Z4221,Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5138 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5792 u117 117),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6969 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4743 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1378,Z5258,Z1378,Z1378⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨Z3373,Z7408,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5488 u48 48) u112 112),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6492,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3593,(R Z7625 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3875,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z983,(R (R Z5060 u84 84) u96 96),Z983,Z983⟩,⟨(R Z1920 u117 117),Z5666,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2837,(R Z6816 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),(R Z4356 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,(R (R Z5168 u84 84) u117 117),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R (R Z5845 u48 48) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3116,(R Z7032 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z551,(R (R (R Z4777 u48 48) u76 76) u112 112),Z551,Z551⟩,⟨Z1459,(R (R Z5293 u48 48) u112 112),Z1459,Z1459⟩,⟨(R Z2289 u112 112),Z6260,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3430,Z7457,Z3430,Z3430⟩⟩,⟨⟨Z770,(R (R Z4917 u84 84) u117 117),Z770,Z770⟩,⟨Z1746,(R (R (R Z5525 u48 48) u93 93) u112 112),Z1746,Z1746⟩,⟨Z2576,Z6584,Z2576,Z2576⟩,⟨Z3661,Z7682,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4000 u76 76) u96 96),Z161,Z161⟩,⟨(R Z1072 u117 117),(R Z5094 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,Z5696,Z1954,Z1954⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6851,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4488 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5215 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2141,Z5972,Z2141,Z2141⟩,⟨(R u126 Z3207 126),Z7227,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R (R Z4820 u76 76) u93 93),Z632,Z632⟩,⟨Z1558,(R Z5426 u93 93),Z1558,Z1558⟩,⟨(R Z2320 u61 61),Z6332,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3475,(R Z7512 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z828 1),Z4957,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1794 99),(R Z5560 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2631,Z6692,Z2631,Z2631⟩,⟨Z3716,(R Z7743 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4136 u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,(R (R Z5115 u84 84) u96 96),Z1102,Z1102⟩,⟨(R u7 Z1981 7),Z5738,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z6881 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4655 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R Z5237 u96 96),Z1358,Z1358⟩,⟨Z2212,Z6041,Z2212,Z2212⟩,⟨Z3323,(R Z7333 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z683 74),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1627 u28 28),Z5448,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2370 u48 48),(R Z6412 u28 28),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3524,Z7579,Z3524,Z3524⟩⟩,⟨⟨(R Z888 u26 26),(R Z4981 u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1832,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1832,Z1832⟩,⟨Z2675,Z6755,Z2675,Z2675⟩,⟨Z3778,Z7803,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,Z7811,(R u1 Z5 1)⟩,⟨(R u90 Z908 90),(R Z4986 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1837,(R Z5609 u96 96),Z1837,Z1837⟩,⟨Z2686,Z6774,Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R (R Z5761 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6909,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4667 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5242 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2222,Z6060,Z2222,Z2222⟩,⟨Z3333,(R Z7358 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u74 Z696 74),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z6440,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5022 u48 48) u112 112),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1876,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1876,Z1876⟩,⟨(R u62 Z2789 62),Z6797,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z298,(R (R Z4228 u48 48) u112 112),Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5149 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5803 u117 117),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3047 121),(R Z6980 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z514,(R (R (R Z4755 u76 76) u84 84) u96 96),Z514,Z514⟩,⟨Z1389,(R Z5264 u117 117),Z1389,Z1389⟩,⟨Z2251,Z6216,Z2251,Z2251⟩,⟨Z3382,Z7419,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),(R Z4906 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z5495 u117 117),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6520,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7634,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z996 u28 28),(R Z5065 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1926,Z5674,Z1926,Z1926⟩,⟨(R u120 Z2857 120),(R Z6829 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4396 u48 48) u93 93) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R (R (R Z5176 u48 48) u84 84) u112 112),Z1193,Z1193⟩,⟨(R u121 Z2112 121),Z5886,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7193,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z599,(R (R Z4799 u76 76) u93 93),Z599,Z599⟩,⟨(R Z1471 u61 61),Z5301,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6284,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3443,Z7485,Z3443,Z3443⟩⟩,⟨⟨(R Z783 u48 48),Z4926,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1754,(R Z5534 u93 93),Z1754,Z1754⟩,⟨Z2586,Z6608,Z2586,Z2586⟩,⟨Z3690,Z7701,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z166,(R Z4028 u76 76),Z166,Z166⟩,⟨Z1077,(R (R (R Z5102 u84 84) u93 93) u96 96),Z1077,Z1077⟩,⟨Z1963,Z5711,Z1963,Z1963⟩,⟨(R u57 Z2933 57),Z6859,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4548,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5224 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2163,(R Z5992 u28 28),Z2163,Z2163⟩,⟨(R u63 Z3231 63),Z7257,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4829 u76 76) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 Z1566 63),(R Z5433 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3500,(R Z7522 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4966 u93 93) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1805 99),(R (R (R Z5570 u48 48) u93 93) u112 112),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2651 99),Z6717,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3739,(R (R Z7761 u28 28) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z7815 u116 116),(R u1 Z15 1)⟩,⟨Z917,Z4992,Z917,Z917⟩,⟨(R u99 Z1848 99),(R (R Z5613 u96 96) u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2731,Z6782,Z2731,Z2731⟩⟩,⟨⟨Z268,Z4195,Z268,Z268⟩,⟨(R Z1127 u94 94),(R Z5127 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2013 71),(R (R (R Z5770 u48 48) u112 112) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6923,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4734 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5248,Z1370,Z1370⟩,⟨(R u99 Z2226 99),Z6092,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3351,(R Z7375 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4869 u48 48) u76 76) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z5467,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2413 63),(R Z6456 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3572,(R (R Z7595 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R (R Z5036 u48 48) u112 112),Z971,Z971⟩,⟨Z1893,(R Z5645 u96 96),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6805,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4315 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2062 120),(R (R Z5821 u48 48) u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3060 121),(R Z6995 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z531,(R (R (R Z4764 u76 76) u84 84) u117 117),Z531,Z531⟩,⟨Z1393,(R Z5273 u117 117),Z1393,Z1393⟩,⟨Z2258,Z6232,Z2258,Z2258⟩,⟨Z3388,(R Z7444 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z4910 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R (R Z5512 u93 93) u96 96),Z1734,Z1734⟩,⟨(R u121 Z2541 121),(R Z6536 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z7646 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R (R Z5069 u84 84) u117 117),Z1041,Z1041⟩,⟨Z1931,Z5685,Z1931,Z1931⟩,⟨(R u120 Z2908 120),Z6838,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4407 u93 93) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),(R (R Z5183 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2121 121),Z5910,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z3193 62),Z7203,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z615,(R Z4807 u76 76),Z615,Z615⟩,⟨(R u62 Z1515 62),(R Z5419 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2302,Z6300,Z2302,Z2302⟩,⟨Z3451,Z7492,Z3451,Z3451⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z4931,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1759,(R Z5543 u93 93),Z1759,Z1759⟩,⟨(R Z2611 u122 122),Z6660,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3706,(R Z7733 u28 28),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4096 u48 48) u112 112),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1081,(R (R Z5106 u84 84) u93 93),Z1081,Z1081⟩,⟨Z1971,(R (R Z5718 u48 48) u112 112),Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z6872 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4623 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u74 Z2175 74),Z6012,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7268,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4833 u76 76) u96 96),Z667,Z667⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5437 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2348,Z6380,Z2348,Z2348⟩,⟨Z3509,(R Z7559 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z854 65),(R Z4971 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5587 u96 96),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z6725,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3753,(R (R Z7766 u28 28) u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R Z7844 u116 116),(R u65 Z20 65)⟩,⟨Z938,Z5004,Z938,Z938⟩,⟨Z1855,(R Z5619 u96 96),Z1855,Z1855⟩,⟨(R Z2741 u61 61),Z6789,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z287,(R Z4200 u93 93),Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5132 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5777,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3021 57),Z6955,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4740 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1375,Z5253,Z1375,Z1375⟩,⟨(R u99 Z2233 99),Z6176,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3357,Z7400,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4879 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5481 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2440,Z6480,Z2440,Z2440⟩,⟨Z3579,Z7602,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z5043 u117 117),Z977,Z977⟩,⟨Z1899,Z5658,Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6813,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4328,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5161 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2075 120),(R (R (R Z5839 u48 48) u112 112) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7003,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4773 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1450,(R (R Z5285 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2271,Z6248,Z2271,Z2271⟩,⟨Z3425,(R Z7450 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z758,(R (R (R Z4914 u48 48) u84 84) u112 112),Z758,Z758⟩,⟨Z1740,(R (R Z5516 u93 93) u96 96),Z1740,Z1740⟩,⟨(R Z2556 u117 117),(R Z6568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,Z7661,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,(R Z3984 u76 76),Z152,Z152⟩,⟨Z1049,(R Z5090 u84 84),Z1049,Z1049⟩,⟨Z1942,(R (R Z5691 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u120 Z2920 120),(R Z6844 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4448 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1224 120),Z5211,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),Z5956,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),(R Z7213 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z623,(R (R Z4817 u76 76) u93 93),Z623,Z623⟩,⟨Z1554,(R Z5423 u93 93),Z1554,Z1554⟩,⟨Z2310,Z6316,Z2310,Z2310⟩,⟨Z3470,Z7500,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R Z4953 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1763,Z1763⟩,⟨Z2620,Z6680,Z2620,Z2620⟩,⟨Z3712,(R Z7738 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z194,(R Z4123 u84 84),Z194,Z194⟩,⟨Z1098,(R (R Z5110 u84 84) u93 93),Z1098,Z1098⟩,⟨Z1975,(R (R Z5733 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u121 Z2954 121),Z6878,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4644,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5233 u93 93),Z1341,Z1341⟩,⟨Z2189,Z6028,Z2189,Z2189⟩,⟨Z3320,Z7289,Z3320,Z3320⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1608,Z5444,Z1608,Z1608⟩,⟨(R u62 Z2365 62),Z6400,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,(R Z7566 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z877,(R Z4977 u93 93),Z877,Z877⟩,⟨Z1829,(R (R Z5594 u96 96) u117 117),Z1829,Z1829⟩,⟨Z2669,Z6751,Z2669,Z2669⟩,⟨Z3763,Z7775,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R Z7851 u116 116),(R u65 Z28 65)⟩,⟨Z943,Z5013,Z943,Z943⟩,⟨(R Z1870 u116 116),(R (R Z5628 u96 96) u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2772,Z6793,Z2772,Z2772⟩⟩,⟨⟨Z294,Z4223,Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5140 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2031,(R (R Z5796 u48 48) u112 112),Z2031,Z2031⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6972 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R (R Z4744 u48 48) u76 76) u112 112),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨Z2244,Z6192,Z2244,Z2244⟩,⟨Z3375,(R Z7409 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5489 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6496 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3594,Z7627,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R Z5061 u84 84),Z986,Z986⟩,⟨(R Z1921 u117 117),Z5667,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 Z2839 63),Z6817,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4371 u93 93) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5170 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7188,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z553,(R Z4778 u76 76),Z553,Z553⟩,⟨Z1461,(R (R (R Z5294 u48 48) u112 112) u117 117),Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u112 112),Z6264,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3434,Z7464,Z3434,Z3434⟩⟩,⟨⟨Z772,Z4922,Z772,Z772⟩,⟨Z1749,(R Z5526 u93 93),Z1749,Z1749⟩,⟨Z2581,Z6588,Z2581,Z2581⟩,⟨Z3663,(R Z7683 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z162,(R Z4012 u76 76),Z162,Z162⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5095 u48 48) u84 84) u112 112),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨(R u120 (R Z2927 u116 116) 120),Z6852,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4524,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),Z5216,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2157,Z5976,Z2157,Z2157⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7239,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 Z1560 63),(R (R Z5427 u93 93) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2321 u61 61),Z6336,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3488,Z7513,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z830 1),Z4958,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1796 99),(R (R Z5562 u93 93) u117 117),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2634 u35 35),Z6700,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3719,(R Z7744 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4140 u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5116 u84 84) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z5739 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6883 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4657 u48 48) u112 112) u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1359,(R Z5238 u96 96),Z1359,Z1359⟩,⟨(R Z2213 u35 35),Z6044,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3324,Z7334,Z3324,Z3324⟩⟩,⟨⟨(R u74 Z685 74),(R Z4853 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5452,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),Z6416,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3528,Z7584,Z3528,Z3528⟩⟩,⟨⟨(R u90 Z895 90),(R Z4982 u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1833,(R Z5602 u96 96),Z1833,Z1833⟩,⟨Z2676,Z6759,Z2676,Z2676⟩,⟨Z3780,(R Z7806 u116 116),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,Z7812,(R u1 Z6 1)⟩,⟨Z909,(R (R Z4987 u96 96) u117 117),Z909,Z909⟩,⟨Z1838,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1838,Z1838⟩,⟨Z2722,(R Z6777 u116 116),Z2722,Z2722⟩⟩,⟨⟨Z247,(R (R (R Z4164 u48 48) u84 84) u112 112),Z247,Z247⟩,⟨(R Z1123 u94 94),(R (R Z5121 u84 84) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2007 71),Z5762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6912,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4668 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R Z5243 u96 96) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u99 Z2223 99),Z6068,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3337,(R (R Z7360 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),(R Z4862 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5459,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z6444 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,(R Z7592 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5029 u48 48) u112 112),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1879,(R Z5638 u96 96),Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z6802,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4240 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5817 u48 48) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z3048 121),Z6988,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z515,(R (R Z4756 u76 76) u84 84),Z515,Z515⟩,⟨Z1390,Z5266,Z1390,Z1390⟩,⟨Z2252,Z6220,Z2252,Z2252⟩,⟨Z3384,(R Z7421 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4907 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R Z5509 u93 93) u96 96),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6524,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7639,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3881,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1023,(R (R (R Z5066 u48 48) u84 84) u112 112),Z1023,Z1023⟩,⟨Z1927,(R Z5676 u117 117),Z1927,Z1927⟩,⟨(R u120 Z2858 120),Z6830,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4399 u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1196,(R Z5178 u84 84),Z1196,Z1196⟩,⟨(R u121 Z2115 121),Z5894,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7194,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z603,(R (R Z4800 u76 76) u96 96),Z603,Z603⟩,⟨(R u62 Z1504 62),(R Z5303 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2295,(R Z6288 u116 116),Z2295,Z2295⟩,⟨Z3445,(R Z7486 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4928,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1755,(R (R (R Z5535 u48 48) u93 93) u112 112),Z1755,Z1755⟩,⟨Z2596,Z6620,Z2596,Z2596⟩,⟨Z3691,(R Z7703 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z180,(R Z4044 u76 76),Z180,Z180⟩,⟨Z1078,(R (R Z5103 u84 84) u93 93),Z1078,Z1078⟩,⟨Z1965,Z5712,Z1965,Z1965⟩,⟨(R u57 Z2939 57),Z6860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4564 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5225 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u74 Z2166 74),Z5996,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7261,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4830 u76 76) u96 96),Z652,Z652⟩,⟨Z1574,(R Z5434 u96 96),Z1574,Z1574⟩,⟨Z2345,Z6356,Z2345,Z2345⟩,⟨Z3501,(R (R Z7529 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R Z4967 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1808 99),(R (R Z5573 u93 93) u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2652,Z6719,Z2652,Z2652⟩,⟨Z3742,(R Z7763 u28 28),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R Z7835 u116 116),(R u1 Z16 1)⟩,⟨Z919,Z4994,Z919,Z919⟩,⟨(R u99 Z1849 99),(R Z5615 u96 96),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2735,(R Z6783 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z269,Z4196,Z269,Z269⟩,⟨(R Z1128 u94 94),(R Z5128 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5772 u48 48) u112 112),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6926,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4737 u76 76) u93 93),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1372,Z5249,Z1372,Z1372⟩,⟨Z2228,(R Z6096 u116 116),Z2228,Z2228⟩,⟨Z3352,(R Z7390 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4870 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5473,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u63 Z2415 63),Z6460,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R (R Z5037 u48 48) u112 112),Z973,Z973⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6807,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4316 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5157 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2068 120),Z5823,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3071,(R Z6996 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z535,(R (R Z4770 u76 76) u93 93),Z535,Z535⟩,⟨(R u90 Z1424 90),Z5275,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2262,Z6236,Z2262,Z2262⟩,⟨Z3390,(R Z7445 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R Z4911 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R (R Z5513 u93 93) u96 96),Z1735,Z1735⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,(R Z7648 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨Z1933,(R (R Z5687 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u120 Z2912 120),(R Z6839 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4408 u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z5185 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2123 121),Z5918,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7204,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z618,(R Z4808 u76 76),Z618,Z618⟩,⟨(R u62 Z1516 62),(R Z5420 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2304,Z6304,Z2304,Z2304⟩,⟨Z3452,Z7497,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4933 u117 117),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1760,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1760,Z1760⟩,⟨(R (R Z2612 u116 116) u122 122),Z6664,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3707,(R Z7735 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4100,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1082,(R (R Z5107 u84 84) u93 93),Z1082,Z1082⟩,⟨Z1972,(R (R Z5725 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u57 Z2946 57),Z6874,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4624 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5229 u93 93),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u74 Z2177 74),Z6016,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7270 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z675 u10 10),(R (R (R Z4834 u76 76) u96 96) u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5438 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2354 62),Z6384,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3512,Z7561,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5588 u96 96),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z6726,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3754,Z7771,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7846 u116 116),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5005 u48 48) u112 112),Z940,Z940⟩,⟨Z1857,(R Z5623 u96 96),Z1857,Z1857⟩,⟨(R Z2743 u61 61),Z6790,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z289,(R Z4203 u96 96),Z289,Z289⟩,⟨(R u7 Z1137 7),(R Z5133 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5789 u48 48) u112 112),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3022 57),(R Z6957 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4741 u76 76),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1376,(R Z5254 u117 117),Z1376,Z1376⟩,⟨(R u99 Z2235 99),Z6180,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3359,(R Z7401 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5482,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6484,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3589,(R Z7603 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R Z5058 u84 84),Z980,Z980⟩,⟨Z1902,Z5661,Z1902,Z1902⟩,⟨Z2825,Z6814,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4339,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u112 112),(R (R Z5841 u48 48) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7007 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4774 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1455,(R Z5288 u117 117),Z1455,Z1455⟩,⟨Z2276,Z6252,Z2276,Z2276⟩,⟨Z3427,(R (R Z7451 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z761,(R Z4915 u84 84),Z761,Z761⟩,⟨Z1741,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1741,Z1741⟩,⟨Z2560,Z6572,Z2560,Z2560⟩,⟨Z3633,(R Z7676 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3996 u76 76) u93 93),Z158,Z158⟩,⟨Z1050,(R Z5092 u84 84),Z1050,Z1050⟩,⟨Z1951,Z5693,Z1951,Z1951⟩,⟨(R u120 Z2924 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4464 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5212,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2131,Z5964,Z2131,Z2131⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z625,(R (R Z4818 u76 76) u93 93),Z625,Z625⟩,⟨Z1555,(R (R (R Z5424 u48 48) u93 93) u112 112),Z1555,Z1555⟩,⟨Z2313,Z6320,Z2313,Z2313⟩,⟨Z3471,Z7508,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),Z4955,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5553 u93 93),Z1764,Z1764⟩,⟨Z2622,(R Z6684 u116 116),Z2622,Z2622⟩,⟨Z3713,(R (R Z7739 u28 28) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1100,Z1100⟩,⟨Z1976,(R (R (R Z5734 u48 48) u112 112) u117 117),Z1976,Z1976⟩,⟨(R u121 Z2955 121),(R Z6879 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4651 u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1352,(R Z5235 u96 96),Z1352,Z1352⟩,⟨Z2196,Z6036,Z2196,Z2196⟩,⟨Z3321,Z7301,Z3321,Z3321⟩⟩,⟨⟨(R u74 Z679 74),(R Z4850 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1614,Z5445,Z1614,Z1614⟩,⟨(R u62 Z2367 62),Z6404,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z885 u26 26),(R Z4979 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1830,(R Z5596 u96 96),Z1830,Z1830⟩,⟨Z2670,Z6753,Z2670,Z2670⟩,⟨Z3775,(R Z7789 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5014 u48 48) u112 112),Z958,Z958⟩,⟨Z1871,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1871,Z1871⟩,⟨(R u62 Z2777 62),Z6794,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z295,Z4224,Z295,Z295⟩,⟨(R u7 Z1145 7),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u48 48),(R (R Z5797 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3033 57),Z6973,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R Z4745 u76 76),Z493,Z493⟩,⟨Z1381,(R (R Z5261 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2245,(R Z6196 u28 28),Z2245,Z2245⟩,⟨Z3376,Z7412,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),(R Z4889 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5490 u48 48) u112 112) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6500,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3595,(R Z7628 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z5062 u84 84),Z989,Z989⟩,⟨(R Z1923 u117 117),(R Z5668 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2840 63),Z6818,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4380 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R (R (R Z5172 u48 48) u84 84) u112 112),Z1183,Z1183⟩,⟨(R u57 Z2093 57),Z5855,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7189,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z555,(R Z4779 u76 76),Z555,Z555⟩,⟨Z1464,(R (R Z5296 u48 48) u112 112),Z1464,Z1464⟩,⟨(R (R Z2291 u76 76) u112 112),Z6272,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3437,Z7465,Z3437,Z3437⟩⟩,⟨⟨Z779,(R Z4923 u93 93),Z779,Z779⟩,⟨Z1750,(R (R Z5528 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2582,Z6592,Z2582,Z2582⟩,⟨Z3666,(R Z7688 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z163,(R Z4013 u76 76),Z163,Z163⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5096 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1959,(R Z5703 u117 117),Z1959,Z1959⟩,⟨(R u120 Z2928 120),(R Z6854 u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4528 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R Z5218 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2159 u10 10),Z5980,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u63 Z3228 63),Z7244,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z647,(R (R Z4826 u76 76) u96 96),Z647,Z647⟩,⟨(R u63 Z1562 63),(R Z5429 u93 93),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨Z3489,Z7518,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4959 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1797 99),(R (R (R Z5566 u48 48) u93 93) u112 112),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2635,(R Z6704 u116 116),Z2635,Z2635⟩,⟨Z3722,(R (R Z7746 u28 28) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4148 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z5117 u84 84) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6903,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4659 u48 48) u112 112) u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1361,(R Z5239 u96 96),Z1361,Z1361⟩,⟨(R u99 Z2217 99),Z6048,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3325,Z7340,Z3325,Z3325⟩⟩,⟨⟨Z687,(R Z4854 u76 76),Z687,Z687⟩,⟨(R (R Z1629 u28 28) u64 64),Z5455,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z6428,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,(R Z7586 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z897,(R Z4983 u96 96),Z897,Z897⟩,⟨Z1834,(R Z5603 u96 96),Z1834,Z1834⟩,⟨Z2680,(R Z6762 u116 116),Z2680,Z2680⟩,⟨Z3782,Z7808,Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36319 ok36319)
