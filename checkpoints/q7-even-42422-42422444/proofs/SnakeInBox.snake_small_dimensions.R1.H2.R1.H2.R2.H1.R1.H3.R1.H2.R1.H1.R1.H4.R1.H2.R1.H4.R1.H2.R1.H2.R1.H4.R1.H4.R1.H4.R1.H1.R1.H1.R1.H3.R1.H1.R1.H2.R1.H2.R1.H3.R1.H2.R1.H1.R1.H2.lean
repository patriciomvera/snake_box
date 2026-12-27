import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060532296) (lf 57349) (lf 57349)) (node (lf 29140078338083) (lf 954862083894837300) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 1144037459110920278) (lf 1663051) (lf 1663051)) (node (lf 3277083) (lf 107762474844186) (lf 3277083) (lf 3277083))) (node (node (lf 106507) (lf 864791188308672536) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 100062403936310) (lf 1433647) (lf 1433647)) (node (lf 123159329751244) (lf 7674521149379438624776) (lf 123159329751244) (lf 123159329751244)) (node (lf 3162439) (lf 7305793449980110340134) (lf 3162439) (lf 3162439))) (node (node (lf 1543675923) (lf 119853479051288) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1053947873035092032) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 7453178237092054122508) (lf 1859683) (lf 1859683)) (node (lf 3441009) (lf 936857580453101638) (lf 3441009) (lf 3441009))) (node (node (lf 102815008776339) (lf 8043735273822407524396) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926222913568) (lf 119853479051336) (lf 175926222913568) (lf 175926222913568)) (node (lf 1728691) (lf 114359142055956) (lf 1728691) (lf 1728691)) (lf 954857684640038923))) (node (node (node (lf 1335431) (lf 1144030862041055243) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 9371927873127721943092) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 9371999951612480929882) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3309863) (lf 91270202834976) (lf 3309863) (lf 3309863))) (node (node (lf 774698310208405636) (lf 1008908577555300376) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 100063075156022) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685304900) (lf 7674593206973476683784) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3211601) (lf 104465416306736) (lf 3211601) (lf 3211601))) (node (node (lf 3556941843) (lf 139646433361944) (lf 3556941843) (lf 3556941843)) (node (lf 105015911276715) (lf 8634031095177303195712) (lf 105015911276715) (lf 105015911276715)) (node (lf 13208400242012121219110) (lf 96766418878476) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441021)) (node (node (lf 1302559) (lf 1008900881376870444) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 128650377510984) (lf 13624729795) (lf 13624729795)) (node (lf 1720444884563509310) (lf 7674539171474529533974) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 981883680853491723))) (node (node (node (lf 4630618117) (lf 123152148201483) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 7822257256844736544822) (lf 96768164659336) (lf 96768164659336)) (node (lf 114362968260748) (lf 139646433362020) (lf 114362968260748) (lf 114362968260748)) (node (lf 3375413) (lf 882793494203629600) (lf 3375413) (lf 3375413))) (node (node (lf 1433739) (lf 1144019866924613656) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1053944574500208698) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 7231979435594699227144) (lf 1794139) (lf 1794139)) (node (lf 3490139) (lf 114361960628286) (lf 3490139) (lf 3490139))) (node (node (lf 116560313360516) (lf 819749696892747820) (lf 116560313360516) (lf 116560313360516)) (node (lf 69823350956087) (lf 9371954901322555981888) (lf 69823350956087) (lf 69823350956087)) (node (lf 62129856929895) (lf 82473304375316) (lf 62129856929895) (lf 62129856929895)) (lf 98965375057944)) (node (node (lf 12819095703) (lf 7822257255745224917044) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 981901273039814740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 3449251) (lf 111060741341206) (lf 3449251) (lf 3449251)) (lf 954865381221548043))) (node (node (node (lf 188423) (lf 94565516541976) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 100062269603894) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 5460866824533992112136) (lf 13893198023) (lf 13893198023)) (node (lf 3522875) (lf 130852890460196) (lf 3522875) (lf 3522875))) (node (node (lf 5435957257) (lf 112157702848536) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 981886980059775034) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 5903633720499123699724) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424613) (lf 15972810846) (lf 3424613) (lf 3424613))) (node (node (lf 819742003734659206) (lf 954857684640268332) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 116554004594760) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144045712696787118) (lf 720657310548230164) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 123151744958475)) (node (node (lf 1335331) (lf 98961818452020) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 116555749556308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383)) (lf 1008911876090232843)))) (node (node (node (node (lf 548869) (lf 139647037456456) (lf 548869) (lf 548869)) (node (lf 55528357404677) (lf 981883680853770292) (lf 55528357404677) (lf 55528357404677)) (node (lf 99739700883462732043010058) (lf 139646433280086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3490077) (lf 10335535130) (lf 3490077) (lf 3490077))) (node (node (lf 1155211) (lf 981884780365135896) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 981884781036519478) (lf 7449485359) (lf 7449485359)) (node (lf 123159329734800) (lf 87970057289736) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293511) (lf 7453277332776530870314) (lf 3293511) (lf 3293511))) (node (node (lf 10134659219) (lf 123152013983768) (lf 10134659219) (lf 10134659219)) (node (lf 100617260679318) (lf 918839882871832640) (lf 100617260679318) (lf 100617260679318)) (node (lf 7181492323) (lf 7010483400919983849484) (lf 7181492323) (lf 7181492323)) (lf 3391859)) (node (node (lf 981886983952621706) (lf 954857686519414828) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953460897) (lf 1144034160575987784) (lf 12953460897) (lf 12953460897)) (node (lf 958517) (lf 7305793440084505690132) (lf 958517) (lf 958517)) (lf 981879286095626284))) (node (node (node (lf 1597579) (lf 123154631229526) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 1008905280094470196) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 123152819322976) (lf 44535388921869) (lf 44535388921869)) (node (lf 3260715) (lf 7453277327278972731424) (lf 3260715) (lf 3260715))) (node (node (lf 918828891447050372) (lf 102262098051096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 7822284280641524072506) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 7674611221371986198536) (lf 14295916741) (lf 14295916741)) (node (lf 3375445) (lf 114361021104176) (lf 3375445) (lf 3375445))) (node (node (lf 29138736029701) (lf 8043591158634331406380) (lf 29138736029701) (lf 29138736029701)) (node (lf 855786745484361882) (lf 1008911876090413120) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630363545429098570) (lf 108861046964236) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359103)) (node (node (lf 6375612447) (lf 1144008871808630828) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 954875277900152908) (lf 15235375299) (lf 15235375299)) (node (lf 17114710206) (lf 7453205264187376533526) (lf 17114710206) (lf 17114710206)) (lf 98963563118603))) (node (node (node (lf 10000343173) (lf 139647305891952) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 837769593094619190) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 10067288086) (lf 5436465227) (lf 5436465227)) (node (lf 3506485) (lf 909815091967901728) (lf 3506485) (lf 3506485))) (node (node (lf 1695879) (lf 119852807815192) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 918836585276473402) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275482) (lf 882780300064096264) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277151) (lf 111063828348996) (lf 3277151) (lf 3277151))) (node (node (lf 30238650343447) (lf 837764093523214380) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216672815) (lf 1144019866924908608) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129856897071) (lf 84672327663636) (lf 62129856897071) (lf 62129856897071)) (lf 105557411430411)) (node (node (lf 6509830169) (lf 864790089333997620) (lf 6509830169) (lf 6509830169)) (node (lf 954875284410613892) (lf 116555749441620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707)) (lf 981886979388424203))) (node (node (node (lf 1237127) (lf 98960878764056) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 7822338321638029361206) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 6272523563778688778248) (lf 62127843434569) (lf 62127843434569)) (node (lf 3309887) (lf 7453376408669798318116) (lf 3309887) (lf 3309887))) (node (node (lf 9731940489) (lf 116555078336536) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 8634085135074296856634) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451407) (lf 82472767504396) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359079) (lf 882809986878046270) (lf 3359079) (lf 3359079))) (node (node (lf 18143619751945) (lf 94564711465004) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551833759) (lf 116555078336584) (lf 140200551833759) (lf 140200551833759)) (node (lf 202317723713584) (lf 7453232284685629177876) (lf 202317723713584) (lf 202317723713584)) (lf 9060614168)) (node (node (lf 6644129827) (lf 98962892193844) (lf 6644129827) (lf 6644129827)) (node (lf 113263053914246) (lf 1144030862041202772) (lf 113263053914246) (lf 113263053914246)) (node (lf 3293455) (lf 90170288537626) (lf 3293455) (lf 3293455)) (lf 112155286896651)))) (node (node (node (node (lf 548899) (lf 116554004594699) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 1053941275965440052) (lf 11611185315) (lf 11611185315)) (node (lf 129206509478091) (lf 1008926170144309338) (lf 129206509478091) (lf 129206509478091)) (node (lf 3277089) (lf 7305793443383040573466) (lf 3277089) (lf 3277089))) (node (node (lf 1155085) (lf 1053942375476805656) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1008906378800791606) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 7674566185375712411656) (lf 6107619411) (lf 6107619411)) (node (lf 3457353) (lf 114360618450986) (lf 3457353) (lf 3457353))) (node (node (lf 10403111059) (lf 1144037459110920216) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 918839883945574464) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 90169349013516) (lf 15772442787) (lf 15772442787)) (lf 3539315)) (node (node (lf 2214813709) (lf 94564711579692) (lf 2214813709) (lf 2214813709)) (node (lf 5033730115) (lf 1144037459110920264) (lf 5033730115) (lf 5033730115)) (node (lf 7986798679) (lf 891794096388620308) (lf 7986798679) (lf 7986798679)) (lf 819754091852234763))) (node (node (node (lf 7158066364012550996100) (lf 1008926169741606923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368229) (lf 98963563511860) (lf 1368229) (lf 1368229)) (node (lf 1495239061920104460) (lf 1144037459110969440) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3457325) (lf 108862389141536) (lf 3457325) (lf 3457325))) (node (node (lf 385031) (lf 954868679756480536) (lf 385031) (lf 385031)) (node (lf 11215908654132681342992) (lf 864793389882146874) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112082825364) (lf 7674638242969750470664) (lf 117112082825364) (lf 117112082825364)) (node (lf 3490133) (lf 7453340386469849055280) (lf 3490133) (lf 3490133))) (node (node (lf 46732801122309) (lf 9371756731943835041836) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581237) (lf 1144019866924793920) (lf 1581237) (lf 1581237)) (node (lf 131407411765419) (lf 130851279847436) (lf 131407411765419) (lf 131407411765419)) (lf 3473791)) (node (node (lf 4228112407) (lf 7822239241346715402292) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 9371900864724097204300) (lf 55530505150531) (lf 55530505150531)) (node (lf 3195139) (lf 7453223278585886048278) (lf 3195139) (lf 3195139)) (lf 100064618414134))) (node (node (node (lf 11074117765) (lf 94562832187416) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8043645207327418089526) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 11141029926) (lf 5302214727) (lf 5302214727)) (node (lf 3424567) (lf 93469494558756) (lf 3424567) (lf 3424567))) (node (node (lf 7600842271574581133446) (lf 128649974579224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 8265096210403906191418) (lf 12550840499) (lf 12550840499)) (node (lf 14698561738) (lf 5534689831825006821388) (lf 14698561738) (lf 14698561738)) (node (lf 3408225) (lf 111063962566726) (lf 3408225) (lf 3408225))) (node (node (lf 84023517438318590189256710) (lf 864785691287486508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691405495) (lf 954875276826345544) (lf 106115691405495) (lf 106115691405495)) (node (lf 69826438291535) (lf 7453178241490100633620) (lf 69826438291535) (lf 69826438291535)) (lf 112159514787864)) (node (node (lf 123708011454623) (lf 8265006135112823734324) (lf 123708011454623) (lf 123708011454623)) (node (lf 47833655337027) (lf 8634058127770183745620) (lf 47833655337027) (lf 47833655337027)) (node (lf 3260681) (lf 7453376400973216923670) (lf 3260681) (lf 3260681)) (lf 1053944576715079738))) (node (node (node (lf 9739988966106397196292) (lf 981883680853491736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 8043735279319965663286) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 5903624711100845686792) (lf 62128917192781) (lf 62128917192781)) (node (lf 3473729) (lf 104464745218086) (lf 3473729) (lf 3473729))) (node (node (lf 10805715081) (lf 119852807929880) (lf 10805715081) (lf 10805715081)) (node (lf 12148056213) (lf 1144016568390041658) (lf 12148056213) (lf 12148056213)) (node (lf 1843297) (lf 7674521151578461880332) (lf 1843297) (lf 1843297)) (node (lf 3359083) (lf 891817186132803646) (lf 3359083) (lf 3359083))) (node (node (lf 1261025489527668744) (lf 7822338316140471222316) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9371810785588751483038) (lf 119852807929928) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 958515) (lf 7453250299084138692628) (lf 958515) (lf 958515)) (lf 819749699509993516)) (node (node (lf 15235063971) (lf 7822338320538517733428) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1008926169741606998) (lf 44535120453701) (lf 44535120453701)) (node (lf 3227927) (lf 7305658335394219212826) (lf 3227927) (lf 3227927)) (lf 116553870278667)))) (node (node (node (node (lf 1204357) (lf 1008922871206674443) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 981883681524891700) (lf 12148056197) (lf 12148056197)) (node (lf 129207314768067) (lf 1053962166686482522) (lf 129207314768067) (lf 129207314768067)) (node (lf 3162407) (lf 936833391197290522) (lf 3162407) (lf 3162407))) (node (node (lf 81000834017446539126980612) (lf 102259413696536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 100062404050998) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7231862342004387381256) (lf 14698569923) (lf 14698569923)) (node (lf 3244363) (lf 8781505956480817807402) (lf 3244363) (lf 3244363))) (node (node (lf 14161240211) (lf 139646433263640) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 8043735284817523802176) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13134604253569890156580) (lf 93467883945996) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3219847)) (node (node (lf 156132798840852) (lf 981879283478380588) (lf 156132798840852) (lf 156132798840852)) (node (lf 13356277955) (lf 139646433263688) (lf 13356277955) (lf 13356277955)) (node (lf 2089087) (lf 6272586621870053474326) (lf 2089087) (lf 2089087)) (lf 98965106786356))) (node (node (node (lf 2483101701) (lf 1144034161448697946) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 1053941276368257076) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 7517028452) (lf 112713566560397) (lf 112713566560397)) (node (lf 3211569) (lf 130852622024736) (lf 3211569) (lf 3211569))) (node (node (lf 1302673) (lf 105559827677208) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 981886979388538938) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 111059801817096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3490135) (lf 909823888060923952) (lf 3490135) (lf 3490135))) (node (node (lf 116558232961156) (lf 7527091331768779194412) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 981890279399964736) (lf 1564735) (lf 1564735)) (node (lf 130857655943338) (lf 7453367388276404027404) (lf 130857655943338) (lf 130857655943338)) (lf 100064618266635)) (node (node (lf 10805829783) (lf 8633895980591412068404) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1053954470105088076) (lf 55531042054213) (lf 55531042054213)) (node (lf 3318163) (lf 7453277321781414592534) (lf 3318163) (lf 3318163)) (lf 100064618741814))) (node (node (node (lf 13221798021) (lf 981879282806915096) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 864791191529979958) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 13959602256) (lf 7449862223) (lf 7449862223)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803))) (node (node (lf 3288473613) (lf 112155958018072) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1008908577555529786) (lf 12282388643) (lf 12282388643)) (node (lf 120410617757850) (lf 7305577262904345001996) (lf 120410617757850) (lf 120410617757850)) (node (lf 3514795) (lf 114362765934666) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 8265006130714777223212) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 112157031759944) (lf 140200686117047) (lf 140200686117047)) (node (lf 140203773485231) (lf 7010483405318030360596) (lf 140203773485231) (lf 140203773485231)) (lf 9328836632)) (node (node (lf 123158188531870) (lf 864790092018352180) (lf 123158188531870) (lf 123158188531870)) (node (lf 56630687899719) (lf 1008922871609426004) (lf 56630687899719) (lf 56630687899719)) (node (lf 3195149) (lf 8781559988681230073878) (lf 3195149) (lf 3195149)) (lf 954868679756480523))) (node (node (node (lf 9740205143287027277830) (lf 1053941275965161496) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 9371900852629469298742) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 5682272789415183171592) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3359043) (lf 114360350015526) (lf 3359043) (lf 3359043))) (node (node (lf 14027071633) (lf 128649974693912) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 981890277923422272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457250336) (lf 84671790792716) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3285391) (lf 891820484667686980) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 918828888829296684) (lf 6107389979) (lf 6107389979)) (node (lf 35738356162593) (lf 128649974693960) (lf 35738356162593) (lf 35738356162593)) (node (lf 679987) (lf 104463537258516) (lf 679987) (lf 679987)) (lf 94562832187399)) (node (node (lf 12013887651) (lf 954862082821095476) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142154308) (lf 1144034160575987798) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3408153) (lf 7453250302382673575962) (lf 3408153) (lf 3408153)) (lf 119856096297032))))) (node (node (node (node (node (lf 90117) (lf 9328967752) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 8634031088580233429044) (lf 55528357404707) (lf 55528357404707)) (node (lf 50033081294923) (lf 6845923414) (lf 50033081294923) (lf 50033081294923)) (node (lf 3375389) (lf 108861986488346) (lf 3375389) (lf 3375389))) (node (node (lf 221195) (lf 100060390408216) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 100063075024950) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 5903651732698609958920) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211591) (lf 7674728331454972461094) (lf 3211591) (lf 3211591))) (node (node (lf 1812111379) (lf 119853613269016) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 105560633049152) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 6125039685380314759180) (lf 6913040483) (lf 6913040483)) (node (lf 3457393) (lf 8781587036667273412678) (lf 3457393) (lf 3457393))) (node (node (lf 120409073868947) (lf 8265096202707324796972) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575601) (lf 119853613269064) (lf 12953575601) (lf 12953575601)) (node (lf 15168323762) (lf 9932881940) (lf 15168323762) (lf 15168323762)) (lf 954857688331354156))) (node (node (node (lf 1597575) (lf 119856096297046) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1008905279289163828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 1144034160576168026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3162411) (lf 7453232291282698944544) (lf 3162411) (lf 3162411))) (node (node (lf 918813498284261508) (lf 102261292744728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226791) (lf 1144014369366786102) (lf 12819226791) (lf 12819226791)) (node (lf 1531287650685304852) (lf 93467615510536) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3244369) (lf 107763951239216) (lf 3244369) (lf 3244369))) (node (node (lf 46732801122323) (lf 810742495758942252) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 954868681635692608) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400238163494748198) (lf 7453277316283856453644) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473789)) (node (node (lf 2214846491) (lf 1008900882047959084) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1144042956669141064) (lf 14161600707) (lf 14161600707)) (node (lf 2089198) (lf 6272613643467817746454) (lf 2089198) (lf 2089198)) (lf 981883684142137396))) (node (node (node (lf 2483200005) (lf 123152819290123) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 837769592020877366) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 128650377511014) (lf 112713499443340) (lf 112713499443340)) (node (lf 3391797) (lf 7453376406470775062560) (lf 3391797) (lf 3391797))) (node (node (lf 1695883) (lf 112155286896664) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 102262098165818) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 7305766411889671651336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3539291) (lf 12751454270) (lf 3539291) (lf 3539291))) (node (node (lf 1237015) (lf 819749697698054188) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 105559962189888) (lf 69823350956079) (lf 69823350956079)) (node (lf 69826572574827) (lf 7453160227091591118868) (lf 69826572574827) (lf 69826572574827)) (lf 100064886702104)) (node (node (lf 855771900802187414) (lf 8043618184630142189620) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 117111747289283) (lf 1008922871206690900) (lf 117111747289283) (lf 117111747289283)) (node (lf 3482023) (lf 114359276273686) (lf 3482023) (lf 3482023)) (lf 954865384912748602))) (node (node (node (lf 319495) (lf 1144008871808172056) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 100062403821622) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 5682227753418909384712) (lf 16040714443) (lf 16040714443)) (node (lf 3211583) (lf 7231979450987862016036) (lf 3211583) (lf 3211583))) (node (node (lf 3288604689) (lf 116554004594712) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 981886980865081402) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701855) (lf 6051207673089068548108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457381) (lf 7305793463174249873470) (lf 3457381) (lf 3457381))) (node (node (lf 18143619768341) (lf 94563771940908) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866551) (lf 981901273039798344) (lf 140200551866551) (lf 140200551866551)) (node (lf 139654017433774) (lf 90169885884436) (lf 139654017433774) (lf 139654017433774)) (lf 123154631229464)) (node (node (lf 2617548835) (lf 981883680853655604) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1144030862041186388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3211535) (lf 7231844337501482516506) (lf 3211535) (lf 3211535)) (lf 105559827677195)))) (node (node (node (node (lf 548871) (lf 112159514869836) (lf 548871) (lf 548871)) (node (lf 55528894275589) (lf 1008905279020646452) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1144042956669141078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3522845) (lf 130852219371546) (lf 3522845) (lf 3522845))) (node (node (lf 1269899) (lf 1008906378532012056) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 981884781170737206) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 7231844327605877866504) (lf 1728595) (lf 1728595)) (node (lf 3342663) (lf 107763548586026) (lf 3342663) (lf 3342663))) (node (node (lf 10403094675) (lf 123152148201496) (lf 10403094675) (lf 10403094675)) (node (lf 104465886920854) (lf 8043699256020504772672) (lf 104465886920854) (lf 104465886920854)) (node (lf 6913024067) (lf 7231844329804901122060) (lf 6913024067) (lf 6913024067)) (lf 3424627)) (node (node (lf 981886983751221386) (lf 9371900847131911159852) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115624206496) (lf 123152013983816) (lf 106115624206496) (lf 106115624206496)) (node (lf 8523800679) (lf 7674728321559367811092) (lf 8523800679) (lf 8523800679)) (lf 1008900880973791239))) (node (node (node (lf 1335443) (lf 9328967766) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 9371954894725486215220) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 1144037459110953056) (lf 42336231399437) (lf 42336231399437)) (node (lf 3309867) (lf 792721501656055840) (lf 3309867) (lf 3309867))) (node (node (lf 139275) (lf 1144016568389681176) (lf 139275) (lf 139275)) (node (lf 62126769446959) (lf 864793388808405050) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 96766150443016) (lf 14295916693) (lf 14295916693)) (node (lf 3391829) (lf 11811930160) (lf 3391829) (lf 3391829))) (node (node (lf 46732801155093) (lf 8264952087519248678956) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581243) (lf 105559827857472) (lf 1581243) (lf 1581243)) (node (lf 1630363545429098538) (lf 111060070252556) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707)) (node (node (lf 2080595991) (lf 1053936877919060012) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 954875278034370636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114710206) (lf 6272631657866327261206) (lf 17114710206) (lf 17114710206)) (lf 1144013269854748683))) (node (node (node (lf 11074084997) (lf 810742494416699416) (lf 11074084997) (lf 11074084997)) (node (lf 58827831861283) (lf 864791188845625398) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 10738376736) (lf 5436465223) (lf 5436465223)) (node (lf 3522869) (lf 936836689732173856) (lf 3522869) (lf 3522869))) (node (node (lf 1433759) (lf 123151745351704) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 918836586081779770) (lf 3557187603) (lf 3557187603)) (node (lf 1558295504352788506) (lf 7674737322161552801800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3318163) (lf 114362363281476) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 7822257251347178405932) (lf 47832447000599) (lf 47832447000599)) (node (lf 96111964126363120197550110) (lf 1053947873035337792) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69826572574767) (lf 7010456383720266088468) (lf 69826572574767) (lf 69826572574767)) (lf 9060286488)) (node (node (lf 6510092321) (lf 7822284277342989189172) (lf 6510092321) (lf 6510092321)) (node (lf 112163408068740) (lf 1144030862041071700) (lf 112163408068740) (lf 112163408068740)) (node (lf 3178761) (lf 7453340372176197894166) (lf 3178761) (lf 3178761)) (lf 981886982677020730))) (node (node (node (lf 1368199) (lf 918833285130780696) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 918834386253217846) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192783) (lf 76974940848136) (lf 62128917192783) (lf 62128917192783)) (node (lf 3350935) (lf 93469628776486) (lf 3350935) (lf 3350935))) (node (node (lf 10805715085) (lf 1053958868151468056) (lf 10805715085) (lf 10805715085)) (node (lf 12148170917) (lf 9371954898024021098554) (lf 12148170917) (lf 12148170917)) (node (lf 105784551419033653416149022) (lf 7231799293808627335180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408231) (lf 8781532989073698357310) (lf 3408231) (lf 3408231))) (node (node (lf 1261025489527685140) (lf 94564845682732) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7084410014100092207262) (lf 1053958868151468104) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1657386792661942320) (lf 93468420816916) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 7516389387)) (node (node (lf 11208532131) (lf 1053941275965325364) (lf 11208532131) (lf 11208532131)) (node (lf 13356253318) (lf 1053958868554301524) (lf 13356253318) (lf 13356253318)) (node (lf 3326223) (lf 7305649328194964455450) (lf 3326223) (lf 3326223)) (lf 112159514787912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561380948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 98963563397172) (lf 12148056227) (lf 12148056227)) (node (lf 129206375243971) (lf 1008926170815397978) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195173) (lf 7453376403172240179226) (lf 3195173) (lf 3195173))) (node (node (lf 3020038157) (lf 100063074762776) (lf 3020038157) (lf 3020038157)) (node (lf 7449468967) (lf 1008906378935009334) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 720650713478463496) (lf 14698586323) (lf 14698586323)) (node (lf 3490121) (lf 11409276970) (lf 3490121) (lf 3490121))) (node (node (lf 12013723795) (lf 6845923352) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 918839884616663104) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128658095751330) (lf 7453223273088327909388) (lf 128658095751330) (lf 128658095751330)) (lf 3252619)) (node (node (lf 1812111373) (lf 94565516886060) (lf 1812111373) (lf 1812111373)) (node (lf 5570601027) (lf 6845923400) (lf 5570601027) (lf 5570601027)) (node (lf 7986798647) (lf 8781559987581718446100) (lf 7986798647) (lf 7986798647)) (lf 837768490630152203))) (node (node (node (lf 1089541) (lf 1008926172627337306) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 1053941275965571124) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920055308) (lf 9371999954911015813216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3506477) (lf 111061412429856) (lf 3506477) (lf 3506477))) (node (node (lf 81605370723245044590002182) (lf 105558888153112) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 918836583665827898) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470487) (lf 104462731952136) (lf 52232641470487) (lf 52232641470487)) (node (lf 3539285) (lf 7305793455477668479024) (lf 3539285) (lf 3539285))) (node (node (lf 117110136283283) (lf 6863008545114027376684) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581229) (lf 8265123235300205346880) (lf 1581229) (lf 1581229)) (node (lf 129207851638955) (lf 7231979437793722482700) (lf 129207851638955) (lf 129207851638955)) (lf 3506559)) (node (node (lf 6375596055) (lf 8043600170231632674868) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 1008918473160179788) (lf 55531042021443) (lf 55531042021443)) (node (lf 3227907) (lf 91269531746326) (lf 3227907) (lf 3227907)) (lf 981884783653765174))) (node (node (node (lf 13221601413) (lf 918828887084204056) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 8265006136212335362102) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 855777395541000234) (lf 6375989323) (lf 6375989323)) (node (lf 3506487) (lf 96768029491236) (lf 3506487) (lf 3506487))) (node (node (lf 1187857) (lf 7516782616) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 954865382295502906) (lf 12148170915) (lf 12148170915)) (node (lf 14698561690) (lf 6272559594774731063308) (lf 14698561690) (lf 14698561690)) (node (lf 3440993) (lf 114362497499206) (lf 3440993) (lf 3440993))) (node (node (lf 84023517546408279848181766) (lf 7822284272944942678060) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200686117051) (lf 112155958018120) (lf 140200686117051) (lf 140200686117051)) (node (lf 69826438291503) (lf 693635712783958036) (lf 69826438291503) (lf 69826438291503)) (lf 116553869885451)) (node (node (lf 123708011454609) (lf 864790091213045812) (lf 123708011454609) (lf 123708011454609)) (node (lf 56629748359235) (lf 981901274516242516) (lf 56629748359235) (lf 56629748359235)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449)) (lf 102263910432826))) (node (node (node (lf 79791760533807327459983364) (lf 1008905279020367896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234469) (lf 954863183272247350) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192777) (lf 81372987424776) (lf 62128917192777) (lf 62128917192777)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497))) (node (node (lf 11879456905) (lf 123151745466392) (lf 11879456905) (lf 11879456905)) (node (lf 99517749035156) (lf 918839882200711232) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332689952801) (lf 6051225687487578062860) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391851) (lf 7674755366246876266558) (lf 3391851) (lf 3391851))) (node (node (lf 1269787) (lf 918828887755554860) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 123151745466440) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 974931) (lf 96766955749396) (lf 974931) (lf 974931)) (lf 837764092583575563)) (node (node (lf 11476983971) (lf 8265060178308352278580) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 119853479051350) (lf 40136939708425) (lf 40136939708425)) (node (lf 3277079) (lf 7453232287984164061210) (lf 3277079) (lf 3277079)) (lf 9060401224)))) (node (node (node (node (lf 1335429) (lf 116557561495636) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 981883681659109428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8043708269824413548682) (lf 119854284439642) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3211559) (lf 6125057710773940551712) (lf 3211559) (lf 3211559))) (node (node (lf 112709673787525) (lf 918836583665713176) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 1053942375477182518) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 91268592222216) (lf 14698569875) (lf 14698569875)) (node (lf 3391821) (lf 7674728333653995716650) (lf 3391821) (lf 3391821))) (node (node (lf 7748434236364146507923) (lf 128649974824984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325099) (lf 8265096213702441074752) (lf 12819325099) (lf 12819325099)) (node (lf 1603345245796859940) (lf 7305676342096147333132) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3375485)) (node (node (lf 156132798840844) (lf 981879283612598316) (lf 156132798840844) (lf 156132798840844)) (node (lf 13624713411) (lf 128649974825032) (lf 13624713411) (lf 13624713411)) (node (lf 69826438225983) (lf 84672461881366) (lf 69826438225983) (lf 69826438225983)) (lf 954862082686615563))) (node (node (node (lf 4630585349) (lf 123152013983751) (lf 4630585349) (lf 4630585349)) (node (lf 1450149) (lf 9371999930721760002100) (lf 1450149) (lf 1450149)) (node (lf 114912724033677) (lf 139646433280100) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244337) (lf 7453340377673756033056) (lf 3244337) (lf 3244337))) (node (node (lf 1433745) (lf 105559961894936) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 1008908577555415098) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419007622332438) (lf 114358336749576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3359067) (lf 107764890763326) (lf 3359067) (lf 3359067))) (node (node (lf 116560313360530) (lf 7822239236948668891180) (lf 116560313360530) (lf 116560313360530)) (node (lf 35738356244535) (lf 1008911876358930496) (lf 35738356244535) (lf 35738356244535)) (node (lf 129207784521898) (lf 7453376395475658784780) (lf 129207784521898) (lf 129207784521898)) (lf 119856096296967)) (node (node (lf 12819112095) (lf 819754095744565300) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 112157703045196) (lf 55531042086981) (lf 55531042086981)) (node (lf 3326211) (lf 104463671476246) (lf 3326211) (lf 3326211)) (lf 864793387331960843))) (node (node (node (lf 7231862348606289805445) (lf 1008900880973791256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913991695816810634) (lf 9371810780636921724982) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 958558) (lf 14027448523) (lf 14027448523)) (node (lf 3440955) (lf 111061680865316) (lf 3440955) (lf 3440955))) (node (node (lf 5435957261) (lf 1008918473160097816) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 102262098280506) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539297) (lf 13556760650) (lf 3539297) (lf 3539297))) (node (node (lf 86871553228934) (lf 864785693300752428) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117039) (lf 1053954470104891464) (lf 140200686117039) (lf 140200686117039)) (node (lf 139654017663182) (lf 7231844334202947633172) (lf 139654017663182) (lf 139654017663182)) (lf 119852807421963)) (node (node (lf 1008911880453079184) (lf 9371810779537410097204) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630151012419) (lf 1008922872280514644) (lf 56630151012419) (lf 56630151012419)) (node (lf 3244301) (lf 6125039693076896153626) (lf 3244301) (lf 3244301)) (lf 105558888153099))) (node (node (node (lf 9731907717) (lf 98963563118616) (lf 9731907717) (lf 9731907717)) (node (lf 11879686285) (lf 981884780365398070) (lf 11879686285) (lf 11879686285)) (node (lf 101553901350691461298454544) (lf 82472499068936) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195205) (lf 11140841510) (lf 3195205) (lf 3195205))) (node (node (lf 14027202705) (lf 7516897304) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 1008911876090298432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556703776) (lf 7010456379322219577356) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309935) (lf 936856480941473860) (lf 3309935) (lf 3309935))) (node (node (lf 50031738740763) (lf 8633995055385167888428) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 7516897352) (lf 175926223028272) (lf 175926223028272)) (node (lf 13651122103079349665842) (lf 107762072190996) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94567060275244)) (node (node (lf 15235113123) (lf 8043735278220454035508) (lf 15235113123) (lf 15235113123)) (node (lf 1477220814650114056) (lf 123152013983830) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3424537) (lf 765696605356900378) (lf 3424537) (lf 3424537)) (lf 123154362794056))))) (node (node (node (node (node (lf 155653) (lf 128652189450312) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 954862084565925940) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 7517012054) (lf 58829979623499) (lf 58829979623499)) (node (lf 3391773) (lf 111061009776666) (lf 3391773) (lf 3391773))) (node (node (lf 352267) (lf 954863182198259736) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1144014369366655030) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 84671522357256) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227975) (lf 7674737338654227218470) (lf 3227975) (lf 3227975))) (node (node (lf 5570207763) (lf 119854284357656) (lf 5570207763) (lf 5570207763)) (node (lf 104465887019174) (lf 1144019866924679232) (lf 104465887019174) (lf 104465887019174)) (node (lf 7181475939) (lf 6272613637970259607564) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 1071965570348073030) (lf 3482023) (lf 3482023))) (node (node (lf 837756402512576650) (lf 954857685714108460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575585) (lf 1053962166686400584) (lf 12953575585) (lf 12953575585)) (node (lf 958565) (lf 130851816718356) (lf 958565) (lf 958565)) (lf 94563771711499))) (node (node (node (lf 1204363) (lf 123154362794070) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1008905279423381556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 123152148234336) (lf 1679437) (lf 1679437)) (node (lf 3195179) (lf 7453250305681208459296) (lf 3195179) (lf 3195179))) (node (node (lf 7527046280383705464964) (lf 102261426962456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1144014369366868022) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 7231889363602151653384) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293521) (lf 108863462883376) (lf 3293521) (lf 3293521))) (node (node (lf 3556974613) (lf 7527082324569524437036) (lf 3556974613) (lf 3556974613)) (node (lf 105015911211163) (lf 9371900858127027437632) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925227) (lf 104463000387596) (lf 1925227) (lf 1925227)) (lf 3506557)) (node (node (lf 2214846487) (lf 9371954890327439704108) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 139646433361992) (lf 15235342531) (lf 15235342531)) (node (lf 17114710206) (lf 87970996813846) (lf 17114710206) (lf 17114710206)) (lf 1008905281906409524))) (node (node (node (lf 4630683653) (lf 1144037459110920203) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 8264979114614571089974) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362968211596) (lf 909801899371872264) (lf 114362968211596) (lf 114362968211596)) (node (lf 3424565) (lf 7674737335355692335136) (lf 3424565) (lf 3424565))) (node (node (lf 1302663) (lf 116553870278680) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 1144016568389795898) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 7674701293364533772296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211615) (lf 130854635290686) (lf 3211615) (lf 3211615))) (node (node (lf 30238247673875) (lf 9371765739143089799212) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823350956063) (lf 1053947873035321408) (lf 69823350956063) (lf 69823350956063)) (node (lf 69826572574823) (lf 6125012668180596998164) (lf 69826572574823) (lf 69826572574823)) (lf 102258473893899)) (node (node (lf 1318945) (lf 8264979113515059462196) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 116554944135252) (lf 117111747289221) (lf 117111747289221)) (node (lf 3514795) (lf 10067099670) (lf 3514795) (lf 3514795)) (lf 102260353220619))) (node (node (node (lf 581639) (lf 819754091852234776) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 100063074910262) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 5903588682303826657288) (lf 16040714439) (lf 16040714439)) (node (lf 3244351) (lf 7453340379872779288612) (lf 3244351) (lf 3244351))) (node (node (lf 5436088337) (lf 981901273039798296) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 1008908577824047162) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909938767) (lf 6272568601973985820684) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506533) (lf 7453367415764194721854) (lf 3506533) (lf 3506533))) (node (node (lf 13745439023113) (lf 981879282807144492) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866527) (lf 1008922871206674504) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129856716849) (lf 7231862348601457147924) (lf 62129856716849) (lf 62129856716849)) (lf 6711083019)) (node (node (lf 2885984291) (lf 1008905279020531764) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1053958868151615572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3244303) (lf 7305631313796454940698) (lf 3244303) (lf 3244303)) (lf 1144019866924613643)))) (node (node (node (node (lf 286739) (lf 981896878281670732) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 98962758090804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385855918090) (lf 139646433362006) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3178785) (lf 7453340374375221149722) (lf 3178785) (lf 3178785))) (node (node (lf 1400971) (lf 100062269456408) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 981884781841825846) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 7305631303900850290696) (lf 5839167571) (lf 5839167571)) (node (lf 3408201) (lf 108863060230186) (lf 3408201) (lf 3408201))) (node (node (lf 12013707411) (lf 1053965465221333016) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 8265060184905422045248) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6913024035) (lf 7305631306099873546252) (lf 6913024035) (lf 6913024035)) (lf 3473779)) (node (node (lf 8043618172539877081226) (lf 981879282807259180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 123152148201544) (lf 1597507) (lf 1597507)) (node (lf 8523800663) (lf 882786897133862932) (lf 8523800663) (lf 8523800663)) (lf 1008900880973791243))) (node (node (node (lf 1597587) (lf 9060614230) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 98962892423220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 1053965465221382240) (lf 44535388872717) (lf 44535388872717)) (node (lf 3391789) (lf 104464342564896) (lf 3391789) (lf 3391789))) (node (node (lf 253969) (lf 105557948629016) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 8043645209526441345082) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 7231916385199915925512) (lf 117112149942421) (lf 117112149942421)) (node (lf 3424597) (lf 130853695766576) (lf 3424597) (lf 3424597))) (node (node (lf 3556941829) (lf 810742497637990444) (lf 3556941829) (lf 3556941829)) (node (lf 1532085) (lf 105559962075200) (lf 1532085) (lf 1532085)) (node (lf 131407411962059) (lf 114358605185036) (lf 131407411962059) (lf 131407411962059)) (lf 3408255)) (node (node (lf 4228112411) (lf 1144008871808647212) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 8634031101774372962380) (lf 1613893) (lf 1613893)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371)) (lf 837769590141796363))) (node (node (node (lf 13221568645) (lf 819749693805658136) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 7822284278442500816950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 855771897982861344) (lf 6376005711) (lf 6376005711)) (node (lf 3359031) (lf 1071944679627145248) (lf 3359031) (lf 3359031))) (node (node (lf 1695903) (lf 6711476248) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 954865381355978810) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 891787499318853640) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3342687) (lf 13154107460) (lf 3342687) (lf 3342687))) (node (node (lf 47832447049751) (lf 837764095402262572) (lf 47832447049751) (lf 47832447049751)) (node (lf 96114251527134608856825886) (lf 105560633294912) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69826438324327) (lf 7231817312605183361044) (lf 69826438324327) (lf 69826438324327)) (lf 4832034827)) (node (node (lf 53330676293657) (lf 864790090273521716) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561454579844) (lf 981901273710936148) (lf 116561454579844) (lf 116561454579844)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529)) (lf 1008908580441292858))) (node (node (node (lf 1630343) (lf 954862082686615576) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 918834387058524214) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750395977) (lf 7453115184498247565320) (lf 53331750395977) (lf 53331750395977)) (node (lf 3408193) (lf 96768163708966) (lf 3408193) (lf 3408193))) (node (node (lf 11879456909) (lf 116555749425176) (lf 11879456909) (lf 11879456909)) (node (lf 12148170901) (lf 102262098395194) (lf 12148170901) (lf 12148170901)) (node (lf 105785658228184424664121374) (lf 7305586270103599759372) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424615) (lf 7453376422963449479230) (lf 3424615) (lf 3424615))) (node (node (lf 1261021641035644936) (lf 94565516771372) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9371810785588751548590) (lf 116555749425224) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 202317723467824) (lf 7231889370199221420052) (lf 202317723467824) (lf 202317723467824)) (lf 139646432641035)) (node (node (lf 11476967587) (lf 98963563282484) (lf 11476967587) (lf 11476967587)) (node (lf 13826056326) (lf 9371999948313946046548) (lf 13826056326) (lf 13826056326)) (node (lf 3162391) (lf 7453223280784909303834) (lf 3162391) (lf 3162391)) (lf 116553870278663)))) (node (node (node (node (lf 1106053) (lf 981901276328181844) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 1144013269855027252) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 9371954915616207143002) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227941) (lf 7674737332057157451802) (lf 3227941) (lf 3227941))) (node (node (lf 3020005381) (lf 1144014369366392856) (lf 3020005381) (lf 3020005381)) (node (lf 7449600047) (lf 8634085132875273601078) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 6272631650169745866760) (lf 14295916739) (lf 14295916739)) (node (lf 3162443) (lf 130853293113386) (lf 3162443) (lf 3162443))) (node (node (lf 14161207443) (lf 128649974808600) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 9371864829330008408128) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603345245797105732) (lf 91268860657676) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3449251)) (node (node (lf 2214764557) (lf 1144008871808516140) (lf 2214764557) (lf 2214764557)) (node (lf 5033746499) (lf 128649974808648) (lf 5033746499) (lf 5033746499)) (node (lf 7986667575) (lf 936830092662407188) (lf 7986667575) (lf 7986667575)) (lf 864790088797028363))) (node (node (node (lf 872488965) (lf 119856096477274) (lf 872488965) (lf 872488965)) (node (lf 1450151) (lf 98963563528244) (lf 1450151) (lf 1450151)) (node (lf 114912724082885) (lf 1144037459111051360) (lf 114912724082885) (lf 114912724082885)) (node (lf 3522861) (lf 114359947362336) (lf 3522861) (lf 3522861))) (node (node (lf 1187979) (lf 981890277923356696) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 954865381221662778) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 107761266884616) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359063) (lf 7674728336952530599984) (lf 3359063) (lf 3359063))) (node (node (lf 117110136283269) (lf 7084369473998944649260) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482925) (lf 981890278594658368) (lf 1482925) (lf 1482925)) (node (lf 130857656139978) (lf 7305766414088694906892) (lf 130857656139978) (lf 130857656139978)) (lf 3539327)) (node (node (lf 6375858207) (lf 8264961099116549947444) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 981896875664425036) (lf 46734412161093) (lf 46734412161093)) (node (lf 3260675) (lf 6494019608349008805910) (lf 3260675) (lf 3260675)) (lf 1008906381149601846))) (node (node (node (lf 11074183301) (lf 954857684640038936) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715875) (lf 864791190724673590) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 13154295876) (lf 6375989319) (lf 6375989319)) (node (lf 3522871) (lf 104464611000356) (lf 3522871) (lf 3522871))) (node (node (lf 1140957193) (lf 139646433034264) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 954865383100809274) (lf 12148170899) (lf 12148170899)) (node (lf 14698496154) (lf 81373255860236) (lf 14698496154) (lf 14698496154)) (node (lf 3473761) (lf 13288325190) (lf 3473761) (lf 3473761))) (node (node (lf 84023517546408279781031942) (lf 864785692227010604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 981896874993221704) (lf 106115691372719) (lf 106115691372719)) (node (lf 110621361578709332567638062) (lf 6272613642368306118676) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 116557561364504)) (node (node (lf 105563922088080) (lf 864790091347263540) (lf 105563922088080) (lf 105563922088080)) (node (lf 47834058006599) (lf 9371927890719907987540) (lf 47834058006599) (lf 47834058006599)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217)) (lf 1144016568389681163))) (node (node (node (lf 9740205138888510980100) (lf 98962757812248) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 954863183406465078) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 7453151213295266594824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3522881) (lf 108862791794726) (lf 3522881) (lf 3522881))) (node (node (lf 14026940553) (lf 6711590936) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 954868679756546112) (lf 1499191) (lf 1499191)) (node (lf 193520556818512) (lf 6125012663782550487052) (lf 193520556818512) (lf 193520556818512)) (node (lf 3441003) (lf 909831584642318398) (lf 3441003) (lf 3441003))) (node (node (lf 3959676955) (lf 8265060173910305767468) (lf 3959676955) (lf 3959676955)) (node (lf 9371806279240076607646) (lf 6711590984) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 811091) (lf 7231916391796985692180) (lf 811091) (lf 811091)) (lf 837764098019508268)) (node (node (lf 12013854883) (lf 918833286741590068) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 119853613269078) (lf 44535120453641) (lf 44535120453641)) (node (lf 3293463) (lf 93468823470106) (lf 3293463) (lf 3293463)) (lf 9328836680)))) (node (node (node (node (lf 1597573) (lf 116555078336523) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8634058110177997701172) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1144034160576069722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3227943) (lf 90170691190816) (lf 3227943) (lf 3227943))) (node (node (lf 112711552868493) (lf 954865381221548056) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 100063075139638) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 7231871349203642138632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3457357) (lf 7453376411968333201450) (lf 3457357) (lf 3457357))) (node (node (lf 1220629) (lf 7517028376) (lf 1220629) (lf 1220629)) (node (lf 12819325083) (lf 954868680830386240) (lf 12819325083) (lf 12819325083)) (node (lf 61029808136231) (lf 7453250294686092181516) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)) (node (node (lf 156132396138508) (lf 9371927868729675431980) (lf 156132396138508) (lf 156132396138508)) (node (lf 14161584323) (lf 7517028424) (lf 14161584323) (lf 14161584323)) (node (lf 1720444884563640414) (lf 7231817313704694988822) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 954862086377865268))) (node (node (node (lf 1409392645) (lf 123152013983755) (lf 1409392645) (lf 1409392645)) (node (lf 1351817) (lf 1144013269855240244) (lf 1351817) (lf 1351817)) (node (lf 114362968260804) (lf 128650377511012) (lf 114362968260804) (lf 114362968260804)) (node (lf 3260721) (lf 7305793446681575456800) (lf 3260721) (lf 3260721))) (node (node (lf 1695889) (lf 1053947873035026456) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 102261292859450) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843413) (lf 9127575560) (lf 1843413) (lf 1843413)) (node (lf 3391835) (lf 108864402407486) (lf 3391835) (lf 3391835))) (node (node (lf 954862087049461892) (lf 8043600165833586163756) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 1008911876493148224) (lf 69823350956091) (lf 69823350956091)) (node (lf 1071985919098699946) (lf 7674737324360576057356) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94560952975371)) (node (node (lf 10671579287) (lf 9371765743541136310324) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150469) (lf 1144026463994675276) (lf 55530505150469) (lf 55530505150469)) (node (lf 3350935) (lf 107762206408726) (lf 3350935) (lf 3350935)) (lf 102263641669690))) (node (node (node (lf 1105927) (lf 94564711235608) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 918834384642572342) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 936853183950094398) (lf 14027448519) (lf 14027448519)) (node (lf 3473723) (lf 114360215797796) (lf 3473723) (lf 3473723))) (node (node (lf 2214731785) (lf 112156897542168) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1144016568389910586) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 666609716973174796) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375461) (lf 13959413840) (lf 3375461) (lf 3375461))) (node (node (lf 100065692762246) (lf 9371810775139363586092) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117023) (lf 112157702848584) (lf 140200686117023) (lf 140200686117023)) (node (lf 139654017663150) (lf 7305631310497920057364) (lf 139654017663150) (lf 139654017663150)) (lf 119856096296984)) (node (node (lf 1008911880453079184) (lf 918833285130944564) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687948871) (lf 116555078467668) (lf 56630687948871) (lf 56630687948871)) (node (lf 3293453) (lf 6272613645666841002010) (lf 3293453) (lf 3293453)) (lf 981890277923356683))) (node (node (node (lf 79174032212100) (lf 1144013269854748696) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611185293) (lf 1008906378532274230) (lf 11611185293) (lf 11611185293)) (node (lf 123709085573325) (lf 7231799291609604079624) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227973) (lf 130853024677926) (lf 3227973) (lf 3227973))) (node (node (lf 7674638256168252833928) (lf 139646433148952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512780695877238806) (lf 105559827742784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101206689) (lf 7231817308207136849932) (lf 15101206689) (lf 15101206689)) (node (lf 3375473) (lf 7674755370644922777670) (lf 3375473) (lf 3375473))) (node (node (lf 50031738707987) (lf 9371864818334892130348) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028256) (lf 139646433149000) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859795) (lf 108861583835156) (lf 1859795) (lf 1859795)) (lf 94562832187403)) (node (node (lf 8338730055520019054755) (lf 8265096207105371308084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477224663142154248) (lf 123152148201558) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3490073) (lf 7453277323980437848090) (lf 3490073) (lf 3490073)) (lf 9060515912))))) (node (node (node (node (node (lf 286725) (lf 9060614216) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 9371900851529957670964) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 139646433263702) (lf 58829979639883) (lf 58829979639883)) (node (lf 3440925) (lf 114359544709146) (lf 3440925) (lf 3440925))) (node (node (lf 614411) (lf 100061329932312) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8265123229802647207990) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751184) (lf 7453178234893030866952) (lf 123159329751184) (lf 123159329751184)) (node (lf 3260743) (lf 96768432144426) (lf 3260743) (lf 3260743))) (node (node (lf 1812127763) (lf 1144034160575987736) (lf 1812127763) (lf 1812127763)) (node (lf 104465887019158) (lf 7822338327135587500096) (lf 104465887019158) (lf 104465887019158)) (node (lf 6778806339) (lf 87970325725196) (lf 6778806339) (lf 6778806339)) (node (lf 3359091) (lf 936859779476357194) (lf 3359091) (lf 3359091))) (node (node (lf 981871590588432522) (lf 954857685848326188) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 119854284357704) (lf 106115691323553) (lf 106115691323553)) (node (lf 958549) (lf 7453340371076686266388) (lf 958549) (lf 958549)) (lf 94567328825388))) (node (node (node (lf 1335435) (lf 123151745466379) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 8634085131775761973300) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 1053965465221365856) (lf 44535388921925) (lf 44535388921925)) (node (lf 3244331) (lf 96767761055776) (lf 3244331) (lf 3244331))) (node (node (lf 918828891648401546) (lf 1053944574500093976) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583343) (lf 864793387868880954) (lf 16040583343) (lf 16040583343)) (node (lf 1531287650685190164) (lf 7453250292487068925960) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3342673) (lf 111062486171696) (lf 3342673) (lf 3342673))) (node (node (lf 5704458261) (lf 7822230229749414133804) (lf 5704458261) (lf 5704458261)) (node (lf 102816351084699) (lf 981890277923536960) (lf 102816351084699) (lf 102816351084699)) (node (lf 61030076604459) (lf 107761535320076) (lf 61030076604459) (lf 61030076604459)) (lf 3539325)) (node (node (lf 4228128799) (lf 94565517000748) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8043735291414593568844) (lf 14161633475) (lf 14161633475)) (node (lf 2089150) (lf 7305631311597431685142) (lf 2089150) (lf 2089150)) (lf 98962892029963))) (node (node (node (lf 9463472261) (lf 7517011979) (lf 9463472261) (lf 9463472261)) (node (lf 32438613270563) (lf 837769592960401462) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 9933070356) (lf 1695823) (lf 1695823)) (node (lf 3473717) (lf 891800693458386976) (lf 3473717) (lf 3473717))) (node (node (lf 1433735) (lf 5771952152) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 7822338323837052616762) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 855758702299824136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244383) (lf 108864805060676) (lf 3244383) (lf 3244383))) (node (node (lf 47830433718291) (lf 7084387488397454164012) (lf 47830433718291) (lf 47830433718291)) (node (lf 69823216705591) (lf 105560633278528) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129856897103) (lf 6272586620770541846548) (lf 62129856897103) (lf 62129856897103)) (lf 102263909990424)) (node (node (lf 4362346521) (lf 8633913994989921583156) (lf 4362346521) (lf 4362346521)) (node (lf 116561924366530) (lf 116555078352980) (lf 116561924366530) (lf 116561924366530)) (node (lf 3547567) (lf 130851950936086) (lf 3547567) (lf 3547567)) (lf 102263910219834))) (node (node (node (lf 1122439) (lf 837768490630152216) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1144014369366540342) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 6051162634893771505672) (lf 1712209) (lf 1712209)) (node (lf 3277119) (lf 7453367401470543560740) (lf 3277119) (lf 3277119))) (node (node (lf 5436219409) (lf 116554944118808) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 1008908577958264890) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825364451415) (lf 6493929530858903093260) (lf 69825364451415) (lf 69825364451415)) (node (lf 3539301) (lf 7674728344649111994430) (lf 3539301) (lf 3539301))) (node (node (lf 18143619768329) (lf 1008900880974020652) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551833775) (lf 116554944118856) (lf 140200551833775) (lf 140200551833775)) (node (lf 202317723713616) (lf 91269397528596) (lf 202317723713616) (lf 202317723713616)) (lf 6845300747)) (node (node (lf 2886000675) (lf 98962757976116) (lf 2886000675) (lf 2886000675)) (node (lf 113263053914246) (lf 116555749572692) (lf 113263053914246) (lf 113263053914246)) (node (lf 3260687) (lf 7453205266386399789082) (lf 3260687) (lf 3260687)) (lf 112155286896647)))) (node (node (node (node (lf 548883) (lf 1053954472319729740) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 98962892308532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 1008926170010091610) (lf 120410416455883) (lf 120410416455883)) (node (lf 3244321) (lf 855768597904474138) (lf 3244321) (lf 3244321))) (node (node (lf 1663115) (lf 100062403674136) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 9371927874227233570870) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 7453205256490795139080) (lf 6107603027) (lf 6107603027)) (node (lf 3424585) (lf 111062083518506) (lf 3424585) (lf 3424585))) (node (node (lf 14161191059) (lf 123152819290136) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 918839883811356736) (lf 1531963) (lf 1531963)) (node (lf 15772442819) (lf 7453205258689818394636) (lf 15772442819) (lf 15772442819)) (lf 3506547)) (node (node (lf 2214813717) (lf 1008900880974135340) (lf 2214813717) (lf 2214813717)) (node (lf 4765294659) (lf 123152819290184) (lf 4765294659) (lf 4765294659)) (node (lf 8523800631) (lf 7674737328758622568468) (lf 8523800631) (lf 8523800631)) (lf 94565516541963))) (node (node (node (lf 1597603) (lf 139646433148939) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 1053941275965554740) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920104516) (lf 123152819339360) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3440941) (lf 107762877497376) (lf 3440941) (lf 3440941))) (node (node (lf 385041) (lf 918839882200645656) (lf 385041) (lf 385041)) (node (lf 62126769446929) (lf 864793389747929146) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295802005) (lf 7305703361494888349704) (lf 14295802005) (lf 14295802005)) (node (lf 3473749) (lf 7231979457584931782704) (lf 3473749) (lf 3473749))) (node (node (lf 5704687637) (lf 810742498443296812) (lf 5704687637) (lf 5704687637)) (node (lf 1532077) (lf 105560633163840) (lf 1532077) (lf 1532077)) (node (lf 131407411962027) (lf 9396011020) (lf 131407411962027) (lf 131407411962027)) (lf 3441023)) (node (node (lf 6375596059) (lf 819754093060210740) (lf 6375596059) (lf 6375596059)) (node (lf 55530236715075) (lf 954875278705459276) (lf 55530236715075) (lf 55530236715075)) (node (lf 3187075) (lf 90170020102166) (lf 3187075) (lf 3187075)) (lf 837769595577647158))) (node (node (node (lf 10000375941) (lf 864785690750451736) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 864791189785149494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 909815093511405600) (lf 7449747535) (lf 7449747535)) (node (lf 3408183) (lf 91270471270436) (lf 3408183) (lf 3408183))) (node (node (lf 1695919) (lf 6845693976) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 8043735281518988918842) (lf 12282405043) (lf 12282405043)) (node (lf 120410684874907) (lf 936823495592640520) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375457) (lf 130855037943876) (lf 3375457) (lf 3375457))) (node (node (lf 84022336846697872777953286) (lf 9371783753541599313964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251522628260181950494) (lf 1144019866924924992) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61030076833839) (lf 7305604288900155785236) (lf 61030076833839) (lf 61030076833839)) (lf 9328721944)) (node (node (lf 87046201075363972919787536) (lf 8043645206227906461748) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 116561924366468) (lf 981901273845153876) (lf 116561924366468) (lf 116561924366468)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913)) (lf 102261426962443))) (node (node (node (lf 1122313) (lf 98961818288152) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 954863182332723254) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418185) (lf 5682263782215928414216) (lf 62127843418185) (lf 62127843418185)) (node (lf 3440961) (lf 7453277330577507614758) (lf 3440961) (lf 3440961))) (node (node (lf 14026940557) (lf 1144030862041055256) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 1144016568390025274) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658228184424395685918) (lf 7453160222693544607756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457383) (lf 7674737351848366751806) (lf 3457383) (lf 3457383))) (node (node (lf 1261025489527685128) (lf 1144008871808401452) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9371810785588751548574) (lf 1144030862041055304) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 974965) (lf 7305676346494193844244) (lf 974965) (lf 974965)) (lf 810742494416699403)) (node (node (lf 12013838499) (lf 1144013269854912564) (lf 12013838499) (lf 12013838499)) (node (lf 113263053914246) (lf 1144030862041284692) (lf 113263053914246) (lf 113263053914246)) (node (lf 3211543) (lf 91269800181786) (lf 3211543) (lf 3211543)) (lf 116557292929096)))) (node (node (node (node (lf 1138821) (lf 1008922871206674439) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 8265123228703135580212) (lf 11611185285) (lf 11611185285)) (node (lf 129207314800843) (lf 119853613351002) (lf 129207314800843) (lf 129207314800843)) (node (lf 3309861) (lf 7674755346455666966554) (lf 3309861) (lf 3309861))) (node (node (lf 5167751181) (lf 864793387331960856) (lf 5167751181) (lf 5167751181)) (node (lf 11879702699) (lf 1008906379606097974) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 90169080578056) (lf 14295916691) (lf 14295916691)) (node (lf 3195211) (lf 7231979454286396899370) (lf 3195211) (lf 3195211))) (node (node (lf 12013756563) (lf 7517011992) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814563866) (lf 954868679890862144) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603345245797105700) (lf 7305658327697637818380) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3187075)) (node (node (lf 1279039888104259596) (lf 8265123224305089069100) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 97322144410151951708749891) (lf 7517012040) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 3113076) (lf 5903651740395191353366) (lf 3113076) (lf 3113076)) (lf 98960878764039))) (node (node (node (lf 1409359877) (lf 1144034160575987723) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 1144013269855158324) (lf 1368201) (lf 1368201)) (node (lf 114912724082829) (lf 128649974825060) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178801) (lf 10738188320) (lf 3178801) (lf 3178801))) (node (node (lf 1187975) (lf 1008911876090232856) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 102260353335354) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672326) (lf 108860778528776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3424599) (lf 7674737344151785357360) (lf 3424599) (lf 3424599))) (node (node (lf 98966046916740) (lf 819749695013699628) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565599989932) (lf 981890278728876096) (lf 105565599989932) (lf 105565599989932)) (node (lf 130857656139946) (lf 7453340366678639755276) (lf 130857656139946) (lf 130857656139946)) (lf 9059893259)) (node (node (lf 10805829787) (lf 819754095073476660) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 112157031956556) (lf 55530505183301) (lf 55530505183301)) (node (lf 3293443) (lf 96767089967126) (lf 3293443) (lf 3293443)) (lf 1053942377691824182))) (node (node (node (lf 13221666949) (lf 94563771711512) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 864791190858891318) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 13556949066) (lf 7449731143) (lf 7449731143)) (node (lf 3359035) (lf 107763145932836) (lf 3359035) (lf 3359035))) (node (node (lf 2214731789) (lf 954875276826345496) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 9371900854828492554298) (lf 12550856883) (lf 12550856883)) (node (lf 120410617757850) (lf 7010429357724455305228) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490145) (lf 130855172161606) (lf 3490145) (lf 3490145))) (node (node (lf 100615985488019) (lf 8043645201829859950636) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 112156897542216) (lf 106115691372703) (lf 106115691372703)) (node (lf 140203773485263) (lf 87970862596116) (lf 140203773485263) (lf 140203773485263)) (lf 9060401176)) (node (node (lf 123156108132496) (lf 8633941016587685855284) (lf 123156108132496) (lf 123156108132496)) (node (lf 56630151028807) (lf 1008922871475208276) (lf 56630151028807) (lf 56630151028807)) (node (lf 3178765) (lf 909809594409762838) (lf 3178765) (lf 3178765)) (lf 105562176553024))) (node (node (node (lf 9740205143286557491204) (lf 98962892029976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234445) (lf 954863184077553718) (lf 11611234445) (lf 11611234445)) (node (lf 101553901283135817486237712) (lf 666607517949919240) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 6845808664) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 105558888218688) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556818464) (lf 6272586616372495335436) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457387) (lf 7453376426261984362564) (lf 3457387) (lf 3457387))) (node (node (lf 3959644179) (lf 918828888695078956) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 6845808712) (lf 1581121) (lf 1581121)) (node (lf 811059) (lf 7453277320681902964756) (lf 811059) (lf 811059)) (lf 864785690750451723)) (node (node (lf 15235080355) (lf 918833287546896436) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 119854284357718) (lf 44535120437257) (lf 44535120437257)) (node (lf 3326231) (lf 7305676349792728727578) (lf 3326231) (lf 3326231)) (lf 119855827861576)))) (node (node (node (node (lf 1204359) (lf 116555749425163) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 981883682330198068) (lf 30239724199971) (lf 30239724199971)) (node (lf 8634058124478226456714) (lf 1144034160576086106) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3260711) (lf 6272640670563140157472) (lf 3260711) (lf 3260711))) (node (node (lf 112711552835717) (lf 102260353220632) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 1144014369366769718) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 3178833) (lf 7674737340853250474026) (lf 3178833) (lf 3178833))) (node (node (lf 29138736029715) (lf 139646433280024) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550758555) (lf 954868680964603968) (lf 12550758555) (lf 12550758555)) (node (lf 13208400242012121219142) (lf 7674611223571009454092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3416479)) (node (node (lf 156132798791692) (lf 1008900881242652716) (lf 156132798791692) (lf 156132798791692)) (node (lf 15235326147) (lf 139646433280072) (lf 15235326147) (lf 15235326147)) (node (lf 1720444884563640382) (lf 7305604289999667413014) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 98961818288139))) (node (node (node (lf 2483134469) (lf 123152148201479) (lf 2483134469) (lf 2483134469)) (node (lf 1450121) (lf 837769591081353270) (lf 1450121) (lf 1450121)) (node (lf 936861435992506508) (lf 1144042956669141092) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3309873) (lf 7674728328156437577760) (lf 3309873) (lf 3309873))) (node (node (lf 1302667) (lf 105560632983576) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 102261427077178) (lf 12953460881) (lf 12953460881)) (node (lf 1835220) (lf 130851011411976) (lf 1835220) (lf 1835220)) (node (lf 3440987) (lf 111063425695806) (lf 3440987) (lf 3440987))) (node (node (lf 954862087049461892) (lf 8264961094718503436332) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356211743) (lf 8634085138372831739968) (lf 35738356211743) (lf 35738356211743)) (node (lf 1957999) (lf 5682272796012252938260) (lf 1957999) (lf 1957999)) (lf 94567328481304)) (node (node (lf 12819095707) (lf 837768491569725492) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 1053954470105104460) (lf 55531042021381) (lf 55531042021381)) (node (lf 3416479) (lf 108861718052886) (lf 3416479) (lf 3416479)) (lf 102263910105146))) (node (node (node (lf 73735) (lf 94564845453336) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 954863182198407222) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 114357061795920) (lf 16040730831) (lf 16040730831)) (node (lf 3506491) (lf 11006623780) (lf 3506491) (lf 3506491))) (node (node (lf 3288473609) (lf 112157031759896) (lf 3288473609) (lf 3288473609)) (node (lf 6863008549520194945170) (lf 8265123232001670463546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332690001999) (lf 5682272791614206427148) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391845) (lf 130855843250256) (lf 3391845) (lf 3391845))) (node (node (lf 100066162565254) (lf 918828887084433452) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911309487) (lf 1144026463994478664) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407344681134) (lf 7453205263087864905748) (lf 131407344681134) (lf 131407344681134)) (lf 123154362794008)) (node (node (lf 123158188531856) (lf 954862082686779444) (lf 123158188531856) (lf 123158188531856)) (node (lf 98530627489893313900199942) (lf 1053958868151599188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3326221) (lf 87971265249306) (lf 3326221) (lf 3326221)) (lf 981890281211904064))) (node (node (node (lf 1138699) (lf 837769590141796376) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 100062269718582) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 7305586267904576503816) (lf 123709085556881) (lf 123709085556881)) (node (lf 3342661) (lf 7231979452087373643814) (lf 3342661) (lf 3342661))) (node (node (lf 1204243) (lf 1008926169741606936) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 105559961960512) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101198496) (lf 7305604284502109274124) (lf 15101198496) (lf 15101198496)) (node (lf 3408241) (lf 909835982688829510) (lf 3408241) (lf 3408241))) (node (node (lf 85232590957989897410068490) (lf 954857684774584364) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047604256) (lf 1008926169741606984) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859763) (lf 111060607123476) (lf 1859763) (lf 1859763)) (lf 94567328710700)) (node (node (lf 1351717) (lf 954862083760619572) (lf 1351717) (lf 1351717)) (node (lf 1477224663142137864) (lf 123152819290198) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3195163) (lf 104463939911706) (lf 3195163) (lf 3195163)) (lf 9328951368))))))
set_option maxRecDepth 524288 in
private def p26411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39dc7478287010a079c73785bd1f9e34046f382651d73093c31287190c723ae27e7cd2b032238ca7c4c2651a55336e0848f890322063c66d4f899a1e064c6af4eb9850e3ae22dece0503ce0214143831104a203a42de82611f113ebe0c78d7e9f13189438c8639050e38cc75cc0e306f20ac2737c0690372057a6dccfaf0c4917c675f8f891bfa39bc7448db9010606b4188810700c60a440f382f704a213a431386250e261c642f8866302aa0d3c2738eb89f1339dc7478e0503ce0214143831104a2189c389861d00c60a1c7f48f888c030ccc0ea45f5805e086a274c0830c0113962728fcf02aa13a42fa86698cd20d3a272c4e709ca3ff41a7503989fa121a81bc4fd03b13fb607c84868c0305fc1288fed0c0140d607c84848cd31b2c3345033852206b41888f89069e187438986649fd339dc17b8dc08c43004c7f48620a06304040b1814ea05f06e40684fd79fae0942816c04d1e4540ae275858d0b8d40a613480d90c6d089603182248bcf179c059502781f6117406846898d120262812c2b701a1408e1fa90218aca11da80fc6810b95407613082b0a0370a2c7c446978e321a5a20fc08f083d406607b81d69f4b02cc7d28150a02f0c0c1ba4423811e108a80ac3f708e9404e01a8098a0233f44313500f8d3e11da2f5c5eb0165403605985e10e2e172c03a500b80be059c0a84f2b89e63caa804cfd10d45401e2f080b29f1b3e341124ffd9ffa02ca384c71f0e1215ea800c05f200140167e8863aa007037403cc05f00f1400601c80709fff017c7c34f9786f20ad2006c4f308f5001602f80050d961884111800d000e3e5a002c05f0ba617d40024ffd8bce199e37c86668c1b02cc30681ce9f33004c0598f990b6118ae365862a9ff707041824ff9819e121a33ec7130cf91a2e335868a8d131a240594ff78bc602ca795c0b308f63cac2f04ff59fa2176a7f9c49109b613227f8c29906e10936042824c9fdf0cf41bd46598e3e19627f6c6f90c513fae353866b0bbd3eee04480ed04f23eea2dcc5b90d4d3fa636585b69fcf1cb435ec71f0d7917a62f480b28d571c7c3554fe5858e0b927a0c6231e820ac27f1c2c705c716241714fe18b1a13842d04fdf859a0d1c18a4fdd81d63e7a7edc45f01a13f6607485bc9f0b02e405f8f849faf02cc7cc86249fab1c5c3114fd38e2618727e8c7130b9d3f160318fc49f9f01840598fa502a9195e39586569f9b03e47e5c4fd03b93f263128faf05653f1e02481de9f8b00dc03845d98e32176278cc57b0b2e3c643834fc38e5216827e0cf130db93efe79b85169f7b03bc7ddc05101413ee6042806303ce3ecc127861b1f6f1c643124fa180c63eca344c5e10e2e175a30cc0d904d20aca2dec089008e02822dcc0b30b7a17aa2d7c6190c4216bc2dc85cb0d123e822f2c5e501653e867d080748d0b1c4c3424fb58c421b2c3444fb383ce0892002c071000a053a7d8c5d91f5f1c6431c4fad811e3eae22d80d09f533e940594fa39f4602ca7d3c7130be13e962f887130bc93e8e2f38f3d029d18fe2dc863e9f4300241f04f9f81123e122f6c7170bd93e1e03880b31f0e172a7c9cf930c313e760d5814e9f371c5c30c45ff8e3217fa340c7170d013e6638c85e28c1b3e1c30641898116062230fc10902b117ce2f986f90c3d3e5e0a780711f2b17b47c9c7170b953e2e0468f8a9f2316e431045c98a0a14a42e486f09f1f1cb4379c71f0de53e3631080b30b7217a27c5c29f04b50636045818c9f13079c111418d8222063231bc2b1016618dc7c3c7170bc13e1602780a08e0702e405d83748cab15a42e1c5c30e05171e394859e86df022c0c6436d86de032c1b641f78b8e19520fac1f503ee160a7c1cf7d09e93e060e484f69eff05e40cc46438e3e190a7bbc587091a128a38ec59709f23ddc38e47298e5217262e4871b8e36165a7bec5bf0da13dee2c48f6e8b8b1b5c2e2867306f93de62c785a08d5b07341be464d8e5619322e0c6ad0b821c8639085969eef1c7c3684f7589221322322c64506fa17043374f738e521cac3204f7185ca3cd62cb8f350c893dbe0e58f6d86fa3dae33685bf8b7e1c742cb4f038a8a0f647814f6982960bea385c70b0af53d9e3038f658e2a1ab235dc6bb0e56180a2fec5c50bf93d8e39586ba9ec3170432882fa9ebf15ec35f87150e153d7625b8f5b8d521ad639586b49eb33d4c2c14f578c0e3d5638a86449ea700ac01685129ea316540a584b89e9f0a7c12b4f4d853a09627a5c415087912262ce85670e521cac37e4481890202f42444f498b1e0d0417c4f478b0e12342504f45803200b41e4427383da09cc12b42ef85de043409b4f43821204da7a0c7170c6d3cfe05e80cd03ad0f9e03683e69e7b1be42f94f3b818603240184f398b0a146c79bc5970dc23cd638a872083e307bc0f8858288c301b423083e69e67043c24e4f31889211e20efc0f100fb019c03e41d983be02e40ec4f2f8196076a796c4750d023cae38b869e9e530a6c2b14f21811e0e6c7904f2788ba3c96036839907d13c8e03380f500f93c8621a845b08353c7e22e83e69e3b165c1bd871d0e3e19b278dc5970d763c66395871a9e2f07cc12b46df8e3e1b7a78ac40509953c4e39587289e2304640c34f0f892a125c0184f0d855a15b2785c1f3053a08b2263c4db0922131a784c3d907f1) (q (ReplayFast.packedGroup 6 0x172c2e885d30d2a0c3c308863f06ee0ad2712c30f0b95388e01783ca9c1b068c07181e700c60a0c042824f0dee38343138fb71fa23fdc03c844707ae0fb477e4e0d850602141278e0d0c4e3edc7e88ff708d201e262bc695201d313e15385628d9700ac10d45558d9615521c9c39306d5311629d85110435010e73b81e7010a02cc19c8c4501be010c6278043188a39dc62b80f901be079c1418ed91a56099401a824f1c1a189c3158fd10bba01d423786f89be701c401a8d2a861f079c7cd8fd50446094417a830f06d5315e6228043016606ec73b81d501be079c0428df282bb07040af40439c66311406f8e7703ce021405981bb01d6010c7ee826103aa0ddc0ae404381be0ce46bf810318ae010c647cc8f1cb5357e0f8821a9a273f4403a4c459cee02cc7118c4501b234aa636c68b07c131160f380850672344c6368c451abd344e19c823d1a25388e7198e2319710e4e15385a28087079c0318283010a098c6b480430dee093c31386151fa616cc107820d0446142c162859306fa19b436f870907261452711c0eb1c2f011c03e4d0f871e0f82627cc4f1a1e357e1328d5e9be70ddc7c4815c9a27079c6f980851ad205741328d129c1b0a0c7e4824e9bfb1a7c23a4df99e6e14626f9c37d18ae3daa235c6b90e0d0ad60e7846b056937b67e880789bcf3f440384d9381de10ec0524d77895e0e641e64d7183ca00e4127901100e135a6042826303ca05726afcf6d02b9354633a837c9a470e7c1ce85829a0309840504cdb835e1a5231cc0711f2a18e2647c051207d321e0dd81d498eb1b5c27a472b8212056a393c0ef01411c7e1288fb70cc502ce73b80b305ea1c7c7588dfd1d121c96146831103ce09443138fd304451c7e38f8e8e8e473ed41f0471f9cee0a1405982f503ce18ec30d8fb704a23afc1888e0489cb06d4272415d850605722fac01d0be91c6604090288d130204344471780c63e3238ac0e7204516be03285ae8e27018c819471181c24052006c44d00191c2e0d290308e0b01b481346fb834a402a37cc08120251bde1458fb880eb017c03a407180be01c203bc05f00ed01ce02f80728a33161428c422380c6088a04cc0810131093e042824e82ff020c0bf43e180ca0f82205c08708150f7e03283de87cb01941f243e380ca0f8a0aac06102a90546030815082a701840a9414f80c2053a204c08708111036043840c85cf162417342e58b120b92174c58905d1129e2c384a6894b161c25244a38b0e128a128c08504a112862c384a08a37161428d45158b0a145228bc5850a2d1bb638a870a8dc31c5437646b78e2a1ada347c7150d1d194638a86508bf71c542fd46d98e2a1b8234dc71f0d3518b638f862c8c0b1c7c30245b38e2616ca30ac7130c291a5638b90068b5b1c5c2d646778e2e1a5233ac6770ce9198633b86608c9719dc32546358cee18d2305c6770c151b5e36c86d68d831b6436046b98db21ae2358c6d90d611a4e36c86928c131b6430446f18e0a1bda377c7050ddd1a76382869c8d231c1434846e38e0a1b8a2ddc72b0b750e5e39583968dd31cac37846cd8e561ba2335c66b0d991a9e33586a68cff19ac33f46cb8d961bea30bc6cb0c2d1b2637c86c88c231be430845b18e3216c233dc7190cf5184e38c86128b2f1c9c2cb470f8e4a165a386c7230b2d15ee388857a8e0f1c3c2bd46798e1a15ea2ddc7070af50e5e33c8396802716ec00945b78b6e004a2dac5b5002516ce2d980128b6316c400945ad8b5a004a1a5c311035a0a341a5463b80c6406a31cc10700c23e72318c5891fc918960468f4c8c4702347a742ef80aa0bba139c08d04e5187e0368f1e8837023c20d40a9811202a2052c08901491076047841c8843023c210422d80d608b212fc08d04bd095e046825684b3023412c425b811a096a30ec08d1e2d0976046825c82c301a40b040a38112028a050c0890141029e04480a682b701a40ad446181163c420c3c08b030d061604581848317022c0c543eb80da0faa1f6c06d07d90e861d084608be301340ef45e380d63c2a2e7c2a71fb502ce2f880b31cde38ec706818f0a8e361a0aecf41049d02ce2f880b302ba37f46918ffd2076173a0aec2871cde05746f98d011bf2379c040826503ce3ae20aec06919b605722f0c1b902b301a430f40b38be202cc6fe81590b9f38a40c785471aed056603481b902b2006482240b38be202cc6fc8e6f1c4a063c2a38d708b7b143c018454782120fa6034815c869b1c1431840b38b7a17c482080691ad20d346438de70166411c6a840b386f2069c06f81e700c60214143808902d23f142e585cf0e2e1c4c2f086230c1e18ec059824f039e3e5c130826308d637b47de8e16869b01a41f4904706990fa6143808503ce0c4412886250e32178c31387130c3a173c2d981ad00c6040c0c78c8f01be00dc0598fb3002601d4223838d07a60fa4721434d850e02140f3831104a2189438c86630c72178c31387130c3a06b4031806918ea357c06f837901663ecc7cb834d088e151c2cc8d930ac602ec065901d02b135a60348df31c46063c6b4904782120572822c0eb2087022430080a0a08339bc2f8415f80d2057a81fc0eb207b022413e80a0a03b00641888085050e022412886250e32028431c901c8b7b16f4753503b80d206e40ac4ffd8212064c6bb45bd8be2) (ReplayFast.packedGroup 6 0x3e5e0308fa49b730164018424d85060ac46dc824c9f270a0c0f28263049d3e360de811102c1054e0d28fa902a53d3e0df8325053e0daa7a0c3250c453c7e7aa866e9d3309242a18e989e233c4c2ce48418a06145a40ec5210f9f1b3436e47678dae1cca0a0c10b030904ee0a08019027515c62b886090102020c0cd819d0f9e21040e487668f9f12f440e81270ecd1e9e30286d08ae31c3c32f8083010a15c42c483190f4e0cb43e74f078c16067277fc5c109491bd628a86d90de93bf62e084a6879f0b9c2bb8518878f0f1c00e83ce8adb1c342e1856c9def0b1477ac64b05c53bce2bb85149ddb1aac36f85150aea1282266c4e709993afe24984b09d1f0cf418b4e69858a0d0417d4e67859e0bca732c65b1eaa18c272dcf650cb5392620a84d09c771aac2708e258da213d2706cf650945381614f83709be7073427d4dd989261342136c2ad04d9375e097819c9bab0eb421e4dd18646372e08b81849b83195c3014db18c16165a6c3c5890e360b1c32b83189ae30b1c18c4d3b8b0a1c6a69cc1ed04b133be2c2870c991f020c04081cb03351c96231855e8e3f123c2654705811203ac06846798dde19e2341c053014518ee20f842307361112314c5d90d050f861f0901f00e9189e01d83f307c2407c03945f3808e028a2f0c01f030d13a60de811103090d2e08b82d1030905d60858119836e0612083c0db008210b404c4043830a062408c84d0800b3a3c0028043020e034c7a780dd01c203547198ed902ea02ac69541759a7606e41c48fca820f38140ba8f4f000a17cc0838d0109d109460e0815a820f010c0028e771e9e05d475f81070be617840e1810904a23c7c1a542518516079c71d831104a2189c7e98f408bc31cac2f0434b8516079c18882510c52199c0e3834a8bc33bdc0f380630c76178438f81671bae116422a8dd91ba20a6c3828089032233ba38fc3110516079c03180851b52323c72445bd8a2216f2083c1070e3e0704274471f8be61cac274ce3302ce3702083c5f30516018c0428ef7020e04242748ef31dea11342f48f911e8113a678f872489cb139422684551df91396783844b1dfd041e2f981c30e563bdc14581e700c6021431d83110bc234e4083816705ee13a42728e488c7738ec0b38dca8be735fc0b48e3282eb381402180f71e9e39dc0028d710be6321c02180051cee3d3c6b885f302ea361c0d081b91d7e0a2c0f38063010a0c447f48edb0e3e37022f9c28b03ce0e1c2f941758086001473b8f4f1ae203dc0ba80f71b6207540d081b91d7e0a2c0f380630622178412886271fa618ec69c4db18516079c2f9c5f31d7d35c669d81b91ae11c7e083871e9b0f03dc7e54d3b9a7637026b8c38901ee075269dc1651afd34e66ea844d1bad18ee17b863a9a6f0a641604c8f820e0bdc38fc4e509d117ce188871f1c190e961d283a30b051786042828d06223f5a002ce8f000a3812223c4fd090101de17b81010c7617cc0a74005800a3d3c06a8d2b00ee00147a780dd008638cc055c27b1fb901de0028f4f008601dc06e8e3301c23b640dd838701a63f2a03bc0051e9e038405580af1cee3b646bf8103006e3afc0f38063062209443138fd11fa616cc03b8fa1071a0f4c30f8ed082eb06ec1c381d4800b0014747407983c640047c98222800b39dc0218f4f000a381403c81751f9d0c3e226869482eb01e414c828b070e06ec18785cb1be501e603c828b02ea172c0f38fd5049e09847198faf07df03b47cf43db80d207040684175a00208ec72d407985320a2c1c381bb1c4a400464740059c0a3d3c73b8043000a03b407b807907de34da03ccef70516079c188807904a100167a78e770516079c0218005035a0f6c69b803502e90f6e0d68ef70516079c6b88fdd1b0e00dc0bac0710b963f540ba8250800b010c73b8f4f000a0a2c0f383db00f209441888d37006a01c42e58f9b0c760bd40c98d870bc20fbe0c88e3a80f30a2c04280630c4e3edc7e88fd31fee01c403c8fa1088e00ec01a83d71a723c9469d43db808639dc7a780051b620a2c6b883db1c76063c7cf8d8687b701a414581e7010a018c7ee8d87020600dc03885cb1f361a542d68fa1088e0e341ed83ef1dd936c614581e7010a018c18882510c4e3edc7dd8fd11fa63fdc800807100f23e84223803b07ae399c7928e68800b0a2c0f380051b960c4412886271fa240040388db1006a3992002c28b1e22001417b8ebe9ccb3eec6774d7184c209e46b88e649e9f3d3c0214f898aae168a7a7c23f19713d3613d80a09e8318ec78fc2f507d10ae615c8fd89e2f01a48174f11835a06ac6e54f0b809201f277bc1ad034638ea75cc0cb03a93ac606a803500e13a9e14785e49c1b0ddc1a582f50bc23fa26bbc38f07bd010e0218ea68b9f070403485ce856b056c01683e68087010c74740b39a460f32021ce050166064402140b39c0a34ac0218e7701663a2465c82b502d2059c6bf8dc11a03070439546f7809e40f215acfaf009e068c07186f7017602e40778ed9056a01c403c803b07ea3b246bb8ed0856b038c042828500c60ad237bcfaf009e068c37b8d011c193a260748e169c870b1c18945b582a23cf42da4e2988ba120a37bcd0101c603bc0f380630506021412786f70c4e3edc7e88ff700e201e4223803b07ae121421d83ed1ded174e32b871a856b))) (q (q (ReplayFast.packedGroup 6 0x1b40338023002a209465b83cd20ad20960338023002a0fd41f888249b43415c65b46458c8a18c21f0c0c5029202dc0ee8f831c6d001e008800707c105260a4882d207d36262818514905b1da43a54825879a32d23dcc3f507ee36223dac06900ce41320a4c06900d6052418583391bea368481f87b50fe61e6440485890b1a3f0a3dad03d00ce0fd465e4149a07e12fc0a487b507ea0fdc03680691b7e3b1c0b284af1af91ed63d887f302961fec06280b700d2075c0e48da482931ed43d881490fe51ed681f87b508e620b40a487b88f6b1ed4412814980d2019c0a58c7a828b05240a28f98a0af0fd41fb8ec6a0ab0fd476a47698ebe11cc3b44627871e189a049c0931081401680282b2a0a719ec1e050518b1612262a28488a09b41248268c7300d2019c827c16318f54136034904900ce3222825c01f002a04e2824d04902ce05a46a050499aae05946d2504782ca370a822c1671c6d410606280b703ad40fe6d38edca07b01b476a50178b4231d663a8732a0270dec803c6750e693e0e3fd874b039a1f5a77acf550da53bce6a286309d2301b403480671b7e32dc0b38e309beb01ac03482cf061136a627a86b50d9d369e0648da3816e121a6d0c06b00d20d641854d9d82563dda38bc2850e2d16be2d782249b3315f42c081fc9a8706f40ad4d3f85260892689c4751a261a8a68ccf3b07cd341623283e699f70a8c80b4cf18736106a675c28901b21792670c061036617a20d8c3a90b0505560d8815499a3074c23f84fe98f3118c29683a9083918ee31d8440988b05cc18a48299052049409788e6905321d409389fe9047132435dc6bb03351e2604b8788879f0ee41e784a50aea15e428c902305c90f3e35786b30dc6192c1e748158aee0b9a409c3b9101f141428a480d86b2169a405c3b70a291f4e0dd8f9a8f8f105422144338e1a1a7421947c39eaa1b6477982e48deb141437a85288f5f150428485288f13067c7b384a48f0f0d041be477580a602a23b8cecf197e0fcc76b475d8b1234123a8cc9b1ce60fcc73a473f9cd639dc2938e7c812b1b6438040939dea1b9a002c00501261dd43e987cd018602d43df848708e602240468d2d1d2209941338ea904763972049c7af200e023c012801701161f1c25e87c302721d1c24681270296376c69f8d43098613543e54005a00e1dc404980050f0e023c0128017011612f409c87830e7e1234093814b1bb634fc6a184c309aa1e22002cc45200e1d7426081790116022467c8097004a005c04684bd0272404c27e8e09000a0254407880b0ea209240a58d98812b023c0448440800b02d400b807d011e00a4046808b0a4a337c00283cd10161d440a580948ebb12f466f90070112009400b81391eb6208c40a880d0eba025c093814b19a11fd60938f768ec70ce42d247598b0e0b341a38fe88e7709a468c44df8da231642df409389be024c39d87550eb11cee049873a8eb3022c7c188228e77022401480170f0e204c3fa8cdf1016025c1da83c91a4d137e047808b09aa024c26f8823188a023c045808d000a130c05f80b5011620a467d875889bf208c3c3808d011609240bc8df4848f11bc2b342458a06161478c40958112022c04a880d0fd6130c63c8da107ee367204ac09519e2109c6754095885210ac6e74093818602fc7ad8771200e02d4014808b07ce075c81e87630296366c0d7808f011201fc046817902ee1e2439d883309be07246d18ce11b52369c1228247012602541ca8f988ec71d7426d8762a07b022c704903d02f21d7281ec14b1b893e0e0bc8e089bd311cc7b04c458182009c11647b788e23e0a3d9cf7d09ed17062e08f768ee31ecc0bc87b70ee11ece047808b09aa1eca3dbc08f0112005c046808b1bea33e412482670f6e37a41988c44a0773c4c2cf4cdf811e0224014801719bd40ce1a38e98a0630eec28a502f8e0e128635884a0a053355c6a4819119a933ee0eb81c91bbd337e1e6844299a7334c67d831119bd409e28b90238dc6191a783c2c5024a0b926aac2c505c933ce1038cf29a8f3c1c2cb4cdf8112022c66f8cfa9a0b3cd47f14cd3811a351c669819103263552669cd4701120234669818f1a0933d624784a28eab023c0458cf48e83408c3a0812f0ea9408e09381250f3940762ca8f689eb7023c04584d49bb716540a5812709723d6c2514d9785ca351632586b299eb124c26b4cdf99ea0bdc69f8d97032a337a67ac0890116376c6a2819519e93d8638685c30acd3776378865c8cab19543864d598e1a1b8c28a4d47811202340458cf71bba06546a3456b8e1a170c2b54d098a0a145a67dc0890116335e67d8cd71ab2064c6844de19ec21cba67dccfb1bc1406e24790159e361322809c0890116377c67c81951a9140462438440a01f0b1c7b8500b86763db2803c025017e0582706ce0d0e41352e2e084a099f7352c0ca8cfa99af063c0c88cd69ffb16242df4fe984921c6c32b83129fcf07e40fd85829fcb131c26d8fd78d7a1b4427b4fd5810e114c34a40a581da09c40524fd3837e0c940c24fcf8b16167a7e5c0f71f9306ec0684fc59b020fdc6bd4fbd88ca0fb27ddc1ed04ad3ee67188ea51d7a06ec14c838706d53ed6025807c9f67141428c4faf80b202ca7d4c2ad1e393e967f384c89f43130c2044f9d80aa04f27cdc08d053e03421b7c11706dd) (ReplayFast.packedGroup 6 0x3a7e2c5904a99d702046754715889e1c5274dc03f2081391e14c8fca9bb712346ed44cd89221332006c0e5001931962248c648f6b03b43da4e158372056a67dc1c119f5350e0888d429c270d047bc46f981aa1be2139c29f04e5187614e861c99533a7c74d83f319513846028821a9be3107c20e84931bd70e6c25840078a3a001a6f3c083010a35c26d1c0bb017a0964017841c9b3f081c1374d5385ae0c1269fc3590b4934d607580a09a2f16041844cff81de029a2d7c463054214c42af4007800e16ba676c91711c20eec4764cd9992a2e7c2a08ba2992b15142a18b9a9923279c645c12f16cd320e0f18291044517ce07485f298f70124084813898cf124c2694c658722109c204462583e618922aec50f082614d20f5c1eb0459156e2ad80cf0ab90be62a2859f0e5e194437082f90aee148240ec5031082151440e47b584e21d7e02980a08eaf013403e4739803a0f9a39bc2c51e311c2e28e8d3e8df70fc466746178c36088a2f5c46709fd13be7be84fa84e70c6c13940c9834a038c7cb4077893a160a02ec32f0141008e1c084fb0dae19ca010c023023a01743da806700ee01a40108c7b07ea40fc823402180ba008c08e87b5018a02dc0ea837700ce01740118165023a1ed481f8cbb004201dc225806b193632f43af81b318d60e2419584ef1955008602e8023023a1ed406280b703aa005401083330662086a02ec06700d2017463d80770eae12d465e405d80ba037c06a807707ea0fcc0648ea91d46319469040c980ba037406a807707e6032405b85eb090a121c30b843b20b1185e27e8d068bd7017406a807707ea02dc00a8f4d1a590a2e30b820e80bb008c01b80710b9617b403b83f5004601a402e8dc30202087c76e405da07e017213acee11db6149c749405d804601a402e8da5032a063c674828b1b35017601187370b9617b403b810100ba38dc10fc1b3096a054202ec0230202172c2f685cd006e01dc035805d0df61c2c0d283d1096a0f542d88e7b043e1a5203bc02300d201b46df8c6702ca01dc01b903f1da6038482d8c67004601a40368dbf02ca040403b903f1da6038476a81b3089a1ce419c81c5016e00542f6814f05ea09d47dc85eb065e380c05081931a5109d6036806b1cea019c02e802105520a1434a80850102020c7468d291c06090413a8f408e7301a40368dbf00d639d402e830b1d7a0a4417b87391f45319605b801519b11d7e06280b7002a410a335c2ad070101de0368e3100ee13fc03b875f004601b4335818f1c2919ae633802302d219aa3afcc67004605a4036828b18ca34f4335c66b0ebd31960ca80228517031405b801f002a31940504077818a01b4034801f00ee06940d181a71b3e0a2c6e441e79bce183a03bcc67004605a4062806d00d601a400f819503ce345c6318ced030a0c7418f8d3500ee346a0f3c0b7002a028c21d8437016e0054050818f02d2037401b80c500da01ac034805d003e09dc13e832f030a384c6f58df71c2237c46cf8391200204040f385cc98cf01b40338cb68cd713cc0a441e7810a079c2d845eb818a007c145c31d0309008e064828b016e121c641802300da019c65b8cb507e232ea2f0cc8b19220fc464644ef8102017414280d918ce18da145c28b1906008c0368067196e32d464483f109fa32ea145ccff09e2320c01185e100da019c0d48c73196e32d422a838f09de0a2c64a8c6a8517019c02e801f0102035c2f58291051632cc65181911fa63212277c06700da32dc0348c7b096a115406480c70d1619ac1f284ef0a3a16642b18cbe992b391c64a4c8187e2320267fcc8300d6019c64d4c83990603140368cff1b4613f482e8d7d1aa60cb419a8141192a380c0c88d28a0bb01b47184da38192368c67fccff07ee320c0368ed2a0b7172c038504184d2026267fcc83004601b47634c83804601b403483f307ea417467f8c8320b636f267fd05d07e6008c0348dbd208233fa82ec5e100460fcc82e84b50ead41760348dbca0b7059c82cc4fd1c5d16e62dc8478a09b078c111504b8a8a147a6b0c54506823f3a011c023002a35841e6503d8d66192c1744d619ac217840368069095e35f46a084b5207a355c81fc4fd208140f60348d4100ce31cc0b3875698df31cc6378d7c9ac340f46b08d80a07b40f403383f51ac231ca81ec06d1ac235f2723c01f002a0cd409b4e3f840e0ba471ed0230a35325605b80150141319e06380670042098412b8c9518ce098c6344da78d220ffa64ac26504d232526a9c01f002a04da2f0c1491aa617826c8ce3507ea38c26c6ce3d07ea38fa6b0c4af2095354e25e904a9a9f38240c88d2e99bb392c1fa8e468bc301b42f08d9099b310ec0514c779a9e35740c88cd88bc331dc2f08da718df0fd46c045e198ee0fcc1fa8d951b1a13f46b0903d086a33746a985e109a212a4637503d819202dc2424cdd8876064466e4c7780ce31da748cf351aa934366de8cff82ce38ba641ced318e30fcc7654c6f804600541e64c65865e0612631cc631bca064c6864c63832a063c67f4c61882a14d20a9c2f70522054a416c1e30e2d20961ca84088bc303142f047698ed231c4630819118dd1da63b48c650326320a3b4c195031e318a1f0c2070a35052606280b700ce40fc0a483e1104a077441683f507e232d425787b50ed120b6748882c904b)) (q (ReplayFast.packedGroup 6 0x4542c151a7817602e41b8519fa33e3b728d2c2d305aa00c28d0c2d92341364e0298d92a3470b1c2c4902e933b26944ce84db1329468616d8030a33f3b7c2cd8ec0a33b16041824a43867a0d04521519b88de3c2231cc1650c71466619d88aaa2d345a447f84e711e5465e483919589b623f28c9caa9068e2932086c10d021e160a8c8c0bd019a07728c7c2db060946360dd8370a3170b1c1628a449c7b0cf482549f793ee11b44f64dcf893210726e6c2c5040e0b8e71e82e298fb373c63e83f51b991dee010877aa31315942dc5187852e09021b9c0bb01720dca8c2c39907d514a62828528a27f123c89f50678a82419a8c1cfeb08f146064f883b713bd167e156859e9aa33544845517f86821ca6394904aa2fb0eec1dc8b549027123c409517b8b0a081c7df51798a821ba28bbc47f08fa03428bac5850f6545ce35484a2a2df0f0c25844c98af213228b3c585040e1c8436c8f5505d20b8c08e857722de12c2859c213043200c2316c62d0cd91ba62c285bf0e3642cc37f86e90ad2098c8b347078b2a0b14383503b87760ee45ae46fda0761bf2275c5e70d9213aa1e7c12b079d3e9637386df0cea1bfc1bd87630ad116862c6849109ce3e942d04fd78d261b92263c4db039a3f5c263517188e213ba83fc7211ee23d9483f516f875a14628b6c4dd09c22fda8b5c5850b7d40fe2c2903ea2d3137427088f0a2cf1414295462f840e09be317826ea2cb162410391638e423d5436c916185c615dc28b515f855a3ea488bc5bf06721bfc88b85a4a2bb0a842d2515b8d5a456678f82e4a2af190c2fc440f881e13528aac02f0939454e0a5864d05f545461db9108a1b34364390514f825644721ffceed0d1a0ffa8a6c6e50d260ffa35ac6b50e35452e1dd90e889ef136c27b46b78922136c35b8ff2a2930e941f351478b0a42ca6cbc12b1b2d4516237842ea287161c70651418b8619c289fc48d164d3c0678084c6a27b136c47d513b8042201a32ac2ad0ca915ae156856a9c7738ec7a3513989c241da89bc47108da2db289ac3390b4d3d4624884db1ea144ce2c58b76a1ab04ac86a51318d9a1bf2897c3b51e8d44b629f85a2a25707341c042f98b1e0be2808c089011e02d40619010a25300843a5512782b60c2a892c47108e62772712cff309b63892891c4630b45448628485410a55447e88f8a2109b6285288fc4e109ba282288ec2c51ee1446e2398f0ca14f429c2215119888603bc243508d852e0962838c3530b4d3c5638d8f631e291676394859c891313842c68488a027122c2bc90708b3f404c2cf5071a11a12c2781c46f1e0518be838862e9b63072c6d8819ea22f14fc2b44431812e10c288ac2ad0ad1444e7b58380a22313847c0510f84d20ba235fc3d91d3d1ade35f86b71ea110861cd84209e231c6c2c5854509c23c42780c6b70d7d3bee1818328999f3bec78083f3199d44360e584f6a21707240cc4db18b1236c284fc4dd213d3dc62c48f70a2131614862510786823f82875c4dd21d544161038ef6a2073f64222510180ae0f2a87fc3d921fb052c6df50fb81c620b287cc49321ef0164863c05509613bde2c48ef69f9f0d0478e4f8f8a9a431c7c78fcea1eb0b5c2c14813892225fa250c3b91026128437250f38b0e16fa878c3bb07722d6a877c12b094543b602c83cca1d715342c5859ca1d3123c6a550e789ce2fea872c12710f9438e36c8840a087081c82150c1a1821b92870c4e10b3916ee16285930b75437e18e84d2a1bb408c1744fc389c23f0a86dc22b061541f6246907d1aa9436636c88129a97161c6a550d78b0e1c3c3588d9ca1ab365c6ce50d385523c72868c1cb038e21ca867c2070a06409e81390c8a197162486550cd80a202a2865c2072165432616282e283630e9c0d850c78a12153429450c58a0a356277bcef70b2d430e01087b0a1831ac425350bf8752144a0c1c49b0306134a85ecdb1033142ee1b185a6a1730eec7a350b789c21eca6a8cd510e6942d61a08fc28ff700843fd50b38a0a3efa858cdd71b8337046f350af88b6121a856c1cb038e2422855c58d09ce3f0a854c4731c69429e211845b088942960e484eea14707243d94deb811e00c409b8deaa14303341b947c38e4204943e1509f89c22fca84ec4b12137042c09b50998042202284bc0210fad35c60bc8d70a12b06fc1b850938b223c62712c6bd1c494246016801d0279423e2a68c16a11b0474172508b8b1e0d042cf5089825e421e2c4900e894b1294842c6b10dc9420e23182a121051d8e29f8762a107097c0178422a10306f40888186a0ff15e4251507d9a8a128a83dc1cb033d41e62818d589e0b139c78250778b1615142ce5073a0e62faa782c3d91e0941d66c285651b0141ce2a28be4a0e33d54174506f8a8615345ce506d8a8615345f34cdd9e66160a5fec4e717f9324e66e8c9298af039c62b506b9ed60dfa834c54117d1419e1ec851ea0cb16442dd5063825e3dda830c3b91e8d325664a8ba0a0bf161c2e0505d8b12416e0978e0ca0b335e46c2859b1b05412e2a28fcea08f06dc06850438b0e04bc81f504180421e6281fcf3505d13f2e0e488b89f73192c3184fa380421fba7bec1cb1e9b11cc277429d839613ec3d3819883e707cc14e825e9e83128c2bc82e49a8f161c0978d468ac30a842b04d1381c2344a76dc0590795) (ReplayFast.packedGroup 6 0x4ec728487f90fe339c1a08347112d493614d82c0861f0394187524b80a63ada800c55b0ac6118c29d4f95829e3e548004a9f80760fdc54f524987ea2a7a687c44b07e2343a81cc0f908be40e2923c3991a093f560d48fd49fb703ec7ed50078a62401a922c2f70445490e269842286530cbc3128328a48314bc2c14d658352359291fc44f052a17927edc29b1fb548f600e807ca3531a9c23a519987e235da814cfe704bd3cae1d184b087c712d41f14db981c21ef26d6c0f71e2d35d622483910815315e2b28c569adb044c8d44d65889a3caa159c5650565069e0d382870d292ed66918db895e304440ad4ab18032077a54fc0e100e9292646e8bb517522c3c8db8ac8802300448144a479aca35b41318d7492bb2c7419e8ad2929f2ac4578833b1545251e54f8b4906762bba4a2c94514aa0d1c557494586820cf4523493595620d0419e8a48926724cc49a8947068e2572499c933128a0cec4a74ce790fe4664460487f90fe2252671cce304ce098c6734ce399c609946d6523ba1ca23ba425c84b024a049c493484b90aa04bc42552399a1a32d291bc1bf023548d61cd83cc801f003c1ef487f90fe2202872c12f21c948ce2c183210a7546b607a8f0a95bb0d048d64ad794f22b5c19d8b24950b2b74542833b166144ce2c69132a46332447bb522f866204ea85ec1c7217933de247812709451f46124808f0112023404580971a3a33dc20281790fa109366c08d631ae635ac073824c8f0f1e1c70945c98b0a1722916ce2d02ce36ea8acc1651af1454e2ca9152a2270b1c8ac4c778396444a631cc6318ed001606080bf000a0daa915c08f011a14ea914c4af0799489e07680a2a44b0b2c09082e4a44709c47ec52219fea1be290fc0f11f692216420852103fe0874120486590ca04bc442521d942611cc4f0521b824e27e280fd01f04b5486621b80ef08b6121290bc207012508961428224a42b10ec3415213845a0902887c0e1221d48462148d12a32f21bc09788e2a2d345a48cb8910a41f0b1c1248318a41b163c1a385c6a4170ab47d2520985fe160a903c36902b548160868030a3570c1418481c12356056a901c5851e6d480629f8f609c47006c71151ff809e02a27aec0f103ad383e02f8e0e85930b241724e0f80c2019463f4ddf80be037c14185e68f3b3d1c2468f5c802347fc3ce8dde801309a400880090c3617643098e9b041e141c1d88d58821f042c08784d28347068c0d481a71c1d47fe0ca8dde95632d3c558834714ad001e22b8006a3fb035403a51fb8b4e156a803c2a104bd378e22e83ec9a170d6c2d34787a00e1e1a67eccfd0326063c6854cfd99fa06546f14ddf9a0e063c67c479d8326377a3c1c79d0f06081c40d463d8c2218f28fcc02b026d47de01483caa3eb3f9c12b51f3837e0c9402151f19fce188a306c2870c19079e0f381cea3df00d403951ed8172033424251eb830a479600c91e4a3d30b3418a51e7810a020c67b424d83ca098c12651e5805a0f2a8f1ce7505ee3af27a1c0491e854786024813ca3bf03c40ee51dd82be0fa405c801900f9476e0e581c9116544a68948b4103922302894c1cb038e244226bc41509ad401606f900500e907ae15281eaa043016410d500d88de0edc04ac567012a145233cc6790a3d3f06243841108853eae1ab838a9f070ce410e8304991b1bbc3984349836a0d2431b4809a0963f04420463781ce113431b47fb80b23ada3fbd13506f91fbe0db808b01f23eaa3ebc0e720411ef602f900c84b711441ca83de83f7096c12b81fb0a69158629885608cdf1aac3464149a3b6323440490412252052c0a485a706721fec26d859500420b1417d864f0ca21964355866f1b3a1fbc3fb849309a605cc8e887bd20e21ab43eb4c8d80422024646880d0f6132360108f83029202dc06281dd225201b4033801f002a477425a8c8d02ca04dc6ae51dd816e03140ee80691b49476e01087f29bc316346f08fe0a3b30b5c18448098ff620240a450459b8a411465e51d79d8a147475e472388ae078c39151d5880214d28e9c53108393fce0bc8ff2a3a30b1c18a4c6d824a3502009cc6d002512de24684b6901300843f984e11011473e2a28ee0a39b04bc7b851cb9cea12d473d4c838afe0c22310c1e30c42320a40ec58b1039471e0b191c6a10714c48414e9b81b23a6a8e4c1091c291cde2c48736828b01840a2415380c6054a391c51d0e461c2a8e3c1a502a1443e1fb803b00e50e062df87210cda3d5488783809dfb161c77e4d979b3a0b1c6cb51c5824e38328e1c0571e8a04e28dbc1c7236d47062d182a70b4d46fe02b83c8a37b3d5c31851bb855a3e941f051b983a60d6a1bfc2ad06fd46de247812709463d9c7bf435b86ba0d6c0685159a2b23ad28dac4dd1ef13086044808f0885302e6058c3309b630828d9ceb709ad46c619e89bea35f15fc183487f867a21fa827c371060d3cbe05d8f2e9d0f015c09e426b849209aa728d0491912413c639473b9d0e1cec7284eb7811e3ada499c341067a24ca14bc297053614da72ac29704ad34967508d2504d2395275bc39b00613a36067825682a304040a844e588a61392745c29f04bd0e9e1d3841a84a30c24128830499473a2c65183f31d1939a62c78e689d6b0cf41be4cb199623ad41f98eb69b23364464451ad867a28fa8d5c3092353)))) (q (q (q (ReplayFast.packedGroup 6 0x136c5be520580ce01249024f03840e1d72429c86110c6217c42b8f0310a54b3e932812f10f5315e2278c56a59b00dc06e816900e14b2e04282830bc94b2607d8486a58f02140408d1aa58b0eec8609030a58716142cb52c188821d7c21e52bf9e8e19bc1fc52bd8d9e13d295dc5031015404e32583ad20254ae62c88244a4c7027413f515b9eca33d27dccfb90dcd35166a28cf49f630cec8ad46199d363ec430c523b95ba2b128fbc01723ed473e2df86ad8cda44d43564f6b824a22622e9c1790ba53ad67b58eb4a1cb06ec1c95023811209fa7efc32f06663fc47ef4d17a1ca48ec0928a068c7b009409b42a382f204bc8114217a4b60a8c68b42118422085c01842b181c60ac431e81ce90e3498c472812f10e1219e95c91cf10cd4ae6092812713813bce7798cf49fbf381413f45d38ba63f7a95bc33b23d110ce87986d10b0e0ed42368efd09f6065421952b58b0e16244e54ea19d823a842b28ec4a563372c7ac8184a4ab071c88951bd87724952811d1bd2045473e097812511392cfe6bc8e2d02c636ea146c291051a39aa486c1e30012473a45ec8bd167e071c48652a198f21342922cd452145251e0c78eb4928b25144a35215867a47428fec581205147be08b818a9ef30d1c7bc4ce781f2339a8f3c58b2541473e148924487c711541f150e18b1a43826efc0851bbd1f5e22787d6904b1144412519981f60832842c44b2331386e1818e1aa0e303ec926502f81aa47ba80bc03523f915862318560837b02048f3418d837a0632795c0ef2429387e2c3902e9b430e647954b7f96e22e242708b7e94770e847938440947303ac341422180c628e470f82211f0d28e634585d500e10c0601683e906020e92519c1bf1f3528be15085311a71289e6d08ed2943b15fc9394a118a06421245ec1c9039622f24f5c2ab0a9215a2011c1cb0045275e2709016938f16142b6487986764aba2e0c9eb0b82289c43c89d7147228bc2c28f7c8f0f13843c349b9a246157a43cca110b82289c43c8a3b09c228e4519855b239d21e62e08a1d10f2169c4069071067226e44e392b10cb247a40b98c67097d4ac683889c70b4e193c9584f8188e64a9a50ec32b138e17045138a11143a136c7f986bd0da23e0443c52b194220ce41ac92b0a56715147b0514d90160edc8a65085a10a3d1a6f0c347059a37823c3c1cb0f0d4ac64dc92af859a4072956d08520c112e635a84b8a02b05e480a52ab874210f237ec5450b161bf28e2c5450df944be2cd85669e131234501c58723891a4689783b50d5e1a4478445c1897a280c2c38a1110f2049c2e052a983760e140ea4ce788be339a953d2010b454a9680e864d0d514a8e2c285031e6e202a842d0850a2948b6281851ea367160416b82d9030a46ca811c12f0331145e28b90232145450616391409d2b3a5469882651d59184e9168cb2859738e46e38167197d083622f84868013078c0318269007e020430d80090c2616c410682cb02423dc2950c5090a9a1482903c305240e0c2294ac5850b0e2d9a914c41509a2126c09c8057009e1f1a83fc50320ee32366468e9e9b6b14ec29a82a10ac51bf637e8566812b151404a4dab895e36d2672c0572451338e6d58ce319c93a462a2904b191a14823d3d07f126e1e9c491811d252a3a4294fc14b22ad4a7602b84af1e8a04f283fc7a7253a41fc4b750a3858e0b9a83fd29520fe12f4428896312ce1384851507f924604744b0929520fd4a763d38923023a4a7431890bb12914a767aa929ca1bb4374420529da52a1c8294dc4e122e94a667108db302ce326a94bc24122e70a8c11647a78f4e25844b1848d023a4a5a8a9d15322e54a5e94a8e0c8f4f12f4428811d12ce07244b1832d129213dc4b287a70c1606640b98c668f4f4a542cb44f79efe1e9c27b52958b0a25a2949c12522391c261668708910b140c396872f0dbe1b844425163889611da8b0c58922c540ee10386df0c8645820b7c06100be05ba206c449085210325d7d03b16da0edc5d75291a4ce144c7a9801b026d15ee28185910af50b8e16382e2a51f124c72444c98e5a196435e84c906294a36268818a9b6b015c84883cc9b5702446718dab04d236d2945c09104ca1cea64cc035007e010464c5289803600ac09c4eb981763ae2943c9e713ba0eec4ef528580ae02ca941d283024e04bc43b528391d20494500528181d6029a93fc0530165387e22a84b507c90e4e1c985a69c370704151836a9a07386c68182671c3d2c1619d834716093e862298fa083b702d405f81da9bbb0924890452b8a563774189527d8216061a93dc10b036e061a93cc0eb24ef013c0515157824a05ac8ab8d54a4eb16242775273874a0faa527ca43149d487690e8a0aa4e300bc12b825d05421572847c4710acd205640a8516983330748478c18a4df43247b9908aa4db0f1425845738ae63832935c6e50d260fea934c27f065e420c2205141824a3dc21bfc2ad06fe45042b45267805a007409b5265824e04945025263824e04944fd52619b8636040b28cbaa4bf136c6064bf597ea13846084c23982645b4611525d805a106a92dc581060d496611a838aa4af350c18340958a060252907c2c7040e483c1248d9f03260b9a92ac12f1de6129a929c2530a75494620a853aa49f1c9c221501b8b0e406a7e4c57f0609339e1538fc8912f) (ReplayFast.packedGroup 6 0xb340bc92b70cb62e7428180968767123c38691430dc6047473381ff10822e721d4c70d0e361b8c7b1865702f21c7c20085a30b4e14fc19c8f61062a119c2bb8dd50a2909ae5cb8afd22be25a2125cab915862a9c247824b20b626fa125c33522be2522121c6e90ec63fa20bec53f0dd105ee13586e6827f0b1c83240978b261bb2048c097027e2d545598b5b01222bcc5ad8b5916ae2d748bc8b7081232d4494a8b5d0e1e182438685c30de21b8c5ab87e90fce2d642a092f113d645e442087af22423d842b483b3077e257c0ff84070486092c15480e704fe05ec048901b1bfa066a09fc097252a04fc0be8b6322fa0ea20bec13f02fa101489685c882fb04fc04b8b6b21e24bc45cd413f812e05f494a813f16cd05f65608abd156a2ae41dd8405225a1bd20bdc17b02fa3e621d4d0c5170904fe5ca8b81091e05e478a4097a52a025c09f83a916ba2d445ab8b590a0615cc5798cf316e30ccc4af457382e61c3438d85c30cae168c2d3853f067244548e8895f066a27721d4c3a90ae62bd45b38b690a064a545b8906712c115ce1d48b6716d2140c5b6929516e2457c4b043a987520eec2b9914b0753025c0b9929517022e5c38d90e91ec61c7c72185a2827f34445594097875237d42be809716aa2d645599295027e2bcc199909312bd04fe5ae871b0cae14d429d853f048619544af83351ae2277204bcd11075237d494a8e83027e2d8c5b68b6716d2140c5b8896122be2bd47ca89610ab23eec12b83310036277c0548096827f04fc1dd914b0ae504fe6889295170204fc6488afc827f0ea46fa8e83066604fc7cac5a50c463bfe0159154827f156412b801b005604fa688cabd1a222ad26facf89074d34461dd8fa2992323340bc8127217915ce9788b8287534a546fa912308360ea42c182c319222acc5ae8b5116ae2d64281857312be457c5798cf38662277428bc207025e145a2b9cb5716b2140c5aa8b51091e4a5419a8d11250e3c6409785729923448c20d83a9003a00bc7ca8c9116c62ad45b68b6716d2140c5b8896116ce4a5429b853f0caa2bd419880a913be086c04bc09702f233ca5b8c33516e1324694a8c9117022e0c8be90789923452c6484d11866a3bfa648c48f2246106c00e802d252a2e5c820896922be2bf409fc9690662324409f80a91a21410619a8c9122853e5629885a29beb37d47ca8e8316ba257c5ac904115e6424e5ab92950e1a1b8c420820720cb0cc44ee5041a52a4192741cf951d064a54820914b16da25848328af516d2419e38686e31082081c19889dea0cb16fc37f91150a7e14e2820c96916ce2af429c853f20820cc44f38c91012e05e46eb915b0c0d41065cb92950caa2bf27cac3350a7614045b88b5515662d445ab8b5913ba2d4c24782c725712dc694a8f9517022d8c5b8917d091a3bfa7cad2951f2a410455a8b6913be2d8438d82c709224192820c48f07763bfe97889e9025e3bfa7d1d2f1157d3e5694a8abd16ce2e4c4f38b75091e0b1c8494df59bea169a741cb8116c62e0c8be92f09c87109c9004df584860ce48f883351bea2d54559911f13b937d694a8df51702390c5b14df5a52a37d47218ab5223e277a721c3bb0e364bc432b8abf1c8627a26facabd223e279a6b6c0a90eea013c25848859c9215f4403c41524a247cc26a48018afa13443fec52d0b451fce24985a30b4e319c6ec852d1ba2160a3e7c869040e233216ec5bd0b050b4616e82d1026d16f600a85bc8f630eec57a474ba22a45ac37f45c58b8a13ea314c0df1f290526192818880cf12d431440219ada056a00ac067066200840a484bd0029052603383310291005600a874a8f330fcc741477b8a12419a391c38f078104f61c7872280db480c420406b991232f42798cba80d30fcc722401f8772140c95640159f4600843f9806d00d2007c00a813d208204ac03543df88960f7a2c7c4c1083508562c084b0818f0b1486a40b7865e0dc2056c0ad00e501ae6a08d7d096a360a033d097016e37d4034806b06120b0c010830b0672019c3fe87991002161404981ff21a6090205bd0c3212e019c05b858f0042201c3fe80c721161cc42e185690552221440040c78a8a200205bc0b72131031628183d90a2a1f3c74f40b7a12e031c05b806b00ce008489d87b110021ff410a824105820cbc0628392842b07fc42086e70c964324820821524161dea6e4d1e31b914bc62c2907888c3124c23051f58b060c9c8fa4e2582f238928fec5350a760a848fa429f853e47f2565cacb156611c45614acb88da11cc56552ef8ec60dea976c15d0b4d4bae21486f8a5a710f42f9511f82f2361a823c08b208d285e88f92d3142d4ba69748d2d01ce3482974c0d901b63aa2135c63504d5344604b8cd484c7098c68843758b460dd2973c399017a0f9a6fdc085010637ea6fec4f31bf9353e6a78e36a5cb02fc19683709fd7112421484751fd6026268ec0850102021c68e52e39e1e12c2970c49116314b7e2c192dd8936126401852db8b3644a223dc44f0aca11ea96cc0f7070e0b0296bc3d918c5474e2f18536a2b345646594f8b8c3a3e2c1824fd588c6474a314d0850c52041a66dc08319b537f622480e51faa37f26e8c1bf1ba13e1e06f805f0512115c7c34bab96b22eac1dc8bb6a5ab02e40668486a5a728ac2738a0aa1cf439c61552d189ba)) (q (ReplayFast.packedGroup 6 0x22146ec83a916010c560098763062a12f42c286f10fce232c0e385850b7e19b4335832f12cd1e5e0e3866a8ec7004c25e876315fa2bdc4568afb0b0a07243d984db15f21fcc3cb476380260c542c284bd0ec61bc63788b8e8ec7161425e87e71576232c0e3876312ce0cd48a089e48fcf072c2c291351ed90c5600984bd1716072c40a8c4b172e1f9c3b1831513cd1d8e156906b0ec619524a4d1ed09fd24de27f91ed0725205600987fb897a07623f8c0bd019a07523f7c5bd0a791fb63f687ef0852109c69347ef9d9210b469547ed9a5a3b642158eca8fd30d64002835a8fcf16248e788cc8fa7162478d47cfa1c61c823d7cd2300290b8e10382e28f2f168c8e089b91bb1145e2d191c10a2e0e4a384c96b040e27a2382c2c71f611bd61de83088de703cc03e4517819a157a0b9c2bf0a2d004e009832b02e51bc689a8f6e8ddb03b405346e9838e4a7a00ac01525c51b9e00a90468cb7005496f4659802a4b72108c0150421194e00a91b28c8b00546734635802a28ca2f5c0151f5915ee00a924a8ae700545da452b802a1fea294c0151fb5145e00a9024891f0054685435b802a0d6a217c0152371103e00a87ee880f005475b4405802a46921dfc01522ed0ef600a91a08767005485943b1802a37aa1c0c0150fa50dfe00a8f9a86bb00547234313802a1c12068c01501a100c600a80308497005478741998de61baa0b9c17315ea004c94a88c516da071c2df866d0cd60cbc4b0417380264a540b9832d139204bc38786b1033105ce0098173172e0cb44f6812f065e25b45bd820711a640f46ce417380264a541258173065e1c8436c870f0d621824189886910a2081c42088ce8627071c093819f1eee27841c0896285cf04bc09388688497092c4f388cd21ae2dd2125c8cd038e43cc336866b0629090e1dd88c282e70cb4009409789a6373c26a4091891a16442818e1e80270244009817316da2d9c04b8333049625841218b6b22f22da2121c41516d24bc41d68f4b06ba4b54021840e812f05cc5b68af5012e168c2d3853f067223140e3817d13be0cd41bf896082fb071c092864482e70244009809702e60ccc125817d172e25b41218ba10a0a0cc428b89ec84873e245bd833106ba2e7424689ed075a140c2c891a282fb0244009817304960ccc04b929505ce1c8438d85971eaa1b647b286570c6a0ec4198831302fa2de490789e082fb3ddc09782430b8205f469f43b19f120cc4189835d075a3d1c1f089e086bb105488c8f4a8627248c831896285cf05cc94a87211eca2dd4198923084973d6c173417382e612fa0cccf7715ed05de1568c7682e7004c04885a30a7e0efc0bb8b0311a62dec0e381271eee1abc35986f10c1606640b984d5080210542948ba083d3105426a41778122025c00983bf0b4e0ce494a8177118e280c38d8657091d05de0bb8335091a3c2482d886882ef005424685a70672168c29f91c11eb607a44568951024e3ddc35786b30de2182c0bb836922ee13fc0e2819902e6135420084150a522c020bbc3b314962c04166817683d3169c19c8e0d1f52049c42841778a0a04fe124852a802704fc5b6801316ca2d4489b9295254d04fe0bb8405101a004c04b81e916a604fc52e848d0b2a09145ac41e983d22dec1258b7283d30eec85c86af0dc615cc6c4824b171905de0099295172e2d5c5c58471254e2e5a009c405078e025c04892950b4e20340ae833906ba1fc43f68b6716a22d844628a5f0b2a0b340a58dc51b7a40741d883bd0c9e194c0fb86590d72123c8f4831309761c242bd817703d21154009435d8b4e0ce4406840706ba2d4c461813f14ba049c9528f7686bb0d744638127258a140c5bb435d8776169c1ae90b90d5e1a7415180150b4e3d6c2009123085e46e42f54407919a2dd4530848d059a049c8a94405a52a10142038b6d16ba1c847b290b916f515ce6c48b9c880f4a540488097080a168c29f840715ea2d8438d86570b7e1bfc2b982c713be0cd488a89608ae7169c19c848f25722da2203c5a706721c6c32b848f1a960eec2038b52891f122c2bc8c4509a5101e3908f65091a42e47068127118510165b383bf96ea3c2446643b3882a200426a92511e9e169a1d4c4010b910c5619a896885cf00542d38cd106ba342c89182a380861352125c3bb1dda1bfc896908e812f2ad455b8f09113102460488097156a2d9c19889df06663c0c4b04243935e0b341214097812e024412582a3062a0ea44f1896511920b1c095820705ce191c371884117050ea6048809704960a8c1d483148487248c12185c087530ecc40683a88767214443487cf025e351485143a9891e0ea489a826a875324dc4d7820702564914877431593ce23346cb8b7485470cc4048426b82f233dc72d91e884972af455c8949091e0cc44df8899040e04ac87786af0d661b8c3258814812f0ccc048d29501222d8c55a8b6d012e277c16381790e36195c89a8314812f4a5419a896122be2bd2048c091252a092c94a809704d642244f1426ba52a025c1518b0313da09ac46942a3a52a025c212929502f2123c386871b202a170c7b186570e3e168c2d3853f06723d842b491d1062e0a0c4e487971bfa3db2135c1c70545025e19a8097170e2be44b282ad0caa14fc2d2833920d6071c464417b82f6342204bc48f04d60ea458183b314ca) (ReplayFast.packedGroup 6 0x296454b8a8d098e2a0a685d1691d8531061f68e8d0a79106620c8dd8983f095c64e4c098a8a171a5fec41909a12fd60d98e08977b143c3f58f3b0ac52ee6209853a974716142c38be0974315045fe4b9b97ea307c26d8c08972b2fd46184ac99242224c90688a894d72e545cd8ba110122e8a4bbcb551d2a1e9a3accac914d62ee44bb8759177930f68ac8dba973b2e744d34c2795222b94613899f206630aa5cecb9d15392ed65da8be092e30edc1dc8970973b31045f08b9d187933f61dc8eba99b3022404780b50186342a666d0110b79332e6e18ec105ee39e2662c4af144d330648b83b911d9320625791c296a332045a883f307ee3bba640cee719820fd4771476998c61da41f98cfd19aa32040c88d4c998733c46da47b98f72362c1f98d8e993f11542268cca992b0fdc1fa8eb29903356c1f98d5c98ff00b41e64c7d91a6230c23888ca96a3330c1f88cc491b72d44487846f11b514f61d0853c98e3327c64d4c3582ca36fa468cc7d18e2320463f44a1894223425aacc3519292d46236847311c1297615187ed16aa29745a88ddb16a532861e383cd07361574287853b05420cb412b47bd9b721ef406a8d2c96bf234c46788d50a8a32825aacb5f16aa139c5a94cc98f4e23246978cab9cbe099c74947ef890a117c2f580c30fdd14f67de853c99432264441920d11a9327e73a83f51cf1327680085368df7332437d8ccc900b351453547f98542095a3f5c5370a72023c2de47d180ae0f323dfc0d501ba341a3bfc8050fd61efc3bf87d10ff12dfe7528ea307e632aa47ccec31b8a0bdc73d47998f322dfa475c8f911d63c6c48a4139805a007409c4b918176032c0eb4b7f993a3282464c8c916fe4b445c84c9d993a0fc464f47998f320fdc1fa8e808f331e647424caf806e00d466a4cad995a0fc46574c3599b230d2250c4a111a532d606e81ce98e30fdc1f98dd2944f289c65a8c71197508960f1800904493dbe5c78ba511a62dec5cb8f6b83924a6a611cf6b18450eae2bf83aa9bbb3ef42d144a1919e21448bc88cc827f128447e813f110e0d1c44f477b88de453209fc8f710ae221c44f85090a8204fa250c48d094206663bd885d12260664451424995a609244c241998332377261ad06f1749308e5ff8c3509ce308a7b5d16d24be308a65ad05707e232d27a7d0551db9339602b8ce5005a04e2619cf3f1fd92ba62558582952b1c6c7898f4d152a30b457487b11865352e23990a48aeb0ee42c3870d1a961b8c2ba8514992b32545d14f1f9b8e370c2b28db69e3712347848d4b0772234258ac50325892c361ec92be96172c545858b1121d62c3204bcaf92176168c1518463083a025c01681848ef7245c3bd89129e2b05e460d4947a42a251c3184f0f854a16923d8c34720950cfe1db87b085f712442dd414d867e053417d4f0398ee160a684d13f1a1125660e489589ddb2ea42388bd69d6f04bc09288b09d070f642914e5b87d23942723c87915a530fe1438636975b30f461b8d61187d2dae5f28bad25762daa57dcafb0271390e967926511d9387e4bf83d9130d2dbe0098b6e9c1b310c15689aa95372a7454c8a9b0ef629fa3f4d0ad1f962cea1a9c3530fd111ee073847a829306fc0a44dff85324b625ccc01317310a7e190829e9beb12548b7422188aa08826f5c5850e41188603186208ca70b6c3294c578512315a6eac2a92515069e07181a6861f06a418740078526001a2ddc5890b751dee2c8877a8a0f0ebc28385149b9f376420e80cd0282319a63bc58118ee134a6cbc3b9076e235a6b8c0cd157135662c08497092a0ecc1794d45877229a2563c3b9076e2b1a69fc3bf09fd344606092e49a17121c21f44058b0245bc1698a3324da1012684d2e1162d33de87285a699e7072427d4ce788be0dd25fec5431875019e71b8e351a0e38bc71880671b492bce84f8af2929f37fc716818f1af124d649a894e97eb2fd426e8bfc9923074427f413f859a04fa63bcdd10b4d3116320864d1e912ed61da8bba973b1d645764b85876a2ef25b9c57d2542168a5b8c0bd05812d76086813896b719642684b578fe213fa582c1c70396242a580c4db18612bee7a9810c95f30da42d34af3a1ce303a56ec02f08352b060fd853895733afc55ad1eb18cd2ace2498582954f0124258436186ce03421afc35f06c20342519c1351465299e6e1816719750ca616b8d5324ae0ca2525c43d24fe11024b3c49312cd28fe085818a946704cc01849e383a626fe15f838a937312442739014935f3f8c78f8fee92cf43e46af496582120c224afc10b027113261a391b509ba05e426448c996fe13742738b72910b22145258885160a2a9a442d23b06762b7453348159fce09723f3c5851ab11aee2d381bf18cd0ea635d84ca862b072494f401392be004c18a87e7110a25942c283a910d2232c162871b1ec60cac44c88c71fe6232424988691ee204742588815119d0ea63f3895f12ce25941d48585226a1c6c2cb864d0c964abc78389e092cf0cac18a43a9875226fa4b2c8cd2526279a4afc7e7062a257c2c2880d110626bc4b2832b147d2596092900e92bf0c544068a60910b12f40094815875a4bc23f3c33106291d8e8fd85a48de30cec0be43a99ed6447218ac013062a2bf458184bd15ee22b457d81c90b0a1ecc8b884db15e6168c2d38af90a7e))) (q (q (ReplayFast.packedGroup 6 0x7fc17882130432076c808841904ba0fec28d8ad706da09242ad8b9d16de1c342df86ef0e5a3b145d08a9b175a2d121fdcdf5002a0fac1d683fb086513262ad8eee88670db40ec8f1b06da313438686e30a323ecc2818c43117a2a54535441983b601b4175821904260bc419a832d066210cc05981ff08324a545b7870d0dc613243e387271e9513264208abf14c62e0c5cf84c9171910660ff851b15ba0db47cd92d50e4e10643e380f901ea06243b4451b910a251452083b91d1910ce196833500da084c56e82eb04320bc40ff833106da3d3454283ad07f60cc46268f37066207642c185010a2a3c6a1fdc885128a24d442086e51486076443f869307b20fec8248f8d02be318c05c80a083b701b410981ff06620cb41b683350902146c12e855b1d0a076c1e38ba308662e745b78c2717be11cc3ac83b51dcd076e198832d066a01b428d82f10426086417581db1a460f2a0edd0cd09623afc00a8495092e062c06181db0efe0f9c11e87688a370cd403684810432084c17881ff06620cb41b68a6d150a29a45d187210db22b747cd8b6f0a36297a56ecd5d0a1e3102542cf4d096129b61e591e5080e143c54242a5888a110c96a80f50bd501b615282f300da404420284be9267314c60f8537052e2eca291d0af0885131e2df91430dfe2d2c2b38bec854b12fc176806d06620cb41b68335026a04cc0ec8547054a148c2638613094212bc0ec854706da184c10192d51bc605046338cc68a473f648d6807d0a0e110405c80bd078612b40a09242898f25142c2888510fe24d42ad854703b212bc2558583143a289c16592d50282319c8228c230b3615048948a94854b151c808836d0b7a0a9449985231fb246b403e823f0882293c20084151a163a842634933910a290c4a2893507b2148c0378507075a49ac6c44523848212bc14b83fc8a0f3f64210d1ad08890a962f18ccd0fd60a9464e44199f8211121fec3ef058203ec222406d86620cd4196841900da0bcc2c082d5097e156c240836d09621dd48c2842103b20fa4268928d1a9a394411f8e8105ef221452192d7126901b603684be84072d441f683eb019e02f40178d0280db10642ad8331065a0db40368eef00da0cc420c855b09020cb41b68c8105ee00bc6e783eb04062d4217bc4ab190201b409a833102660bb420c855b09020cb41b68583074a42fc5a88dd9040708fc740406d866a0cc41968885128a24d420c85850e421b646c483ad026a290c1ec893322d61bac2c885030a460874283851f052a01b410482030d1a4a8c43f80a90a8e0bb42ad8481095620542c18a1d144e4b1c037807d047e0bdc1fe80d319c629b4227814488330cd4198832d06da2b7420c82f30afe0b4c16a8c1f0176032c79780a7030a335a5d1c58518ba2e8a5a9c3bb16a5106625f82ed06620cb419a8add06da04d40ec8547189a02a420c87a716be184c5dfc07d01e6349220cc1350902106401785111c460fac5a8823700fa07f405d80b9017a293c0fd814118ce106a20cc133026a03049158c41183e28cc05d80cf083201f46618b50818316f4060808d0fd52b764428a43126a0f6456e82f30afe0b4c16a8c41183e02ec0658f2f014e06146314add910a290c49a83d9128a140c2c2859109022efc09a813322d61c8437586d90a3e362429f83ad0fd602342de85350742289c03e80bb017202f460f814118ce2b72210c4211ae237c258ac29704810e961d28f3b229122c62ad88f5119a240448a89171232244c5d08f04915f22e445888af162a22ea731cc891dd238ba598cb3116922c9400f8b4e9c1b46b427f4d339d2e398c1338d3298a7293c9268d03054a09023f7c7ef144d30b606790a08ad73e5447688550ad622c2605cc23172a15048258c0a97bf2b4c5f18bdf1d3226125cdcec516972e6c83690728a4f3bac7718e971dca3abc73f85270a3a38345a54bed97d62f9c7c78bee97cb2f745f1854517c10eae2c083aa977b143c5dcd27117712a166da80cf183d293e05d80bd0ac503062ad85bd0a5e03045de42498b0a0922521ca85149e0d1c5218aaa97372fbc8348bec972b2e6c5ca4b6f97262e5c5cc8a6122fe2bf228dc51b10820eec5d54a5fa52a2da45b68b6f15ea45fc52f4bbf928a2904442893516d716141dc907895af451c79c8d8b14d60ee42818be494832b5c282d193067a0d0452042498b0e314c1248bde886710cc8a38a6a8867161439086d91b1621042828c2d16d610cc5df4c5d8b0e3bb462e4a6994d222127cdc23d16a11fe629d87f90a693e562c2858711cd33b667684a711d931360ec85850fd231327bbc0cb0172340a7a6c57d2456092a78dc7e91c593bc63f48af3180e30747f28c2a9ddf2d5476248959126223c44688091129066647a8199122d374e1b68dd294d3251449a92030a06145495d83b9158e29a419d8b069dd30fcc7184eb38dd63a7a746cf391289331e8b48cc71dd20fcc7784e85928a01b603689349d033a846118ec29bb702ec1164b71819e2dc26e9c885252a184c5af4d8b8b0a3efa6aec3e71a0a0e840678ac09ab7032c05c82c09a9b21fc1b681d90316335a4e3c2ad138d351658288ba9a5f4a545af4d038582484a5d9c61d04810bde0ec8935128a22144998ce305ee44a42a28e9485ef08242c28d0305ee18849518f4d028e2eca263cc2311f2) (ReplayFast.packedGroup 6 0x46fc2de85830a02377425f801315f21cac184821d046e009c68488af144e119c27e856f0d222c8c1b68b128d231a445888b09003e2c1a348c77b076e34322b7cb1d14922cac3488b42804f004c013856f0b0a289c23392a68adf292423785a30a7e091c7b087010b0e15bc370852117b916f60028331097e129e67b8936804f1d1c5d785150dca182435884a719da2b545e981c71efd001628c8133026a00143fc8725240e009c04680b5017e0e9411b801323ee1fba002c519026a04cc19a84ab0b0616f400285a68a330cd41798219219a290c28c8ddd047a02cc0098743097d1d1e5768be1183646dc48b47438ed213f451345198e860bcc1189207004a479428c4743866a0bcc8668219066208f43a18ddd016612fc0098a6b19ee1da23a1c2f3046208f41988335097a07649768a431ca214d4002874319a61d1a29ac2f30432084c19a8d59023614d254ac22d22e63c3a3c4c1c70f112a161b5876294d706240db894894d3140c1b645ab84ae188c2ac85aa94bf47c484185a494bb007400d85590aae095c20d853a94870624520c1bf0b4d28ce11b8a2691b7236c63e494b80fa289a03bcd2300ed25168d38304895b04d409984ac926b481c458cf5323551dfe2898cdc84ab0b3c1848ffb0efd07f67338133026a16f4167832d0662124c5fe8a33045207f412a88b1061613a463349338afa22c48d7891589d2134a475c5bd177200c23acc61d0c4639543ac830a916342542694895826a04cc392488581ea090243fc0bf1a2248ac0ad91ae902b08c4128477f859e0c141988e67065a3fc43bf480f90123e0c40e47f986ce08ac18247d18d9a1c6a3bfc3090eb331ec12045358b7a00c40d885350a76156412b44ad8eb2144c0188583095a3082101cd59002a160c7a982028eb30f0c0d885d28e4b16f42c191ab0452092a219c75508651b661679229082a0bcc10987f90d2715f472445e18a0614822e2c545222914f64a589871c7a262a293c6591c91146e2d38af90b460d9c39282a28a2305040ba89488993200440385a6898f2e145cc44338b7a2aca034c5e11b1a0fdc0344419839a17121fec58522fd0db61dd84a520610d2e2578ce485ab287429e429798421462121d2350881089e6ec9168840715cc17941db918a090c46641998772430428a4119842a12c410982191e99030628880c080db0cc4196836d00da04644428199099204fe09f8331097a0f1c0ed82f3043202ca0edc335065a16042bf82d3044d0666198832d023201b419a819905e2084c25e888506da13240ff823d1a5e22141b68c3d252a057c0658c1f05aa2dba0ccc11906620cb4442836d09920cc41968119110a0db419a81991fb2076c179857f05a6307c0658eb90696335a0edcfd90f4e01245df419980da12f408c8335065a0cc40cc82f30afe0b4c4994199a52a22141b692890a8e3ddc0a081db033210cc5af41dba512374c75c84d30afa307a0ccc54702724a54442836d16be184c7ee87f1088a106c52e41198232086417581db01660cc4196811903b601b436c836d04063e6c1fe81988407378c5ab83ec83330cc41968119040601b419a81db0db208641b68f9b08ce1c9c20c8433052e066220ccf8d07d204540af84d3005a429c8f6420386620cb41b68119066a084c56e821905d6076c05986d91f36080c1fec0f51f69080e198832d06da046419a821315ba086417581db016601b417886d91f361c9c0ff8203086622547cd8467066208c46e4829711ea0f6448942d58a02362a14bc5750ad623a4477854511d9080e56e8f8d0831076e25e806c823301b419a811904060bcc16982d5097a0f1c0ed8fd9009a3c8c124c4070881076e1968331066a01b410182f30b0212f436c81190afe0b4c1e3822706da205412482d507d20eb461e81db0331089e8fe8c1f086a0fea101c06d023207ee25e8ce483b73cdc0ed4199833224520edc80f1b12246a09fc335065a12f434983c6823301b4198832d06da0cd40ed855b03f60bcc10a858105aa1b6440a824904063f6411b823f027e077c27e81190fe2007422284d307da490c29383fd14920ed4113413f9fb20bcc16a83e9042a1b641b68297098e089c59f813f1229131e59f877e852f085436c836d19fa089e2ad8b9a840707ec17982d507d20cb41988335042a1b640ed836d0b02205412482d304063ddc61e84671bc64ac426988eb116243645a5875883f701b428d8331066a0cb41b6806d097a1b64101846705da04740ed9289027209742898f770492160c086848b093a0a8c20084c683b70cc4196836d066a076c17982150afe0b4c36c8c1f0176032c14b81d5069607ec7ec8cd683f7314c8e9824083b701b4198832d066a0bb425e851b0db20db410181db044e14e430e918703f5089e629845f0a2236d20edc36d0db2080c08e82272432116c0ed85110a663ddc27e81590c263e543bf871b1e261f442ba8805a0be23d23e8c8e9209623ba3bfc861198234ca3accf611591076e29b81db0c3a121407d824083b714dc30e81da8db3251449a8a41003e290a113c52d18a61584800822703f91a4e5de87d08ba7493c21e451b9f8e383210ac21505e514666ac84b0886713f4309441989fa1da20edcb1503b50ff61db8ac7077220145d885d3174d0fee75c84fe83b70ff4283824080db0cc4196833500da)) (q (ReplayFast.packedGroup 6 0x1409f9011066a2ef41f58331012e0b3c73382971ab207fc109821907660eb42c1852707f607f4280823b04620c148d38e0506e2033c15384870a7210040cc8f6f1192362c0ec87e912d22bf41568e2a83330cfc0ec87e91de2324a09fc097000a04d419a8bbd06620b3c1f5813f097a1b641358507023208ac10a850103321e9c17582f1115a2bdc7848af485e345ac37f82f1170e234c5b691b715850bc67868467088a3f7427f42eb957a2bf44668b81236e2d9a0ccc2eb0b0a06649018b310a2a0ee45548b1713722c620ccc11d06da472427f846705da06645f78ad5067a0bc21b6c11d060e0ce48c684ff08ce0bb40cc82f18b0a2fbc5e990ab17910bb62c2856d0aea1c6c1568f130a790bae17588b91a12280c58e42eb823a1d1c17691c90e5613fc06684670ac61dc41758be485db0c1c8c68371019a13fc2b1846705a60bae2c3856d20be0ab44c842d397ca0b2c2b5426b812e04d419a8005097a04fc6108bbd07d60cc41678e6703fe0864118823d07660c248d5830509d2055c28091a703aa02843b492951b162e5c4b48b9315fa0db42a28654812f09ac25f826b026a0b3c0029011112a04d4002826b2022004c6ee82cf066a0cc47338d5903fe08ec11885830612140427484d71b1607643f482eb1c4e025c59a8aaf16562d0c0bc82d2812f0ab404b899913222534712899e85d72bb461c8f15180a0b4e1ec8de4812f0ab404b426b800a04d416787f9097a337c57c83bf0026377419a826b1cce4a142838a2684d7084c10c823d1942289a101ccb1192a32b209ac335000a2ef403680131bba0cc409a85810afe0b4c17682eb23fa023c20a8a5f080a47bc29b84bf0a7e156467b85a706720dac7bb84ff00de3f6423382030ad609ac1dc83fe84d7244c96b88f48407080c13585850aea3d84591426b955e295458e826b1669080e10185851ec21c842ba865114ee2b5443c8bc884071d1c2b38f610e02161c3288a731c8e2f1209ac005026a005c6109011097a0f3209ac005040612fc1788133026a12ac666858285e301b425f92ed000a356429a8e491485080e0368005097a132425182f1250a4a2479982030b061ff422144a380da00142648a43066233dc25e92ed002637741798213043208f41d98ca10b56046c2be85370ab2169c1b580b901421da2218c3bf0881106e7b387f487f7055c91b8306874b08a4256425587b236fa101cfd907de013c1208ddb014107f6117894500f906c68e0855e827302d403e4005865a0012034c4d1217e160a002c00500da01a416781fd040606c409c821915f504e6034800500da0b3c0fe820303620cc412a8229045604e425f85130b0610c492d91c9129200820fec00500d20e9417881fd00da0cd41988255045624cc10a41fd80da124c3aa8bfd02660ecc0fe43a580d20014101c06d059e0cc47338213043208c4101891506110db63b48b9884071964688919c823301b4178825481830b3c73382130432080a034c00500da030408c806904e70b3c944836c80d300140368119059e04cc1288229043a04d40608331074a08dc25784bd0902076403487e90b0a22f489482730b7e1bac39691e7160a2bfc1db8b0a80d3156c03488c916aa3932139c1d904e622f488487e884e7390403488c882330304002806d059e0cc47338213043208c41848305234e34440e0820306e2033c24283fb097d030613982f1000a01b419a827302320b3c19880c1003600743ac84bf04aa08ac20d91ed0e56413a20dc4a30a722d5c20d44a396ae158a060c00500da09cc08c82cf066a0cc412a822b042a030408484bf060e10c68c6894906e109ce198800500da0b3c733821904620c24182827303820dc406782a70fd6497429c433f8b0a37e208cc00500da0cc41678119026604d443f8724842b08a41158c1e823301b419a8e67042608645368118812f11cc4cf40278afa143c1e584b0800b00140138097042906c66e781b11bb1085601380050662085425384bf1b9e376417681b0842b009c19884a7097e3afc35d8ab4804f00142188027059e08546ee8935090208dc0098cc5097d085601382cf000a0cfc7334027886212fc10a8331086204d46ee8481002612bc013894a842b10c425f8331086237740098481004e0854109823d144e47948fb82eb0ae5085619a833105e60b4c54a82150eae0904219cd370b4d10c600284bd08620b3c49a822904620db417944318662129a1b6c1390efd0cfe1188934800b0014176800518ee001416982cf066a16ac8f7857f066214dc52e80a919ee0042013c0b9072500161988335000a009c1b6811d23fe4a2409c91bf1bba12fc0098b731eb614442d18b5d0b0648142d384d50a7e086424586230802129c57c91ab0e5608d421988af144e119c27e9045067e2c8c5a38b2f169a0ee4586433f88621a44281895b165a2c4458f8ce3096a0cfc95f4431963a10c45958b43161e0ed4346919a886713542008013094610cc476891711c229a448e4433886611bc46f88dd11ae007c46c44a3897e13542008013144e119c27e843309462ebc91c44a397762f845da8789134d10ce2b386ff0b8633bc218c6ab0d36128c4c2843117510db600282f3042608645b98f5b0cb5009e0028027026604d42194027800a124c5fe82f31db63afa002c3310a32047400281391e66) (ReplayFast.packedGroup 6 0xcac1ab84bf06aa0b64311877f07060cac25f85bd031209047448f5d193a320c7a1801083e73aac2538310804f09ac17f9273046a08c411b832b19f60d5c1aa84bf05b207cc79f83330c46009c27b8189067e4a44574433f9ca245a471b8e09031e360a013cf3f066612fc19583770a4a1afc0fd84811ada4ba4013848103121d0c51388c9062107ce13582ff046a08c411b832b19f608741ab8355097e0b642b180d101a60cfc0f984f7083e0ddc211801d24ce1eba211c4230a2615bc2c191690956394227bc4930e8d107e1c2826a867f0ccc292835706aa03440698563067212fc16c832b06ee188c18886bf067e1d64186433f8a6e140425f8b95142e308c40a899d22ce13da135c26b047e08dc158838a84d70cfc1958333097e107c348870b05620c2c7e484d123fa032c06692d504d6350c800877f0c760fb46b6871b0696004238dc4b1144e1e9c5aa88c9195634c220fc32b066612fc1bb861d046208d438d838b0ab618ec79f8fed25020fb46ec92e90ade232451383ad083e13da2b7c2750621107e2c2856e867f0ccc25f832b067e1a4438582b106163f2406580cd04d61a3464e863b083d0cfe25f82d9065608d41c58f3f0e3642fc31d833f083d1c6e115823507163cfc2b18fed04620cac199861d097e0ddc292871b0a6e15fc8d792571e2e4724069824d06221bee8b48125142d0c467558e931ad2397a126cd791ad63524188824c836306c42d14519999e1bec1fa83f71df1085e10b8518902b162c748480997160f646124807870a496a3fec85310a11fe61d083eb074613423f7c3a11bc6461421e47eb823213fa25cc4db09711e262c3858913bd1d9e27a876720ed1dfe16c869104364084863477b8b0e16244ff44f795e6285c8b4812509ed1ca60dc875489ef2bbc6158c1d1232301c0e484f6833f3d5c0cf45238a46120219fc33f04e50ac6158870a8d97499c6d0455d9c864a0c3948d168a7746bc29d455982f247421ddc4bd101a00141dd85590aea417c2ae8b79219627822acc5850e421b843bd85590efd0eee1dd82b70aea417c5a98efc8abb15d482f8962856f0b6440682b70ab90eee16c880d056e203425e832b000a04ec16c8585078615741dd87210dc21dfc36586230c3a1c2a3bfc989131625844c383b312fd1b2e1e381ff040e4604523455d87860b6400286d90d96334400c80d1043615723bdc5c1140a28048bc892687773ce46c58503077507ee05e841103f62b0210acc9d042a3eec1204759882a392426a857d0b02350c40383068eab00847a9815a8e8f4ac4633463b86560b6400287250a2618ec346827306160cfc92c463b86660cac31d838b137e08d4182870b0d2247bc96a80cd24864b0231dcb911e7e3fb4211863b01724b0231dc3130c75009e1398c670282061400c80268e8712048f2929d02b6394446d91691c9638640c78d948b7b16f41394725a4ce37d238dc68d061646bc10a470ba31e449a2dec57d0b7a320a380cb950dfa308a2aec07d0ab91b6605e841108fa4b02365c15b19a21b2c06842b786560adc1c182351f92307a365c35521b51afe2be82150d2114d61dc85348d3723f446a88ef003e247a348c57d0b0246aa346cd4318cd129624684a51b1116ae2c285aa8cb3231c46588d50b76234a2e4d19d061616f66a184d28b77161478845ab88e64aca29ac3d90b223d1c35786ef0a6a168a028c0510e4d15ee1d08a3b088515ce239848887f7293c92643bb97560eec1fd456fa2123ce483c85c1040e26aa2b6d26d06cd15ae6a184d68abb08ac1204559840e40fa29ec055043514d629f922c8a4f345c72188092505027e04f801482332be408c4413888a110c20892c8878707447d541f39d1607cc18243ab849600c416e83c30aba104c7de83aa8a330dc492d451786c6354a288c08d20450b6601582d904520942283c08318ad12b67fa9016835706ac5fa8d9a835706ac0d78dc4894f039c06f8cba8947388c8f2857a8917140c2dd446b99220a8a203c0550d9604da202c49316e63c0a17dc50305f51006281917a87ff140c2a2852087f70edc5b443b38a061afa1d2c8dd11ce0ed446641db9b2e076a1b6c0f50909030616d80c0844306cc1104367800a357a1b0c0e51ac90d462c689d6867f06dc633430d98ce050455c42f1992e0fcc72c42ed85124622175c40716b50b4e06d8fea848f091c8a2853f23a909ce249827315650ac60dc830a852f0d4474542739b96134a135cfe723e239541c5423b882a494c6da80cd054508669108eb084270a1c1bc82b083fb10546308db5149e07ee22f92c083332f9c5e483d916d904fe0f180090e1504d677f81f482670da41b04119877e0d9c2d340c186d2055c1864097813a10e429c806d8ab2155c06840698b2a11ac7a84005865a025c03680c1000a01a425f4005859e0cd40028133074a0942060c06900da025c0029011018212fa034c09700da0cd41678f8b000a0cc425e81350ab604fc08e827303f64a2408c8069046a08dc57d848b009e1114221846709fa10044bb819903fa15d45a585c9164107f61768575169617245f541998ab6450c5a582d317c6257470d8ec4827f0b3c73382311162205209ac06d097a0b3c04b89350a3608c41398e6680db0cc404b851700d9025e04b813f097d025e002813f026a0b3c8088895026a))))) (q (q (q (ReplayFast.packedGroup 6 0x38dc7668edd1daa41147558a3f00be037401d807508960c0c70485cb1d86020c0d3424b897e076412583a107d60c046ec8e510385092e0ec81f30d1a09d416e41f383b212040e18311119232f46c180b782d238da04fc22b004e08dc11a8231013e499c1f5834b03e64b54395824b009e0ef405b830684971cac0ec827f08863f7c19781410ac2496c269824b0c26411446481d91cc64b6c3b8424ba2d2353a0f9c027045208dc11a8231013e0d2c93383eb02760764115843d088a289c027824b026e42741de8109021a0b54183852d0a660cbc94783711192068465e8eab1cbe411476a8dfb1dc200e47c3409f897e08c411b822903e6005604f801483e708d4118872507d6009c0ec8237045608a41e2824b00620ef416a8583065e4a3c158811b060607cc795801083e714940ec82f104ee253c18888c91d5638dc1bc81f2862331bc37d8f4f19790bc6220853304fd0b7672880fd919a1964467409b897e009c07e809a852f12045138dab0346076413ac48118de0bd46c88e5111b632ec7548e5d1b8604040d2862884d734340b383f31b7d085e1788e56842b117c2d141a38606169a07ec5a706c60cda054c7630a26482204dc0a9092616049398495046208d411b8027034608a41258493046208d411b822b078a03f425583c5084a124c2c092730afa016c04d821506360c7c92d8021019a068496a8563144e232465e8eab1dba3b84704805f0a0d08560ec81ab193a0c1c728855b04d60d7c8b48a271cc6116c13a88bc81fb1604939857d046a08dc115821504d6289c96a8755042d02a614b80fd05ae49cc87a8231046a08dc114802703b20c44312855b0a264a440d5801d1ca202a416e4311804e03f487a82d724e608c411a82370a1e068c34690df060d068e0ec848103860c4451388c9197a316c7558e5f1c6e411476e805f01be00e403a91291a860c0c7e891330b3a38240d18ec3010648fa188c1c303b21dd48808305856e39420e1c48111b645a476e41ab85ae350c77d40fd85ae49cc87a8231046a08dc1158229004e1c94289928f01fa06ac299834b0886013c2e941ab884a0b5c1a581c3009e3e7c3938f85213a293c513872b035623247078eab1dba3b846fd8c5683870d2c222846725aa1cac93e8307067233240ec8e6322521c046a740fda51e076487a850105ae49cc93684b107560eb407e831f03021c9c0e18d91119238da0e1c7e70fd106060ec801081fb03f40508439149e14e207ec0fd088214e40abc45f0ac503f62088f2101fa03441af81570302070a16ec48111b61ff47548dd51a590b5616d8f588563425492b4297804e0cda00ac05b00290976004904c827b39ec72f8ee11daa04f47664007997a38dc73d8ee11daa03740034027901a009a104c02b0032086a0e9ce7508aa39ea0b9c2850e31009e199817303a60d5c16c82970ab6009c25e813b06560824744823f046e1a44958825d1a9233541c281911aad0976425846b1d2909366c08d7b07e235f2104c32b004e05cc0e983570eaa0ce425e813b05b2082434892b104ba394425082b1049a0fb41f580bd003a028400842b1a0420e0c120425d870a074a104c17303a60d5c3aa83550672009c25e813b05fe49cc1c28e5109420824126c55b097a1dc45a5846b05ba2012104cd3f078d074e01381d3047e08dc1e1870a83a70cac16c817306660974013855b097a04ec17a81d30b920ac418291ef09fe119c10488291af241646b58d670e263522104c4bd0b0a08247218d1725664a0a104c3330775074e16c825d0ab604ec1bb82f5043a08c411a838b078613f43948807256209344148e431096345c941846b103a3c7c8cf8cbf1c160824070863882e7009c25e813b05b20cac188833906aa0d5c199862305aa05cc744823703a6327464182b79a8600420e9c4bd06660adc1e3813b065613f40e982dd105236046bd8d7d07e2107a16ec4bd0b0a15741dd4173804e0c4416c832b0666188c1ab835505ba1a441c38173067e105c268433f86660adc188835506ae0b64195862305ba0b5419f83870dda12f409d8189002111ae7218d170a8a4a0a1c3c2d90482086c64e801902b6320a19fc4bd06660adc1e3835706aa0ce419584fd070e074c5138241083e07fc29383ba85bb0c4416c832b0666188c16a821d05fe33ec118831106ae0d5425e813b06560adc1e382dd03a6394419f8a2708ce11ac414880511cd11ae25e83bb0d36076c211ce43012a4a0a19fc4bd10d22334462812f0775074e0e984fd01a2105c23542dd897a0adc1e3831106ae0ce409d832b03120cfc5138cff00b61afc16e433f897a0cac20f83bb0a4e0cfc68b441f96ce20a45c089e71de62af219fc4bd07761c24721850310290b7608d82dc862312f44f18333056e0f1c053833f046e0c4219fc70b05622522188c3330a4a12f409d832b06ee08ac11882350c3a0e2c16a84fd193a1afc51392e9235e0c446a184d3049a0b9c68b8b6309ce2d82135c55b16aa232477040278666009c1358357083e1d5418482c30ab60cac25f85bd03120ce421182bf070e08fc19f811d1f3e353c8b48a1705960b947b98c0a8847009c34884bf084613dc05e84a689ef01f43ab8aa6894f09ac1ab8f5d1d12009c20f875506120b6c19584bf0b7a06241aa80d100f604dc0084423897e1dfc120441f8666) (q (ReplayFast.packedGroup 6 0x9942928e4f1a7239aa1b8c03f034e39e406980bd056b1a7c23a842d06e100fe01f8fbd007e02f473e82b506e33c9473942b59cf6069c73c844f01a60fdc64d80f301d203c47368d151c42159421682b509e6460a01fc1a71cf2034c6388e7501e603a4078806508960fc47368d151c4239cc04083870bb200fc73e828906e23fda1e5cdef078b350c6d9403f9cf603c471081a9007d0ec61cd83ca870f013415a8425085239dc1cd8195079212bc6b342b59d3608f4727403f834e39e42258065056a39dc0748d15010203c471080f31cda034c11e8e4f007e09a41c385d7013206542128c811acd0e1e0698695050616bc73542b581d234540798e6d034e39e422580bd017610a41ca823d1c9e3a6c2eb8677081614942af41a781de03d468a8c9b070e3ac415a8e7d01ea03e471080ef1a2a03ec73680d3017a02ec2e585cd1fa219dc2ec83b106e206546b38e7b034e3c9c7398d050742157c1c68e770a4a10ac229840a834f326c02f803501021d440e984af00ae069c1148e711cd60f147278e9b084a06447a28fd31bdd0f161e384250436098404c43b1856a39f407c8e2101de34540ca8d671f7a39d41c380b907610f0e0c88dee8763172c73d800f0e5636ca1c3c0f5193603e471080b907610ad673d838701f639b414480f51936017c0778d15006a020407c8e2101a602e422c81a919d63f441de87511ffe03d407c80bd01720ad494c43bd993638841ddd02f07634a641d5c16907550e1e7938e7508ae03ec736828901ea326c02f80ef1a2a00d404080f91c42034c05c838719d63f447ff92cd25320eae3958d66870f03e47108371835239ea1b7c1951acd0dae7108c9b253205a40ac8d6683bb07040ee42e785ce231409289de82371fc475c86e71e2e046a13ac2751a890da63e8851e86bf166c38e4359856e165a0cfc1251e0e07240cf4357886a120425e83c686ab138463a90e0869712bc743433f8b0a1dea194c9d510ee0734512432389520f3218dc01b23f10c460428ea68617153c2054307800a009a05fc005017e009a178c38509fd02fe199832b017e0d541ac80c3011e158c56040bf800a009c0468025011e02fc0ad853a84a7398475682691a6106ae0498013174a06ac1298b8f1fc21cb48b58b9684a712f44698b6d1e12024a0d5cb9700262e940d58a6506822c0c19889ed04a644144b6425380262e940d58a6506820bc20d5c33906162b0c00982d7172e16145d28307028606ac25e868d171e024c5c3858d092212e20d5c2d7060e354c5cb8b6d065206ac002825313da410c4b6430b80262e9419e8b03066227b48a088d28607138404942f186662c0a177c6430d560bc2049c09305dd0bc6172857921dd024e5ba8b7700262df489982f1156e024c5bd8301867a1624604409395ee0bc455b82c716ee024c103833312c50bc60098b7d06562bdc5bb8b7b0a8a1d2c197896285df00144f042dd8b0a16244f34139802e04e216acc691a360fd468f42b78cea192c3308946856346c44e442a7995e01ca14cc51d08ae1c5a14bc285209909d658281c9167909ce65c8cbd0986321210dc1ed000a086a11dc12f1df907f611d81fc84bb10b47968d0e849702ec05c836a8453036496542118892109c38841f387e2458a0f8c32306dd003e2f68681096a1154007821e83873bfc0f841c18376169a0d1d1db11e5060600c8c7e827b46447f640fd85321692060c3ed07d602f491e40b39a5231ac1f98d2681531b2c1f5409f80be019465b409b9afa31cc1f98d7a812f41d46b9405580320b6c0594031850a097200ac8d5123e0f6447e4007800e004c00a803100ce377402a804900ae0904513806da332168a018c007002a169c1b48691097e0b6403680971d7e00c402691e50ca6481a04bc06d004e005428b81d91d12290c008406d802a145c01381d90d2212fc16c84b100da1aec01891e509a20614251801080631c949368031077a0b542b5830880db005434884bf05b2145c01384b100da014c04b92271ada09f4120409780a61c9401880c105aa0cdc13b809680db005428b8a43004e0602033d267026e0ef44b24007800e005401380671e86012493386f480cf12fc34881d91d1212c4026807d01721c2c8d382d7056e0c22003c027002a1a4403684bf03b2019c0038dab24ce026c04f821105de259204fc241013e12040e18a27119204f48228f29019a1caa04fc27b0826429a04dc2d90a7a09046ad870b0e5647647f840678d1a0c2c1848dd109a5001e033802703b20054348806d05b212fc0f9872524da00c41de918f0612070419791a706e2033c1538487000d019e01380150d2201b425f80670d1a259c641824121ea356c139406d943a0fb487a80cf019a0dc43854067804e076416c80150d2212fc0f9872524da15b40188241231e0a641fd82c101f6001e18888c9000d0056013809b00ce004c6ee8237046a08c414b8067046208d411b84bf1bba004c1148725002a0d2c2558a2701524b542d382ff0b46160c036852f24c5005625f8231046e0cbc1148015095202a43f98a43078a12a401883bd0346046a033c09f004e08c411a8237090208a40ec824b0276499c1f59101144e03f413a868d0276124c93381d904c2376408784d3208a0ec4027827f00ce3f547e991290596166c30942758902289c464832f197a) (ReplayFast.packedGroup 6 0x13c0c88d14801b001409d400b80de07146a19298800302d405c800100ea38840058d1501d2326c006816906d6359c167804f00cd00360058d1501d2326c02f80ed1cda39ec03a8e210352069c73c84f3022e1134000803f01a602e40c28e6b0132098480182130b9617442ea8e710c221a9c0f881cf001a37bc1558cda830b017c0d4844d25963f448014099801634540748c9b00be03b47368e7b00ea38840d481a71cf213cc22680010afe160406980bb03f2095c8fa83211bde39c404183790c19002e04c8d6700ea388408b80b90322002a04cc075032a388203ac0bd017202ec18980f71a2a39b40c28d67013201d4083c1931bdd02660c685db017202ec05e83131a2a03c464d8035022e069c73c80d3020e4bac04c8e731cee1094678418d830a359c05c80bb017a0c4c68a80f11936000401f8fd1205e05941148db2830b045c73d927b1bde06bc000818503de02e405d80bd0626345404080f1193600d407b8e6d034e39e473d844d007e405c3de85cd050e0a2414185d91ce239f4735829f0642095c298826125d639da0c2c0b9017602f41898d15010203c464d803501ee39b40d38e791cf6113401f80d31c9e405c3de82690b9a0a2414185d91cfa39ac975809906c239da08bc0010b02134c0d38e791cf6113400080b9022e37440c28e71064e0b5c0da8e6b031a345407480ed01d6326c7368e211bbe13cc1bc861106d632d20c6c001022e02e40c283271cd602146e88e71051a39ec0da824f193603c47108195031a359a127c1a71cf239ec226803f006a36e2114c1131c29063602482d081e7063c6f74075800215fc2c080bb04c209948fa8e6a801749f46f74003831e359a000c0bd0002000c1f68e74800702e405d80bd034e39e473d84f31c420c4c68a80f1193600d407b8e6d007e000c73b800b08e2063473e8289200a39e42168e731cda098413482651c9e39ac02c821a8017000c73b80b9017602f40d38e7909e638841898d15010203c464d805f01ee39b4226803f0016098413482651c9e39ac5178d391cfa1494144856518ae1c5427185550d49002e05c80bb017a069c73c84f31c420c4c68a80f1193600fc25686f88007069c73c84f31c4203dc73680b9017602f41898d1501e2326c226803f072a10a400192eb0bb6175c342867704b6136c2044003834e39e4214803f0176098413482651c9e39ac69c852508160b4c34c40019cf6000473a80031a2a03cc71080f100ea002c73b407581e2326c01a8075034e39e4226803f1a26063607b8e6d01e2326c0408065034e39e4226803f01a602f405c8425085a0d847398e6b07360a0c20e8525031a3edc3158ff719c206bc6d98af11bdd0636132828300ca093c7c981e11c9e14ac1698229035e06cc6f781111b6503ce0408065034e39e4226803f01a606a4079830f0bca1a7c12e847519361094214842d1cee39cc02683b081e701d40d38e79089a00fc15a8c9b01e639b414382831ce239ac18586a30d421a1434b85d9070e39dc1ca842904b63e8420484b51bde13046d9832503190e1e0d38e7906c23a6c72781ed200e0c941e14361884a10b47ea839b1ce50c2e01f81a71cf2034c23a84290b5e39da15ac1a900ea14fc0d38e79089a00fc06980bd18a2097435186c708ea1094214842d1cee39cc1cd8cf11faa1304146902b09d9097603781c5007e02e41c3407580ca069c73c844d007e034c73e80751cda03dc0798e211936097473b8395085211d46fe86a30d420d8434b830a84bb39f403a8e6d01e6326c07b8e2100ca00fc0d38e7901720ad412e800d0d460e1e7e883ba84bb01d473680f71c4206a40798c9b034e39e4226803f01a602f42a4854b04ba39cc1b086a30d8e11d42768425098233c21b0c03f01721a147e883e3205e0eac6d942b59c4202040d38e79007e02e418785cb077901d60408065034e39e4226803f01a60a2423d869f0d2a336c0d983ca8007000473a80651cf600fc0d38e7901da03ac7368e21000639dc04380751cfa0a242b2836080eb00fc0098a4e8007000c2ea86a700e9000e0018075807e069c73c80ed1cda11ec73e844d01a611d42128c7901d638840d480e9193602f42d78a4f1cd616646ef86c909da13041d38582800703ac71080e9193601940d38e79089a00fc069869f000603b47368289050639f4735853100ea09dc6d1407581d2326c0d38e7908720ad2000ce7b000201d41b8c3a11ced0b4e7e8901680eb069c73c844d007e02e403a86a30d423f4434b82d31cda03b407b80f3077a3452169c1a71cf20a1c1418e711cd60b4c9738e7285a7319426084c3029237ba15aca9f1ce501d601f81a71cf2034c23a8429084e345473980ed1cda0a241694001834e39e473d803f0002345407480ed01d6326c736807508f60e8473e8e77248e084473940759936017c71081a71cf2113401f80d30d3e000e0018cdb2532350c6f7400380be1a8c34f8fd1061e000c0394001834e39e473d844d007e034c05e8081000236cc03081b30d2a0ad2000c1a71cf239ec226803f01a602f405d80b5000238840788dad193639b401a80751a26175421686a71ce611ec169d2471cf9002e64d8035034e39e4226803f2421000604081a71cf239ec226803f01760dc433b830f00be00040058c9b01e639b41d08e7708520b4c205826104d2))) (q (q (ReplayFast.packedGroup 6 0x682001c0390005028e01c8d67032a3cac68a400f801e3454051810b1c41003e06d80a7086e39e40078e7307e2112c0518e2101ca109401c8d671cf613cc23a818f0d4637bc34281092109029e0518e2101c239e40078e730072359c00580011cf613cc0c785f3014e37bc64d83f7221e172c05581d11ce902ae73c800f015639ca03ac10900e903860518e2107420612051c0a31a2a038422d84372069038673c80db0016003c73981071936443c2ea86a70b961a047e880e100be028c68a8d0f01fe36cc70a81ef037200646f7808303a606bc73d41d38896003c739808f0002179414080d108c639f41888549051239ac0f98e6d084a029207fc0ff0016003c73981071936443c2e585ed022f087c73d40ff8072359c07f8101022d041e0518d150002385a051c0391ace041c04080391ace002c0f78db3020239ec0d980a3081e0a041d08e7503a612d47cb80d501b2326c0c6c23f1cd9028e0f78db31cf600e46b38101001e39cc0058e790146036e1d08e7481470fc4225821f096a17dc3458d76801f00e46b3800b014634541d08e75031a39e406d8195032638846f785f1193631c415385cb03de36cc0078e7a83df044470a418d8742116c0c640a380a6000421c80a283db09ec73641d7a03e01ca0c6c435030a40d4710418588b600040c68c9b090606142f98d14831b063473a80391ace002c03781a10b96065468a8f2b19fe1d4473d81d1801e36cc0d3c32f09d1068601c92cd1acd063601c8074830b042c27e8e20821700e41b74109896a0f12074c001011a00e46b3864508be388431a80f28157002c1b88057a21e4024108403b865a04ea01cc03b0072015c73984af073215ec8df405780ae00040558f0b193600e468a84f1001603a473c84fd1c4239ec0d481091cee114c1c8842b032237bc0c68cb50216061434c410b86ee042c73b8409081613040c5927d037e39c41bc8e6d20e20c7c39f418d8016183c0c2cfd11d6103a601d80011e16326c074844906e1015e02b8e7702130e8401d405780ae39e40008f0b193600ec22480e9230a39ca02bc0ab0072345401d84fd1c420cbc0c88def0742187c08583a3251900e600080ab1e16326c0058f9f24ee015c7278039021239e427e84371c4239ec73b827b04ee03740d48453010e39b473582831ffd0426233800124ee00ec95591850075015e00086f6807700040558f0b193613c473a803b1cf231c422580e101d239cc2578057084a11d40c286a280af03a473980e1015613c400580010d0646fc68a839b205e39dc2ea8429235100ee01d8e731e5634542578057015613f4710895f078500ee05584fd1c4239ec0d480011e16326c06e81d31cea0194278800b07e600ec03985cb0ba23f4400786111b6632d4084854702b634043a68af91ce217941a188d481d302ac278800b01d2443c8048710830b326c0058dec81d3000421280e8826f0b146228d54815712fc0558425026d02ae0558e79095e39cc0c2849f001600047858c9b0076443c2e6867b0e460f0473a839106e1061600083f71e16326a09bc4af1ce602ac73c849f0016000409b8e751e160e8464d8e7707ee00ec88784270722061209bc4af1ce602ac73c83f1026d061682985cc826f002c00088c301d310b493b8d148157000405584af01d238a4241845f1cf637648d687510b462322074c0ab0002116c24140ab884a127c00591ad095e326c739803b01d204dc73a87510e4619fc2ea902f00e6345406f80ab1cd904de22e81d906621c941f340e99ce646b464d80011c4203a43a8845d090d03a606e803b001601cc2e6867b0e460f0473a838d0c3d00fe002802702bd002e01f8e790016019e710800109fa4b540eb403f8002002c710803f01d2075201fc03f1d12019c73a800b1c4206e46d98e7b096a119c638809281d303a401f800b1c4200040e88137193606147ee8d351ace00640b2815b1b650616000800b1c4203a40e88600826f18047ec40e980ce39d4032803f0016388400081d703b206840db81bb06ee37bc73d8e71010603a47ec82b904c230fc73640e98016388400081d7037236cc0ec803f193605946b383331fb9019e01f8e89007e119c0058e21230a019c6b383a1087a49e2033cc9b001638840b28db31c2a00b41f5403f807e39cc09b80cd1e4a03a40338db31cf6119c73a8c71096a024a033c03f00ce39ca09bc00b1c4200040ea8001007e39cc0748db30eae326c0b28d67095e48ba074cd15001638848e48d43020e359a033c0010ead012e084834a807f345406d8001085a00fc1f883f71cea326c11e807d047e393c00e8e6d04d23a6c68285dd1cfa18fc14482b2807f345401f804b0552326c02f842d0082036c040800b1c4231440338a9f1a2617342ea8fd109e2176435386f908ee098480c870d1bfe06842e18e71247e15a2025c03f193639b468a82d3085a176c34c86a30df23a6c3eb826104ca393c73e8e6b03da28bc15082591cee14946ba403f9a2a00fc00e804b01d2393a08bce151b6503a6216804101b608fc7368e9b0bb6177c33e86a70fae39f46828e7508961c8c23a849f09e212fa04cc5f902e1019e2268e7a801700040058c9b00ce36cc0b18f0b1acd019e6a1806700eb03cc6b340678016326c024803f800201f2005c06f038a05a46b392990212002c6f78005026e) (ReplayFast.packedGroup 6 0xe4c16c8c770612196c118805a814b002c27f8215036213540068f5b2382169c05180d101de03d46ee83570ed2004a051c1bf03d247b2050c00b09fe085440081b0801b0284249800c814302844008f028143002c27f85a308be06c2005c0a1000a043c04691c10b461fc409d834b080a002c2af40a1814247042d385a321762be40468f5b014620042ab835d062631dc15185830b5e126c128823105e609fc19b40a3814242ec28d40a18b4e028c046859909e206ec05080bd01a603e407880eb049631dc0c18161097a168c6ee81b10026383c29284c910020cbc1e385830406234428c832d014a0c9429884d4814b06cc26080a5099e06f405380ab193e11343dc8d3d1952099442540ab837a13b436485e7050637dc16a81931add029e0d98455096a13b427586c705061a14654908507ea3292052cd1d09ca13b436386c50d923f4434b85e7050a0a0c3cc82d5195207ac2068c991d3a492465340a381ee169c050c1bb03aa02367ad808d014210bc2d340a18656028405c82a309fe1fe41988cd116e603bc07a8c7700260c3409d83c70b06133c3b440a1811a3d6c247408d8656033404684ff08b60a8a046c0cd06560a8c23183850b5102262a1835480eb3c047a84073800a014e43a805300af21dc43e886910f6015c4398473091221ba02bc4bd00ad019e2a283b300bf44c42b3405790d2015c43a405d815207648688e3080af15d4436400b8f8e124c75f800b09ad014e434887710f616140298f8110e5014e4378535097a21b2027c2e725060f648cb404792f615344bc4045800a26ea01cc8f11206239400f8900806f049c09289b08017013c84d40038016260c00183331635002e00289fd006e002c568403780060cac58d400f83763d72001c37717b600144fe8bd900062f5a005c75d040e2f5a001cb1b0b0a458469d92f10b7e1c8410386cd0dfe3d544c189eb0006002c1978ad08017082c1028503102e20643188b65075e04842d8861b209a2f0c2c88e828007161469d865722c2081c88e800315a20cec8f4818f1ed9000e1978982800300040228e788003003c73b80031ce6000464d800b07ee443c02b85cb0cee004c63292d11cf5000e8c28036800301140018e21001e00e46b3800b000217c47448d150fda10fc002886b032604bc6f788d7036e118427b40458006019a01bc0031c4200dc0dc8039000238540128115022600fc08d4037806e01140078e771cea011c2f78697104a130473d84c31bde000c71081b71562061a023ce751b6600e46b381010016045a01bcdb31cea003c73b80391ace002c64d803700a60174023825a80bb014c01c8d67193600dc0228db30202003c73b8e75072a114403280031c42021c0058c71207239f473d81b3043e16d42f785f703c21a5c345840b07ca149439f854f1f2e037c06a8e6d1a2a09c48464053a39636ca023c6870d163cf42ea80ad02a101160228e79084a000c2238e20808b10940078e770006388421484271a2a28e473940038002042c68a80451ce6000c21286828007042c68a800300be3a2464d40039cf6000c73c84f301ca003c73b84530352021c01c8d67008e17942dc8fa7031e37bc001810b1a2a0114739800100a6028473c80731b66017473e856503d901ce000810b1a2a01147398053034e0282023c10b1a2a011473980471b6601cc03a92471cfa0a241478e6d0f6a39aa03ac0030216345473a80751d1231c203ac00f1cee0e5434280031cf201d41ef40738006042c68a80451ce6014c0448e7b1cf213cc07281a9001e39dc01c8d670016000430786a3039e3cc40c782ab014237bc736827104f2044484082eb1b321342023c003021634540228e731cf639e427980e50352002c62880471cda01cc73e805d1f4e183c0e787b5051a3c7202ec0391ace04040228e731cf6002c02e40738502042c68a8001052a0a3c7388e6b04e20e0c16040478072359c08080451ce639ec0018e7909e603940078e7708a606a4043800b05da39f402384790d463e9c02ec21f248e39d2023c0391ace04040228e731cf6000c73c84f301ca06a400582ab039e491c3078e751f4e087a022c0030216345473d8e7909e6003c73b800b00ae326c1d692d2800700e46b380f30072359c0ca8d15000603740718c9b1cda09ec7ec40038072359c0ca8d15008e36cc74480030072359c0518e73008a003c73b8e7b08a606a4043800b1936017c2f28fd1210201cc26887510932187a023c0030072359c0078e771cf6114c0d480870016000408081951f2e345425a8e750c3e00b400e83a300ba4a32001c08d1936011c00080751cea187c140845d005203440018def021606fc68a8e71050e0a349118e6c80eb39ec01c8074811b01bc051808d1bc61d42046c0a30072359c7398e7b011a39d430f83a309620014173408d801602bc140800f1cee114c313808d0026055a046ce7d0a9206aa023c0af0072359c0518e73008a003c73b800b008e326c6f18e750ea2075a023c0471b660634000828705060a247388e6b1cfa02342e7404781620a040078e77014639cc1c880391ace011473d84530352021c0058101238e16d42f78697014e326c0858d15008e02ac7364047808e07840078e770472393c0f28e6b04e2029412c84250a4a102a055c28705060a247388e6b01d239f2053cf3d0ba2)) (q (ReplayFast.packedGroup 6 0x2bc03f808d0fba0cd419787a10f920cf40be875a811b01fc0418087011a0cbc0d087db0cbe1b04266408d8106020404281a70d86182c330819b1d1e071c197808c834f020c0438085099a0cd40d38d870f3d069e19787c482eb0cbc3e4416d80fe02bc0418087010206bc41b87e503960ea4248882e815f069c0b680af065e1f520b6c0af0016029c057807f065e1eec64786050d5a0312057c1a7015e05b40ba84bd108905d6002800b00ba05d4005800500ba04943b0416d815e020c040816d000a002c02e90b1000505b60d38083010220840dd865f0c12375c0b641bb834e379c0b640af834e02bc0418085191e180c32b8de7062e0ce42d3816d800a1eaa057c4c100fe020c0b68005015e1e520d3c1a7035f0cd419781af0106021464786030c16195c36d8e8f0f8a06de270910c835f01fc04187950f7602be6f3865f0c1202bc3a441a780fe020c04081a70fc20cbc19a87bb0f2a379c32f86091bae12f43ec41a7865e069c00683350f26020c0408d47097a1f020d3c083010a3a3c0d38083010a3a3c33087351c7a15c20d3c65f0c12069c19a87a8834f020c04088431bae12f440f41a180fe1eec6f383350f29067e2d0882683070204042826d0c5a19aa03fc18300fd067604180810e7a1e1420d8dd683070cc425e819d0f361d4c092817503050676198818d0c0e3d547b2819d025e3d020cec0530fea1e7a0c6c0830102375c0ce8185824e014a0c1c32b0f8105d67328de680ff05d40c1800500fe020c040808500a607240cd86030cae0cac3c98319059a009c3c84183830606140c6800500fe0cac01387ac831b060c0418081010a379c32e865f069a18246cf80af0ec90616040819f0656020404287451bce19741a68d9f0ec9060e041833306561cf43b98dc1015d05d60ba83330f1905d6002805d010202140ba8761024a09ba0bac207107905b63ee87e500161f820b0c7030715054600b863c80eb01d402e414d8be24982090c3a10c3e10fa08dc0bb1ff1031e18a80c70005045e2398cf2806f00dc432411386ba169a03ac631001901a635b8075098a01a207ec29b01f904460e08fcc821f370c09e8da4807700ec0ba410b8382477a079c0f3109e072c42d40f3838e2562072c0e50b4d022627080890f6e0224212847109e213842408c5e8113042407984e10b1a02242c2916b0b3a1b442a19111123502260558c3708e60222079c0f30212042c3689111122616144dc89028217042435e916b1fe6305a079c0f30b321a4c0fe41098b7615cc05540f382122d6489c87330dae4444079410989c211cc2b984f50da245ac5db40f9800a2802062c8a51152023400680c5115603e406288ab011a003407b810788e61d9a07cc4e1113d0236451808d000a014c07b80f9040e3ce41dc84bd113903e601c88a8811b226c07b88a3020e03e4386808d1151041e44d88a722a2228a062c0f901ee031444e87211eca227c83088a2818b031425e800c81f3162403940c5914622a42c28f8101ed019e0028006807303e40628333065e019c19780f70672002c2c484bd0072165c2ba86610ab22272062c0f90b4e0ccc197806781ee1fbc25e869b00ce229484488e880cf162c033889f060222ca033c0a520ee15141ec80c500ce139c76b83ad0772119c2ad8f4b11c903fe052904a81f3215c07b84bd10aa03e437286b120c103e61dc8d8910bd03de0d580f381e60ccc428832b11320cc402982c70156485c46740f3915a03cc00988d5000a014c2c4917f119d03ce45680f310a20ab40028053002603dc44c888305ae23540558207101e233a07bc8d510a222b44d78207015503ce441800500a61d3c1978899058e001c25e91cd118902b62df872d0cda1c8432883411f9e0df415780ac81d71ac438340e9873a0c8a070c0cd01c103960df81f081c3033c67340df8b2a053206dc2691b6102be092910a815702bc57e833113ce0cac55e82c71ee202bc57e833113ce322c0558a61015e2bf419887ff016312f400340ab816202ac5cc84bd06062e2a058cb67015e2bf419889e7058a4732055c0b101562af2058c0af15fa0cc44f38b991ef21cb43218f07119902be00289e705ba2e6439085bf0b2e3d5433686610156251c55e40ad858a422c7098ef71e9211640d4882c81570cac57e8b9903560cbc4b4800505ba19542a28b92811b170c34e86e310160edc280824680bb0234199805d1449029e197800c814b140c2a2872d0e5e1cc436f86e10b86362474f83f10acd017651185851e6e27944e88d890772000c50583d900b902862c98545014102364f284bf011a1e940038ddd144a282c1ec8053136a028e97690fc811b27945128a0b07b2288c2818a29011a28ac2a2907f201a285c94789f281430d042cf408d945217045128a2322f224aa006cabb15ca001400687cd000d0036573800d16d6000a006c005001a2712010cd890dbe1bfc36e8f130a8a412c04a90771ac20d242b4400d9142008456c8a450296462c170859515763c1c09291570c82192400681c50c9a17f42a384af24ce0bf40b68d0d04d608741fb861f199500868c588a1148a2b6419c901d0c9e190c783400d9142291456c814b1a823e342d38d8318ce2bac2738ade8017002c04684ff001a12f47ad8215036202842d380a323820efc06880f5014a0f1c0778021063a) (ReplayFast.packedGroup 6 0x2b202ac00500260394005818d00aa02644fc8ddd01f20f6419780051382002c521821281330394002805504c2028c009833f0f86377409e83f3024a071c2df8098827b001409d81251af9028e476803903b64bc44744055800a0ddc00980e51bba04f40a1878302ea081c4c48055078e25c4763405581ca261c281800b031a204c4bf8ddd000a00e4051893b15f2046402a872b109635f202ac591000a0cfc02a8dbf02ca0b0c78c40a385ea028a0bac00506ee281449380f9055a140c7d28ea50a2a08fc21980fb075a289a09ec005027a27e41ec80f882873774009800b000a396411e85f5041243b47ce81c30136289c708811101660654731413d833205d470f40e581ca08445f040e597c200145ee833f002604f46ee814301ca2ea423792a681cb004c5e283d911ce36fc40d800b179a046402a816505ae0394569821382f2380a0b2c013240e08dc65b8a2702ca4a146be405580260b6c02a8a330611050e0058bcd17ba004c5e2849107b21644002833f02861ad425d413d94e6004c4738bdd178a377409e42118006004c002833f1f01080e7838ef5022d06ee286850b051606ea09ac135152907f67fe86d0810b1cec04282631a4107e615e848e83e7014c09389f083e30d2c72d40ff980603fc5e381d38aea024a0e8c35f1ec103fe07f8005105602c207fc005141e2a041628f71024a23da071d08b1c2611641a082c50cea192c0fb837b06fa43247a480e30352074a052c0a5163d039e073844d0379029658e80a5164a44b40528b2501fe07441b181f083a30294592800513962c8c2c28aa9058e2bd40e8800b162e342495c41f1814a169c59240a5814a2bd20f7c58b0a8a140c37186ef10820a5c29040a59646029483b800513962c5c1ec84e716321fe409d8eb71af903fe5268b1f163a03fc1978953000a433c4e540ff83de2c7458f8af516462aa407f8b25000a002c52189cb163205e409d8eb71a9103fe28280fe83df2bd45918003163a2c7c0f785ab164907be2788af50006001495a8f8083db2f442a18bd283a337a400140ad83a2185a03fc07f015907ae03f829883d301fc87d41e580fe08820f0c07f0c41077603f8f9883af01fc31b41d380fe20b2064c07f0191054e03f8152828b01fc0a241d180fe16c20e7c07f0b5906fe03f85e6837b01fc2f441bb80fe16da0d7c07f0b65069e565800c83430494318832f1589067e89289f6833b13742738a7c8337081c8134197a0523bfc12f418d8b32007a0c1c01f02da2cd20bec5290b4505b600f8901015e021c00f8bf3101a305c6ee8a89027b4bb487f410f9836007e00f80db027a2f4a00fc01f01b604f4002810f0b0a1c847aa89fb065e2b3c4388630827b15d4057410f810e0014087813d12520ab40438005015e0ee47d28d89143504f60578087021e0ee409e816d0dca1ac47a3898c82db02bc1dc8d89133504f605783b92376021a087c00513f605d44c0401f81b604f4002801f13f626042008bce803f02bc002810f02da286c00f8a0882db02bc0b683ce821f043c057416d815e081c4cd801f131904f606d8333015e2c6459b801f164d043e478801f1205036e09e810f02da036c08784bd11fe16147be80ae82db0ccc45a413d827a043c0b6885882eb0ab481d874b0cda4bba0b6c2070b0a1f3c481413d81b612f4043800500ba02bc2c28f80821f021c05780db097a05f40c1806725da377409e810f164e294487f8b36827b2fc454390ff1821043e06d80af010e12f40be818300ce4bb46ee8473039a043c09e816d02e904f6769813d1c61060e04380af016a030c3ef883303ba121c0e690a882fb021c4068087097a036c057858502fa3e045f8417d810e4bb425e80af02fa2a1c0a58ddd04aa30420bec0af1f02021a0bac585015e352c5f8416d82960f6454540db906a12f4033890517ee12f45468005143e0c5460940af8026021e0578bd5010e3072057c005144220e425e8067097a30544838bf9062a2a3a046c12b05dd021e04380051441021e5c483b90475021639d8dd504ce394a010c07f0041020e8e6857920b902061eb83dd012501fe03f80830e92021c3bb8081010a00143ca81250c5e1f8a041c08701060234002876e811b020c043808d0f1a323c30586db03961e3c3be847309f502360418087097a06743c04083815e1dac00287a9038e02340418081024a065c30386091eaa19cc174884301b644aa057c08d010202141368633069a18243388c8f0f2e1d82046c0830102021404680af0ed609b431986091bae12f43a940af811a020404281c7024a060c3178846811b001402981c703061ea2043c16d000a02bc03f817d010e20c43ee8c8f0c06195c0ba408780fe05b40418081010e1f843ed84db0922208c0e48748810f02340b68083010e02040c6882709220ea40e38760831b323c0e586090ce61fda0bec083010e02043d0879500ba1e7c0e58491075105b625e8083010e05b43018f630cae05f438f84cb092220420bec005015e1e840bacde702e905b6002816d00fe020c04087951bae1f620b6c005010602040cd818d038e1d4a046c08d00fe1f9405788370106021c040882f09220ea40e3876c811b05b404680af106201fc3f0808302fa003419e819e82fb05b404680af010620c4043817d099a209a0bec16d011a0cb43e9805c811b)))) (q (q (q (ReplayFast.packedGroup 6 0x37740e18013013a0cbc5218768813b00141e381811f5e0cbc66f811905bd01666ee805504fa015400584bd0386004c51383c700b206041244055813a0aec04e80d104f60152068c0c3019a169c0be84ff05e21fc202ac013097a015400b802902720f9c66f83c9090a289a02ac0fd01a2044c0fc8af909fe119c242857b047e4bb413080ef075a001425e813b084a004c005801f1ca2015401c8cf519aa1abc10c8da681df001425e813b25da004c1308e510072026a04ec00b013a09fc8e084bd01de3e24197819681df144404e827f01ee12f42d185a7001603bc1c0813309fe0d948418485026a110c3ab824081ef03dc07a80f109fd015625e8055014903de25e809d0016377407b83c708fe49a42d140f7813a12f4009827f0016289c27e85a70292001409d876881df03441bf915c813b027425e80eb00263a241e38ddd144d0276288809d066603bc0e081d481df3a2425e800b04821fac09a403980a612f441480391c8503ae07782150909039e41480372506433c42540db965e004c06d8b291656161438786d7022e22ca06dc013000a273459588b301ce255410383cf01b5039e07f88b300262cac1978aab097a02941dc812b1f72362206dc4bd01490326395815b092e12c205fd0f706cd02be06781fa815b289c0094093891a161c0758d9c81131624044407588de004a00fc0751202007c25e807511ca0014029823b011b0ee40094075802602b40e3801f015a02bc25e809300ea029404686eb1672060c59a83b3166d02be03a81c7164d02b6049801f097a0494002813b00ea355c3f89037015a31cc2f881df0e720932056c06f1f8a3c946374093800a007c50484bd1e1227ea044c0c90209021e8098244803f024c056801f000a287c57180751672072c2c48eb5021d007e00f818300ea024c00f80ad155a0224593401f815a024c002801f138628240448087031a286200fc0ad0126007c05f80af08e6072c93a40bf8b12072c75a8ae0803f072c2c4801f1eda004c23981d0815b024c03a8005166601740068c0f1826007c09e8c10812702b460780ad0126304c03a8b33000a017403f801e815b024c03a8005017e273c0e580ad22d62862056c66d015a0df205fc075017e447409288b4817f3dec056c3390682169c0434093812601d400289b314a22a1c546858902ee0cbc49e4093812601d405680bf065e255a05fc093017e02b41978996817f02fc85d8093015a072c2c48087065e26648b58f6d0dd60ce46a9899b043a162c1ff40bf800a024c056832f125102b603a8005015a01744e781cb0cd619c42e1911b002502b603a858922ca2cd40bb8c0e812701d459c8c130396001450f85892176308c3d9407580ea02b425f40758126004c05f80ad0656036c40680e7010e162400281251a962fc403a8c11181e191c37783b281cf20d403340db920a23fc06288f11202022406d40bf812600143d18026815b12f40568093065612f4009816d0b32039c05f855b000a04ec0928d85004e30640f691bd0f95039e0028057120203148de88e48127039c04984bd015a29ec5e0914f11e1039e04984bd015a16240738a7111ca3cd478340e78126123425e905d015b001402989fb1e122822055c5750025024e0558093010e4bb40c68901010e06345448087031a004c0a58c171bba0952055c013000a282453d8bf111e2080c5fb4093800a024c05589b300a6052c6f0832b138502ae04980ab024a13840098903020e2412055c0ab223a2222055c1fd2221024e002805d150e23fc1628f070c821934055832b0019017e07a820c802700140b2801301ce03dc04984bd09e2017c17386310c921ac43fa80ac815716341a38f688027004c195805f157d004e02f8aff0026059402f8589015645944b5832f06b22afa009c05f00262e7a0b2c05f13d1039e002805f13d2017c073816515fe200c18341658156017c0b28abf22ca0cbc4b54165802605942c4805f173e0cf404991331f85059602f8b8c81cf017c53180e715fe02ac2c28013173e00144f481058b7e165c39680e281cf0cc404980f700be27a453183151719017e07380130156017c961864b000a27bc0d080f681cf039c0558585020a06ac2a2858b00be00142e3832f0561039e0558585035615142c5805f04c21f3c69d916b2566171c2ce82050d9a1bfc0da85e10ad2018c148819901ce01fc7c88222820b0ccc02fc0ab002605d402f840112dd017e055819f0ef205d40b285850b7e1c3437f872d019206ac02f85450ad2412c4f582af03de0d147c881bc819316142cb864b0b7e1cb4327858b0a061cdc8458d55068239a47098f6d1f9e04142a9855102c612cc064419f815610040bac165000a004c4f7892322d61bfc2e281aa82cb004c0b2833102ea27bc2c5819f0f12277c055850322d61c3c37586ff0d62075c4ee8d8b25e207fc1d681ab0a8a4acc2b485e108ce0aa410e91030481075e85c8092833f0594049833102ea12f402e801313de02ac2dd81aa82eb02ac0d581750ef2004c4b78589033315142c587210b8e45ac7b0859d0dc21bfc0da85e10ad20a440eb4175880202aa0b2c9510156001420089c88287445c78e405f8a0615142c5814320fe147c226805e8287112c22a9050827b38f415b8734815b2e3425e8b688147067c02e407f8b1245fc03f4099850a) (ReplayFast.packedGroup 6 0x4bb402e898f017624fa022c99f125a250418a899080430eb4013878b13422694010893e804f04346c080b31cde477471a816900d5006e00884bd101a02bc00d81250089006e42f885d10ae216c2dd88628023003c1d68331097a0044195880d015e006c0518053018a162417180468037006c0138052815f003c8c284af1b0235f41838117027231ca022c00f095e0cc425e805d021a02cc6a1818a80230044198800f230a0eb425e80af019203840228a3514260724068814b1c6239bc6df40e181c22a7418a8c0481c3049471f40c980ba2a5c6e68c288177052c63640b39b0205340be40af8022028e198800f230a12bc1d684bd014604946c08d7d1c7e04344048bfa814701740e4810d00ab137c27d401b824a017451e8a131ed628c2008c00f0662014c1d6801b004e0cac062800f0662014c8c284af097a015448488f512260434068801080ab003c1d682e2808f242447a89131e222462013c589122e3cdc1f0401b897a003c2f88b91095202fc1c4824103ea08b2008cd8f1a7a0654722400f866212f401381391d1208fc11e83330656001c007809b00f613dc18d8fc7235a02e44df8623088a0504042801b008e004446d4047816601d44d1401b9c6a381c0c88d2c802324e44928975062a25ca007c4bd004e0cac199823f018208f47448055096215f424a8497020e003c1c58f3f172230cc0ef82a50b4e006c2c78c1f0ac6095c3f68199010a011c4be400f9d12003c00840558662009c19584bd0272001c744811d24ce3c2c7e391ad017602e44df844502160dd40c180a302ed009e19884bd02a201ec0f78c3309024b5466c80c9004e39440298589015e0cac2d180c50a7e0b1c0778054815f12f40ea832b097a30cc05792c902c2121a057c0c50662014c25e848118660ccc07080af07160aa411a88f902f5015648b88fb123a07c40bc850300a907c689e890e83df0cc405480ac83cf101c075824082a30cc493383eb097a054461980ac82a30cc40a8830706620ccc203926707d60c6c25e81e7057e0fbc29180ac83db17ac0b641e7a52e0e2a0dad119090106667678edf026a3b5a017c199005d03be0da890b11e6034424889090a0603ba0bdc88d112221340bd884d040e22320edd1851bc63aec0898ec083ab07548ca891083ab139c0ea419984e604640cc41d797f629f460083fd17fd075626e88f283a31a3c6f54087858e021a0e1c10d09dd07066c1872b208906d60868f6083633d1c33781ab81a2004a0d3c117186a35f20d0c177033f09cc08b81999daa380c2618ed0832f03fc2738b008327035c6bd418d9d76046475e4159996605640898117019a3aec7928ebc82b338b4659861302d205646bc418b9a5a381c0c98d808147069c84380a283133b2c65d81191da5061e08685668307118c2c74087a5e2021c961417782ee3b620b9ccbf1d9e046476b40e783b60e9206bcc73023235f200cc4bd000a039c1bb813b003235ec06b8d8109fa378c6c183331aae35f422a81a900ca04646398fd9047e08f411b8cd51ae6358c0b9800081af04d40898d7d018231ca00cc4bd000a04ec07383c7230a35f406b8d81022e31cc00c875681af12f40c083c701ce001409d837709e213f48168f2b1b06355c6398cd519be035c0d48caf060e07c40f340e7800a12f400592831a2e060c01b832b10ce039c1a3805324ca1ec43978651255e486a073c4bd0666060c00280e68307001425e8741060d0246046809082fb370c0b18e3482ef3b742618e0682eb0dcc616848682db026c03b401387f2004a0b2c3d3002505261e88012827b0f54009413587e2004a099c469002504661f98012822f0fd4009411387ee004a087c3af002504362398012821713040c441078982062a00fc4d3003d041626a801e81fb136400f40f7882a007a07ac00b021503be2c8867881d707d454a40d187b2004a059c46d002502761a083508137124c00f407b9d7e007a03bc4d1003d016e633801e80b30ed4009405589223dd42c88f5e80a3162485b402f9d9a3b242618e0080333a2403d82430889002e2d3801905e2006427f800b097a00bc09a85a31f7a169c00c801300aa00146ff8051144e03c464340518be209040e19020805f168c017857f1f7a006400984bd05b2014411b8a27073e0f1c289852d14950146017857f15f212f418492070e560604028402f8b4e006425e80550016001401782d90302408403b84ff05fe17c46ff8240805f001425e80190b4600bc028c0190026169c2d18fbd144e3a2402a90bb000a12f4126823d047e0144042884a80a3187434891f0805f004c848810d1a0a3a1c8f08a26803312f4002813b0b46117c8e085a700aa001400c813906da03d41df83530139006627e85a300aa3ef401785a700a2004c00c802d003a1c9c02c876880a3117c07d835320e100662d1845f000a015425e8fbd005e06c48e085a70026002c5bf809b0e82212c0688019093a0144120805b026a0464075405180a202cc1328ca31f760c8492040d18e4e02cc13282691946086c10b402f8b4e12f402a800b1e4200bc0058f2100aa364c2d1845f2382169c25e8005078e0f3423f801708620d6c04ec365066d00be2d1845f005e00a4016801d073a0e7c1e381b1246623aa02cc00b1482061a02ac055047a12f4002805500b213f413e813b0016)) (q (ReplayFast.packedGroup 6 0x36c54188fb15b61c145ff40e5811a0164072400f801e0e4a0a6c00f02e9051600782f68283003c13a4111801e044207ac00f01e904b6007903681e7003c079411d801e0ca208cc00f150904560078d5a8217003c6164107801e3ada082c00f2251040e007837281ef003c19b40f1801e2cf2077c00f1689036e00780da814b003c05240e5801e2c3a070c00f168d034e0078b3a819f003c16040c9801e0762063c00f117102f600788be8177003c45b40b9801e230205bc00f13a902be00789d28153003c4ed4083801e22ea040c00f168501f60078b4c80e3003c52b4055801e2202025c00f14b101260078a52807b003c52d403b801e2d22019c00f169d007e0078b40803b003c5b8400980663b2c00f80091b020074002804f230a3b4a019c033003e00246c0801d000a003c72180531d6e002c073882908d61d2c01c4033897e007e00f8ed3097a0074019803d01a200ec485403d803a23cc01dc1c500a900ce007801f1da612f400e8e350346034413a401f874212f400e8ddd044e3b72004c0051b563b2c004801d07423b741f684650b46007c25e8226803f10f40734009823a001400e805318b236ac0568e89047a08fc69682371cba3aa40008009223a0a5a00ec005003a007c9308033074236ac0c44033806638d400f801d24c200f425e803b02ee041201ec00f0066076471a401f801e00cc71a81b91a86056c08a87fb003a007c0bb83a103020622019c005003a32ec0b48a671b02012c05683a11a861cac0bb80cd00b642441f3401d800a0074019817d1b0200f425e813a807b0074019817d1b0201243798ea91d1234b478580d31b86316425f84af1d96010411b823d0182000472e8ed303c608941428009071e02040a28222806701c400280331b02350c70381031d1212fc8ee8d2d00160bd401e8d171c8608dc11e80c12506000472e8ed302ca078437e4071897a04e403391dc80671cac05c8f0a803b007417a8c59243e3a2411b823f1cba34b400080311d5100760788e6f243e3c2c744807d0eae370c72e8d81003a00cc765806102023b740d9807107d63b4a038c38f08aa08dc11f80011d524ba40f1828503b901ae06680bd019e07b201ace31191204647174011800a0174008808300a100460078b41001e07640078011225201ac48f8c31004604346068315154a21240034023824a13ec20c8023053a1b4436986cf050e06b430286430bf641ec783922505d20b94164863102de05c40b580d9006a0d3c13485770af2199433186671f4e18540d785ff0bb206fc0aa820f021e05241cb817f08063a6a035c00f225200440548e3100ca00540688081024a3034600810d09f61064011829d0da20aac15781ad0c8606f478386310cd100460088053015e071c0388a15146e0344035800f0ff501c600780af0016076402981c71bba02dc5098071146902de005805d021a37cc20c86d50672170c2d2853f0016061c02e40af801e014c00880db13b6002c02e81d90392275404fcddd00e30344718406b815238c2008c4bd00ba01ac2708071039606dc368801122d628c2008c01122ea28b2038c00f09c2276400889d480d7003c02e80db0396017490e84fb0da245ac5064051801e0294035809f0146000c038878700a200144d84051801e000c05281cb00a101c605780050146000c04f806b01ca01c45028a77018e23b2057c00f0146000c0028a070b1202940e581c317dd028e04f806b0112002c0028a0714f2003c05286e911dd0226035858d013e001419f808914ee29d453980d10a8a140c1b4408980d6027c00280af01462f8400780890149028e007806b013e001405180ae81670d040688d610a8a028417c872d0e5e49bc03186430dc235549128e9f025a140c0dd40af801e02944d88a05140227fc0688d610a063232051c07f0149027e00780a5000a028c04f8a051c8623b45f08be7080249544c4832f15a9027e00780a3013e001409d806b014a02cc04b89ff015e2802059c8e711d202be8b5850301a23aca051c00f000a027c09d800b014a2fbc503809711dd027e00780a50006072c0078005027607646ab8741000d025e007800b038e04946ab8eb90fe213f42b183ed1b02025c11f801280d72f14002800f014a01ac001800b179627e44718125038e4594889897f065e2b32035c06b17962f24038c585021a4a9a035c00f014a072c2c28bc922d61b4437f8f6d021a44bc27c4047801e02945e48a6f00fe27e2022c08d1421010e8c28de31af6044c6c0403f81ee3e240da40278b26150428480d10cf100862c5858d01fd00660e080b71979003e0078019097d006e08684db0b2203446d484b6802731cc08b8d7c802304343b3400f801e46140088e891e560ccc3ba875f087202e41958043034205b2008c333001e00448168f27013e12bc2548331097a30cc24092d506560d5c2129011007e394402980bf002632246ab8da51c6238746838e33195e04047588219072a172c10081ce802739440098c73032a31aa009ccaf0f7e01c42e58677002635f466a8d7f032220940858d488027063c0ca8cf91a5234ac085882480230cc40088013003602bc4308125125d006e4308331097a250c4c989a3062a24ba009c0110036003c1d684bd0042217c42e885710b6034408681d10025008600784af066212f40228021004e) (ReplayFast.packedGroup 6 0x4600183e9005a05740af80cd07ce39bc2a392ed1f1a0044120832f04fa00660a28cd6802300141048240801f068407e400da3ba000e01b800d0006003c2cc80ff0022036c0e98c0514fe151408683410012046c0a681571d8900460eb80da801f00dc006800300420014007833f0032004402e816b010a0b1424680d1012202141628c29107601442a280a10262048c93781bb0cf1004600c84e100220424068879d096e023435c8a9d0e66441a008c01118722a64086809c80231234002808d1e8e38ec35486b3021a05a40088aa08033006c00c807d0102023471d401989c20424068801901c1006e078804501a50066046879c80233c4c24580e2800700342cc800f006e02940018021000a0cfc023807f09c2042485a8a76801f003401b8005001e014c00c801101fe020c3c3890a80230064008891711ea042448440118042004400d890f016623ca00dc3410f0e23ec08691c48033224c443888d111e16ec445401181b6020c05e85bb0175003e01b80c9001a166401b800f002246b4816807b003238dc273819d01b60d040a68e2c8033003c00891ad1d12006467481951a8100660068599006e003c008902d235a01ec0608163188e360c11b805f02de065c0a681608023002400780c11d1200342cc8237047e08f400092e90022006400f801b1896389c7178d071c3a1d5c09f8a4f1c71007e7448c491b7a33a46db8daf0eae04fc5278dc68037002422580c11d12058c00d8c551d46349c6bd8e57027e3c2c52781988037069406084af0eae311c6b98d6302de293c08191d703d100666df8ec71c6212bc0b18d7c8023018c09a8dbf1c6234a47528e59034a10b4020828504d218640998688801f001400685991ca236ac91c800f001202b408983ed1f7a32f465f810b0b360562007cde3000a39446d5800d0b3200dc96a811b029a055c07c82cb0b360062006c033006e0044002801b003e008c00680091866009c08d800f065e022401e8e5100a6221c47a90cf10ad00f600284ab03cd003e01b8011000a006c00f8023001a002496a800e801b487401e810d17f629f447985030336263c19786f1001900f65418c0511f6140c0cd8993065e04940a84033806e12fa013c05f0b45008e008801f006e008c064809e804700dc25f80230022006c0028053003e03446ee8dbf0b2206940138d7d020206546948e89196e4b342e585ed029e42b40e585030336021c05380f2804f00dc25f80230022015c6ee80051b5612ac0758033015a4b540368241004e003a019c0051b563a2421040238022377400f80d1003600dc00284bf1b7e01840a3814b0046027c0b181cd02ce35f402e8a91196e36ac86e8237047e3b1c105820500023a940878098804703d40888cb7001202b425781a68023007c00d8037002200fc0e6802301a200cc0088aa5021a00246f18c331c61008e01b801b007e00f400881cd181a0434011403f91fa00dc008801f01a2248402b810d00121fbc61981051c6100f600f801b006e00144de8053002200140e68a15006703440a58dbf1b4a3cfc1f6401f803600dc00f8073111e242c48e8913021a16244e3885f065e050480580c4803f00dc00f8aa301fe00440028315146d007e00d80ff007a007c01b8c25153230e40e6814b021a00ca01ec005006e26dc08e8169029600ce6d281110011007e2c28ddd01fe00dc00f883f185e2a4c0a582c51b7e3dc48b092c30286052409e811f025208140fb82ab055e037c0ee401fa2d61ab200dc0db003e015405c8083006e001400d80bb00a602f4063810d001200fc1d6803d006500fe0d58fd71b1100f617d84db257900ce01b811b25aa026c035803301d604640aa8027865e02fa00dc005067e0294246804501a60384057801b021a0b1400481b1075a00cc01380ee806700fc240401f806e007c0388049007a012c0868ddd01a2002461981c91c61007e00280370296007c6ee8dbf01a203c418a80b6803f00140a58c490066007c054803b058a140c0348093014a026c06880771b7d022607d80ce810b02ac54840578902236c0044051952241f45fd403780a2002c01b80c107da042c0ed8cb2806f12f400280d90016345c0288037010a015c0978088810b001425e813b0016225c61e8103255100de25e800501b200dc941800b1a2e01440428001026e041c28e8dbb1b8e042c6274137801604da042ce89000a178c1178233010a09fc42541379d123af46948103255206547184107a506013c068851d02c6354406d40d980a2001425e813b001635e46a0810b02060fb49548d7d1aae06940838e89047a08fc11b8cd51ac635cc00080d9189e078c0f58d84820f001425e813b00a235e400581032552355c08583ed1afa3504009819318e6394400480dd00ae00547958d83195e12d406d80ff110e04dc0b281e480a3001425e80510276002c0838d4102de31cc0218005001612f4083813b00a235040b78c731afa064c009800909fa3cac6c18e511aae1efc25a845500ae005406d888702a604da0b7ce8919aa08f411f82371ac635cc4868000820f345c01b8341020e061405240f9831a32ca023c047179501fe0528a7517d203e403f8be682d702ac612407d80fa0434078404d809a3a24124416980ba043451a4161a3ae000203bc3a100ed01462c3805082ab121c964888482a3))) (q (q (ReplayFast.packedGroup 4 0x3a2411f823d046e000400c884b08d6094a016cd890a061b7436f86cd0dfe147c88a80d101b500ae016802b135a265425289a8805738fc6038c3b005600ea016c005015228dc4988a1500570ab40688ea4802b00ac00f8007097a001409d8d17002a0f1c013cd7b011a131a00ac003000e12f401580051a2e04ec00f82d90fde00946be8d7b002a06040138013001204b479583048057098400f8007000a008c006812700710036003801f0006008c3f78025097a337c212800502760b646bd8d7d030201940138c73002600240968f2b001a11f423f8d831aae32bc66a8455035208643448e5105020f6c0ab9058804f40b40264025800a12f409d833f011a20a406b8e89047e08f411b80190001008e0028007097a04ec00f802301ce023402c80e51776025c4fa4023800e12f41e380050276007c6bd846b10524a0c7218ecf012a3ef403a8ec703e604ac027401f800e12f4051401980060bd46b98cd50062358a006c06f0f7e037421d8034800f00640048003000a0b64003800d0116005c0128029011e04e468c819e8037000c0028139000d0066001800509024044003401180ce000a006c4bf0006001402d808b000d000e001815f07d2032c015822d00064bb40af80cd07d200b40ae8e6f0a8e3e3400683e70022045413d832f0031) (ReplayFast.packedGroup 3 0x354a000c005000e12f400f8015002604ec2128019000208c411a8d8518e635cc6b1800900860a2466a802504d21864006802a8027345c425846b10524a0c7218021011a00b2004cc730086064c009843b0011000600c8005000e000c25e813b002a0b640008e110482007407683ed0ebe00c2000c0010032001400384bd0276005400f80330482007408a83ed004a00d465f8ed71b0a045c68b8423105100d60028007000612f409d82f508d60a4c0c98cd518e6358c009818101aa01e4004815b025a225a019c019000a001c00184bd0276005416c90210bea0484018c19308d605ca00cc005000e12f409d8015067e)) (q (ReplayFast.packedGroup 2 0x1c0048003000a02c2004c0090002002c04580170052023c05a80c3090e03a400d83e7001d00260068009011600a404780c3027205b41f3802e801b0004005801080130004003c00b097d000600384bd00020f1c00a801f000a04ec0118013004d000600a800700060014000855b0db203dc62785630456) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26411 : (runProg 6 (evenMask 217) (s26411,get4 s26411 0) p26411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h107 h108 h111 h116 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u116 (R u108 Z3105 108) 116) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s26411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4494 u100 100) u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z869,(R Z5377 u115 115),Z869,Z869⟩,⟨Z1871,(R Z5801 u107 107),Z1871,Z1871⟩,⟨Z3446,(R (R Z7354 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5476 u107 107) u115 115),Z1129,Z1129⟩,⟨(R (R Z2077 u100 100) u120 120),Z6759,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3642,Z7605,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4877 u76 76) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5594 u100 100),Z1381,Z1381⟩,⟨Z2507,Z6926,Z2507,Z2507⟩,⟨Z3828,(R Z7824 u111 111),Z3828,Z3828⟩⟩,⟨⟨Z637,Z5269,Z637,Z637⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5681 u100 100) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2963 121),(R (R Z7132 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4587,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5396,Z935,Z935⟩,⟨Z1922,Z5834,Z1922,Z1922⟩,⟨Z3505,(R (R Z7413 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z294 u78 78),(R Z4819 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R (R Z5500 u115 115) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6813,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3690,(R (R Z7688 u28 28) u92 92),Z3690,Z3690⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4902 u76 76) u120 120),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1484,Z5613,Z1484,Z1484⟩,⟨(R Z2635 u52 52),(R (R Z6982 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3876⟩,⟨⟨Z705,(R Z5293 u115 115),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5702 u100 100) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7183,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4283⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4655 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5421,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5861 u114 114) u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3563,(R Z7465 u111 111),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z325 71),(R Z4837 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R Z5528 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2295,Z6848,Z2295,Z2295⟩,⟨Z3739,(R (R Z7736 u28 28) u92 92),Z3739,Z3739⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z5216 u114 114),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1560,Z5637,Z1560,Z1560⟩,⟨Z2826,(R (R Z7043 u28 28) u92 92),Z2826,Z2826⟩,(R Z3988 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5330,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5753 u107 107),Z1734,Z1734⟩,⟨Z3333,(R (R Z7251 u28 28) u92 92),Z3333,Z3333⟩,Z4383⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4781 u76 76) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R Z5448 u100 100) u114 114),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6713,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3596,(R (R Z7530 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4856 u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z5560 u114 114),Z1288,Z1288⟩,⟨Z2407,Z6902,Z2407,Z2407⟩,⟨Z3778,(R (R (R Z7767 u28 28) u92 92) u111 111),Z3778,Z3778⟩⟩,⟨⟨(R Z545 u107 107),(R Z5248 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1591,(R (R Z5663 u100 100) u107 107),Z1591,Z1591⟩,⟨(R Z2875 u120 120),(R Z7079 u111 111),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R Z4023 u76 76)⟩,⟨⟨Z811,(R (R Z5354 u100 100) u107 107),Z811,Z811⟩,⟨Z1788,(R (R Z5776 u114 114) u120 120),Z1788,Z1788⟩,⟨Z3382,Z7298,Z3382,Z3382⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4510 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,(R Z5382 u107 107),Z883,Z883⟩,⟨Z1893,(R (R Z5810 u107 107) u115 115),Z1893,Z1893⟩,⟨Z3456,(R (R (R Z7359 u28 28) u92 92) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4805 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5482 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z6783 u28 28) u92 92),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3649,Z7637,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4883 u76 76) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5599 u107 107),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u57 Z2518 57),Z6937,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩,⟨⟨(R Z649 u78 78),(R Z5274 u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u94 Z1646 94),(R Z5686 u100 100),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7145,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4596 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),(R Z5400 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,(R (R Z5840 u114 114) u120 120),Z1928,Z1928⟩,⟨Z3522,Z7438,Z3522,Z3522⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4823 u76 76) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1182,Z5511,Z1182,Z1182⟩,⟨(R u108 Z2164 108),Z6824,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3707,(R (R Z7692 u28 28) u92 92),Z3707,Z3707⟩⟩,⟨⟨Z454,Z5200,Z454,Z454⟩,⟨(R Z1499 u125 125),(R Z5618 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6994 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3880⟩,⟨⟨(R u7 Z714 7),(R Z5302 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5711 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7196,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4728 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5426 u115 115),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z6193 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3569,(R Z7476 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4841 u76 76) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z5536 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6860 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3754,(R (R Z7742 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨Z499,(R Z5223 u100 100),Z499,Z499⟩,⟨Z1571,(R Z5642 u114 114),Z1571,Z1571⟩,⟨Z2832,(R (R Z7058 u28 28) u92 92),Z2832,Z2832⟩,(R Z3999 u76 76)⟩,⟨⟨(R u14 Z771 14),(R Z5340 u100 100),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1760 u100 100),(R (R Z5758 u107 107) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z3341,Z7258,Z3341,Z3341⟩,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4787 u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5454,Z1088,Z1088⟩,⟨Z2036,Z6719,Z2036,Z2036⟩,⟨Z3611,Z7546,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4863 u76 76) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5568,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2415,(R (R Z6907 u28 28) u92 92),Z2415,Z2415⟩,⟨Z3784,(R Z7773 u111 111),Z3784,Z3784⟩⟩,⟨⟨Z557,(R (R Z5252 u100 100) u114 114),Z557,Z557⟩,⟨Z1598,(R (R Z5667 u100 100) u115 115),Z1598,Z1598⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7101,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u1 Z830 1),(R (R Z5358 u100 100) u115 115),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5782 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z3388,(R (R Z7310 u28 28) u92 92),Z3388,Z3388⟩,(R Z4471 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4555 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),(R Z5386 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1900,(R Z5818 u115 115),Z1900,Z1900⟩,⟨Z3472,Z7370,Z3472,Z3472⟩⟩,⟨⟨Z247,(R Z4809 u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5488 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6788,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3656,(R (R Z7647 u28 28) u92 92),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z424 65),(R Z4888 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5603 u115 115),Z1461,Z1461⟩,⟨(R u121 Z2551 121),(R (R Z6949 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3841⟩,⟨⟨(R u14 Z654 14),(R (R Z5279 u107 107) u114 114),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1666 1),(R Z5692 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3032 57),(R Z7155 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4623,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5405 u114 114) u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5846 u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3531,(R (R Z7446 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z312 7),(R Z4828 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),(R Z5516 u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6834,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3713,Z7699,Z3713,Z3713⟩⟩,⟨⟨Z460,Z5207,Z460,Z460⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5624 u107 107),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2761,(R (R Z7000 u28 28) u92 92),Z2761,Z2761⟩,Z3884⟩,⟨⟨(R u7 Z722 7),Z5317,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,Z5716,Z1718,Z1718⟩,⟨Z3319,Z7209,Z3319,Z3319⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4772 u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,Z5435,Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R Z6409 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3575,(R (R Z7502 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4845 u76 76) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),Z5544,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6884,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3759,(R (R Z7748 u28 28) u92 92),Z3759,Z3759⟩⟩,⟨⟨Z515,(R Z5235 u100 100),Z515,Z515⟩,⟨Z1580,(R Z5653 u100 100),Z1580,Z1580⟩,⟨Z2842,Z7062,Z2842,Z2842⟩,(R Z4008 u76 76)⟩,⟨⟨Z794,Z5345,Z794,Z794⟩,⟨Z1767,Z5764,Z1767,Z1767⟩,⟨Z3355,Z7272,Z3355,Z3355⟩,Z4408⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4791 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,Z5465,Z1105,Z1105⟩,⟨Z2044,Z6733,Z2044,Z2044⟩,⟨Z3617,(R (R Z7588 u28 28) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4868 u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1331 94),(R Z5580 u115 115),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2454,Z6912,Z2454,Z2454⟩,⟨Z3801,(R Z7779 u111 111),Z3801,Z3801⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5258,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1603,(R (R Z5672 u100 100) u107 107),Z1603,Z1603⟩,⟨(R u57 Z2937 57),Z7112,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4196⟩,⟨⟨(R u65 Z847 65),Z5363,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z5789 u107 107),Z1819,Z1819⟩,⟨Z3425,Z7325,Z3425,Z3425⟩,(R Z4475 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5391 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1914,(R Z5824 u114 114),Z1914,Z1914⟩,⟨Z3498,(R Z7389 u111 111),Z3498,Z3498⟩⟩,⟨⟨Z270,(R (R Z4814 u76 76) u100 100),Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5494 u114 114) u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3665,Z7659,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4893 u76 76) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5609,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2585 u54 54),(R (R Z6972 u28 28) u92 92),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3868⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z5286 u114 114),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5697 u100 100) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3211,Z7176,Z3211,Z3211⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4648,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R Z5412 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1957,Z1957⟩,⟨Z3546,(R (R Z7452 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4832 u76 76) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),(R Z5524 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2212 u44 44),(R (R Z6842 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3722,(R Z7720 u111 111),Z3722,Z3722⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5211,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1553,(R Z5629 u120 120),Z1553,Z1553⟩,⟨(R (R Z2769 u118 118) u125 125),Z7010,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3915⟩,⟨⟨(R u71 Z736 71),Z5323,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5739 u114 114),Z1726,Z1726⟩,⟨Z3326,Z7242,Z3326,Z3326⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4776 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,(R Z5440 u120 120),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R (R Z6549 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3591,(R (R Z7524 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4850 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5552 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6894,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3763,(R (R Z7754 u28 28) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R Z540 u76 76),Z5240,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1586,(R (R Z5658 u100 100) u115 115),Z1586,Z1586⟩,⟨Z2866,Z7073,Z2866,Z2866⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5349 u120 120),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1773,(R Z5769 u115 115),Z1773,Z1773⟩,⟨Z3373,Z7282,Z3373,Z3373⟩,Z4431⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4795 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1114,Z5472,Z1114,Z1114⟩,⟨Z2054,Z6748,Z2054,Z2054⟩,⟨Z3621,(R (R Z7592 u28 28) u92 92),Z3621,Z3621⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4872 u76 76) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R Z5590 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6922 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3823,(R Z7800 u111 111),Z3823,Z3823⟩⟩,⟨⟨(R u14 Z609 14),(R Z5263 u115 115),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1614,(R (R Z5676 u100 100) u107 107),Z1614,Z1614⟩,⟨(R u57 Z2947 57),(R (R Z7128 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4205 u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5373 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5795 u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3433,Z7337,Z3433,Z3433⟩,(R Z4484 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4496 u100 100) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,Z5378,Z871,Z871⟩,⟨Z1873,(R (R (R Z5802 u107 107) u114 114) u115 115),Z1873,Z1873⟩,⟨Z3451,(R (R Z7355 u28 28) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4801 u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5478 u107 107) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u100 100),Z6764,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3644,Z7607,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4878 u76 76) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z5595 u100 100) u120 120),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z6933,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3829,Z7826,Z3829,Z3829⟩⟩,⟨⟨Z644,Z5270,Z644,Z644⟩,⟨(R u94 Z1634 94),(R (R Z5682 u100 100) u115 115),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z7134 u28 28) u92 92) u111 111),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4592 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5397 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,(R Z5836 u120 120),Z1923,Z1923⟩,⟨Z3517,Z7417,Z3517,Z3517⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4820 u76 76) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5502 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z6819 u28 28) u92 92),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3691,(R (R Z7689 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z450,(R Z5196 u100 100),Z450,Z450⟩,⟨Z1485,(R Z5614 u120 120),Z1485,Z1485⟩,⟨(R Z2637 u52 52),Z6986,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3877⟩,⟨⟨(R u7 Z707 7),(R Z5295 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5704 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z7190,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4663 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5422 u107 107),Z1023,Z1023⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5863 u115 115) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3564,Z7468,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4838 u76 76) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5529 u100 100) u120 120),Z1235,Z1235⟩,⟨Z2310,Z6849,Z2310,Z2310⟩,⟨Z3741,(R (R (R Z7738 u28 28) u92 92) u111 111),Z3741,Z3741⟩⟩,⟨⟨Z493,(R Z5219 u120 120),Z493,Z493⟩,⟨Z1562,(R (R Z5638 u114 114) u115 115),Z1562,Z1562⟩,⟨Z2827,Z7047,Z2827,Z2827⟩,(R Z3992 u76 76)⟩,⟨⟨(R Z754 u111 111),Z5332,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1743,(R Z5754 u107 107),Z1743,Z1743⟩,⟨Z3335,(R (R Z7252 u28 28) u92 92),Z3335,Z3335⟩,Z4384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4783 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5449 u100 100) u115 115),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3608,Z7531,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4859 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5563 u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2411,Z6903,Z2411,Z2411⟩,⟨Z3780,Z7769,Z3780,Z3780⟩⟩,⟨⟨Z547,(R (R Z5249 u100 100) u107 107),Z547,Z547⟩,⟨Z1592,(R Z5664 u100 100),Z1592,Z1592⟩,⟨(R (R Z2876 u115 115) u120 120),(R (R Z7085 u28 28) u92 92),(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩,(R Z4024 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5355 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5778 u114 114),Z1790,Z1790⟩,⟨Z3384,Z7299,Z3384,Z3384⟩,(R Z4447 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4520 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,(R Z5383 u107 107),Z884,Z884⟩,⟨Z1894,(R Z5813 u107 107),Z1894,Z1894⟩,⟨Z3458,(R (R Z7361 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4806 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5483 u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6785,Z2083,Z2083⟩,⟨Z3651,(R (R Z7644 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4884 u76 76) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5600,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u57 Z2521 57),Z6938,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3837⟩,⟨⟨(R Z650 u78 78),Z5276,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1657 u92 92) u128 128),(R (R Z5687 u100 100) u114 114),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R u57 Z3029 57),Z7147,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4225⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4604 u107 107) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z5402,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,(R Z5842 u114 114),Z1931,Z1931⟩,⟨Z3524,(R Z7441 u111 111),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z302 7),(R Z4825 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1191,(R Z5512 u107 107),Z1191,Z1191⟩,⟨(R u108 Z2166 108),(R (R Z6829 u28 28) u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3708,(R (R (R Z7694 u28 28) u92 92) u111 111),Z3708,Z3708⟩⟩,⟨⟨Z456,Z5201,Z456,Z456⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5619 u107 107) u114 114),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6995 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u7 Z716 7),(R Z5303 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5712 u115 115),Z1706,Z1706⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),Z7203,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,Z4311⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4768 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R Z5431 u100 100),Z1041,Z1041⟩,⟨(R u7 Z1984 7),(R (R Z6309 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3570,(R Z7480 u111 111),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4842 u76 76) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R Z5539 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6864,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3756,(R (R Z7743 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z503,Z5225,Z503,Z503⟩,⟨Z1574,(R Z5643 u115 115),Z1574,Z1574⟩,⟨Z2834,Z7059,Z2834,Z2834⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u14 Z774 14),Z5342,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5760 u107 107),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z3351,Z7259,Z3351,Z3351⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4788 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5458 u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2038,(R (R Z6721 u28 28) u92 92),Z2038,Z2038⟩,⟨Z3613,(R (R Z7568 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z362 71),(R Z4864 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1319 94),Z5571,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2423,Z6909,Z2423,Z2423⟩,⟨Z3786,Z7775,Z3786,Z3786⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5253 u100 100) u115 115),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1600,(R Z5668 u100 100),Z1600,Z1600⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7108 u28 28) u92 92),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4039 u76 76) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z5359 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5783 u120 120),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z3390,Z7313,Z3390,Z3390⟩,(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4556 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R (R Z5387 u107 107) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1903,(R Z5820 u120 120),Z1903,Z1903⟩,⟨Z3489,Z7377,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4810 u76 76) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u7 Z1148 7),(R Z5489 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6790 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3658,(R (R (R Z7649 u28 28) u92 92) u111 111),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4889 u76 76) u114 114) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5605 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6953,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3854⟩,⟨⟨(R u14 Z657 14),(R (R Z5282 u107 107) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1668 1),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z3033 57),Z7162,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4259⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨(R u84 Z1002 84),(R Z5408 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5849,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3533,(R (R Z7447 u28 28) u92 92),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4829 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R Z5521 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2202,(R (R Z6839 u28 28) u92 92),Z2202,Z2202⟩,⟨Z3715,Z7705,Z3715,Z3715⟩⟩,⟨⟨Z476,Z5208,Z476,Z476⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5625,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2764,Z7001,Z2764,Z2764⟩,Z3885⟩,⟨⟨(R u7 Z723 7),Z5319,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R Z5718 u107 107),Z1720,Z1720⟩,⟨Z3321,(R (R Z7217 u28 28) u92 92),Z3321,Z3321⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4773 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,Z5436,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6457,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3578,(R (R Z7512 u28 28) u92 92),Z3578,Z3578⟩⟩,⟨⟨Z334,(R (R (R Z4846 u76 76) u100 100) u120 120),Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5545 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6889,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3760,(R (R Z7749 u28 28) u92 92),Z3760,Z3760⟩⟩,⟨⟨Z518,Z5237,Z518,Z518⟩,⟨Z1583,(R (R Z5654 u100 100) u107 107),Z1583,Z1583⟩,⟨Z2843,(R Z7065 u111 111),Z2843,Z2843⟩,(R Z4011 u76 76)⟩,⟨⟨Z804,(R Z5346 u114 114),Z804,Z804⟩,⟨Z1768,(R Z5765 u120 120),Z1768,Z1768⟩,⟨Z3357,Z7273,Z3357,Z3357⟩,(R Z4412 u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4792 u76 76),Z163,Z163⟩,⟨(R u94 Z1107 94),(R Z5467 u114 114),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2047,(R (R Z6738 u28 28) u92 92),Z2047,Z2047⟩,⟨Z3618,(R (R Z7589 u28 28) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4869 u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5587 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2463,Z6918,Z2463,Z2463⟩,⟨Z3803,Z7782,Z3803,Z3803⟩⟩,⟨⟨Z599,(R Z5259 u107 107),Z599,Z599⟩,⟨Z1604,(R (R Z5673 u100 100) u107 107),Z1604,Z1604⟩,⟨(R u57 Z2940 57),(R (R Z7118 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4199⟩,⟨⟨(R u65 Z849 65),Z5366,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R Z5790 u107 107) u114 114),Z1822,Z1822⟩,⟨Z3427,Z7326,Z3427,Z3427⟩,(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4568 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u114 114),(R Z5392 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1919,(R (R Z5825 u114 114) u120 120),Z1919,Z1919⟩,⟨Z3500,Z7398,Z3500,Z3500⟩⟩,⟨⟨Z286,(R Z4815 u76 76),Z286,Z286⟩,⟨(R u71 Z1165 71),(R Z5495 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3672,Z7662,Z3672,Z3672⟩⟩,⟨⟨Z436,(R (R Z4894 u76 76) u115 115),Z436,Z436⟩,⟨(R u94 Z1475 94),Z5610,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6975,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3873⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5287 u115 115),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5698 u100 100) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3231,(R (R Z7178 u28 28) u92 92),Z3231,Z3231⟩,Z4275⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4649 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5414,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1963,(R (R Z5856 u114 114) u115 115),Z1963,Z1963⟩,⟨Z3547,Z7455,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4833 u76 76) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),(R Z5525 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2213 u44 44),(R (R Z6843 u28 28) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3733,(R (R Z7733 u28 28) u92 92),Z3733,Z3733⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z5212,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1554,(R Z5632 u114 114),Z1554,Z1554⟩,⟨(R (R Z2770 u118 118) u125 125),Z7016,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3942⟩,⟨⟨(R u71 Z739 71),(R Z5324 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R (R Z5740 u114 114) u120 120),Z1729,Z1729⟩,⟨Z3327,(R (R Z7248 u28 28) u92 92),Z3327,Z3327⟩,Z4371⟩⟩,⟨⟨⟨Z87,(R Z4777 u76 76),Z87,Z87⟩,⟨Z1073,Z5442,Z1073,Z1073⟩,⟨(R u71 Z2007 71),(R (R (R Z6557 u28 28) u92 92) u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3593,(R (R Z7525 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z338 7),(R Z4852 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5556 u107 107) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,⟨Z3764,(R (R (R Z7756 u28 28) u92 92) u111 111),Z3764,Z3764⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5242 u115 115),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1588,(R Z5659 u100 100),Z1588,Z1588⟩,⟨(R (R Z2872 u115 115) u120 120),Z7074,(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩,(R Z4019 u76 76)⟩,⟨⟨(R Z808 u78 78),Z5351,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1777,(R Z5771 u120 120),Z1777,Z1777⟩,⟨Z3375,Z7294,Z3375,Z3375⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4796 u76 76) u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u94 Z1116 94),(R Z5473 u107 107),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2055,(R (R Z6754 u28 28) u92 92),Z2055,Z2055⟩,⟨Z3633,(R (R (R Z7594 u28 28) u92 92) u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5591 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6923,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3824,(R Z7809 u111 111),Z3824,Z3824⟩⟩,⟨⟨Z615,Z5264,Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5677 u100 100) u107 107) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7129 u28 28) u92 92),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u65 Z856 65),Z5374,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5796 u107 107) u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3434,(R Z7340 u111 111),Z3434,Z3434⟩,(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4500 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R Z5379 u120 120),Z873,Z873⟩,⟨Z1879,(R (R (R Z5804 u107 107) u114 114) u120 120),Z1879,Z1879⟩,⟨Z3452,(R (R Z7356 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5480 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6769 u28 28) u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3645,Z7613,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4880 u76 76) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5597 u100 100),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u57 Z2512 57),Z6934,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3830,(R Z7831 u111 111),Z3830,Z3830⟩⟩,⟨⟨(R Z646 u78 78),(R Z5271 u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u94 Z1635 94),(R Z5683 u100 100),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7136 u28 28) u92 92),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4594 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5398 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R (R Z5838 u114 114) u115 115),Z1924,Z1924⟩,⟨Z3519,Z7428,Z3519,Z3519⟩⟩,⟨⟨Z296,(R (R Z4821 u76 76) u115 115),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5507 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u46 46),Z6821,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3694,(R (R Z7690 u28 28) u92 92),Z3694,Z3694⟩⟩,⟨⟨(R u14 Z452 14),Z5197,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1487,Z5616,Z1487,Z1487⟩,⟨Z2719,(R (R Z6992 u28 28) u92 92),Z2719,Z2719⟩,Z3878⟩,⟨⟨(R u7 Z710 7),Z5297,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R (R Z5706 u100 100) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7192 u28 28) u92 92),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5424,Z1025,Z1025⟩,⟨(R (R Z1976 u110 110) u118 118),Z6005,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3566,Z7469,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4839 u76 76) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5531 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z6851,Z2313,Z2313⟩,⟨Z3752,(R (R Z7740 u28 28) u92 92),Z3752,Z3752⟩⟩,⟨⟨Z496,Z5221,Z496,Z496⟩,⟨Z1563,(R Z5639 u114 114),Z1563,Z1563⟩,⟨Z2830,Z7055,Z2830,Z2830⟩,(R Z3995 u76 76)⟩,⟨⟨Z758,Z5333,Z758,Z758⟩,⟨Z1756,(R (R Z5755 u107 107) u114 114),Z1756,Z1756⟩,⟨Z3337,(R (R (R Z7254 u28 28) u92 92) u111 111),Z3337,Z3337⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4784 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5451 u100 100) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z6716,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3609,Z7533,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z343 7),(R Z4860 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5566 u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2412,Z6905,Z2412,Z2412⟩,⟨Z3782,Z7770,Z3782,Z3782⟩⟩,⟨⟨Z548,(R Z5250 u100 100),Z548,Z548⟩,⟨Z1595,(R Z5665 u100 100),Z1595,Z1595⟩,⟨Z2888,Z7087,Z2888,Z2888⟩,(R (R Z4027 u76 76) u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z5356 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5779 u115 115),Z1791,Z1791⟩,⟨Z3385,Z7300,Z3385,Z3385⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),(R (R Z5384 u107 107) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1895,(R (R Z5815 u107 107) u120 120),Z1895,Z1895⟩,⟨Z3469,Z7364,Z3469,Z3469⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4807 u76 76) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5485 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3653,(R (R Z7645 u28 28) u92 92),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z421 65),(R Z4885 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u123 123),Z5601,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u57 Z2522 57),Z6939,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3839⟩,⟨⟨Z651,(R Z5277 u107 107),Z651,Z651⟩,⟨Z1659,(R (R Z5688 u100 100) u115 115),Z1659,Z1659⟩,⟨(R u57 Z3030 57),(R Z7149 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4610 u107 107) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u115 115),(R (R Z5403 u114 114) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1937,(R Z5843 u115 115),Z1937,Z1937⟩,⟨Z3528,(R (R Z7444 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4826 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z5513,Z1197,Z1197⟩,⟨Z2171,Z6831,Z2171,Z2171⟩,⟨Z3710,(R (R Z7696 u28 28) u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u14 Z457 14),(R Z5202 u114 114),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5620 u107 107) u115 115),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2757,(R (R Z6996 u28 28) u92 92),Z2757,Z2757⟩,Z3882⟩,⟨⟨(R u7 Z719 7),(R Z5306 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,⟨Z3317,Z7204,Z3317,Z3317⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4769 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5433,Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z6313,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3572,(R Z7487 u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5542 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),(R Z6866 u111 111),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3757,(R (R (R Z7745 u28 28) u92 92) u111 111),Z3757,Z3757⟩⟩,⟨⟨Z512,(R Z5229 u114 114),Z512,Z512⟩,⟨Z1577,(R (R Z5644 u115 115) u120 120),Z1577,Z1577⟩,⟨Z2836,Z7060,Z2836,Z2836⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨Z777,(R Z5343 u107 107),Z777,Z777⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5762 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z3352,Z7265,Z3352,Z3352⟩,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4789 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5461 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2041,Z6725,Z2041,Z2041⟩,⟨Z3615,(R (R Z7578 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4865 u76 76) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1320 94),(R (R Z5574 u114 114) u120 120),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2425,Z6910,Z2425,Z2425⟩,⟨Z3787,Z7776,Z3787,Z3787⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5255 u100 100) u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1601,(R (R Z5669 u100 100) u120 120),Z1601,Z1601⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7110,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4047 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5360 u100 100) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z5785,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z3422,Z7314,Z3422,Z3422⟩,(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z5389 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,Z5822,Z1905,Z1905⟩,⟨Z3491,Z7378,Z3491,Z3491⟩⟩,⟨⟨(R u14 Z264 14),(R Z4812 u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u7 Z1149 7),Z5490,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6794,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3661,(R (R Z7651 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4890 u76 76) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5607,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6961 u28 28) u92 92),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3861⟩,⟨⟨(R u14 Z663 14),(R Z5284 u107 107),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u1 Z1672 1),(R (R Z5694 u100 100) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3034 57),(R Z7164 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4640 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5409 u115 115) u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1951,(R Z5851 u120 120),Z1951,Z1951⟩,⟨Z3534,(R (R Z7448 u28 28) u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z318 71),(R Z4830 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5522 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,(R (R Z6840 u28 28) u92 92),Z2207,Z2207⟩,⟨Z3716,Z7707,Z3716,Z3716⟩⟩,⟨⟨Z486,Z5209,Z486,Z486⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5626 u114 114),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7002,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R u7 Z725 7),Z5320,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5726 u114 114),Z1723,Z1723⟩,⟨Z3323,Z7227,Z3323,Z3323⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4774 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1062,(R Z5437 u114 114),Z1062,Z1062⟩,⟨(R u7 Z1995 7),(R (R Z6537 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3579,(R (R Z7522 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4848 u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z5548 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z6891 u28 28) u92 92),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3761,(R (R (R Z7751 u28 28) u92 92) u111 111),Z3761,Z3761⟩⟩,⟨⟨Z519,(R Z5238 u107 107),Z519,Z519⟩,⟨Z1584,(R Z5655 u100 100),Z1584,Z1584⟩,⟨Z2849,Z7070,Z2849,Z2849⟩,(R Z4012 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5347 u115 115),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1770,Z5767,Z1770,Z1770⟩,⟨Z3359,Z7278,Z3359,Z3359⟩,Z4419⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4793 u76 76) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5468 u115 115),Z1108,Z1108⟩,⟨Z2052,Z6742,Z2052,Z2052⟩,⟨Z3619,(R (R Z7590 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z5588 u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6919,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3805,(R Z7784 u111 111),Z3805,Z3805⟩⟩,⟨⟨(R u14 Z602 14),Z5261,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1605,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1605,Z1605⟩,⟨(R u57 Z2945 57),Z7120,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4200⟩,⟨⟨(R u65 Z851 65),(R Z5367 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R (R Z5791 u107 107) u115 115),Z1825,Z1825⟩,⟨Z3428,(R (R Z7333 u28 28) u92 92),Z3428,Z3428⟩,(R (R Z4480 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4571 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5393,Z917,Z917⟩,⟨Z1920,(R Z5827 u114 114),Z1920,Z1920⟩,⟨Z3501,(R (R Z7401 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z289,(R Z4816 u76 76),Z289,Z289⟩,⟨(R u71 Z1167 71),(R (R Z5496 u114 114) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),Z6810,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3675,Z7667,Z3675,Z3675⟩⟩,⟨⟨Z440,(R (R (R Z4895 u76 76) u115 115) u120 120),Z440,Z440⟩,⟨(R u94 Z1476 94),(R Z5611 u114 114),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2632,Z6976,Z2632,Z2632⟩,Z3874⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5291,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R (R Z5699 u100 100) u115 115) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7180,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4651 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5416 u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5857 u114 114) u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3548,Z7461,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z322 71),(R Z4834 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5526 u100 100) u114 114),Z1222,Z1222⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R Z6845 u28 28) u92 92) u111 111),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3735,(R (R Z7734 u28 28) u92 92),Z3735,Z3735⟩⟩,⟨⟨(R Z490 u76 76),Z5214,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1557,(R Z5633 u115 115),Z1557,Z1557⟩,⟨(R Z2771 u125 125),Z7017,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5326,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1731,(R Z5742 u114 114),Z1731,Z1731⟩,⟨Z3328,(R (R Z7249 u28 28) u92 92),Z3328,Z3328⟩,(R Z4374 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4778 u76 76) u114 114),Z88,Z88⟩,⟨Z1074,(R Z5443 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2010 71),Z6581,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3594,(R (R Z7526 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4853 u76 76) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5558 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,(R Z6898 u111 111),Z2404,Z2404⟩,⟨Z3775,(R (R (R Z7760 u28 28) u92 92) u111 111),Z3775,Z3775⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5246,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1589,(R (R Z5660 u100 100) u120 120),Z1589,Z1589⟩,⟨(R (R Z2873 u115 115) u120 120),Z7075,(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩,(R Z4020 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5352 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1782,(R (R Z5774 u114 114) u115 115),Z1782,Z1782⟩,⟨Z3378,Z7295,Z3378,Z3378⟩,Z4439⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4798 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u94 Z1119 94),(R Z5474 u107 107),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2058,Z6756,Z2058,Z2058⟩,⟨Z3635,(R (R Z7596 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z386,(R (R Z4875 u76 76) u107 107),Z386,Z386⟩,⟨(R Z1365 u28 28),(R (R Z5592 u100 100) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2498 108),Z6924,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3826,Z7818,Z3826,Z3826⟩⟩,⟨⟨Z618,Z5267,Z618,Z618⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5679 u100 100) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2961 121),(R (R Z7130 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4207 u100 100)⟩,⟨⟨Z859,Z5375,Z859,Z859⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5797 u107 107) u115 115),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3437,Z7347,Z3437,Z3437⟩,(R (R Z4490 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4502 u100 100) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z5381,Z882,Z882⟩,⟨Z1885,(R (R Z5806 u107 107) u114 114),Z1885,Z1885⟩,⟨Z3454,(R (R Z7357 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4804 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5481,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6773,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3647,(R (R Z7633 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z398 1),(R Z4882 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5598,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u57 Z2515 57),(R (R Z6936 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3833,(R Z7834 u111 111),Z3833,Z3833⟩⟩,⟨⟨(R Z647 u78 78),(R Z5272 u115 115),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1640,(R (R Z5684 u100 100) u120 120),Z1640,Z1640⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7139,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4595 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z944 84),Z5399,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1925,(R Z5839 u114 114),Z1925,Z1925⟩,⟨Z3521,(R (R Z7434 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R Z297 u78 78),(R Z4822 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5509 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6823,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3696,(R (R Z7691 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R u14 Z453 14),Z5198,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1490,(R Z5617 u107 107),Z1490,Z1490⟩,⟨Z2735,(R (R Z6993 u28 28) u92 92),Z2735,Z2735⟩,Z3879⟩,⟨⟨(R u7 Z713 7),(R (R Z5300 u114 114) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5709,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z7195,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4683 u114 114) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R Z5425 u114 114),Z1028,Z1028⟩,⟨Z1977,(R (R Z6129 u28 28) u92 92),Z1977,Z1977⟩,⟨Z3568,(R Z7471 u111 111),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5532,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6853 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3753,(R (R Z7741 u28 28) u92 92),Z3753,Z3753⟩⟩,⟨⟨Z497,Z5222,Z497,Z497⟩,⟨Z1566,(R (R Z5640 u114 114) u120 120),Z1566,Z1566⟩,⟨Z2831,Z7056,Z2831,Z2831⟩,(R Z3996 u76 76)⟩,⟨⟨(R u14 Z770 14),Z5336,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5756 u107 107) u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z3339,(R (R Z7256 u28 28) u92 92),Z3339,Z3339⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4785 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5453 u100 100),Z1082,Z1082⟩,⟨Z2030,Z6717,Z2030,Z2030⟩,⟨Z3610,Z7540,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4862 u76 76) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R Z5567 u115 115),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2413,Z6906,Z2413,Z2413⟩,⟨Z3783,Z7771,Z3783,Z3783⟩⟩,⟨⟨Z551,(R Z5251 u100 100),Z551,Z551⟩,⟨Z1597,(R (R Z5666 u100 100) u114 114),Z1597,Z1597⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7097 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4031 u76 76) u115 115)⟩,⟨⟨(R u1 Z823 1),(R (R Z5357 u100 100) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5780 u115 115) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3386,Z7301,Z3386,Z3386⟩,(R Z4469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4540,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R (R Z5385 u107 107) u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,(R Z5817 u114 114),Z1899,Z1899⟩,⟨Z3471,(R Z7367 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4808 u76 76) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5487,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6787,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3654,(R (R Z7646 u28 28) u92 92),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4886 u76 76) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5602 u114 114),Z1447,Z1447⟩,⟨(R u121 Z2550 121),Z6940,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3840⟩,⟨⟨(R u14 Z653 14),(R Z5278 u107 107),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1663 1),(R (R Z5690 u100 100) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3031 57),Z7153,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4619 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5404 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5844 u115 115) u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3530,(R (R Z7445 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z305 7),(R Z4827 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1202,(R Z5515 u114 114),Z1202,Z1202⟩,⟨(R u108 Z2177 108),Z6832,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3712,Z7697,Z3712,Z3712⟩⟩,⟨⟨(R u14 Z459 14),(R Z5205 u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5622 u107 107) u120 120),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2758,(R (R (R Z6998 u28 28) u92 92) u111 111),Z2758,Z2758⟩,Z3883⟩,⟨⟨(R u7 Z720 7),(R Z5315 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1715,(R Z5714 u120 120),Z1715,Z1715⟩,⟨Z3318,(R (R Z7205 u28 28) u92 92),Z3318,Z3318⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4771 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R Z5434 u107 107),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z6325,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3574,(R (R Z7491 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4844 u76 76) u100 100) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),Z5543,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2339,(R Z6875 u111 111),Z2339,Z2339⟩,⟨Z3758,(R (R Z7747 u28 28) u92 92),Z3758,Z3758⟩⟩,⟨⟨Z514,Z5234,Z514,Z514⟩,⟨Z1579,(R Z5646 u115 115),Z1579,Z1579⟩,⟨Z2838,Z7061,Z2838,Z2838⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨Z783,Z5344,Z783,Z783⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5763 u115 115),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z3353,Z7267,Z3353,Z3353⟩,(R Z4403 u115 115)⟩⟩,⟨⟨⟨Z141,(R (R Z4790 u76 76) u107 107),Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5464 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2042,Z6732,Z2042,Z2042⟩,⟨Z3616,Z7582,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z364 71),(R Z4867 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,(R Z5576 u114 114),Z1322,Z1322⟩,⟨Z2426,Z6911,Z2426,Z2426⟩,⟨Z3789,Z7777,Z3789,Z3789⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5257 u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1602,(R Z5671 u100 100),Z1602,Z1602⟩,⟨(R u57 Z2933 57),Z7111,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4191⟩,⟨⟨(R u65 Z845 65),(R Z5362 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5787 u120 120),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z3424,(R (R Z7322 u28 28) u92 92),Z3424,Z3424⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4561,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),Z5390,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1911,(R (R Z5823 u114 114) u115 115),Z1911,Z1911⟩,⟨Z3495,Z7383,Z3495,Z3495⟩⟩,⟨⟨(R u14 Z267 14),(R Z4813 u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1158 71),(R Z5491 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R (R Z6796 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3663,Z7652,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4891 u76 76) u114 114) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5608 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6964,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3866⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z5285,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1680,(R (R (R Z5695 u100 100) u114 114) u120 120),Z1680,Z1680⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7173,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4265 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5411 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1954,(R (R Z5853 u114 114) u115 115),Z1954,Z1954⟩,⟨Z3545,(R (R (R Z7450 u28 28) u92 92) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z319 71),(R Z4831 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),(R (R Z5523 u100 100) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2210 u44 44),(R (R Z6841 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3719,Z7713,Z3719,Z3719⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5210 u100 100),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z5627 u115 115),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7003,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5322 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R (R Z5738 u114 114) u115 115),Z1724,Z1724⟩,⟨Z3325,(R (R Z7238 u28 28) u92 92),Z3325,Z3325⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4775 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R Z5438 u115 115),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R (R Z6545 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3589,(R (R Z7523 u28 28) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z336 7),(R Z4849 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),Z5550,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6892,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3762,(R (R Z7753 u28 28) u92 92),Z3762,Z3762⟩⟩,⟨⟨Z531,Z5239,Z531,Z531⟩,⟨Z1585,(R (R Z5657 u100 100) u114 114),Z1585,Z1585⟩,⟨Z2865,(R (R Z7072 u28 28) u92 92),Z2865,Z2865⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5348,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1771,(R Z5768 u114 114),Z1771,Z1771⟩,⟨Z3372,(R Z7280 u111 111),Z3372,Z3372⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4794 u76 76) u115 115),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u94 Z1110 94),(R Z5470 u120 120),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2053,(R Z6745 u111 111),Z2053,Z2053⟩,⟨Z3620,(R (R Z7591 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5589 u100 100) u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6920,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3806,Z7797,Z3806,Z3806⟩⟩,⟨⟨(R u14 Z605 14),(R Z5262 u114 114),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1606,(R (R (R Z5675 u100 100) u107 107) u115 115),Z1606,Z1606⟩,⟨(R u57 Z2946 57),Z7122,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4203⟩,⟨⟨(R u65 Z853 65),(R Z5370 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R (R Z5793 u107 107) u120 120),Z1831,Z1831⟩,⟨Z3430,Z7336,Z3430,Z3430⟩,(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4579 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z5394 u120 120),Z928,Z928⟩,⟨Z1921,(R Z5831 u115 115),Z1921,Z1921⟩,⟨Z3503,Z7411,Z3503,Z3503⟩⟩,⟨⟨Z292,(R (R Z4817 u76 76) u107 107),Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z5498 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨Z3689,Z7668,Z3689,Z3689⟩⟩,⟨⟨Z443,(R (R Z4897 u76 76) u115 115),Z443,Z443⟩,⟨(R u94 Z1481 94),(R Z5612 u115 115),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2634 u52 52),Z6977,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3875⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z5292 u114 114),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5701 u100 100) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7181,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4653 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5419 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1973 u118 118),(R Z5859 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3550,Z7463,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4835 u76 76) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),(R (R Z5527 u100 100) u115 115),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R (R Z6847 u28 28) u92 92),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3737,(R (R Z7735 u28 28) u92 92),Z3737,Z3737⟩⟩,⟨⟨(R Z491 u78 78),Z5215,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1559,Z5634,Z1559,Z1559⟩,⟨Z2825,Z7037,Z2825,Z2825⟩,(R Z3984 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5328 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,(R Z5743 u115 115),Z1732,Z1732⟩,⟨Z3331,(R (R Z7250 u28 28) u92 92),Z3331,Z3331⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4779 u76 76) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R Z5444 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R Z6677 u111 111),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3595,(R (R (R Z7528 u28 28) u92 92) u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4854 u76 76) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1282,Z5559,Z1282,Z1282⟩,⟨Z2406,Z6901,Z2406,Z2406⟩,⟨Z3776,(R (R Z7762 u28 28) u92 92),Z3776,Z3776⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5247 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1590,(R Z5662 u100 100),Z1590,Z1590⟩,⟨(R (R Z2874 u115 115) u120 120),Z7076,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,(R Z4022 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5353 u100 100),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1787,(R Z5775 u114 114),Z1787,Z1787⟩,⟨Z3380,(R (R Z7297 u28 28) u92 92),Z3380,Z3380⟩,Z4440⟩⟩,⟨⟨⟨Z194,(R Z4799 u76 76),Z194,Z194⟩,⟨(R Z1125 u118 118),(R (R Z5475 u107 107) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2071,Z6757,Z2071,Z2071⟩,⟨Z3641,Z7597,Z3641,Z3641⟩⟩,⟨⟨Z387,(R Z4876 u76 76),Z387,Z387⟩,⟨Z1378,(R (R Z5593 u100 100) u115 115),Z1378,Z1378⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6925,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3827,(R Z7820 u111 111),Z3827,Z3827⟩⟩,⟨⟨Z625,(R Z5268 u107 107),Z625,Z625⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5680 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2962 121),(R (R Z7131 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4208 u100 100)⟩,⟨⟨Z864,(R Z5376 u114 114),Z864,Z864⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5799 u107 107) u120 120),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3443,(R (R Z7353 u28 28) u92 92),Z3443,Z3443⟩,(R (R Z4492 u100 100) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26411 ok26411)
