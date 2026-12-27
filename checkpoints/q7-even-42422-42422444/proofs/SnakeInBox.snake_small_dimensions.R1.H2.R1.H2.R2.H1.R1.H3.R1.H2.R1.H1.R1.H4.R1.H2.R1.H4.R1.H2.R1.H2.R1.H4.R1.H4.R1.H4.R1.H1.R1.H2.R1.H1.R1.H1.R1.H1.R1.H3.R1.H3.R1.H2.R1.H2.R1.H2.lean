import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s24061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053962166686400523) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 9150666023434607001652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972619) (lf 8560262104693537964044) (lf 14966972619) (lf 14966972619)) (lf 8121147495)) (node (node (lf 95118293082253) (lf 918820092602056732) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 8043744292016778559552) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 8191327254005001420868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195179)) (node (node (lf 14295408787) (lf 8633941012189639344172) (lf 14295408787) (lf 14295408787)) (node (lf 12752142506) (lf 9150539935839179931724) (lf 12752142506) (lf 12752142506)) (lf 53332287299617) (lf 3506539)) (node (node (lf 2214846491) (lf 7527136372163099492404) (lf 2214846491) (lf 2214846491)) (node (lf 127008023109831) (lf 1103463281693196296) (lf 127008023109831) (lf 127008023109831)) (lf 1071986469458690250) (lf 12080734260))) (node (node (node (lf 1597603) (lf 8264916049926136627228) (lf 1597603) (lf 1597603)) (node (lf 15637717129) (lf 131953610063926) (lf 15637717129) (lf 15637717129)) (node (lf 132505178579089) (lf 8191210135125922136086) (lf 132505178579089) (lf 132505178579089)) (lf 8121032793)) (node (node (lf 1187979) (lf 981870487385358364) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 1035933474257403968) (lf 1499315) (lf 1499315)) (node (lf 16711950553) (lf 8781695132953935151192) (lf 16711950553) (lf 16711950553)) (lf 3195205)) (node (node (lf 14429708439) (lf 8633995055385167888428) (lf 14429708439) (lf 14429708439)) (node (lf 12819292319) (lf 8855419056655101018196) (lf 12819292319) (lf 12819292319)) (lf 6778806307) (lf 3424633)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 1103489671583268896) (lf 129207314784459) (lf 129207314784459)) (lf 7584211023) (lf 1116991672695062580))) (node (node (node (lf 11074183301) (lf 8633886960198017777692) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 981884781036519478) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 8191327234213792120864) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 5436219409) (lf 7084360466799689891884) (lf 5436219409) (lf 5436219409)) (node (lf 134152566751380) (lf 126458065109076) (lf 134152566751380) (lf 134152566751380)) (lf 14832853149) (lf 3375445)) (node (node (lf 118757994446996) (lf 981879283478380588) (lf 118757994446996) (lf 118757994446996)) (node (lf 1597507) (lf 1008923970986836054) (lf 1597507) (lf 1597507)) (lf 61029942616103) (lf 810733698323546119)) (node (node (lf 12953329809) (lf 954862083760619572) (lf 12953329809) (lf 12953329809)) (node (lf 1495239061920104460) (lf 7453277314084833198088) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1657386792662138960) (lf 105559827677191))) (node (node (node (lf 145136608681990) (lf 8265006121918684200988) (lf 145136608681990) (lf 145136608681990)) (node (lf 1062944631225090188) (lf 128655746220096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 8191327237512327004198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277079)) (node (node (lf 5570256915) (lf 7896026213243641315372) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220161174) (lf 136354072559706) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6376054815) (lf 3440993)) (node (node (lf 18143888236557) (lf 8855491092258906521644) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8855491117547673960538) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 1080949681536499740)) (node (node (lf 15235113123) (lf 8855419039062914973748) (lf 15235113123) (lf 15235113123)) (node (lf 8707800064226900869260) (lf 8781695088973470040072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669) (lf 15704580202)))) (node (node (node (node (lf 1106053) (lf 131948912345099) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 864791190724673590) (lf 12282290339) (lf 12282290339)) (node (lf 16040845519) (lf 7674566191972782178324) (lf 16040845519) (lf 16040845519)) (lf 974935)) (node (node (lf 112710479093893) (lf 9150503880653881835548) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833297) (lf 8855401031261475225664) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 8781560015069509140550) (lf 66526426882133) (lf 66526426882133)) (lf 3309873)) (node (node (lf 12147925125) (lf 116559775957036) (lf 12147925125) (lf 12147925125)) (node (lf 532533) (lf 1080976068271964236) (lf 532533) (lf 532533)) (lf 1585320401054597152) (lf 3441009)) (node (node (lf 2080595991) (lf 8265006135112823734324) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575865442438) (lf 1103466580496564236) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1071985919098699946) (lf 954862086109429812))) (node (node (node (lf 1409359877) (lf 8855211860285916020764) (lf 1409359877) (lf 1409359877)) (node (lf 127554490237064) (lf 8043735279319965663286) (lf 127554490237064) (lf 127554490237064)) (node (lf 1080978823360118928) (lf 8781650060673777647638) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1121531563521933528)) (node (node (lf 1302667) (lf 1008892085149630492) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 8634112159970596012096) (lf 1466515) (lf 1466515)) (lf 1558297154224275482) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 8265096202707324796972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592305) (lf 8855446078252865290324) (lf 4362592305) (lf 4362592305)) (lf 7181459491) (lf 3187075)) (node (node (lf 1318945) (lf 7822338320538517733428) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 1103509466550960216) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090831) (lf 12214919222))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (node (lf 3288703013) (lf 8855446061760190873654) (lf 3288703013) (lf 3288703013)) (node (lf 14698569875) (lf 8191237164420267802660) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 14026940557) (lf 7896017206044386557996) (lf 14026940557) (lf 14026940557)) (node (lf 3691405351) (lf 119861129461846) (lf 3691405351) (lf 3691405351)) (lf 14832804045) (lf 3490133)) (node (node (lf 1269787) (lf 9150566939844758159404) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1080981565830103126) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 10470088732)) (node (node (lf 8265006124671624773776) (lf 9150539922645040398388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082829) (lf 8191246156226359771144) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809) (lf 14228217940))) (node (node (node (lf 221195) (lf 8855301932278463594524) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 7896125303430559924288) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 8560262121186212380714) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 10403111059) (lf 8486322023603420708908) (lf 10403111059) (lf 10403111059)) (node (lf 4362526773) (lf 131956428636256) (lf 4362526773) (lf 4362526773)) (lf 123710025162911) (lf 3391845)) (node (node (lf 2214830101) (lf 100067638165556) (lf 2214830101) (lf 2214830101)) (node (lf 117111747289283) (lf 1117015860944076896) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642341) (lf 954857688062918700)) (node (node (lf 55528894341157) (lf 8634085131775761973300) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (lf 2023651) (lf 16644137080)))) (node (node (node (node (lf 1597573) (lf 6641602571436743295004) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 112162400469046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395921) (lf 8191291198819703324692) (lf 53331750395921) (lf 53331750395921)) (lf 7986667575)) (node (node (lf 7526974222789667537028) (lf 8486457122796149047324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607889) (lf 8486484164185122619456) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043093) (lf 8781695123058330501190) (lf 136903762043093) (lf 136903762043093)) (lf 3211577)) (node (node (lf 117110136348821) (lf 11543543852) (lf 117110136348821) (lf 117110136348821)) (node (lf 434205) (lf 8265105231896812109908) (lf 434205) (lf 434205)) (lf 1013431976714764448) (lf 3359091)) (node (node (lf 86441664369572614550798358) (lf 8855301945472603127860) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 58829979639883) (lf 1103503963892465676) (lf 58829979639883) (lf 58829979639883)) (lf 16175177933) (lf 98965107015732))) (node (node (node (lf 2483200005) (lf 98966515908636) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 8634031089679745056822) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 8191327230915257237530) (lf 5839167571) (lf 5839167571)) (lf 1941725)) (node (node (lf 1695903) (lf 1035913683048103964) (lf 1695903) (lf 1695903)) (node (lf 3557187605) (lf 117661435084876) (lf 3557187605) (lf 3557187605)) (lf 120410684874907) (lf 3375437)) (node (node (lf 10805764233) (lf 8043744281021662281772) (lf 10805764233) (lf 10805764233)) (node (lf 532513) (lf 8634112170965712289876) (lf 532513) (lf 532513)) (lf 15772442819) (lf 3383707)) (node (node (lf 123705863954589) (lf 918833286741590068) (lf 123705863954589) (lf 123705863954589)) (node (lf 8634058123378647646346) (lf 7453115184498247565320) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131957436268750) (lf 963870384875814966))) (node (node (node (lf 581639) (lf 8486322014807327686684) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 9150666024534118629430) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522516036) (lf 8191147093527231856678) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178765)) (node (node (lf 7674638256168252833928) (lf 8486313016404165951532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691307031) (lf 128657222615126) (lf 3691307031) (lf 3691307031)) (lf 53332690034775) (lf 3490135)) (node (node (lf 10537361555) (lf 8855446056262632734764) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 9150666042126304673878) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 954848891969896476)) (node (node (lf 2886000675) (lf 8486466143189543338036) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 8781559980984648679432) (lf 130305886871693) (lf 130305886871693)) (lf 1085498367919587504) (lf 15033491552))) (node (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 7896161332227578953792) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 8191291214212866113584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244321)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (node (lf 171528109342772) (lf 16107044964) (lf 171528109342772) (lf 171528109342772)) (lf 1008928926708973726) (lf 3359079)) (node (node (lf 88521223397517) (lf 8043600170231632674868) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561454579844) (lf 9150639026026098540640) (lf 116561454579844) (lf 116561454579844)) (lf 16712081641) (lf 1116987274916986924)) (node (node (lf 12148056227) (lf 1053941275965554740) (lf 12148056227) (lf 12148056227)) (node (lf 5302214727) (lf 7674566187574735667212) (lf 5302214727) (lf 5302214727)) (lf 1859763) (lf 1053958870097805396)))) (node (node (node (node (lf 1335435) (lf 7527046286976412385308) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 123157516910646) (lf 11879637129) (lf 11879637129)) (node (lf 132505178595533) (lf 8781695095570539806740) (lf 132505178595533) (lf 132505178595533)) (lf 16577781975)) (node (node (lf 139275) (lf 963856088875843612) (lf 139275) (lf 139275)) (node (lf 12282405043) (lf 1008911876358930496) (lf 12282405043) (lf 12282405043)) (node (lf 16711885015) (lf 8781623070961850581072) (lf 16711885015) (lf 16711885015)) (lf 3326265)) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 8265123246295321624660) (lf 4228309039) (lf 4228309039)) (lf 1859683) (lf 3506547)) (node (node (lf 14966595743) (lf 117659824472116) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 1103489670777962516) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 1053941275965161483))) (node (node (node (lf 13221568645) (lf 8043591149838238384156) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 963870382527004726) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 7674728328156437577760) (lf 14430150867) (lf 14430150867)) (lf 210014640652350)) (node (node (lf 3288473609) (lf 8855491083462813499420) (lf 3288473609) (lf 3288473609)) (node (lf 3557072917) (lf 136353133035596) (lf 3557072917) (lf 3557072917)) (lf 990912328639266970) (lf 3490125)) (node (node (lf 14563942549) (lf 8634040091381441675308) (lf 14563942549) (lf 14563942549)) (node (lf 12953567408) (lf 9150666041026793046100) (lf 12953567408) (lf 12953567408)) (lf 1603336999258325028) (lf 3506559)) (node (node (lf 15100813469) (lf 9150503893848021368884) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 8191102041038283653128) (lf 44535388921869) (lf 44535388921869)) (lf 62129856913489) (lf 12886007872))) (node (node (node (lf 1630343) (lf 7527136358968959959068) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 119859653066816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 8191264187117543702566) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195157)) (node (node (lf 3422724115) (lf 7084369473998944649260) (lf 3422724115) (lf 3422724115)) (node (lf 105015642742935) (lf 14630551642) (lf 105015642742935) (lf 105015642742935)) (lf 6510338079) (lf 3473755)) (node (node (lf 14698111123) (lf 1116987273641754668) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 9150593986731289870426) (lf 15235375299) (lf 15235375299)) (lf 8781695141208057757862) (lf 85770967482396)) (node (node (lf 12013838499) (lf 8265123228703135580212) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 8191327221019652587528) (lf 121510062301325) (lf 121510062301325)) (lf 974947) (lf 819211))) (node (node (node (lf 80999653353768227677749252) (lf 126454307012636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 8486457142587358347328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571270) (lf 8781695110963702595632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162407)) (node (node (lf 10182836931262867980292) (lf 8043645201829859950636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819259563) (lf 136354877866086) (lf 12819259563) (lf 12819259563)) (lf 1843297) (lf 3359083)) (node (node (lf 990879889489084564) (lf 8633895980591412068404) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027664488512300269574) (lf 1117024657037197412) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1630363545429098570) (lf 864790088797028363)) (node (node (lf 12148056197) (lf 8855473082258443518004) (lf 12148056197) (lf 12148056197)) (node (lf 14027448519) (lf 8191102043237306908684) (lf 14027448519) (lf 14027448519)) (lf 2007253) (lf 1008923973335646294))))) (node (node (node (node (node (lf 286725) (lf 1117012563415990362) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 105565330604086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 8560289126291302236172) (lf 16040714443) (lf 16040714443)) (lf 8121147479)) (node (node (lf 112710479126669) (lf 8486421093999130017820) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 8265105220901695832128) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 8560262135479863541828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178801)) (node (node (lf 10537312389) (lf 8855301941074556616748) (lf 10537312389) (lf 10537312389)) (node (lf 12752142490) (lf 8043744298613848326220) (lf 12752142490) (lf 12752142490)) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 2214846487) (lf 7822284277342989189172) (lf 2214846487) (lf 2214846487)) (node (lf 963883583311200390) (lf 1103500665089097736) (lf 963883583311200390) (lf 963883583311200390)) (lf 1071986469458690218) (lf 918833285130780679))) (node (node (node (lf 7158066364012550996100) (lf 774704904525938716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815433) (lf 136351656640566) (lf 15637815433) (lf 15637815433)) (node (lf 132506252353681) (lf 8191291199919214952470) (lf 132506252353681) (lf 132506252353681)) (lf 1693419988264484952)) (node (node (lf 1187975) (lf 8634058096983858167836) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1053947873035321408) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 8781695136252470034526) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260741)) (node (node (lf 14429905047) (lf 9150503889449974857772) (lf 14429905047) (lf 14429905047)) (node (lf 105565935550622) (lf 9150566961834990714964) (lf 105565935550622) (lf 105565935550622)) (lf 7181492323) (lf 3449251)) (node (node (lf 14966579351) (lf 128654940913716) (lf 14966579351) (lf 14966579351)) (node (lf 120410416439491) (lf 1103500666699710496) (lf 120410416439491) (lf 120410416439491)) (lf 7449960551) (lf 1116991671687872523))) (node (node (node (lf 13221666949) (lf 8855247889082935050268) (lf 13221666949) (lf 13221666949)) (node (lf 3288703019) (lf 9150566945342316298294) (lf 3288703019) (lf 3288703019)) (node (lf 14430134467) (lf 8560262115688654241824) (lf 14430134467) (lf 14430134467)) (lf 3260675)) (node (node (lf 9731940489) (lf 98967589650476) (lf 9731940489) (lf 9731940489)) (node (lf 134152566636692) (lf 128657088397396) (lf 134152566636692) (lf 134152566636692)) (lf 15101305045) (lf 3391829)) (node (node (lf 118757323341960) (lf 8486484153190006341676) (lf 118757323341960) (lf 118757323341960)) (node (lf 4765294659) (lf 8486511197877514797142) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 810733703893778460)) (node (node (lf 15100813457) (lf 8486457135990288580660) (lf 15100813457) (lf 15100813457)) (node (lf 1495237412451287052) (lf 7969786148149640167432) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1657386792662138928) (lf 1053947875249963072))) (node (node (node (lf 1122437) (lf 864776897073512476) (lf 1122437) (lf 1122437)) (node (lf 1062946280693858444) (lf 131954281152576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 8560262118987189125158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293463)) (node (node (lf 10134659219) (lf 8043600165833586163756) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 15033204832) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025195727) (lf 3490145)) (node (node (lf 2214830107) (lf 9150638997438796218412) (lf 2214830107) (lf 2214830107)) (node (lf 55531042021381) (lf 9150639022727563657306) (lf 55531042021381) (lf 55531042021381)) (lf 62129454243941) (lf 1116978478555529244)) (node (node (lf 8338730055520019054755) (lf 9150566944242804670516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 7231790286609372577804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007267) (lf 16107233392)))) (node (node (node (node (lf 1138821) (lf 1117019160485757030) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 8486367065097252634678) (lf 15503515811) (lf 15503515811)) (node (lf 8781650092566125297862) (lf 8191075026037589147668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974903)) (node (node (lf 112711552835717) (lf 8043735265026314502172) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460881) (lf 9150548936441364922432) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769431) (lf 8191327255104513048646) (lf 66526963769431) (lf 66526963769431)) (lf 3277107)) (node (node (lf 14295408773) (lf 117659287601196) (lf 14295408773) (lf 14295408773)) (node (lf 532525) (lf 8634112166567665778764) (lf 532525) (lf 532525)) (lf 123710025113761) (lf 3457393)) (node (node (lf 4228112411) (lf 864790091213045812) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 1103473177566429196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177963) (lf 963869285364187188))) (node (node (node (lf 2483101701) (lf 9150359765465805717532) (lf 2483101701) (lf 2483101701)) (node (lf 127555161342088) (lf 8265096208204882935862) (lf 127555161342088) (lf 127555161342088)) (node (lf 1080987069898670224) (lf 8781695096670051434518) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 136905574121688)) (node (node (lf 1695883) (lf 8634085118581622439964) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 9150620994035402981440) (lf 1482805) (lf 1482805)) (lf 1558297154224209946) (lf 3293511)) (node (node (lf 10805764245) (lf 954857685714108460) (lf 10805764245) (lf 10805764245)) (node (lf 4362592305) (lf 9150593983432754987092) (lf 4362592305) (lf 4362592305)) (lf 15772475619) (lf 3219847)) (node (node (lf 53330676293661) (lf 7896125296833490157620) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 1103512765488545886) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507192058063) (lf 12214255627))) (node (node (node (lf 73735) (lf 7527091322972686172188) (lf 73735) (lf 73735)) (node (lf 3020201997) (lf 1053942375477182518) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 8560226089090658467876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178761)) (node (node (lf 11879587985) (lf 8043591158634331406380) (lf 11879587985) (lf 11879587985)) (node (lf 3691405335) (lf 123159664394326) (lf 3691405335) (lf 3691405335)) (lf 14832803997) (lf 3359063)) (node (node (lf 10404098780955983101962) (lf 1008900881242652716) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 8634112172065223917654) (lf 13624713411) (lf 13624713411)) (lf 128108608643271) (lf 918820090991050759)) (node (node (lf 1335331) (lf 8043744285419708792884) (lf 1335331) (lf 1335331)) (node (lf 130305886871749) (lf 7674755336560062316552) (lf 130305886871749) (lf 130305886871749)) (lf 132507057856721) (lf 14362402902))) (node (node (node (lf 352267) (lf 9150449837458353291292) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 8043699256020504772672) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 8191210149419573297200) (lf 48934106488855) (lf 48934106488855)) (lf 3293467)) (node (node (lf 12013723795) (lf 8633895976193365557292) (lf 12013723795) (lf 12013723795)) (node (lf 8120623157) (lf 136354475212896) (lf 8120623157) (lf 8120623157)) (lf 122610245099727) (lf 3424613)) (node (node (lf 2214830093) (lf 7527091336166825705524) (lf 2214830093) (lf 2214830093)) (node (lf 117111747289221) (lf 8855473106447699329120) (lf 117111747289221) (lf 117111747289221)) (lf 136905372803303) (lf 981879282806915079)) (node (node (lf 55528894275589) (lf 8855446060660679245876) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465223) (lf 7674539165976971395084) (lf 5436465223) (lf 5436465223)) (lf 2023635) (lf 963886877550231636)))) (node (node (node (node (lf 1204359) (lf 6715389547731715719196) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 116560447045686) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192721) (lf 8560226080294565445652) (lf 62128917192721) (lf 62128917192721)) (lf 16712130791)) (node (node (lf 7527046280383705464964) (lf 8634031075386093895708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8634058116775067467840) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 8191291228506517274698) (lf 14564384981) (lf 14564384981)) (lf 3227961)) (node (node (lf 7822230220957683957892) (lf 126455380754476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 368669) (lf 963886875201421396) (lf 368669) (lf 368669)) (lf 1013431976714698912) (lf 3391859)) (node (node (lf 10805829787) (lf 9150449850652492824628) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 1103512759985618956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177901) (lf 98962757812235))) (node (node (node (lf 4630814725) (lf 7527082315773431414812) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 8855392018564662329398) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107603027) (lf 8560262112390119358490) (lf 6107603027) (lf 6107603027)) (lf 16376496348)) (node (node (lf 927828394321723526) (lf 1053928081826021404) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3557187605) (lf 13691027532) (lf 3557187605) (lf 3557187605)) (lf 999920078253867210) (lf 3391821)) (node (node (lf 14563942551) (lf 8265105209906579554348) (lf 14563942551) (lf 14563942551)) (node (lf 4362477601) (lf 8855473099850629562452) (lf 4362477601) (lf 4362477601)) (lf 15772442787) (lf 3408255)) (node (node (lf 12953329823) (lf 8486421107193269551156) (lf 12953329823) (lf 12953329823)) (node (lf 8634058124478159274122) (lf 7674476113383164837896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131957436235982) (lf 981884783385329718))) (node (node (node (lf 1122439) (lf 8633895967397272535068) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 7969849215037097885734) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244301)) (node (node (lf 1204243) (lf 8633886968994110799916) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (lf 6510338139) (lf 3359067)) (node (node (lf 14698127515) (lf 9150593961442522431532) (lf 14698127515) (lf 14698127515)) (node (lf 14161600707) (lf 1008926170010091610) (lf 14161600707) (lf 14161600707)) (lf 127008828350631) (lf 954848888546885643)) (node (node (lf 3422904355) (lf 8634040095779488186420) (lf 3422904355) (lf 3422904355)) (node (lf 121510062301381) (lf 7969930263337716285448) (lf 121510062301381) (lf 121510062301381)) (lf 1085498367919390896) (lf 15033524320))) (node (node (node (lf 1400971) (lf 119857237147676) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8043735284817523802176) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8560262124484747264048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277089)) (node (node (lf 46732801122323) (lf 7527136367765052981292) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405189058732671028) (lf 16643981412) (lf 1405189058732671028) (lf 1405189058732671028)) (lf 1008928926708908190) (lf 3408231)) (node (node (lf 86322065875085) (lf 8264961099116549947444) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924366468) (lf 9150666047623862812768) (lf 116561924366468) (lf 116561924366468)) (lf 136355549880550) (lf 819754097288069172)) (node (node (lf 99517413499043) (lf 1080962874132430900) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 8191075021639542636556) (lf 6375989319) (lf 6375989319)) (lf 1728691) (lf 1053958868151468043)))) (node (node (node (node (lf 1597579) (lf 7822194192156302082076) (lf 1597579) (lf 1597579)) (node (lf 15637733513) (lf 12214632502) (lf 15637733513) (lf 15637733513)) (node (lf 132506252353743) (lf 7969741119849947774998) (lf 132506252353743) (lf 132506252353743)) (lf 16577781943)) (node (node (lf 385041) (lf 8634040082585348653084) (lf 385041) (lf 385041)) (node (lf 1482931) (lf 8634085138372831739968) (lf 1482931) (lf 1482931)) (node (lf 136904298930389) (lf 8560289163674697580624) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 12282159251) (lf 8043699245025388494892) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 981901273710936148) (lf 12953575607) (lf 12953575607)) (lf 6913040483) (lf 3252619)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (node (lf 129206509478091) (lf 1103490770289606676) (lf 129206509478091) (lf 129206509478091)) (lf 62129856929895) (lf 1053941278180196404))) (node (node (node (lf 10000375941) (lf 8264952078723155656732) (lf 10000375941) (lf 10000375941)) (node (lf 15771984035) (lf 8634040096878999814198) (lf 15771984035) (lf 15771984035)) (node (lf 14698586323) (lf 7969876233336327274528) (lf 14698586323) (lf 14698586323)) (lf 210014640521278)) (node (node (lf 5435957257) (lf 9150638988642703196188) (lf 5435957257) (lf 5435957257)) (node (lf 3557072917) (lf 117661971955796) (lf 3557072917) (lf 3557072917)) (lf 15101305051) (lf 3178833)) (node (node (lf 14563844233) (lf 8855401020266358947884) (lf 14563844233) (lf 14563844233)) (node (lf 12953567392) (lf 981902373222563926) (lf 12953567392) (lf 12953567392)) (lf 1603338648727093284) (lf 3539327)) (node (node (lf 106113677893777) (lf 7896161325630509187124) (lf 106113677893777) (lf 106113677893777)) (node (lf 42336231399437) (lf 7453250292487068925960) (lf 42336231399437) (lf 42336231399437)) (lf 62129856913457) (lf 12885426187))) (node (node (node (lf 1188959098322862084) (lf 7822284264148849655836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 792728653582860428) (lf 123158187999296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 8560199068592405823526) (lf 119311307415701) (lf 119311307415701)) (lf 3227925)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 126458467762266) (lf 135802505322663) (lf 135802505322663)) (lf 6376087639) (lf 3490139)) (node (node (lf 8043492070650799079562) (lf 8634112148975479734316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 1053962166686482522) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076843046387410583718) (lf 1035913685262712860)) (node (node (lf 15235063971) (lf 981883681524891700) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323533) (lf 8560262102494514708488) (lf 130306155323533) (lf 130306155323533)) (lf 974931) (lf 1138788))) (node (node (node (lf 81000833945388945089052676) (lf 128653330300956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333678124) (lf 8634031095177303195712) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8191327264458147414166) (lf 7969930296323065118788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211559)) (node (node (lf 10182981059645553156100) (lf 8265006130714777223212) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819259547) (lf 131957099724906) (lf 12819259547) (lf 12819259547)) (lf 53332690018385) (lf 3391851)) (node (node (lf 990879889489084556) (lf 8855256909476329340980) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151171) (lf 9150639029324633423974) (lf 118211393151171) (lf 118211393151171)) (lf 1630363545429098538) (lf 12080021511)) (node (node (lf 810742502000967812) (lf 9150620987438333214772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966989007) (lf 7674638245168773726220) (lf 14966989007) (lf 14966989007)) (lf 2007221) (lf 1117010364392734806))))) (node (node (node (node (node (lf 548875) (lf 1053965467167572064) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 7822284278442500816950) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972615) (lf 6493974571253223391252) (lf 14966972615) (lf 14966972615)) (lf 8121147447)) (node (node (lf 112711552868493) (lf 8633995046589074866204) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 8486466149786613104704) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 8781695121958818873412) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 12147990677) (lf 9150449846254446313516) (lf 12147990677) (lf 12147990677)) (node (lf 12752076954) (lf 9150548943038434689100) (lf 12752076954) (lf 12752076954)) (lf 1585320401457315872) (lf 3375473)) (node (node (lf 4228128799) (lf 7896071253637961613364) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 1103463281961631756) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458493610) (lf 918833285130780683))) (node (node (node (lf 1089541) (lf 8486276978811053899804) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 9150503894947532996662) (lf 96768164659336) (lf 96768164659336)) (node (lf 1080987069898670284) (lf 8191327228716233981974) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 136905708437736)) (node (node (lf 1302673) (lf 8855419025868775440412) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1080969471202197568) (lf 12282388627) (lf 12282388627)) (lf 1794139) (lf 3293509)) (node (node (lf 118209782145171) (lf 7896161321232462676012) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 1008922871475208276) (lf 1581121) (lf 1581121)) (lf 6913024067) (lf 3473785)) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (node (lf 129206509461699) (lf 1103500669920936016) (lf 129206509461699) (lf 129206509461699)) (lf 7449960527) (lf 864791193073483830))) (node (node (node (lf 13221798021) (lf 9150395794262824747036) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 1008906378800791606) (lf 3020251173) (lf 3020251173)) (node (lf 14430134419) (lf 8781695102167609573408) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 10805715085) (lf 7527082324569524437036) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 3424597)) (node (node (lf 118757994446984) (lf 8634058105779951190060) (lf 118757994446984) (lf 118757994446984)) (node (lf 6644342851) (lf 8855446079352376918102) (lf 6644342851) (lf 6644342851)) (lf 61029808136231) (lf 819740903148535836)) (node (node (lf 15101075617) (lf 8634031088580233429044) (lf 15101075617) (lf 15101075617)) (node (lf 114912724082885) (lf 7453367386077380771848) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792259289136) (lf 13691314252))) (node (node (node (lf 1187977) (lf 8486367050803601473564) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 8560289140584953397286) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195163)) (node (node (lf 10403094675) (lf 8264961094718503436332) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 126458870415456) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025195679) (lf 3514795)) (node (node (lf 1946378261) (lf 9150666019036560490540) (lf 1946378261) (lf 1946378261)) (node (lf 11953868503918561476612) (lf 1053965465221365856) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 66527500755045) (lf 810742499986800684)) (node (node (lf 1351717) (lf 1008905279289163828) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 5682272791614206427148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251) (lf 16107266160)))) (node (node (node (node (lf 1204357) (lf 1117021359509012586) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 8633941017687197483062) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 8191102047635353419796) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 112711552966797) (lf 8265096193911231774748) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174817457) (lf 8265123235300205346880) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 8560289158177139441734) (lf 66526963769429) (lf 66526963769429)) (lf 3309875)) (node (node (lf 14295670933) (lf 119858310889516) (lf 14295670933) (lf 14295670933)) (node (lf 532509) (lf 9150639015030982262860) (lf 532509) (lf 532509)) (lf 123709890961617) (lf 3482023)) (node (node (lf 6375596059) (lf 8486367063997741006900) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 1103486371706159116) (lf 1663051) (lf 1663051)) (lf 15906726093) (lf 981883683873701940))) (node (node (node (lf 4630585349) (lf 6715425576528734748700) (lf 4630585349) (lf 4630585349)) (node (lf 127555161325704) (lf 954863183272247350) (lf 127555161325704) (lf 127555161325704)) (node (lf 1080987069898653840) (lf 8191102050933888303130) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2007277)) (node (node (lf 1302663) (lf 8855446047466539712540) (lf 1302663) (lf 1302663)) (node (lf 434227) (lf 9150639008433912496192) (lf 434227) (lf 434227)) (lf 1558295504352788506) (lf 3195211)) (node (node (lf 10134659209) (lf 8634031084182186917932) (lf 10134659209) (lf 10134659209)) (node (lf 4362592289) (lf 1053958868151599188) (lf 4362592289) (lf 4362592289)) (lf 15504007363) (lf 3416479)) (node (node (lf 10625612834976808796176) (lf 8043699249423435006004) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8634004080183119200394) (lf 5682227753418909384712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407411994831) (lf 12214951990))) (node (node (node (lf 188423) (lf 7896026204447548293148) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 8560262117887677497380) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 14027071633) (lf 8264952087519248678956) (lf 14027071633) (lf 14027071633)) (node (lf 4228309031) (lf 14362116182) (lf 4228309031) (lf 4228309031)) (lf 14832738461) (lf 3408215)) (node (node (lf 10671595675) (lf 8486511174787770613804) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 8855473100950141190230) (lf 14161584323) (lf 14161584323)) (lf 135805726957799) (lf 918820090991050763)) (node (node (lf 2617548835) (lf 8265105214304626065460) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 8191264170624869285896) (lf 112713566560397) (lf 112713566560397)) (lf 132507057660081) (lf 14362435670))) (node (node (node (lf 614411) (lf 112160655638556) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8633995066380284166208) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 8191264192615101841456) (lf 47834326425623) (lf 47834326425623)) (lf 3522847)) (node (node (lf 14161240211) (lf 8855256905078282829868) (lf 14161240211) (lf 14161240211)) (node (lf 8120705079) (lf 15435874404) (lf 8120705079) (lf 8120705079)) (lf 122610245099679) (lf 3457381)) (node (node (lf 1946329101) (lf 7822239241346715402292) (lf 1946329101) (lf 1946329101)) (node (lf 116561924366530) (lf 9150621011627589025888) (lf 116561924366530) (lf 116561924366530)) (lf 16175145191) (lf 981879282806915083)) (node (node (lf 10773132750418740527108) (lf 9150593965840568942644) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6376005711) (lf 7969687071156861091852) (lf 6376005711) (lf 6376005711)) (lf 2023603) (lf 1008922873824018516)))) (node (node (node (node (lf 1335431) (lf 7084324429206577840156) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 117659958689846) (lf 11208532105) (lf 11208532105)) (node (lf 12396716465226540220432) (lf 8560262109091584475156) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16712130775)) (node (node (lf 7527046286980976582794) (lf 8855392004271011168284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 8855419045659984740416) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930391) (lf 8781695125257353756746) (lf 136904298930391) (lf 136904298930391)) (lf 3277113)) (node (node (lf 1237015) (lf 128654404042796) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8855401042256591503444) (lf 1564735) (lf 1564735)) (lf 1013431976446263456) (lf 3424627)) (node (node (lf 10805829783) (lf 112162266251316) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 1103473178103300116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301) (lf 1053941275965161479))) (node (node (node (lf 9463472261) (lf 7822230220953321111580) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 9150539923744552026166) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 8191147090228696973344) (lf 6107619411) (lf 6107619411)) (lf 7449862207)) (node (node (lf 1140957193) (lf 1080949679992897564) (lf 1140957193) (lf 1140957193)) (node (lf 434213) (lf 126457528238156) (lf 434213) (lf 434213)) (lf 999920078253867162) (lf 3440973)) (node (node (lf 14563860617) (lf 963864884968865836) (lf 14563860617) (lf 14563860617)) (node (lf 106115691323553) (lf 8855491114249139077204) (lf 106115691323553) (lf 106115691323553)) (lf 1603338648727339076) (lf 3441023)) (node (node (lf 10805813393) (lf 8633995059783214399540) (lf 10805813393) (lf 10805813393)) (node (lf 1679437) (lf 8191029983444245594120) (lf 1679437) (lf 1679437)) (lf 131407344877774) (lf 1116992772206690358))) (node (node (node (lf 1237127) (lf 8855256896282189807644) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 116561118134336) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544182333624451366932) (lf 8191210143922015158310) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3162383)) (node (node (lf 1543675923) (lf 8855247897879028072492) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 136353804124246) (lf 105015642841255) (lf 105015642841255)) (lf 6510338135) (lf 3391835)) (node (node (lf 120407194820755) (lf 1035922479141126188) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 8486511200076538052698) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394310) (lf 963856091224653852)) (node (node (lf 11208532131) (lf 8855401024664405458996) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323589) (lf 8191291192222633558024) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367650955440) (lf 819207))) (node (node (node (lf 1663115) (lf 123155772080156) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 8265096213702441074752) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 8781623053369664536624) (lf 122610110881943) (lf 122610110881943)) (lf 3178789)) (node (node (lf 46732801187861) (lf 7822284272944942678060) (lf 46732801187861) (lf 46732801187861)) (node (lf 171531867521078) (lf 128658296356966) (lf 171531867521078) (lf 171531867521078)) (lf 1008928926440472734) (lf 3424615)) (node (node (lf 88521223348365) (lf 819754094939258932) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1117019159478976612) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 864790088797028359)) (node (node (lf 12148121765) (lf 1116991671688265780) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 7231862344203410636812) (lf 7449862223) (lf 7449862223)) (lf 1108019663920054450) (lf 1117009264881107028)))) (node (node (node (node (lf 1335443) (lf 7895981168451274506268) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 126456051843126) (lf 11879620745) (lf 11879620745)) (node (lf 132506252353741) (lf 8191102048734865047574) (lf 132506252353741) (lf 132506252353741)) (lf 16577650871)) (node (node (lf 647179) (lf 9150548916650155622428) (lf 647179) (lf 647179)) (node (lf 12148170915) (lf 8855446067257749012544) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 8781695128555888640080) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 14429642899) (lf 8265060173910305767468) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 8486484175180238897236) (lf 12953575583) (lf 12953575583)) (lf 7181475939) (lf 3375481)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 1103503964429336596) (lf 120410282221763) (lf 120410282221763)) (lf 7584211051) (lf 1080962874132037639))) (node (node (node (lf 11074117765) (lf 810733701544968220) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 8855401025763917086774) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916739) (lf 8191237162221244547104) (lf 14295916739) (lf 14295916739)) (lf 210014103650366)) (node (node (lf 3288604689) (lf 9150666010240467468316) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (lf 14832853205) (lf 3244369)) (node (node (lf 14563942537) (lf 9150548925446248644652) (lf 14563942537) (lf 14563942537)) (node (lf 106115624206496) (lf 8486484176279750525014) (lf 106115624206496) (lf 106115624206496)) (lf 1892455) (lf 774704900767711239)) (node (node (lf 123705863938193) (lf 8043735278220454035508) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388872717) (lf 7674611221371986198536) (lf 44535388872717) (lf 44535388872717)) (lf 62129856716849) (lf 12886040640))) (node (node (node (lf 1188959098322862084) (lf 7896071240443822080028) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062946280693907620) (lf 12885721152) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406084) (lf 8781559997477323096102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391)) (node (node (lf 5570224147) (lf 7527091331768779194412) (lf 5570224147) (lf 5570224147)) (node (lf 855784546461073558) (lf 128657491050586) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376087631) (lf 3318163)) (node (node (lf 1286173) (lf 8855473077860397006892) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8634112174264247173210) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 1053928081825431559)) (node (node (lf 11476983971) (lf 8486484157588052852788) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 8781623031379431981064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811091) (lf 15436144742))) (node (node (node (lf 81000834017446539126980612) (lf 131951865233436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 8855392024062220468288) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061571222) (lf 8191291225207982391364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260711)) (node (node (lf 10537312403) (lf 864785693166534700) (lf 10537312403) (lf 10537312403)) (node (lf 12819194011) (lf 136355146301546) (lf 12819194011) (lf 12819194011)) (lf 53332690018337) (lf 3441003)) (node (node (lf 990878240020267148) (lf 9150404814656219037748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007486173379) (lf 9150666050922397696102) (lf 127007486173379) (lf 127007486173379)) (lf 1630363545428901930) (lf 12080701492)) (node (node (lf 1368103) (lf 8855491096656953032756) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 8191291194421656813580) (lf 16040730831) (lf 16040730831)) (lf 2023543) (lf 119853479051275))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117015861950873696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 8043645207327418089526) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714439) (lf 7010483405318030360596) (lf 16040714439) (lf 16040714439)) (lf 974951)) (node (node (lf 95118293049477) (lf 8855355975473992138780) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607917) (lf 8634040102376557953088) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 8560199086184591867974) (lf 53332287348821) (lf 53332287348821)) (lf 3244337)) (node (node (lf 14295474325) (lf 112161729380396) (lf 14295474325) (lf 14295474325)) (node (lf 11946770586) (lf 9150566957436944203852) (lf 11946770586) (lf 11946770586)) (lf 1585320401457250336) (lf 3408241)) (node (node (lf 6375612447) (lf 8043645206227906461748) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575395639430) (lf 1103464381473275916) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1062978719843958954) (lf 954862082686615559))) (node (node (node (lf 872488965) (lf 8633850931400998748188) (lf 872488965) (lf 872488965)) (node (lf 127555161342116) (lf 7896161326730020814902) (lf 127555161342116) (lf 127555161342116)) (node (lf 1008921229322190992) (lf 8560262110191096102934) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905708437720)) (node (node (lf 1695889) (lf 9150566931048665137180) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 1116998268758032448) (lf 1466531) (lf 1466531)) (lf 1558297154224275530) (lf 3162439)) (node (node (lf 118209782210711) (lf 8043735273822407524396) (lf 118209782210711) (lf 118209782210711)) (node (lf 532543) (lf 8634085149367948017748) (lf 532543) (lf 532543)) (lf 6913024035) (lf 3506553)) (node (node (lf 8191210140627843104918) (lf 136351522422836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129207314800843) (lf 1103503968992739416) (lf 129207314800843) (lf 129207314800843)) (lf 132507192090855) (lf 12214255623))) (node (node (node (lf 7231862348606289805445) (lf 7084369465202851627036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251149) (lf 8634085132875273601078) (lf 3020251149) (lf 3020251149)) (node (lf 14698569923) (lf 8191102056431446442020) (lf 14698569923) (lf 14698569923)) (lf 3482023)) (node (node (lf 11879456909) (lf 7822230229749414133804) (lf 11879456909) (lf 11879456909)) (node (lf 4228309043) (lf 136353669906516) (lf 4228309043) (lf 4228309043)) (lf 15101304989) (lf 3473749)) (node (node (lf 118757994430600) (lf 8855419034664868462636) (lf 118757994430600) (lf 118757994430600)) (node (lf 5033746499) (lf 9150593984532266614870) (lf 5033746499) (lf 5033746499)) (lf 108203214782563847118798918) (lf 864776899422322716)) (node (node (lf 123708011454609) (lf 8855392017465150701620) (lf 123708011454609) (lf 123708011454609)) (node (lf 121510062301387) (lf 7674728314962298044424) (lf 121510062301387) (lf 121510062301387)) (lf 132507192107241) (lf 14228185172))) (node (node (node (lf 106507) (lf 8633941003393546321948) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 7822338327135587500096) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 8781650069469870669862) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 14161191059) (lf 819749696892747820) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 128657893703776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025162959) (lf 3375461)) (node (node (lf 1946378253) (lf 7084369478396991160372) (lf 1946378253) (lf 1946378253)) (node (lf 11953940561512599404548) (lf 1080987063388242016) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66528037642343) (lf 11543830572)) (node (node (lf 55528894275619) (lf 8486511179185817124916) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854109071898083468) (lf 7305604284502109274124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007219) (lf 16644104312)))) (node (node (node (node (lf 1335429) (lf 1117021358502264843) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 8855301946572114755638) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 7969876226739257507860) (lf 62128917192781) (lf 62128917192781)) (lf 7986798647)) (node (node (lf 6346382602072256233604) (lf 954848889621086236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 981890278594658368) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509781) (lf 8781650087062056714310) (lf 123709622509781) (lf 123709622509781)) (lf 3178809)) (node (node (lf 117108525670533) (lf 123156845821996) (lf 117108525670533) (lf 117108525670533)) (node (lf 434221) (lf 8043744303011894837332) (lf 434221) (lf 434221)) (lf 1013431976714764496) (lf 3506545)) (node (node (lf 6375858207) (lf 8633941016587685855284) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1103500665357533196) (lf 58829979623499) (lf 58829979623499)) (lf 15906726061) (lf 1008905281637974068))) (node (node (node (lf 4630618117) (lf 7084360458003596869660) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8486457137089800208438) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8191291202118238208026) (lf 1728595) (lf 1728595)) (lf 2007261)) (node (node (lf 1695879) (lf 9150593952646429409308) (lf 1695879) (lf 1695879)) (node (lf 3557187621) (lf 9150666030031676768320) (lf 3557187621) (lf 3557187621)) (lf 121510733373595) (lf 3293515)) (node (node (lf 14563860629) (lf 9150539918246993887276) (lf 14563860629) (lf 14563860629)) (node (lf 532529) (lf 1080980466318475348) (lf 532529) (lf 532529)) (lf 15504007331) (lf 3359103)) (node (node (lf 10805829789) (lf 8265060178308352278580) (lf 10805829789) (lf 10805829789)) (node (lf 8634058124478226456714) (lf 7231754255613330292744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 131957436268774) (lf 954863185621057590))) (node (node (node (lf 319495) (lf 819740900799725596) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 9150639002936354357302) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 8560289139485441769508) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 14027202705) (lf 810742497637990444) (lf 14027202705) (lf 14027202705)) (node (lf 4228309015) (lf 126458199326806) (lf 4228309015) (lf 4228309015)) (lf 1826911) (lf 3424599)) (node (node (lf 120407194837147) (lf 8634085127377715462188) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 9150639020528540401750) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 954848888546885639)) (node (node (lf 2885984291) (lf 963869283015376948) (lf 2885984291) (lf 2885984291)) (node (lf 121509793849485) (lf 8560199052099731406856) (lf 121509793849485) (lf 121509793849485)) (lf 1085498367919587536) (lf 14630838362))) (node (node (node (lf 1155211) (lf 116558702215196) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 9150503900445091135552) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 7969930285327948841008) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 7748434236364146507923) (lf 9150404810258172526636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705077) (lf 15704342628) (lf 8120705077) (lf 8120705077)) (lf 1008928926708973774) (lf 3506533)) (node (node (lf 88521223397525) (lf 7896026217641687826484) (lf 88521223397525) (lf 88521223397525)) (node (lf 112163408068740) (lf 8855491120846208843872) (lf 112163408068740) (lf 112163408068740)) (lf 16712016103) (lf 1116987274648551468)) (node (node (lf 11611185315) (lf 1035926877187637300) (lf 11611185315) (lf 11611185315)) (node (lf 7449747535) (lf 8191048000041778364428) (lf 7449747535) (lf 7449747535)) (lf 1859795) (lf 116554944118795)))) (node (node (node (node (lf 1597575) (lf 94568469331996) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 119858981978166) (lf 15637733541) (lf 15637733541)) (node (lf 123709085573325) (lf 8560289130689348747284) (lf 123709085573325) (lf 123709085573325)) (lf 16712130743)) (node (node (lf 7527046286980775231620) (lf 9150539909450900865052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11289650596080848748562) (lf 9150566950839874437184) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 15101272279) (lf 8560262142076933308496) (lf 15101272279) (lf 15101272279)) (lf 3309881)) (node (node (lf 47832447049751) (lf 131952938975276) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 9150548947436481200212) (lf 4362592311) (lf 4362592311)) (lf 1013430876934635680) (lf 3473779)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (node (lf 113813212455107) (lf 1103486372243030036) (lf 113813212455107) (lf 113813212455107)) (lf 1080994218401956012) (lf 1053941277911760948))) (node (node (node (lf 11074084997) (lf 7896017197248293535772) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 8043744286519220420662) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 8191210140623480274976) (lf 5839151123) (lf 5839151123)) (lf 210014640652382)) (node (node (lf 2214731785) (lf 1116978477548732444) (lf 2214731785) (lf 2214731785)) (node (lf 434197) (lf 131955086458956) (lf 434197) (lf 434197)) (lf 999920078253801626) (lf 3457357)) (node (node (lf 10805747849) (lf 8486466138791496826924) (lf 10805747849) (lf 10805747849)) (node (lf 106115624206496) (lf 9150639019429028773972) (lf 106115624206496) (lf 106115624206496)) (lf 1603338648727339044) (lf 3473791)) (node (node (lf 12953329821) (lf 8855355988668131672116) (lf 12953329821) (lf 12953329821)) (node (lf 44535388921925) (lf 7453232278088559411208) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 12885426183))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 117660629778496) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531270608053633044) (lf 7453376409769309945894) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 1812111379) (lf 9150395803058917769260) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 123159932829786) (lf 105015642841239) (lf 105015642841239)) (lf 6510338127) (lf 3440987)) (node (node (lf 14698143899) (lf 1053936877919043628) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 8634085152666482901082) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394278) (lf 1008892087498440732)) (node (node (lf 11476967587) (lf 9150548929844295155764) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 8781587002582412951560) (lf 114912724033677) (lf 114912724033677)) (lf 1085497268139327664) (lf 1106020))) (node (node (node (lf 1155085) (lf 10469802012) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 954868680830386240) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609976533143) (lf 8560289146082511536176) (lf 122609976533143) (lf 122609976533143)) (lf 3195173)) (node (node (lf 46732801122309) (lf 7896071249239915102252) (lf 46732801122309) (lf 46732801122309)) (node (lf 171531867521076) (lf 131956831289446) (lf 171531867521076) (lf 171531867521076)) (lf 1004422578034032798) (lf 3457383)) (node (node (lf 720662262378037388) (lf 8486322028001467220020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883331) (lf 1117021358502264932) (lf 56630687883331) (lf 56630687883331)) (lf 61030076604459) (lf 864790093561856052)) (node (node (lf 11611185285) (lf 8634112153373526245428) (lf 11611185285) (lf 11611185285)) (node (lf 14027448523) (lf 7674584201973245181964) (lf 14027448523) (lf 14027448523)) (lf 2040053) (lf 981902375571374166)))) (node (node (node (node (lf 1597587) (lf 8043555121041219354652) (lf 1597587) (lf 1597587)) (node (lf 15637815461) (lf 128655075131446) (lf 15637815461) (lf 15637815461)) (node (lf 123709085556881) (lf 7969849206241004863510) (lf 123709085556881) (lf 123709085556881)) (lf 2039929)) (node (node (lf 81605370723245044590002182) (lf 8265123215508996046876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 9150593972437638709312) (lf 12148170899) (lf 12148170899)) (node (lf 16711885013) (lf 8781650096957661364312) (lf 16711885013) (lf 16711885013)) (lf 3178821)) (node (node (lf 12282224791) (lf 8486421102795223040044) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 8634058127770183745620) (lf 106115691372703) (lf 106115691372703)) (lf 6778806339) (lf 3408249)) (node (node (lf 14966579355) (lf 12080414772) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 1103486372377247766) (lf 129206375243971) (lf 129206375243971)) (lf 7584211047) (lf 1080962874132037643))) (node (node (node (lf 13221601413) (lf 8486313007608072929308) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9150548930943806783542) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8191291205416773091360) (lf 14295916691) (lf 14295916691)) (lf 3162371)) (node (node (lf 5436088337) (lf 6715425585324827770924) (lf 5436088337) (lf 5436088337)) (node (lf 134152566751396) (lf 14227898452) (lf 134152566751396) (lf 134152566751396)) (lf 14832853197) (lf 3342673)) (node (node (lf 87970997764232) (lf 8265123224305089069100) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953452704) (lf 9150566962934502342742) (lf 12953452704) (lf 12953452704)) (lf 61029942616135) (lf 774704900767711243)) (node (node (lf 123708011454621) (lf 8265096207105371308084) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920104516) (lf 8560054936911655288840) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 62129454063665) (lf 963875882433953856))) (node (node (node (lf 145136138895364) (lf 8043645193033766928412) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062946280693907596) (lf 126456722931776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406036) (lf 8191291208715307974694) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211543)) (node (node (lf 3422773267) (lf 7822239236948668891180) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161190) (lf 131956025983066) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6376087583) (lf 3408225)) (node (node (lf 18143888236565) (lf 9150620983040286703660) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 8855473103149164445786) (lf 55531042021443) (lf 55531042021443)) (lf 9076870067985174806694) (lf 1053928083772227612)) (node (node (lf 12013887651) (lf 8634058110177997701172) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 8560289124092278980616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1666396739890462770) (lf 15436177510))) (node (node (node (lf 112709673787525) (lf 136349911810076) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460909) (lf 9150539929242110165056) (lf 12953460909) (lf 12953460909)) (node (lf 9076770979996205891734) (lf 8560226106682844512324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309863)) (node (node (lf 12147925139) (lf 8486367059599694495788) (lf 12147925139) (lf 12147925139)) (node (lf 12013887643) (lf 136355548954736) (lf 12013887643) (lf 12013887643)) (lf 53332689952801) (lf 3457387)) (node (node (lf 990879889489035404) (lf 105565196386356) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023044291) (lf 9150666053121420951658) (lf 127008023044291) (lf 127008023044291)) (lf 1630361895557480490) (lf 12080021515)) (node (node (lf 56628540203047) (lf 9150639001836842729524) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 8191327223218675843084) (lf 13893198023) (lf 13893198023)) (lf 991351) (lf 1053962168632688730))))))
set_option maxRecDepth 524288 in
private def p24061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16342c345cd8b9a18ca6b5c0b5004e01726b4c4c90c65359e19182a1060d35962c982609ac70c740594d59834a35626a9c1a5199934ee2d985b11a5b14ac2c34d2b86860de266cc5a90165038e07181288e6300c415c80f880b7009c0b0805a8e5b10242d9466185a2336c33082068e57162c2c347178e2e34aa33ec6950cf91ca61fc84268b97172c319472380420dba38dc5f70c651c662c3853303f5076e0ed81fa8e2f19f434a82f08e2b101c05943d781920f5c049471186920dc2386c58f04bd0d361a7834d0be9096612c86328c9701743258cda8e07193402e46ff87b218ca37cc6e30a050b96066842685bb0b742f682e480fb019c03e41f3821207ca37bc07119b1060e6538a648233060c08c465580b234ea100c0670ca9017e025805e829701a40a5404f809e080203cc06700f10e56036839486f301441bc4205809e0812103c04f040d0e4e036839280f7019c03d46f58e461c52375c7230de91b3e39186ce8dcb1c8c37546b38e5a1aca349c71b0d25196e38d865a8d3b1ca46a9463f8e5218fa0c8c69d03211b8e37286e28db71b9436d46c98dca1b2235cc6e50d711bc638686fe8ddb1c3437b46b78e1a1ada36ec70d0dd919b6398866c8d7f1cc437c46a18e621bc234dc69b0d7d190e36e86428d2f1b7434b42978e060a5a34ac7030d2919ce38186728c831cac320468d8e561a8233bc72b0ced177e38c85de8d171c5c2ef466d8e22177a14bc68b052d190e3468296832319b40c840078c86001a320c641000d18fe31f800680b702dc025805a9a57013c6964cdb81b60134695415f8302057a663c5f7198d32fe02c8cbe875701d41d5409780de025a049c06f01250eb603a83ac876301d41d8421180ae084211ec0730479117e2fc845e870b01641c2412980aa04a2048c06f0121023e037808e812b01bc04a44658bf21192230c5f908c111762fc845c88c717e423142c18bf60b02161c5fb058518962fb86248c5317dc314415b80e2056a1c3c059070d0e2602c8388870701641c14cd38bf6336a655c35119a519c602b8caa80b719c402d415f80d2035c0af814a8d0b14c401146818d0a1a021c5c0590715358627984f5088212e26afc4d51261046606a81189abb232c4a48d5b85de23e269dc0cf1a753566067865187f602ca03ec65100f9355e2de84149a5b09b469646ad8e561ab235dc07301650ebe03a83ae85130a2405943b380ea0eca32ac02700f9027e04f86550e521aec20a4d55818a02ca6a9c655013d018602580608e271cb438985de80bb012c02e46518ca2027a338c6710359354632686529a7b10d426884a8846701ac119425380de031c1298d3c9a9f06dc0bc4d4d838a145a6a5c1a90675192632486c89a9312a439986d58e5a1b52390c7230e411b4636886e50e711b0e39686c29a8f182426a863a9a8b06dc0bf470b818a1c2a397c7310e5e346a6a1c3fd016519c6338864d8e3619326a0c34b07cd34fe65786e69a7b00f40474d3b87f202ca355c1bf067d074602781d08ca3195439486508d5316744ae467f8e361aa2101c67f0dba1aaa0e8c1d10405195e02686568d0b1cac3424cdd80ea1a261fb80b28caf027c32b8cdd0231191632286888e1701bc0ba870a8cbb1ca432e46698e0619a269cc1b7067d34ae0c481188cf31ca433c46658e561992353c7290d4d02f605e866f835a027c695866e8cc31984381867c8c971974394864a8cb31cac32c4d37817a1a0a668c07519a134d615c803103d934ce322867e9a6315e4697c7330df71cb437d4d2d83a20802341c279013e1a0c695c7290ca91c2e01d808e8c8f191c3854d298bfe18e4658ccb10c45349e0e2833e9a4b0ff42da4ced899a33b2691c49f0c4d192632487269a4317e43194d17851a345a68fc0650289347609182e29a3717fc31d4d19820a34562fd8d149a2f06a419f4d1585320b02689c6170c4d341e68385049a23141421886e11a1f1b142294d0d8c1618ea685c1051a1317dc14d82c09a0f1b0c39686de9a0b041c0bc4d038bf210e424984cb020e117a680c5f9053604341604cff8c2a1264313c5f70c4d1c5638a85de99fb10842e946c58e461b1267dc5f70ad6184c3124cf98d821b4e39886d299ef1b4c398871c99eb177c36b87230e291b2e39886ca99e70c0c18282a7047933c614880b299df133404181bd02f533b60dd808302f533ae2c684bf07420f72674c6370b82339e39787310e093396281842d8e421c8c3704425884a029c21641d983b2075c1834ce3860e338603981d70479337e03a83ff06a20eca15fc5fb057d3376381866099b70a6c15f4cd980e60c1a66bc19909e5335605580af0045076e0ec81db0be9334e02c83ff0705334620083b2999f18542774ccd881202ca665c4c507c533262f485ef08f9331e30986288a0f134c2834cc5898a0f9a661c0a3015a0722660c5950c6518ae2fb862a89030fec21541f381fe07cc011447b890217ac23d44f180b20d241c244ef89e202c4277450b8332142c1fd84f2997f0fe41c14cbd8b2a179465dc4cd0c6532e638f86e98e5a1ba265bc5e50b2a32d6262863299670e3c2564cb18e3a32be398872e995b17ac2f284a10c4d2d166568b2909122d12656c48b091a2c5221fc43d087e008a655c1dd042132a62688435094d329e52b848b14b5329650a848b1431) (q (ReplayFast.packedGroup 6 0x19b438e46538bde17a423f455d8bf632ea2acc55d0bd2156203dc02700f61c0c3294edf8bfe18da76cc3a10b0130862ca808d07cd2f66057801717b10d1e1a3839297b316442c583ac8e1f2f6461084850fa2127c24c87c70f963b7c377870f0ade15c476c87e29a231ee4184877c984334445ec80af015a015c02a8ed306461ea43dc8317093213d46104edf80aa014c3648edd8dc6385c28280f1035204fa688cbd9093e344276dc51b0a6934465ec8d110fa203c43e384991a961f2a76cc7d70ac2015c02987dd1c36079411282731c31344676c8bd9090a015402987d10f8e126409f87cb0352344276cc05500a604fc0db8ed91a121df276cc7c701ea1d226f6c4bf1b95327e00b800906e1323e30a8624985310c42284bd99bda189c02a805908f602bc309862b0ae216cc3e58c290fc6167c3ee4bc980b2015421c847e88d7016402a805317b22ed42358bc89853016402a8c9f191e11ac6144ded815e02b46f684f49daf02bc051842b0b22109a646ced7191a15046474ed78a8615146514ed58c761be439c4ed38c2e1892768c4c102a605e2767c1e51c353b3602b805505320b8a765c5ef0be6078a764c2a106053b1e66a83849d8b029c2da466f830a0cb43374ec3811e32ec0494ec1818a05c40474ebf86b217d275ec1dd0479360625f83991b013aee0e3841f0a253ae66aa8cc4837b107c0de8eb09d6f18043114eb5887a0dba759c51d0a693ac626385129d5f065c35d4e2789a6389c2ee85db0af23ab669786369c4f134c7138e9e9d5717fc3114ea98c6205ec0bc803b01253a9e1d083e49d4b1ae43774ea38c3a11e2750c59d1be714746f985789d3f134c2534e9d8b36148c2bc4e9b8b2a023412f4d2d80ea01cc6964e99867209cc2e14e978b461522384c6e50e113a561618e93826e0cfa365c6cb08e5016e0c0805a98ab184c3124c2198420b4462a4e918942189a24ac4951bd93a3e1468d269d1b071419d4e8b995e18e273bc07500de006c005858d1ced3a261b085349d0f0d84742c5df1d071b242284e8188a61b242ef4e7f899a0f8a73ec28d0bad39ee1b784629cf3166431c4e7786e20f9273ac06f00e60a1c7344e6f80de01c47374e738986123c6e74e718a3a14da737c4c7037e05ea736c43308a539ae03a8071097a10ec25c4e698b26097a733c1f504c1399610e833e9cc710ac1f14e6189a612a272fc2eb0f5939760db833a9cb701bc03884c71cb306e40bd4e578c92114a72ac6f50e69394e01f809289e3048c21c845d08fa11fc20284f09ca3077c0f085f49c9f17d40f08306990332a424584d10daa1b7c2824c3d82120b0a61dcc3b09f6140461e4c3b990213fc61d4e4d818e093c0494e4b8c0e18e2724c1970165391e20383889c8b15a457b4e438ace1594578472f8e5e1c72720c4411b7538fe28e85389c7b1aec0598071060d38ee2e18e398c8e1c9271bc18901b6052a03ccd5100f138d602280229c6714b430d85f49c63029c2d84681850a1654132c08504bd08ce13282790d0208ca13ec5bd04f938be0cd80e9025138b620283889bef0ffc6fb4e2b8af638a618a822f0601389e36d87390db21bc42ce85790bb218da712c257018e024a2d2c31b05420c0226ec4dd0b4a18da711c4cd011a05fa6accd59067d38861988e129c3f385c26a86c1195e18da70ec4a10c5535666ac85169a97383424384d51c2e0c543618d4a98370b3c60d4e1b8a3614da70cc59f0b85385e218848708a5385628d859f0a6e152435086e69c1b10c47064d078862121c26a8d0708a5384e2438e1189aa351c2828e0f8dc61ce2706c4871a8e114c36287349c17128426385109c1304141604e07899636a2702c5ed0581380e26186329c03130c22e4dff8b3a18e26fec4e3075937ee21d845c9bf3162c3194df786a20e126fac5eb0c4d37ce29a8df18dca1bf21b9c04306dd0db61b6801106e537be06480929bdb18543134deb89a614126f4c4bd0876117a6f3c29b060d379636186e90a6a17742284de388621b0c2284de18876118a6d8c08d1b61377e14d82c09bbb166431b4ddb8246376630e84829baf0a646e64dd5851a1742230c43908c1374e36284509ba31bc42bf4dcf8872117a6e6c61d02460b826e5c5fb0c65372611c83068afb16742be4dc78bce18ca6e2c1bf0675370e25f83a1096537062608dba9b7f1afc3584dbd8c3a048c249847c9b77054c25a44ab89a612aa687cd0f0dad36e6146833e9b6f07d46b84db5821e118a6d9c48d08a61144078835d1b6305fc1f381a9081a14226d7c43b096536b62f086329b57179431941bd837a06c40594da9820e117a6d3c5690c453696143833e9b470a1c19e4da18472160a6cfc2390601367614d83009b370a1c2e943c180da019c1e04d9980da01ac6c74d978e421bf26cac27f06710f0620783c09b2706a419e4d9189a234f436a8d4b8dbe352c2824d8f8a3a15fa6c6c58f0c65362e21984ac9aab01bc6aa4d89897e12e2345c5490dda1a2a6c3c03f012133161d783b3069633125fdc0bb016a02e45fd4651833203343284d85898e05fa6c1c035012136062758441096535fe2ca83e488eb04a423a81468d0b14cc3424d7d899234826bdc4cb0c650d561aa83530be935e6265817a9aef10e422e4d758dae129a6b9c407070935c614c82be9adf01540d080b29adb) (ReplayFast.packedGroup 6 0xd641a58f6f1ee63dd431783c70ba6175c5ce82f90a9b17d42a685b49eeb18cc1f385e70842358c1814f73850e3db403a8085079e02cc319831d1ee3179c1814f6f85fa056c0c9833c9edb106465ec4030ba50b9e65e82e6837b06f435d4f6b891a1162789cf1302893da67a3871e9be337c42bf4cbd897e054c65e84b49ec33d843fe4f678b3a15a465842e785ce3d7a7b2c6c90e4e3aaa7b1c4850c4d3d7e25f8dab9b5612d2780c59d1a5130261778a76941b0bbc506485397023024780886705da214a780c0f51c1a369e1778a86981322ec7808b4e980f0b8c191479190860c344c8476393fa274c4f885ff0912369a3b0c6f10e6e18e23aac9e9108227143aa89d28ebf0c346034759931220bc4c287559c1a05a47094747931627d4227c2ed12e90b9e01780cb87320e7403a82e70e8e08d40ac84bf01950b9e17e84bf0c66178417f879109620e641178075071a3aec604805500ae016417384831ebe17dc22783110ebe1d643b087630eaa1d1428e857d0bfe10c414a8f618dea1bf27afc41d038a144a7aec59f1c952e7e0c980b28f2312c425f8399073a08bc03a838d02b20bfc17e82350c661e44065cc090046107c042851307ce032c7ae47918bc217dc02a805700b21e443cb87a10f120b9c241851d0bfe1dcc3c5857f08621bf437a82cb058e2e7a7aec04504c53d6e188830910c12e065b88a4585de2a6a3abc83b061a26220aac2eb148901f65b882eb148d00be11a8159005e05541cc839d00ea01f43ab8c091702008a03ec23502b200bc0aa84bf07320e7403a83e70eae302403e80229eb3150c65844ff891613fa7abcdf10a6d3d562468af29ea712347a8c30914c93d3e2468afc9e9b0c2442b4f4b86220c244334f498e3e188a7a3c6c30df611442ee857e90b73d1c188830910b53d1e41a830d13053d164bf8f43861a20c2776c841061a263a3a3c7470eee0c343a1474786220c243a34dd385d6213a504c2eb141130ee2438a56980f2114602c2ed10592ece2438998973b0a1c19c4b9b8d92385a5ccc0f5035630141958c06972f0bac5184b9581ca044a5c5c2eb10a52e1e246848715a92e164c8897b05da280237cc193039100be0aa84b1097e0e641ce822f00ea08fc0ac82ff05fa08d4319802f1812008c37c8b81819e07dc13146f987ce01f602280498502098a017c5e10bee0e341da800900aa015c02c811305ce120c5d9840d078a1be43d7805900ae014c02485f7170a00bc07a876305d61d12017cb9d172e2e645ca8b9b1702063c017826f07e602d403e4b8580ae01545c68b85170e2e2c07a82d30e891be63c4879117461e5c3c5851d0afe135437c870097672ecc1f34c3981ea1ebe3fa82eb0f5d0f366e986fc82ab12fc1cc839d079a0f24045808502aa01d43ab8c0982ae02ca3abc78f06221d5a0aac15500ea056411a8023089f1d44188878882ab093c227801302aa1aea227c113089d13f617788ba889f18cc27e844e974b2ab4506c2eb141914061778aa2889f01d422744ff8b3e135465844fd85fa0ce2227c5f7046a055c01181c91dda113c27f8ba489f715f4421444f890a13f427d85011876113c60544fd981231f427e8c389747123424389d689ff2e8c27f8ba69e7f12344d34c119326263c4c58eab0a3a365c2bf4c09889e304427e8c0888eb25a417689a68347068c23a4e158ac63852773c6071dcd09f6060827c9c3f182470f44f1892613c23fcc58f0ff1389e2ce8e269d4f12fc7534e0b8372382a722c5651c893cde2608f3e9df712f477d4eeb9ce63baa610c4cd184139de2628e769c83158c70d4201862e343208cc4c11c8101360268118812f02d410040958b26162c2c88f33012e029c04a80931e7a00441d840978b26162c2c88f33075e0eb479e8011012d3cce79b8f329e8300f40fd4dbb875e0eb41ab8dba8ffb148c2bf406b80d201b403586d30d7e36642bf87fd0bba12b279fc153096d3cf63188f3b82a63ce625a85f3060d3cde0538f35847a00841d64f3381263cc6007823c9e5f103c2814f2d893a143a795c5ed06013ca6139833c9e4f06fc7584efb82a63bea792c2a105bd3c8e139833e9e430ad429b4f1f8bd618a278ec56f18a93c6e2b086249e3317c42ad4f178be60b8a78ac29b06053c4e07181469e231024787c1a509e53c3602081129e170d8471f4f0986220c4c46b4f078986117a782c307049a338a781c99f157e03d443b4f0181ea383223bc61d08ee0b8a77fc5630ad22be2721caf31c862bb203cc02700f1013e0e6826f009d360e0618d829dfb2064411836110353bee21d84b49ae714bc0114cb18bfe32c431b4cbf869232fa2a7c54f1ae501e605a807900b93be605b805c9def1634298839f0b0102e62638ee0805300a405c805c9deb3bd453a8489153d3bd6243848b14fd07560ea82108ff308e412e47ed807e023a3f5c7f90fda122c3f547f9891a12243fc4ef3899a05fa778c4c908c53bbe21984508797005c00483cb06dd3bb602c80550bca17e42f084830945143628686329dd7015402c847b015e02b46f484f28ccf12fc1f1465b8cb6199a774c1cd009d3b9e2cf85469dcb167c18b8e4a8c931924311407b816e01ea771c5f304db17b424141d184da0742278c61d09e13b862c986329767005c00485f906e105865e583bb176501ee0b0807a8e07))) (q (ReplayFast.packedGroup 6 0x5ec18189cd01e2065c2298323090a2c9a6e8c9f51ba227b27e3c4cd0e360e343c689db13c627647ba851d091a261c2bf86fd0e423aac17685610aca25c44ee820d0ab13f1604684cd00ea100c1d980170696308421080b30c6605342f3817b032e0c0a7dbc9df1f6e27127e1c1b502f53f0605783b29f7f0d641d9486793be219c4e24db3899a1c7c39386c30dc636ca7dec0cd02f53ee621984cd1f1e1b5c36a86c50dbe36ca7dbc4cd071a1c6c4338db1883a06e4289486793fe13344f48f7b091a3e3c433835d0daa03c436f8db09eeb02342668075050e366c7b683c508423dd47dac14d01653ec6262871a9f53186423c4fa38c2a11e27b0c5230c0e3d827bbcb6305de2a4c1438339067e07047b68eae9e43186c16f4ead886612347c788b90dad343e41f830d13192eae7d18838966b0bbc5494b27824611ea45ec48d15cd22b62b38eb6914f167c2b38d28914b066c074815a9147033421548a185da25ca44ec2ed12f506367568b2705ce337c1c684fb03190ca63c88329112e216c188830910be228c43148978622222e184886a8653216c2be859d0dfa1bc437d87370e0e21c42ff8639062a222c1868329107a22362b485c29117262c4c38f770a3a10cc0a48fb090e3211418689928f232cd43c8486988f6048c4bc418d845e069c2628cb70c66179c2f0818d1f4a0b1c3c38311112e223c2be851d0ad21bf43728f208f0f17843c3831110d222842198d0f0af921a6242848908f221c23c3c5e10622229c2ce8bab09b6227424b8478858f0b1c3c3831111291e1e117831110d222d445285ff0a3a10cc2bf86fd0e021bd436d82951b1621540a4874186363b2227dc4030b610b1e18888bc831b069c65b823f058e06344de88350f0e271c4e489c1061a15f42ce85ff0ad21bc437d87370e0e3b7c26e86390b82170c26f889e831b32dc11f888d111620e43a08845107a13ec21985690b3a17fc38086f10df61b6c39b87071b16129c26e86390b82170c193818d113f03041348682911732dc445889f0afa16742ff87010de21b6c39b8d8b1f6618e244fc9db1f76121424484791395222e4f184330afa1bf438086c50db6362c253816509b6114c44589d6911b278442189f3086614742bf86fd0e021b1436d8d8b094e059426d845313aa222e2428478858f27fc4f889fd13be21044e285ff0ad210cc16386230e3e1b0c36a8fb8858f1214244847913a5069e16381a71116223418888af115222b444f88a38afa17fc28e84330dfa0ab437a488d911a0c44451848d1c4e2282687c6fd11731b14455c2b708a522867dd88a09147389c45341a7834e0c4444941a7834e0c4445541a791720c4445188bb034e22ca45ccb6111722dfc433cf8f0866123468742c790ce3ea47da89e513da27ac4ec851d0afa16742ff8fbb08661bf437886f5090a122439b89cd0c7211ec163812312e53ed67da8fb7091a3eec71389da9f7714742b4857f0dfa1c847554fb99b1605942294fb79c4e278a7dac9e113e637466e88f8e90cf27fc4f889fd13be27a44e281a78bfe12342b481a689fb13f44334fb3862a05241814f95861229ea756c2e7164e3e42599cf9516662c8430387fd09a63ab27d8c6f505260c0a7d7c7070b813e9e303859f0c6d3e462fb8633098a08bc1c68f911f4d3eb609e833e9f5326f44e38e27137d3e467d4888b1f223eae18888749f232234713831110e522367c88af091170c44445888c9f2314742bf83110e023e444524fa9933a2694713899a9f4f268c7d2c31110f53e8e18689869f430c841704f9f8c2615527ccc38d1e963df43ab897f061a3e627a5cf4b13452cd61888869861221a245cc8b901ea2cd27cec4d508e53e6e2ce85a315ed3e6641c8e271085222e4458e2711293e5e2ce85a316d53e562ce85a3166527e62ce85a313f13e4e2458aba834f188c21981a69f231b6c7c7c4331d3d3e362198e9f091a33dc7554f8b888a17d27c3c40308323e1614185d29ed317fc7b4862299f310cc67c8d8a9ef7277c4f489ff0866123474f8cf999f211426f8c51d1be214d25a1c4db16853bb679f89a70bfe188c694871f0b461b544e88ca913b932062d18cb0981711140928dd8974b0bbc5b14b99808a0dc2593c2e705f228c67be8f44832b02cc757819504da0c0a429c2ef15e51d7e2f683028c5f18bc1848f871eb518be3ab8f85130e264c640898482c708bc0b18eec834f33dc74f4121845e0c0c76481a7052618bc09083091eb6216c188885f10d6218c21985ff0a3a33d474f4121974a1d7c5938a47062e0484429475f973228c458f8f7b112518be7c481638ebe261c41789890c5e134c0b1816518153e264ef8841131e27a47bd89789ee3144c3198eaf1ee13e1e188885f10d6320442e4f85861a20e44228c81106d3e0e4ef89e913fe32044e94f818182027a5cccb9909f93dfe1778a7a8a0f141c7bec3090622215a7a1c5710e360f1c2eb450785fe052417c822f071a141c7a1862e9ef7134c0d58317186d18be7bb89828a0f15341d9834b06b20d5c1c689c513be21044c789e91b161b5436f85068a9b107466245078356141c31783c70ba615342eb450787ce10342834f7986220c247ad885f10c637442554f77930e262c6c58dd18a3a374436c4f738ba63dbe2eb856d0b690be603a82871eda0ecc00b801f06ae) (q (ReplayFast.packedGroup 6 0x60c6822f00ea0e3400084c50e3600bc00b805d07ee0f2420e841f016613ec04c83291e9502660338cb5063a2e4431a8b8c80bb00040178cdf031a0e3402e809d09f632d42f28098813b00040178017098a3e1c7b8808519890176000802f19be08d40c6838d1636001402e84fb0133131438d822f196a143c2428099013a0b1c3c383110ea502763d1879f1f761e4a04ccfa50f310176000802f002e13142898f8703263ae2017c0cb1ebd00161ab80ed19aa0eca000c18d00d2019c00083c7079200145c48632800b00bc00083c7034e0fdc1d9801f02b60f2417c83e6800300bc5ab8f99049e00bc66f818d0b6e00047c38121076602146a040018132001404e806900ce0ed41e78be717d62fbc20a86bd0cfe19341bc846908de2fb45f28099000201a4033813500ba2eb2090c24f16ae00bc00b818d00d208bc03a838d1f0e1c6c14183b30166007c00881130242065c19081631ef2283440741218766007c0088113002e01d4059871b071a04841d98357002e337c03a838d03520654317424f96ae00bc1278f98834f337c117838d0c6617dc0d3424f805e093c00f83b308063e12127c24f079e2d5c017815b07cf0a0c0588506849f00bc7c383b306960f9c1278f7296af00bc1c6822f05f2337c7c881a6805f00bc7af46358c6a2e4a1e2c4c9078a0fdc22e843d08760eca59dc6130abd2cd60d58c40964b2c944c74b338ad22692216c505085a188a595c1930392056c053801f07652ca626a8b3a964b27a442081ab1f052c6e006801102b602c41d94b158ad22bf254dc34b0fe12036264836b1b691ffe37e86e51d651fc624f845c8d131bc46c7457d85de3ee454d433d836e0cf20c6c18d05ce08bc1c687630fe212ae3ff880d095615f434483091f9229da45ec2ef05d62812344c30914f915f6255880d0ffe1d8c117838d0d123a842be838d05de22f2344c68906123f245474a0985de2822552c2eb140d29161778a8e8d130c2454a44ab901a1ffc046801719be08bc1c68689148a0234266822f163612ac713857d154a2c92255c22f165e2ca46c78b330e021b6c74f84ab195210bc0a48b1502fa376c0bd4b1b96423f2458d4aa59f8e3962522c08d002e1a24046838d148a3a846c7857d1f722d9a522cadf0afa1bec3838e5915b120363ff8763011a133400b880d148a0c2438d8a7e948b13341c6871b0d122ce45918e27165522f66c78aa4901b1ffc11784cd0e360e344068ea10afe14742be8b78901b133438d8ae08fff1d8c40687ff1efe1d8c40687ff011a133400b8075071a22f47dc8a45037205ec7a38eb0917b20343b18b350fff2b0c04680170d120e343ff8fb91179005e00b8fc0917b0234266838d16ca2dbc2b481b702f605246c586d70e4222f475547ff811a1ffc5ad8b610d1217fc2b48b57091a188c38f8db30dd2177429b81e504fe098a406c763099a3024406871b166d2036266880d0e363d3e1848aac901b10cc04684cd071a1c6c406868916e2134c7c786d70daa1b1436f8f4f1f693da622180229813133438d8b628fe30b9c0c6876319be08bc1c68fc50fe23dd44018a8d1b6230247a9c08d099a08bc28e857f06121bf438086f10dca1b6c39b8f5314ea107461085cf06ba158429a4f5389a63a7c2558ca91dbe10bc0a48a710b4605f40bd8a791bb7186409584829b633dd4046838d1d423ee46c782ef099a36c454c4a8d9eea133438d8a8d061229fa546cf75071a3a846c784cd0e360e345468db116d12a3621984d31f1e1b5c36a86c50dbe3d4c7da48039eea3f144018a8d061229ca546c4cd19be08bc1c68a8d083a308428785cf06ba12142b08f68951b08bc1c68309151a2a3c246851d0afe1bf445c842f08620bac5408ddb140d3dd67e282871eea3db400b83b29007133438d88031eea2c9e1848a968fe30b9c0c68fc50ec63ddc40287f11eea3e52402cfc5011a133466f838d086620142a6841d072e3084287835d090a11441b886c100861b4c0be81491b152016266871b011a0e345278fb9100a3dd45c04a4f8866133438d838d16e220342698e9f1eea1b5c36d86d5155a1b1439c86df0402293c5938fb58a0a114c0d480f11c452c9e2428487164e2d3a7bbc4cd0e361d8c3ff8f769e8f0fdc20f8fb48f1f0bb44c64763845e0e343c787631e8e3f2c7e686fb1d421c1c4e089c7139239662b48e589f9b15fc28e857d13e53f2e4ed89e313c23f262b4857d1cb23f1e35f87049e8f133438d4ea1886602342668075071a1bf438086c50db6362c0a4817d01e2115c1ae8c2107ee0ecc00b8f469cb3167475085c106ba103461048698c160c5c31c4763811a133466f838d13e2277c3cb89c513fa1c6c4ff88670bfe15a4344898f1cb205246c586d70e421d8c31182ed090a21a2344c4cd00ea06fc75d817b1d6205343444fb793060bb44b6444f889e262a450c8a113113d1e0bd80cd1d9306bc059478f899a337c117838d0e363edc7e2878f138226f43c489c90a3a3dd42bf89830dfa1c0437886e50db61cdc76489bf083a30842e7835d0ac23aca764c4d30956346c1008149062a3b244b6478f899a1c6c1c6878f083a30842e7850f06ba15842428f470e3e3aac4d3478f899a1c6c046838d1f8e10cc6e885ff1f7227943c7851d1eea15fc37e87010d8a1bd436d82931b16129c0a484db02fa) (ReplayFast.packedGroup 6 0x1741c6816b02da12bc1828307062a17c4150826d0a3a0c4c78488bf0c16213c2cc85a3082a23420b6c16b00ba1c6c784416b84b201741c6816b097612bc182831502ae09b428e899506c20c4c46685ff0d6212341df816d0e8e103439985611cf2173a0b5c25900ba0e340ab86330bce0c04136851d062a26541b085ff0d620f0c1df816b081a1ad4427cd310c711ad62cc85d3066a0db45d046b18bfe1ad435886e5195e14d431c86b98ac216646ea426d8626233a0abc30d02ad077e0768f311e663af403a8dbb02a605ec05883a319aa12d40be8cf303be17ac09581b7180d096602e826d0d72265c12c881b861e206a425c3090f270c3c47a46b98622017413683cf8626231a136c05d045e0e34136879304b220ec12c884b1006363c37e8701061e1b9435c88191dfa0f3a425c833102220f41b08d8f04971bf438086e50d723c2c12583c290772104413c30f104d20de187880f85d6204a401c30f10451e4e136805d045e0e3418887928fe7186c79247938f261fbe18988d28f270c4c46788c506c2363c37e87010dca1ae41e7ceb3077e15842068e7c84db0174799822f071a1e4c1e7826d0fe62ab43f789928fe70c243f989fe84db0f3c02e87931e6608bc1c6880304da1fbc402c30f12011fbe18788f311fa1fbc40a426d905e13040a9811902f606e41364803879e0174799822f05de0e343f988018616234a3f9c30b119e231440887ef86c2363c260815302fa1bf425a80f10d8a10bc22b47939e6a1d661fb84030ae2173a1e7c05d061a0c440abc313118103b600e823c813300f4048405d813209641e781570e3612bc1828307054203b402e832281db029405883ad002202440764757917a3eda0abc09904b2055c1e7805d10b51d560f2828304b911e62b28eb682af055c04c8259079e01747a541578eae026412c83cf00ba1fbc13287550eb221ac42c8861097618bc79c85e70bc2178c0ab830110c60c8c28e83610f261d1c242848908f221723c9c5610aca2194106855a8eb31e4c31785e1061221143ac8485091211e441b47938f2622ba0c6cea303191d5604c8259079e01743aa418d831a11e41918f2a8eaf026412c83cf0eae0176143856b04ba097c01e8091019201723f7c5f309620c1a3d1c5a313191e4e177883a8eaf09643ab8f4a8f0f0bbc4d1475784b21d5c3b1c763111621123b1c30d0622264a3abc3cf0132096424687550eb20bbc431875710b11d6641e88330eaf14741b087470ac20a0c12e825f0bae07dc06480908eab0c34188897e8e8f14d435eccb91d5519fe785864d9d4a0f0a31ac98105da25aa317c4bb0c6515ae1fb8cbc8a0f11240ac84b4879f0f3c2b58259062221ba1e7c64d079e15ac143822f013209641c686350e3612bc3a08cfb1f4a363c18886fd0e021bc437286b90e6e18bc42588830c16168c28346358c9a0f3c2b58287045e026412c838d0cfe1af445d863517151af6188856a8cff363c18886fd0e021b9435c862f111218d4175884a8c9b2bbc2b582590c9a0c44447464d879e15ac1178259071a193438d84af0e8233ec188884f11620a547b0843119fe2262326c3cf0ad60a1c12c8311116e374c31ac31b067115ae1e7899f0ad6265a283c5070c7115ae04c826504b218d442089b50ad627fc38d84bb050e0ce418a8cff0ea915ae1b08797071a17fc32689f70ad6121424489d308823ea22b5c287071a05b438f856b0c4505b635986c302d91936143851b0aca14d437386ef067232bc35c8315077e392c20685991b3518d6143822f071a363c37e87010dca1ae44ca862f86c23c2c1e181e500ee098a2b5c5610bae369419c83f7019a3aba283c31506710f3e12c885b079e08bc04c8259071a3d2c184831110c621646c783610dfa1c0437286b91e160f0c0f2807709570a0c13144158ad63e7a1f3c2830bad0f3e12c8f44879b126423c432986c230a2173c833107a0d846f8416d88b205b41e142c7854238ca136c981131626144c783611b1e10c477a83cc84cb0d441ff83ac84b31304127c1531b55066e1748a42805f000401783cf01d9058e0ad8d66805f000404c8121002e01d41c6871b02c61074289850f0c66093c24285e7060e052401784030b9e158442d8f7d10e22eac7558cf71b15058e00080990242058c42d418d831a06740d0826d060d063618083050bda066c24141638002026438d8121071a06340b1424f8326065c182418d861206347ad41638132058c05883b306ae1c6c000812119be093c18a819d03420c8418385ed09061d64438830d1809093e38d8121071a0c04182829305422cac7c487570e8e14744388bab0bfe10cc0d3ccf51f1d058e00081631b8e0c1a0cac5ff0c0e2dd20b1c71b000202640908cdf02b60aa418083150646302c42d801f0766100c20c838d02c63d6c1c6801f07661064201816306120636188886b1d5a217a0b1c757164a0a0c2ea85610ada3bb2090c28704ba097c7b683cf04b20ecc2f3801f060e032e180819d02b5026603a8001073212fc79c81570132032a076c28304bd032e31985e70bc20c04017805500ae301a04ec08b04bd02661cc828704be0f2402ecf6f1b3500be14482650165000601782e7000208bc1c684ab0ec500be1738cdf00020634117838d0ec63dd47e2802f10062a346d88f530fdd00be40088050fe5)))) (q (q (ReplayFast.packedGroup 6 0x6f600b80750766331400880c51d863b0404785e7060e06c40de4a9f8bfe174c2e785611d561c7c31986d50df61ff42f385e10bc6362c0a48307060608bc75e83351822363c2af830b12a926360dc8838877f0f240c6816500ba0e341d783f7077d1f0618581bf13250efe1df852983723ac21dfc3bf10210f260c6805d07920aca26fc34b17310ace1d782830ad501ae21985ff05de3aac45c871f0e3a1b5c361806b094e362c22984df01ee03cc159814b0e2619a4294851d0f82001a173c163045e0b9a1e4c41d000200bc610808d06962e64130426d871a0f241368b27153e3e3c26986db0e7208c41848aaa84db0e341e48be5061e09b23fec52308661b5437d87131b1626343fe4be59d5a2e361878d5c87931d543808f8f09a60f2436d89fb0f471ce41184701971a26221e4c48d1f1e134c36d86d50e721b7c76f8d1b0a0a0cb43d142318b46181c31b418d82ca01741c6818d04620f24380882117272e4c2198be5061e27725f2c51d0db21b6c3788d8f061e08bc2d288ef052a182c2ef4b93861e2522410c30f12b11c061c6894117261de4380830f1042133431985e1115e2f8e17588e497272e4c5d6c30f127d2e4e5c9830f103e133431985e1115e238e17588e2972712341d783f70806173c2b08eab061e1c7c48d8a4586c237924a0c9051d5a0c3c4a54905861e250247dc31b0fe708343f943c9871a0f244fa89e313da374428e84331f1e134c11786d70db6169439c897d1a1a182c18a8a450de90f261c687010792266c4ce8779886614742ff8f8f09a61b5c36c86db0dea1bc439c82931b1e38a468d466f8a3a3aac38f86e90df614dc1228d8e879317fc1c6883d13b627947c784d31f1a3ee436d856107921ce46ee85ce82cf27644d6848d02cd08c60c6816500ba0e3411888f9061219bc3bac30f120919be75684dd861e23ea118c755172623044c589930ef21dd44c485ff1f1e134c24686d90db61b5437887390dbe363c26e8d1b0a0a140c11880bf0cdd23e6184830f11f12e863aa897f17272e345ba8b918616235a5c6c30b11991d564c3830b1195063602e818d050e15ac1d786b7805e000474d418d80ba063435b8754954f0c54522c29306011d561c683af07ee100c5228755153f0c2454f4755954e2c9c7c786d70db21b943788d8f061208bc53787551e152a9e1848aa6948b2914592c2ef14b529162468ead148a14741778b9114d5063602e818d0d6f00bc00082831d35063666f838d075e0ec41fb840306ae2c944fa89b913c627b42198dd10d6e08bc242818d17452c964ce848d171a14745c984331f1e134c35b86db164a26025c9c9ad17230d843a38561050617525c6c98b13b62dd67c784d30db62c9639c83271a351ade1b084510d8e1b7435b86f11e160f0c6c781e500ee08bc130416596ea05945924b8b883a0eba5c4c7591f620eba5bac05d02ba00bc1d783f70806366c0b28f4a931b08bc4c64b6f851a3d0a2a6c149060903b603a84c5083a1534319851301623db42f3833519e60c04076815a96c30bac46d49dd92923e3c4a94165862205922a6c3b3002213142a68ebb011d05960ae805d02ca1c04017885e90471314411498d82920a4c1834701875e0a342b5416786c21d1a0b2c15d00ba267c0b2802f02ad05960ae838d075e0ec405380b1003e00441a5809102260594117816282cb05746c7870117560c3436d8d8b130205940b3836117c5058e0ad81628cff05b44ee8f8f13cd058e0b1830480bb2d8402e85930b22263433f8b6f0b26206a5b7c31116c12d9637e86e51c352d8633f899696af0bbc46c4b2b845e363a33fc05d0b22164c4c6867f1076164c592c3110fdd19fe33f830f00ba164c2c8898d0cfe164c188881696370a342ea49018542169418d86171d7a0b7a33fc05d071a24044cf8b1b06c2092c6c78247048a19fa125c36104952c6e2c88994951b186c03a87410b4a12c47988e51058e008a521c3210d752406480805c93ef135431b498d8c62077c79e49018b26230a46cc2eb11b123ce62a85b4917b0c6c45dc28d067122de246887491630a84438c61b05c518a6167847282d71854314405d916221c40b5805d097e093c25f88b7061e1c6c41548b78e362112458c8b7116221c40b584bf00ba093c25f830f102a18cc2f088af101d22de17788b190e205ac25f824f106122be2d2831b0c99222e71e80831f85222630e812308f9220e14685d290e30174435c31110bd2186678833e8d6b185c35a485f8626230a411c41d0a1d1ae618a8300851f0a3c059464d9d7a3c92257c5a313410f3e20685990b9d096645f82ed118105ae12c885f00ba05ac1e7881b10690f3e0b5805d06220f3a132c2eb11bd05ae12c885f00ba05ac326882700ba096442f816b0c9a21843268265061e0e34411882b1dfa0c2438d8815095e169435c8307060a204c39985f1062a182c31c85990b4610544124861861e2182431c2ef10c5218642f82ef102a169440746b98a3a1ba437d8eb30d7215e2326c811071a21041dfc833107a0d8428e830b105e19342b0828d1baa175c2cc840d0af236fc1df464d906620f41b0851d05ce14d4123864c90bf130479d485d85d623aa0b5c16b0622268a427c3571d7d05ae188816a8d6b15c431246b1891212345a0426d85de23ea0b6c5230b4615e20b5c25904ca) (q (ReplayFast.packedGroup 6 0x4316882f87620d5c1a588148c5b0484316482b8c9a0c023afc61b0a5e17d21d9c32319e5091e01d80c7011d066e26d84d3168d058e0cd8a968243141c3e083b106960d5c0b18001024220541d783b10042100c1fb850106b2007c0588cdf00ea0e340ad8cf3048e0c541d9867f91a20c4c41f41218a0e1f041d780010cfe058c28387c107620d2c1ab80010bf220541d8835906ae007c1d784030162337c1c6815b175604843af8d0e824304841e384d313112096467830b1315091e1238821847a0c1a40fc2ed12d1058e283800102c61d641d8834b06ae20543ac83af0762007c058815b0e820fdc2018501061e0c4440748038622200a0b1c5070f820ec41a5835906ae0ebc20180b10622337c000838d103e205400f85f902b60bbc0b188650ebf0b1c191875f02cd207e28387c107620d2c1ab83110002218c40ac4cb020e118a408ccb90c451ff62c88d208cff130c33f47c180021d662fc85911ad11b7e26d8b408d6f17c41804507800217e425e8efb0c66164c28386b71e12211235bc507000212f42fc86330b263bec316c3110f81141e0008efb0a0e20c42838001097a17e4319859310bd141e3168001062217e425e86330b262f64283838d1df6200c35b8a8d05d6212235bc163061e20920b1c2b502c50dce25e843b06e5058e2b28b6502d9055e0b181568c5b18b400086b71df6058a1b9c45d1bd20d2c1b946b78c5a000477d81568cff0fdc796462d8b26000427ec4bd1a41059625e843b008a01042314121864e0eca02ecfb31a3500060008ac300ba04840b2859116dd059602e8591024217dc65d800110b50176000805d02ca13f44cb457d851a089a27ec3af08060fdc28083c9861e24221d9c5a302da34bc725416580ba0ebc09080b107620d5c1ac82f90646100c66f8415004200041c683b3047a0c042f68165109626f44e189bb09b60f1a1d9c2f9080610542fb838d0b2618cc4cb83b3098e216a1d9c57d05d2295217cc5f70542185c2fa412189fa000402e867f0792048435b805d0b220484000862d054216943a0831b047a3af400e8021076602c40ad8cbb0bc20b7a090c5910dbe0be409046df8b223dd233fc4fd000201741d783b107ee100c0108501047a265c33f85010d6f0c3c497467f87ee100c28085a5132e18b6175830f11bd15f65178a291456134c1e345018b26366a27ec00114aa0c241e443cf99ca3aaa1e6c5791a5e3b7a04ac48b01290f260008996878f05b4697823085cf0a54743426d9d061bba0d3c4c702b60c1a0b2c3570799055e0ab8811061620ba0b1c3090622205204ac4d119521b5c36786f500d70b2c239402f86222092000c05d0002164c2c883af0762008411e83f70c6200bc28980b1038a007c0dc8162805f00042c9802f13460c3c48a402f80ba00042c883b106b20ebc2018cdf005e10542c98021047a0e34035867f0a3a0254480830f121a10cc17388e9129a0a5430581a6812b23e4173830f061223fa035c99b05ce2682017c05d000216442c9838d00d606f404a802f15cd02564f88f7b06c226d2035c38d00ba00042c980950b220ebc1fb840307620d2c008802103f608f403580b10c5a059413685a517260a243bc82b3861e2f8a144c30f11c509b6010823d06b20d5c66f826d058e0c8c18082478bda059e2b6855482cb2504410406b9742059403589ed1372235c4f18dd109a60d841228c4880d71474144806b0ef226bc1b0824b1b1e09141238bf480d701ac0b34289919a1de4465416593ca27d44ed8f8d00d7158458d400180ba01ac00085f702ca0a2441d8cbb0eb20eba144c05d000217dc31983c9056500060b2806b00020174076852910f50006035805d00020e340de89a3051200bc5b8428995ce17fc7c784d3091a3e3436d86d50ac21ce436f8637079e140a0dec945061e277a017cead002f0c3c4b1400180ba01ac00b8075078e0f2435b8001005e18cc14385e7060e05341448419037a30821e3c3af07ee100c6cd83c6837b01741a583b308060e340358165037a219c0468cdf09fa15f452743c7871a0f1c27e8b81078e3ab47a744fd974a2a4a1e3c9df131e27fc5ba89e8837b13f4420418d8a0227c2035c06b00ba06f45c4818d0ffa0f1c38d47fd8ae2173c20188f2831b337c1c683af07620fdc201802106b210542e7823d0ac2063433f851d061e1ff41b085350dce1afc0b689128ffb246c173891e8cff2b6457682e78866148c2d1860702da1ff437e87330dea2a9c31c41bd80d617dc0b2805d071a18cc1e483af076202c41fb8403003e366c2e781bd0ac2131c7a682e68793133401741bd99be0e341d783b107ee100c1ac8d9b082a173c2b0818d037a14741e48361061214d437386bf02da297a1e4c30914a506f656c81bd06122a620decf8f0db21bc4184816d154106364cf818d0dce3acc1b08994831b1b4c35f867e80d701740c680ed02ca0f2403581bc81db0fdc5c5406b80d6131428980ed03721f02076c2ef037203b440ac30f102901ae1c683af076202c42018021003e0d0411e85cf00d61dd479387c1861e20aa3bac3090ee901ae2b087c100d63c9c2d2883680d701ac242850f098e058a3e0cb8d1e4e0efe187881e837b0f240c6816500ba337c1c683bf098a1074289850f090a06f4201898d108a1f0446b4a9f8616264a4c6ca9f1319) (ReplayFast.packedGroup 6 0x182421a82950e26146c4ad86131a46189c496848512b928f64e989b5147a132c4e2848712bb0d8477743c592ba0ad41e2495d836e0cec18a84d3078a36e44ae43c5836e36e41e2496f9c4e342c5958901099a25bc26981b706760c5451d87330daa28f4187893911d6182421a82950e26146c78e895a947b274c69e81491a0a37a24b7c4cd06b2059c7138d0b1656134c0db833b062a0f1415a895d92de23541228f1d12b925be2ce8ddb048a230a1e2c1b706760c54269851d12020f14187896f127623b451e8609086a0a5472a496f8b3a18f439986e91ce239042b086250c26244a1e2c1b706760c54269890112de18ec39986e90daa38fc738835d0ac20f1431285ed1c4a05245ec89969ca339546024a3b9a8e343451d4a3d9a8e343451e4e2782ce342c71349ad939626f44d68e4f890e0ca2715c4cd06b1389e4cd830f121938962fb844b060e184c117895c926f357c1878a9a82cf2cac2fb8153098235a465e8633085e17bc2f9843b16ca0c1c1818821063a005449b859703be059c6b08df1836e029c7544937863a0c5475e822f02a632f4260890119da0d6435d83991e6e133c6a98405167625746f4830f127223ac49b895b0c120a54399851b0e2537a64e989c51bbb384c3fe8e0c92bb376c2ce85a313f20c3c4ae4ddb9b3634bc31e4dd1861e23c2595cd0b165637422a6c4d30a3a167431e854d0c6d374e486830b1ba323c46858dc7861e25fa6d5c51d0b86090c1248f571b3523f66d58990904b23f44124a398c12182c51c4dbf861e0c244784db58b3a366a6afc4d31abd25be304860b12dd36c6083849f08bd36ae18789028ec31d846cdc51d0af523f6184830f11f91aa62d186a8926f351c49d8f5d126d362e26081531ad217ac2f98821060e003c75e8bab03be2e6427a8c07014e024c171812b02f5359e6b382a89af7393c4104c3b861230ea0efc4c102a6077c25b4d698982054c6e084b917322e326b3c103011205f267cce0d11912106260815316ca301c0d78841096e31261e8817a9823054c624435786ae11ca595c30918211b1e1c783611dde33e436381490de22cac1834d45869a0dba3c9c79313052bee1848afa88972084183801d089535061aa838a889700842258e5095030d8478586ef0d9211442188a8089e711f423f840509e534c66f7865102f533ee05384f499ef054c65e4cf59c1a24f2672c29b1c11310626984330536123462086d70e6a2e4468d8149062a3c52620c6c51881337e1ae83dc988331042294cbd853631266718cd295032a041858930988303c41604c118616230a605c4d51f4d302660380a5032e3aa2603c32306051e8e36d87a284eb09d42e14c058b3a182c31b4bf581e205e25f7c2eb144d2fb6220886297d71c943768548913b22744c84be7881a133c281469f8c7e1a7c1b34be5836e36e2334c14b0cd2001a5ecc43309512eae0bc817d018a024a5c8c4331cc1264e3ba8b9113252e964ce8f3f132d2e866a38d0d147d2e66054884082cf059c4208b9382ce2e3620084f4970f01bc03a80a10156398a5bacb75170e3e4c5634b8b85520c025c4c01501652dd655e8aeb09122b2a5b7c05500a6050a5b2c071003220825a3c05300ae08aa1d7c4cb020e127c1d7845e9683134c4ef4b29934e2c9e24589989637278c24589ca95f723141858980930b2324185898495df148c2cd857a95b31814301896e954f230c185897e89a3277c26889d295430a6c088c11105812a6e26a84d313952a66469830b131d2a366a389d4949f23541858990945f065c0bc4a2b9c4a0cfa514c303060a01cc154498d80e201cc182498b929234f449e42a9854e0aa4011498980e201bc0be494187ca032421544dd8612137248fc59d1dbd246e1c78e2691ff127c31543c589960f1247ccd03167d23ce29185a31c56392a2a6c5db062a15ec254822f0a9923a60838d44912f0c6c792486786363972248c439092211722b3c59f0ace1702431c55b0aae101c1c14841834a33ca41bc2e9145120be26a848b196112b60a484ac90570a8441543c5893e0f12326c31b0b4a187432648278ade1892402c56f198d1ff607887ef835205e23e0c2a10c2e20aa283c61b115d126e18d833a882b04e419d43b1861e253a1d7c5eb1a450d5e36786d682432bec2b48aee800300bc4d187c10242059c1d7840307ee14041d8834b06ae00bc00088151e9504863e0802f02ce00044178120878f0c2440243c5820e11921acc5910e35059e00084bd1df600bc2fc86330b26059c3f7884082cf17e425e86330b263bec090c311104d03b62458ad0805f0004090802f0986126c28783f7078a03b41d6843b06963802017c1210002141c66f8759075e0ec4201835706b210540b3883709960e341e383f708063eac01785011ef900be187838d0ffa00ba41bc507000204843ac83b106ae2a6a1e3c99d1336134c1e389a08ffb0f1c26984d5061e24c2316c4d31651141e00081210a0e127c1b94507800212f43fe416789223e8a090c0010a0e048426180ed1e59048628387c107620d641ab83af0806048466f80010bf20e3431689e313da134c1e389fb058e059c4fa897d0bda18644eb8ca90db21b6c37887391b1e38a4686462d800218b441b885f8b2621162fc8d7a906f141c3e083af08060fdc31685010242225a316c5070f82))) (q (q (ReplayFast.packedGroup 6 0x129454d85ff130a10d406f831506020c0c75e814906ae045416e40df886a057451c8d4702921ccc39a88210e261b3c0e580df08e6190c3358e369287058c704888b91160962492c2cf06ad222e44582ed12fd222e18589668f471e8c445864d02c638243d1888b124a24bc1758a16924b24bc4cd48af97ca2782445c7a302c6382444584cb0ee2266c49284850916041c175845f146e17ac457492585120c6c2d28ebd112e186c492894516ba07a428d856508f232e429b49258bfe249448e81e91abe32044a149258aca15a445d8b5e91eb36e44f0488b8f46058c704888b13360a242d28ebd112e186c0de88f5061e357c4a185a30aca32c2035c7330e6a1c4c367806a9117058c70481530e82338c181830711162494245848d17dd24960a98741061e2174260822f062a054c3a087fd05d63aac2b085690a0e23b2445c1530e8235a4117842f02ce222c47cc48b174626ea445c315098217fc6f4851d0ffa3aac2b481b702f2222c07887330e6a1b0c38986cf08a625b44dd82cb1f39222e6dc8a8c8ffb1c7c38e86fb195e363c68d838d099e12da3d1c7a302c6382427688f90ea913b60a984410232130441084b909da13ac00a802111160eb23d1c7a30ffa1dc40b182ef14b11ff60b187a30ffa23e61878d5a91eb122c2468b0e8ffb058c0a98d69060610bc18a830f0ffa22e6245848d12491ff617788f511ee1fbe6a388b90e691e8e70487a30ee21d52365c6cb0e391e8e704875502c638240a984c106060c543d188c9118e122c70887fd19f11e8e0a98303062a130418589851bba260a0b1c0771a06058c25281671c121fbc47c85a50e823af40a488970c36134c3d1895d0db60c3c4c5495d8e720c3c4b1823112bd1e8e26989ff13ae27ec3d18d3c91f3058c03b81671c1227740a488f912ba0c3c49e48f989a6275c51c8d3d062a1b6418086f1045e23e24eec4d306060c1c18a822f17421ccc39a86fb11f20c3c4b188ef127a147421a8d7491f327fc4be851d0afe32f41c788f914012576252843512b923e63ac89b88fdf059c704899282c701dc0b381630fde24bc23388f8925f2d940a98b8910411fbe03b81671c121dc44a4830f13c5058e03b85f902ce058c3f78467087218746bd815311f11fbe03b81670ee215f20b1ce0902ce1fbc03b8167180e2e6477d81628fdf054c0b14771887635a23b7ca8b061624f22beca97061625222a6c1f103f2008a283cebd0af90f0e18a882a80ef059c03b895907860a6c0dd43c382ce01dc4ac8e0903770c3c4fa407782ce2bac6728167125e2a7c6b388d712c6147428385f30bce0a844778077129210cc6ba86d70dfa1cd44ee854d071e2594480892280ef059c3b88153098235a46e084b9099e2e64275838d19e61dc43b783151a1a02cc3998ced03761acc491817b06c201dc1e1450782ce258c3f789490866134c67a814917221b5c36c86db0de21ce4479895f1aea141c4774d75852a182c37a4cf58e820c0c4778315052a182c72a8d0c8fdf059c3b8815309820c0c41083150fde2e260a9802106060c742608119088213ac25c8b8919da0eb23f7ccf5127a03c43f78e129acf33941878d2f82ce269a54fc16719ca2a7c3ba88d6953f059c6728a9e9a3b187468e4a9f8eea2a7a497c167125e339418789c8997b16746028bd99a5e15ea53fc92f061629fa5d6cb5704b12e4e2b48244954b2a944c3416382c6278a595ca450e3d28f646f82eb118d09166d587070dd21bec73882451b3525be46382ef11e91ffe3ff8d9a92bb257428e801692bb0c3c4c588ef12ab248436b47038e06188a4a8c2ef118d24763118cb91ce102561c780949203164465d48e586c22ada1abc3570951092e1368f0a82cf059c1258ae28e033a2c382424b82ce092c57343c5862a28e2125ccff12aa059c38083c51a1628ec1258933061e2732125c9010a3a10d426d88e5075e092a472c435061e2474472838f124235d2125c8cd135e26fc1c78361094e092c36b8d8f0dca091471f43c582ce25543808901099a0d64685851d14760f1446689cd13d628f426d859d048a25744b743c5861e24cc47283c512a128f64e689eb09b625bc39986e91e3a39044f34a3b975a276251cc609086a136c6a4863a8e03059c68584dd89ba1c021e2c609086a136c1e2497381123bca4aaccff12a925be4b98c0513d50e762608153073a359a4aac4c102a6059c2fb896f197a18cc4aa8d690b2e17bc2f98ced16ca0c0c1838821062a0c741178ebd002a02cc1cc8f37099e10242028b3b1f2e376a4b7c96f02ce13724b7c4c102a6059c6b48d8b0be60d641818307062a08bc68589cd13d618242ce876092bb34bc6cd495582a635a42f98303063a17dc2608633172638ac79b8df109e9248614a86110de90f460a4817882cf33fc0b343c5852a39420b3cb2b1202059c6858a39078a18b41e881b706760c5431d87330d861b54482830f12ae24d44738435052a1c4c2918f1d12a924164e789f11a7a32a40a4838f136213340bc80f1020e385c4e043d1920a276a1e2cb2b120228e42fb8153098235a4319842f0bd617cc21d8303060e208418a800f036e189c19f817b02f2121472683d101e23cdc267863b0e661b0c2298abe82cf2cac48081671c4e342c4b784d3078a06dc19d831514761ccc36186d5147a0c3c490893911d6) (ReplayFast.packedGroup 6 0x35c187809f01ae01dc00b82a117c5035e03b8017013e0a6c46680f913d62f9426e4017813e17cc06b84cb002e01ae2428da8802f027c035818b0232062c0358167002d062e06b806b013e0a6c469818b0616263c681829b13be132c4e98107036e05e40a482fb1b21062e04f80d702bf17cc6818d6881af01ac04f82a1053601dc06b848d172e271206bc09f00d601dc06b811985420c3c42e40d7813e0a8403b806b0bfe0a6c149815d12f21e643ca89c505da263c08c89df168210cc0db815f1d561c7c38e86c30daa1c4c6f28caf08a62e4428f852106c6346c06b818b0cd1046604f829b00d6271403b82a112f20bb44c787970f3617cc0a984c1097206dc1ce815f136a02565958eaa80d701ac681828907620ab404f82a1012a123413282eb01f206dc6dc8a32812b0a2408c83b1055a027c150830f01290a260358d0307620ab404f829b0512123446380f9036e1342144c11907620ab404f829b0bce0a4c14488cb118e134c3bc8f67071e0e42144c1b70a3a17fc07c88f509a210cc389871f036e36e4335411980d6340c04f806b0232133c1d882ad05120c6424683c886330a840db830f05d63d9c321428982a6130404f85f309720e340358119099e0ec4156851d05360a241e6859d17ca2352144c09f055a0a6c144848d132d0a2604f829b055a054c26085f309720e342f383b1036e05e4081817b0cde2ccc4808a2b0c6501ae156809f05420a4c2f98d6900d60c6418782890cb614742ff84d31ece0bac47688e10eb210d446e86f5071e1b5c654431980d6027c1d885f31ad20ab4150830f1172025647184d31ece06dc175864280d7027c14d85f3076235a454d806b05420ab428e8167012a2ca47b384cb020e06dc0bc81490631025654d8b1b1ece22ba035c09f0be60ec46b482ad05420a6c2f3829302ce23e454d806b11963d9c04a890111a901ae54d8ad90a3a141c07c8095099a2404035409595b202544b6896b071e1de204ac51d012a10cc3bc8713071e1b3439984a7135501ae56c806b138e27540a48433036e05e42ef80f11735141e28e89bd139603e421889e10bbe240436489ac894f18a468643b187620ab404f82a1061e2d5a1d8c2ad013e0a8414d888a855b01dc68180770996147404f82a1052617cc0b382ad1ad2129c477893d1292184421a86f50dae0ec44c544a782ce027c149829b0542147403b82ad0be635a418784cb12fa275c30889e3086a1bd436b8d3d076305240838d4e855b059c3ba809f053634ba04fc79f013e0ec41568d030a0e147404f82ad094e1dc43cf82b30b4a08bc75e88970bfa186c2bd8933127e253426d85a317b218da2bdc2ad0996129c283879f013e0acc2d28ebd112e186c2f5822f063615ec08381b708c605fc19b803f1c9915ee0f4851d0eb23e5c2bd86fd0dca3914738484b861e254a253c4a70a0d1e8e30c85f50d1314b46b9450782ce027c57542ad8f3e027c03b82ad0d120bac4338a46855b141c156868900ee1e7c04f884b061e1e8a425c1b71b722d14425848901f224ca425c5690a3a24a45888b1903d2136c29b8d3f123d141e156868902ce24bc5ba42ad8a0e01dc3cf809f05591e8e3268be2855b17fc28e8abd05560ab415b8a3b08663a02283c68900ee027c0a98741060e08bc181831519c613043cf82eb0ffa3aac2b085690a0e2922297c52f0416156a344c077094f1e7c04f8b248487340c4ec89cd09de10d426d8f6713d61d64146802f135e0e3c2538c6d0db2090c3444771925e1dc23cfce09013e26723cec36908c50966368847282c7044403b409f82c60964246809f061e196c3ce8d030c9a09923cecd031095196e245890a84b3027c3d1816304b2134c32d83c7061e340c0db892d0866017475585691b72258232dc4d3078e0c3c49c843500ba3aac2b48be512c1096604f87a302c6134c7b38259036e0c3c175849b0c8736e4476425985de374206fc2ef11ed027e0b18e09013e122c24680df13a6340c4e240df82c6382404f848b091a096406f8167165206dc68180f909a336e44e340f98b3a2e4a04fc0df0f46058c704809f01f2134c0db8d0302be271475583c38866017638f871d0daa32bc02e84a881f312940ae89d309a206dc0af8eab01f21c7c4e286d50996041c1e88d3c82bf15a46dc89fc81f310d4755871f0e4e1b0c36a8de50dc6114c69e83630a0a035c07c865b02bd0e4646a89011189027e28e80df0f46058c704809f0996041c68181b702f205242698f6709360c666dc806b89a617fc4bd89d5086a01ac4928d46830308bc37d8d9a813f037c3d181631c12134c7b383c30c9a027c0db8642813f06dc6dc84d31ece271c3cf879d0ef21b1c1c8866b0e3e1c7439386d5195e1b8c5c88d1b0a0a140c0c08319017e027a335cb331d550f0e06f886702c61e8c2698f6701be38240db83c30c8736e44bd43c39c12058c3d180df036e134c7b383c31b72190a04ac9bb135210d404a4643938e1b1c4db43c381be1e8c25284ef09a6058c7048167078624042518ba68787134c7b385ff0a3a271c4ea843300d6351c18a83030292364212cc8c91a06231a06fc0df1c12059c12c8d031651096606f8e0902ce2e9206fce091532037c3d181631c12134c4bf830b04b218741e183579a361ce437183318662141206fc7a302c638244a182c50a3a)) (q (ReplayFast.packedGroup 6 0xace17788d483c338240038017098e054c1818821060e0c540f0822f1d7a0acc47e82ef13fa17fc3fe8761113a3aac2cc89f90ac2186c2ab42b385f60acc18cc2ef10010bee15982e7878e263a159c5691e010ab617789c6852f153415f418195262a542ce85691a523aac18a871f03020c02144c59d1c763aaa125c24b02f5077e1b08ab8800f001c0ef829b02c5092e263863307b63ac2122c153189212e2100c2a10be6005c26381531b8212e427280750765077e00b85ed1d21001e00380d781ae33940b1c919061e269a08cc6e91f5d035e24a801680fb06e400b4007800e046406b81df02c601f45a78b0d16c610c41b084db08a21b0436984a9029206f203ec017037e131c28e8e0900fa1b1c1b08949167e09144f1407d960e2c144dc807d09b6182414b849b1449058e00b80070232035c0df84c702a6058a0efc0070232035c58b8b37160214740de814902a62c8c03e838f19661b5c36c86f11b1e08bc2d28a35124238244e441bd802e06fc263816390420c1c0bd800f1c9a0cfa06bca7f02c615f40de86c701ad06f6491830b14dd058e0a9815582aa301c00b84c702a620840078bab060e3af4010801516ca077c0dc84e31a62145c1d6812f097217ac1714155802e131c05884e51b763cda08cc017098e1c6c2cb8119037e05540a68153098e382c25084f70836145a0aac017037e131c38d8b6506062084754831d002a029c430411982c605240a981191a1606f40aa8201150e0c2c49c42018866136c25486d70d8a3bbc1b08afb14d904660b18153002e131c38d85971a16092c08c82010d8e2ac2100ca7113760ba435a8a268233058c0a481190d8e2bec529411982320f143e0411989b610d408c84a90db61ce4100830b11bd046608c89828497092c58789311606272c0f48a808497147400b84c70e36165c12586b50862182414483090ea90a265358a0705ce261a125ca73137a1ad441b4245886207a41254163802e131c38d830310420c1c60481e1195a0be2003c017098e001c12281bf01b2058c20e8513049e13dc2048017083a1644441424f829a2e620b1c16312c60c3c1274163848a0a240b18ad4852f248414a86d70bbe12a4364814917ea114a0b1c6091c12058c2ce8965061e2802144c0d915c1099630482590c6d091612280d781ae258a127ce0913fd091612285910aba264a0e9c591002e054c0e9801510410916122857d049e2abc1858964849f16743b7860902c5091600b815306060c1c18a822f02be13941908f37071a363c3788737048a18e42ce8afe848b18243058a3e8487164420e8ccb005e100466241d3898e054c127830719de138c27286ba83173c8c2e1407782a62104181832102bd001e00b8007094a01dc0df818b029a06ee2638e0b0942063627b84170a2d062e00b81bf098e1c6c0bd83db0942145a03bc077122a059e1858a6082ab29ec185892c80ef005c2638359000e01dc0b385fd0c26055449d86a902c5059e00b84c706b2001c03b84a50bee112c0a481551276240c51c8315062e1f0447641558616298a03bc1550bfa184c2ce8163121601dc5674155894a17dc22581490b3a055452b830b1215058e26d81550c6e05243998181060d055630484db086a352431b4007802e131c1ac800701b205543098add15be243403b8ada82ab3a4400b40d982a60c0c18e815e800f005c263835902aa058c16286170f820c54190815f14b22b7428e81670ed61db449889470b3a182421886390e661b0c37d871308a2114c6cd830906c60d7c06c81d3052e001a0b3cadf0c4a15842ce824482c7005c263871b1082374a0aac017098e1c6c1ac81550c2e1f04190815f16422c7c4938077104e2c720afcb65002e054c4108cef002a02cc1cc84e31e6d05564208927061629ca08cca6714f628145388cb30a3a255206bc30b155901f62198435162d01de2b1859b048901ae20f84170165005e00b806b02ce2da403b829b054205544f24077802e01ac4a5830f1c122792035c01700d6255c08c8aa102ce005c0358b77165a01f403b8a4b0c3a035c5ad8c4113e20bbc415831b1545035e15084ec80ef059c00b806b16ee2cb406b8167002e01ac5bb8cf700ed01f60b3801700d62ddc596895700fa2d6c6208119861e27c203ec07d054201ac00b816716ee054c6088741031901f60b3801700d62ddc5968a4b00fa035e5ad8c4100ed01f603580171496059c5bb8d690be6304403bc2eb13e101ae03b82a1053601aa03bc07710ce01f4035c06b002e035a03ec11100ee01f4326806b002e382406bc09f11ce0c3c4ba409f85d6267a03ec07710ce005c03e806b1c1218b403b80d7013e06dc4ba8db913e6301439986c30daa241206bca4105d6276a04fc2eb061e239a03ec01700d604640a984c11ad20c0c217831519ee01f4187892b0fde24d203ec9c11bba273a03bc06b002e01f403b80171a32209203bc06b002e01dc088801700d601dc00b806b1822027c17680d682331ac42458b1281af28b46208a40813f29dc6208a8e80fb0a8414d80779412113a035c01702ce25640dd829b02c5005e0b3809f05360a8400b806b00fa27a2035c09f0be601dc265806b0232035c00b809f05420aca08cc0d700ee005c04f82a10536233408c82431141046604f815f00ed035e0b38017013e0a6c42589ec80ef) (ReplayFast.packedGroup 6 0x112e05885b087cb01bc03a83e4824b049423f82ad08f9107e08d82e281df0aa401180fd02a2111407744178c36083443140c38186024a1c8c391080325fc1758a0283c708240f143fb827608aa1ebc61b0ab5074e26581071311066e0cd81d316b1047605180af084d03be08e80ee879b0a8468e43c994aa122452b43c58b4e160a1cec6191f150e660818046863301d418c41a5834a0c0a1afc5eb17d90d666b084b686330d2c01142fb850e098a159c4190ba506f62f985f103790ab620283848527284c50c848d14450a1630d81e10be9093e1a48ec68347068c09f424b921e12344844245853a0a7c01141e185460782100c03f07ad0786152802282e70fec213417182e205cc0a341d389aa2cfa0a7c14f035e05e20ddcbb3132d043e5d282ef021d06c6091888908f6110c1c2417b811a39fa0afc12305b9053608282c282230bbc1748a22821f299452a848d14b5037e06f832b066630da06fcc6b065a30d206bc1b51d91020e2668d7e80fb0534182405d81020a1412f402f805e219c003802f00ba339406c8017098e12140df8511049e145c737841d00d61f8c07c876680bb001c01780d7002e131c24281bf0a22093c28b8417083e13dc0a9808302f6179c04483db1d8500be0038485002e131c017841d052500be017807d00ba0a84088835e80fb00bc02e80df00fa043c47882ef1185037e0038485005e037c6898992821f0a8408780f902ab0bbc4d2410f85f617fc4bf81e91ce21b9c65786bf14c616741ac8dfe81bf0174017807d8542044203bc78714c10176017805d1a320d7a02ec02f00ba01dc68c88f1056623c42ce85ff065e0c9c4468ce71bfd01de68c815480bb001c0178d1900ba18747b1899280bb00bc68c835f000e00bc68c848500ba01dc03e896f0912037c464407d80fa122418780f913a901f603e810f01f20ab2087c51d130629f453881e90bfe15a42ce84db0a6e34fc31b407d83c229ca03bc02f00ee01f202ec2a1002e054c02e8cef060e20841818417002a290a03ecd19132501760a9805d02bd01de00384851a2600be0038485002e131c0178591083a240428b850f0bce06c40e98c0702e20f8c662839719a100be0178ce5175a33940178155073100be672802f1325017600b8b9903621452017c017092a001c2428243002e131c38d85f7049601dc0a681b9037500866708d9c800f005c26380070bf20084319802f0b2e080400b81bf098e145c2e6833e805f0c6400b84c70bf218cc0df85170a220f541ed824f08ba05ec21d8439005d00860038017098e00842f982011b51008610080070bf2005c02e8901004201f41ce85f9002e24042638e73087218740878d4508b90176122805d000e005c2638201078a041c2328eab06ba1c7c3748eb306bd0f1612283c5078f0bbc17d43c58402091402e800706be005c263851d020e1194527835d0ad21d1a1d8c2091d950bee2b48a6285cf08bc1734245800e005c2638201048a0bea1d6c15309710bee0038d03000e17e400b82fb12020084100839d8372005c26385110a2e093c20d84f685f701741ce8992831b131c3194021802e10ec0a9882100420bea017c4c7031a00ba03ec0070402340c00b84c700fa3414717810702810e7610082430402344c00b84c70e36165c10080070bf2092c1ce8e73092205bc1ea8516873b005c00384c70e3608042cb85f9049600bc0a9814d09ee105c28b816f1bea3c1a1afc3c715310c6624e801685f7131c77d8dfd09710b9e1c6857e8497005c2638c07173206c412542938372145a017c4c7005e05bc28842458be636a2121c5ed0c4d080600b849d000d06f61ad82a882cf0d241c3405d9542001a017c46507aa143a003c02f10ce01740038ce501b3287c17589a280bb005c01781bd002e131c01781670bce18cc150829b052617cc28e81bf000e165c12280d902aa01742ff84330cda230c36088aa82ab0c3c0aa4167805e059c00b81bd837e36e20b3c02f1c12001c433816703032d84461416790ce059c07c8a2082cf0bac0aac0f91349036651e8155146603644b6415585d603e44e340d983d215a42ff891c8107054c06c81bc80bb251c2b48f0105120c54794402f800e00bc14d82a10732017428e802f05420a6c2f38293000e020c480820102aa0bbc28e81550c6a0d8418588cb117e10cc3028e8482ab055418788d882ab261c4b38981086618147434083805e0a8414d800701060bbc0aa82fb11a9055617780f91139020e02e802f05420a6c149800704020d7c5528433061e14744c889670ad21814381405d800e00bc14d82a10ead00be003802f00ba0c64173405d94c2059c1768d1911d500be0c08007075a38240aa83b1078a0f24363802f05de2312017c0171c1205541e484c71202164420e82430bc2020c1778765005e0bb423c8eab117e0e74468402f8b2210cc38f805d0d86133c777802f19bd0f2630f8d5c878b0c2c1d843b385de266a1d8c8f11c12371a1d6c0071c1229541858950873b15842e7882b0b560c8471e415582a6074c0aa439987320bb41778978873328344c7439185da0d8e177896886bf236446041e185de26f20c0c0071c12060447e830b056506060f080071c12060417d831886b338a46cd42fb8ad23c041958288830306043c9843305ce15a407c88c10bfe3aac48e82bb1cad))))) (q (q (q (ReplayFast.packedGroup 6 0xc3440b40198f0e1ef400580190f161e0415581fb0ed61e7c2b0828d0ee2150c72f47818eca1e023c3c7650f0e1daa3c5c79f0f261e2c3cb87808f271e7c73a87bc8f0f0bbc3c047718f0e1f6a056c793015a1dc23cfc76b0fca15a43ed479b881e14223ccc4310912114a3cbc06f00e6164c733479580de01c46bc479380de01cc6b240ad80160064056478b85de1daa0e7c0c1039d1e1e3b585650fbd0d6603780730e1902a605580a900ea01c41ac47798b1e34b23bbc59519751dd6106822a8ee301bc0398e688ed71dac3f4476f8bda3c623b6c62b02763814312476b8ed63c6a37bc2a10ded1dae2f686f68ab708342ad85f105bd1d9603980711bcd1d864088eb28eb706dc0838e22818f08e43fc8261018e02423abc1f504b9143e28786310b9d1d562af8cab0b01138e27185128e8f0d847594743880616ca04bcd51012d1cbe720854903ca07f411245df862a177a391c1c509451c3e4cf856513411c2609982e08e07299418489a68dfb054c3a046f1837e1442372c2390b491b6e5718f55157d1b6618789108cb7179c37b459b8b36196c74e46d784e60b4a369cde51e9106960078722833f067c0d246cd887211fe30e812308fd1b1e2698ede84b3182412c863a8d8b10c43048d4709aa121c12c40c3806a030a360c03d1bdd1ac621c8dbc808739cc261848f008611721e2c52b07891aa626584628a8b158c2cf860719d10e261fc83888a87083411345418ae218aa29fc53f18b6321c2a28c948a7f150462b853f18b915062a18541191119f62fc8e02869f0d3c1b743ff862a364a1c5c0a5016210a20a3c49d028d0906006838a84670b6419b41cf839e0904119438b803e0dba1a8c3ff06a20e2a337c29900820b021fac3f507de140a335c59304b916861d08d8889af168426b86368cd3358c35d8d9c8c83048c0a24437886e19021bfc37f03c23472022c04503f519962d585568a5b091401180ff05810dfe296837f0ab5198e7b284528cc318042d186368be717cc2f6847c8cbf167c70d846b0dd20c543838e9885e70b34027867d05e5196e1db85c08c9b167c72087091119192e295855682630b7409883368ad715ac2d4858087db0fb40c7889e8c8706cc18f83368c6b0c540fe82de8af71bb439b450784fe1fe2236c3a9096511ae7ae8d3f1c81115e3388226879703041f6868285a7147436e86f10af614da0c5c59d0bfe0cec18a8dff0e6e191c0c542cf808a0c62074c055145203a401142bb8dd21b0c29d82bb08ad052e5268aab05d227ea05ac0c11aad02b614181fa80071f2c05a800301ba1df402b805505de0bac0a580ad0f49052e3e882eb0f521354242805900ae015416e85b1062a113c2b0855b0d89036e295851e816b1f4405a87fb0c861c3a05ac6b10c9902b615082e281370f2c3e8402785a2192a001c05500a6050c05780ad09ea1f4400980090006044c04d84d508d61c3c2838055184a015c6308053028a0b440b7817518622ffc05a80270c95026e00980090006044c3e880dd0f16036c169805500a6026a06dc05500a61c3c3fd809b85de18d43df400381ba196c334870f00061e2c3fd805705de0bac3df88970f61000e32d86690e1e02bc05684f50fce11ac30487d1015a016402b80550026122c6458c61184a19ac23682cf01b605740ad8c3119b6198c6998661040a026c001864a81b718243e8848b00ae318402a8c2500b2322c23682cf015a004c083815b1862062406d8cdb0cbe19940a5465b8fa202bc05684f500b2015c02a843b0cde1c3c32d86090d521e842458c8b18c2309423682cf0ee6381c3a186c119862cd43bb46a98fa21934304805900ae01542458c8b18c2309423682cf0622015c6308059191619ac21d80551c0e1d6c45887448cb71c3c3fd865b0f1519be3e880dd09aa1e2c69187fb0cb70bbc33787be85a7189c32d40dd85a603743dc82ef0ef918661c6858081bb1864354877d05a60bac3d4861b01ba0c5422785610d8b015c02987dd114e08ac14687e28c331f44169861909161f2a360c31b01bb015c02a82dc81ab037406a84528d53186435486b189aa1f42354c77d05a619be02b805505d61ec418d82dc8cdb0bac3d9466b8a8a3d62167c2cf1a360b4412c43cb89aa1c3a169c7d1079619ac30c865b015e02b427a87f50ff6141c02c805700aa19bc6308c25191619b42fe863b0c6e0b4c2a287b50c36202a337c3cb0cd61864251466d80aa014c39987390d863b72335c6190e1e190c3e846698fa2135426987f68c8713543e543cb8c3217ac3e880af015a13d432186310c9a196c26a84d30fee12cc1e587f08cb713543fd464d8e1e1f9a321c7e70fa21c3c26a84d30fee12f438d42cf80ae015416782cd1839184e309877c8c6b06dc0a246198c2a1f9c30c877c8c53134c1e146198c3a184e17587a88bc3187476645df899e113a2e6c5991a5116c602b80550be217a4171457f845209fc0fd457d9cae188a2bdcd9b03ca08bc12e455d8b260a1c2e845218122098a28fc58f1b41141e23387eb0fea121c40344ed8c0e385213ec26b04f90f162c583c48107023404143ad89820eb226ec4cb1b6113462c68ea6897312f46fd43e18c2e3a421efc3e10c620f7a027c2cd009d129e0fa82be892304a414f82c088f31274783445183ea334a227c72f1d5505de01f804302ed) (q (ReplayFast.packedGroup 6 0x2be336878c802b028c0d5805700a6002400a857e814706ac693814701463b5c6be811c8147051c3f38b470fa215840d5840d015e028c2158db90ada06a437086490a111b8624687c68c931b843908eb70fb916c62c684c51b95051e2d888d50c9216c40a381aa8c9316c43dc85b10bc3043400145b18fce1cbc07885e1129a1f44324805700a61f1c3e5822b0c0616c470b45e192961f9c39780f100ae014c3e8877d0f8e08ac11285e1091a15840f28c9f0fae1ea430286230da6247438f87c50fc21b0c675890d0f9d1df60d58013001234e4089472f8fce015c02a805312a21f440a1813f090a128c0d4822b0ac2177c3d48605085a133c4a382c105d61df22efc05700aa0b742ef872e8e8b30e43a249518356015402981c5027d253669381aa9297125c44b4949838a126a3dcc4930f723baa4a3c05900aa3b8a1e8c4d307a11dae0d5805500a606dc3b549458942225a46ac49d112f06ac02a8053038a0512434c4bd1bc11ff61ae84b88fc702343fe47b9821a225a3b5c105027d1cbe02c805700aa23bc6ec41ab9a221ee40d58d19061a1d22324c7cb09121f1a0d5c1ab0f721f9c17687a88b63158432441ab8b6206ac2b887a9035615843dc80530c161f8c3eb876b10d21cdc32385c304e615bc39787dc8ed7016402b85990b3e16743ee876b0fc106ae3dc87a9062e18ac31285ed0c2a1f2c174877d1c12127c25087490f8e1f440d58e128b63015c02a88ef0b620be2292c51b17d50aa629282a8919f146c2b185349093212417588309007200c4678313107920a6414831111a9051e680805316de051c249800292870a2c0e0833e927f132c23245bf8af217022dcc5b90b7e31d249ec9a512770bac510493385d6286a090c12116ee2c545bf493180e22e7a456ca9b115a2762036c5f916ea2ea2033c06700da2fa2497c43f08c5112622484470045147e30b8d228807161c201851e8ee309cc3b84859925e0c241888858925f2604186883281a301940e180d0925b298c0aa8afe92532d145b98b51090e2ce2493cb6709aa2d22386c2390e1924960398ccc915b136c4e645338a6214cc42e4579876e15e23f6cceb17ce370a3c5c8ad1b2e2bba16cc2d9042116ee1f7878a87c732642dd8c6e819f033c21543dd8bda17c42ab423787c61fb41ee41e3846e14cc0f149238b3215aa31dc60709a618ea490c40f0b89243e21c87f10926130442e834908b924362468e6c9217187c5d2412789d2049a482c01f0022044a481c1ef03ee008a480c4391c0123f659989a684632db41188b7091bf10742eb489781ba2f22429ca5d10a6267a075c0eb0f3d2176080810b0045033606688de8a47181c29142ff91420bfa2bdc5630af51e762b888968ad718244fb4147838a051a05ac3ef01690fc62c5856a86bf17bc1af434787e20d1a2e4c0cf0b911d7e1f58d2a8d9b13243ce466b850e19aa260c4930d990bee2c982fa832712f46d7417582ea21720b7c16f0325010e21c804286bf111c1af41a78976069a0a7c4c1029d12c6151875e800b12c400248f986920d4c23148f79592135456b48f5995632fc1f147158e2a1602062c0c51b0d23be2f58f168da70d8424686d291db10c46d948eb84e6239e20685c48d3f135476a4527893e3c7c26e42ff8eee005a154c51b0a4e1a7a04ec59505fe027415448d38b3e234a472c5190a69238e2638d591b8912a624e8e0687a310cc73684a901e20f42378c4c70de1237e1fe8e4891bb2e1446e8a0f05de294246ec2e905d62aba46cc8d916fa168c5bf48d98b3a167c5bd45c987fa1722291c5231d2d06160c38185089d15ee28d8fa70af63b9a08cc59d02323aca2d9c5b30b01234e38085c091a3132422e47a583fa1e92464c59f1eba15ec2a448c186c2241a45cc211044922be0ce83228487090c15f48ab82d21412450c58d1975227e18d82a11b991cbe28d87330e6a1ba4375872e8e571a14395489d91ca2b1231ec5c30e0a32bc31e489785061742445cbc707722f121c1c355070522264cf899506c2265a431c56f1da5039e0738f688f271e4c16e45158382347a273c4e70a2a0fe423d44fd838a36920adc59309f90396072815a832703940c9815a90bb031401d8090909708341e6484194ca288c17489a6906f163476c482b8b1e08e41304827881e1702412c591196912ae2c981f70955208621c843d082d204608f82a11f41202e2c982870bad201e1b58ef08cdf19bc6b84801853234723fec59504c51fee20685148fef1fdc64d85bb18e11fde2dc85bd18ed1fd659e84d516a910a62c9859508510d3e2c5834f0b011fc62498dce833f0a840cf43ad89120ca20cfcdc1075a067c5c645878b1e08e42c347ef89a20da43f5c0230a6608ec3f4c3a11ad91aa6011843f06d21aa23f2c0c9011d05ee2ca817a8fb717c42f482de8f83390c7228eff15fd1efe01f83188f7b122c2468a708f6b130c1b6438580b202cc00d83848a9f0d242a747b38852131421547b1819e350a11ec1d7049a08f23d2c273044d17262e4842a8f4302c4052842a8f3f06840944797856a0bc23c9c219066d1e2e2de8f80869b0d3471a4757810205fa23ec59305061d5a093c1270c3a11f2365c6cb1d551aee02b86ba8f0f00ec089434b86960dc2325c5a70c951e06183819d06011dc60f287f88ed714ac59d430b8616) (ReplayFast.packedGroup 6 0x71a0f9c915049624720c5c1c5031624540e3c31310f506fe02887dd0bfe014c67281c70c4634040df824b06261f120dfc48519a607942d881bf0e0e1ccc74681c51a4e0c541398d1b0b8a133c3fd41bf8dd206fc29d41c79bbe03c466981e50bfe1c7c37485370a76177468081bf0b62071c189886f0f8a15f20e3c909049615f20dfc1bf0626198c43741bf918224220c7c4430e890466125830f17490306060830f132a02544cb40c192120254483409d838e01f6145833e80b321e4189891280a3014451082eb08a22692028c7dd0bfe014c02880590b2a114406c85df0e6e37fc02ec3151b29016602887dd0bfe014c22880d90b3a0164311848500ba2124188899504fe349c4ce8ba5081e246c08c87fd133501762428053037e0174175875b174901763df874880b3147438f87250dd21bec32385371d66170415a8579132901463ee85ff00a6014403e805d10920c4413f87f90e1a349c0fb81ef013a188c2428ba50f1213243f8810100b1027603e805d0e4a1dc4323809d01b501f611c807d19ca3a6c13080db04e60794326405180a209fc3fc870d03ee250c048405d84720a6c3b28cd31bbe37243c081f301ca14c41d4858680a308fc2ff832500fa017467280db0b3e146c3b88623060a1b9c3748caf0d421c1c7d38f5d1dce15242b3888d031e09a402883f3059a03043d58682860b121472088cf056a0d744448789099635da06dc47514390176263805c813b08e4340858f01b61de42cc85ad1a76223436b839f04e60c0404e83048fd321e418889a08ee31c94323871f0dd2167c720877111190176737858f047218cc02e85e70bc60c0420186d68eb7132c3ad81b7020e381c0bf893f087a021c1b747e78b3a209a03ec77900f91f8636b86e080fb163c11c80db00ba01f23eeca1b05d61f5e4cf829b094e38243e8c911062621da03ec5ad0dae01f405941bf837e062a029c16100a61f3e228830a853f036c530405382c2014c6ef41a3853e068a2d3c5a71ba91f2e2c888de8f8f123c48047c5916e21ba3dfcd0319491b061d485808347131c0dc8d850172209436080c30346144a3dcc8f709a6136c56547ad84fe349a32fc2eb11f9177e2ce85de87fb33ac3f6865f0bde0ff441b46f1837e39bc3784749890a0a4c3d681bf0de31d2437844ad899a12b22bfc57f14351ec61b6835a8beb16b40594291852233f223ac2eb13410d8e1b18a0287670ecc570410d821a34521dec8e50be90ede14080b282c311d44204015802a05841db83bd17611ebe4758c2088eb11d420047a985d625fa3d1c80d0d511e3647c876e8f132c9c4ce437386e6064a3c3cae509162b3a3bec5ef104106760ce8a2e8007000c4974773800624923b5c0031261112600184488a67000c29947698006243a3b3c00312051d46001885c8e2b000c38a40cd800603323a4c00311c50276001809c851f000c14740e78006039a344c0030d111d1600187a286ff000c1bf472f80063362396c00319b91cae00187be869b000c1a642cf80060b3a390c0030f611aa600186a8850b000c14246e180062e2a334c0030cd114b6001852c81df000c07740d78006035a0dec00303790c6600183188daf000c6b1424580060912035c00300d5078600181e08da7000c430454d8006153235bc0031aa9194600186508d0b000c6a9466d800633c20f9c00303e502ce00180b28047000c011443f800610fa23ac2ef08e9199e184899c86170c2c42b831311e100be66088a1005d05560aa8a628cc70d84436455f9956157a32fc58d074212fc4a08cea812b15a404a45098a12294a2edc5dd1d111766199879a84db0d8436985d90bb609b429a4649948a3d22309c485083a13146a644ad811a020c0be838d0959047608e8a5c8bc30bbc4cb42618b2a023413045df8c8e1b5c2e1457f944215a4511451185de2682284c2ef1329120e0fa827f05863a4c116446d86d20dac0a344418bf237e203fc0030b4205646e183a10b160bf439585851aa6108403f8666885f08e435b858686cb000c3f7836b09a10a5e14b82fd0b410a5e2c683a10fd21614295872c83bf370c2f784bf07421fa417e84b683572b1c0ef8af28353000c224846d0045051e001836f0b4205643f5411d85de267a06ec0030d0902be25d85108147000c14b409b86c2295202cc00300de1e1c011843f00af0da4468405380a6299450182eb020a25fa029c053020a11d2029c2ab05de210200ac88b175d004e2b1865e8007000c67f87cb0006251404d800280130d0c1b2400380ae014c00a80a3043e000c02c85e10026002466981128007015c029876b00050166161800280af0054051821f19a600542b087e700a6225c2428eab014606ac13f895101e2235402b8789061e1da202bc71f0d861e643e5405392961ee43e887e7002a158405181ab00a609fc3b480570f121b842ef87ae80af1ee43b583130ea1014e00a80530146015610f8cd280a71ee43e887e7002a158405181ab00ae015402980130012051c089813f03520cd416e80590bb6181408e87450ee5016602a805705ba03743e8848d00b210b426784830882134c057414781ba1f443f3848d002a15840d5805900ae015402981b7027e03c408e842f0906133c227831505ba184a08ec0150ac21f9c2468662802b00543b580a303561d2413f83130ecd))) (q (ReplayFast.packedGroup 6 0x163c063414b83aa052a074c98d01d10b9e4c686e084c30984173808287bb0c2c47d805107ba12141858d010c3e2dd46938417043a334a1eec05119ca3404003845119a6377c22381e501e2188c38f86c307ba2474222831312290f7620f83dd0f320c4c49a44478c061814470831310990c2e228829b1c120c2a222c8930f32226a21ac007110a192444940498b2a0214024442388920e8c32884b2806b187c01a40518eca0142122cc690e2e318a051c24501450f8e2dc83e2883f24ac189888e814714b400e80a2882f071474681a19e2606840a243fd83f230f20b0c161087d0fce246848913990f76447879911310f466878311061221920b0c23502c1076e31681da878f021c255435f801e07bc290431d81ca338a105c7f509a62d0a0eac1d505d61e3a0eaca0b05de25da0dfc28d045a0754115416184163b2a0a6c5d50426156204fc29b19a6027c14d8cd319c20c0206dc115067206fc2eb40078c3e001c3e080db01b20c740a6831d000e036c0b08016863b001c06d816100b215943e8416181b2158423e81f50506115a06dc0070e1e001c06c80db0aca24ca003c1611a02001a0b0c0d90c3e05841e380d90c3e00d40038d0107a23a3c00380171a0207ca153c5951af90266064809880af124c21c84c900ae1d443f841f390d6205c1878830834720a41af83131085027e4578ce280430c74010400781b2187c01a8621000e027c22883d0813f0a9c003c0d9000e286c488831310ee339404f414d8bf6382408281a30299001e00381f30536334c671830b00320a6c15f8ddf008203fc3448561117636e414680a3070605bc223837d074616ac1ad85d10baa0f541b641f3800e07ca1e8c0d9072107ce06c81f2878f03641d9c61f054e00d21d4c6890aad0e0e18e86d703821b4a1c0c28100ca08b21bac03d008205fa092c44502490d7e155830f10510d5e15088f28643108c20d8d6e863f1cbc2ea430d823e0c8416e43058f7a2a0c2448a74824b187409241418282050c03286f8854f369400c8561054b157440580cd17390a4e21084190165029e05380b10391080626185f9020e06e424e893f0a2e3b84100817e851f144452f42599d96000a073c2830ff1036607380d914ba0bbc12c899e84d30bbc4e840e781ce159406c8a5f05de268412ccdb70493346418540d9917a03620edc6df16a506fe066833e81db03b457340a5814a33ea0c1cde30e65060609982e281f3132407c845f08ba0da43a840f9899210f421f875106d61192021c04301f1039e42580e6822b18c42e840f986de2402073c1bf01b2060c08a80e7133203e424284890492265a07cc0d903060454073856103b603e40df8999041a060412c898683b7083430d83dd0ab2076c171841b080a173c318850f0266144a12cc56101b206fc0c180e71332187c1068181022a03e41d941bf81b2060c08a82ef037e121412483c8837f03640c182ef14ae0aac08a820d0ac2060452c84bb06be03e42ac81db1956101425940f98b5606fc2b0861b041a192c00c84bb06be096427280f90d09096600084b28493083430d818b0032158412441db841a186c1ee85570ab2178c1c141838ac20a343ba8543006e083430d80190316190c03281da822b045406c81bf01ce0c544cc899d12fe13542458356822b0aac30f81150ac20834177818314ae29540c0877d14b2067c518424b820e1e8a0bcc43b02f10456106861b01b200642b0818b037e045418f828d0eea019403181db81661a24332411581ce08342b081db05de296c08a8a5683b7267408a8998837f083430d80190ac20b7c2ad82dd07ba101c08f80b301f30a3c032877481cf083430d818b0032158407340d98c3e1f0407c81bf041a187400c85611a3a0dfc0af85f107ba1dbc031831f01b20e0471880b281f306fc07c8569041a187c400892c837f187c3e081db01f2187c106861b031600642b088fd01cf17ec14c866f01cd060621a861b037e136c2f8818083b723ec0ed42498efa11e4700810b0d12105c1a483d683b70f1c07c411588621354245861b030217c43ed82e3062a045436241818bfe186c1eb855706ea166423886d11dbd03e60c080f8838f0a2c19b418191f6060443b830d14b906fe26d843505be0b8c18a811504b1062e152841e830303e447d8d19023905e62fc816503b503e630f87c081cf1a241eb8355082d036600c85610c3608343ba8557051616b406c831f0165036600c856104560b74145811f016503066df8aa680a710743f1817b09be308201ac0350afe1f7432f856908a206fa028cddf05360afc0f881f90bf6039c07f8744806b062c49e818b00a206043ee803501f2036201ac18b00a2014c06081f3038e06dc08384cb1a061e54768817f02f238bc3dc8151027e050401a80c3090a1aa422782a704761ae2060c18b00a203040f9c86b109104665d282eb052503060c5805103021f742ff8053038e06dc0f986230e3e1c9436186d50c8e046418780c10492265c4ce84cd0b8a37941e8840d06ba33ac4cd41f3974a0bac3a441198e3e1c9c37486c30daa1b8c29d830f02320d744448997133a13341fe83d11335071e2ff86f10d5637142428273062a188c2278725099e191c4738f26831701440c581bf922e3394189887c831701443ee8053037e34046728cd303ca17fc0c581f301f2) (q (ReplayFast.packedGroup 6 0x5610982530516009c1fe80210aea0c94155861f1da63c7425486250c561d942f585ed0bd2028c1608341027210540978055034e00541b683b50b1a3bdc6f685b30d0a1ee41f4850f009601846b580b717e500561ef835b1c5a391c2c085890c620bf425a87b90a1e019c00a8bb500be2ee2033c06701760182033cc7d192630fc6178bfd077601ea02ac4250b923bda013c1f5042e087c69380270ae6128c19f81b3013a0af409588710301009e10f8d27042e07d40f883fd004215d419282ab0c3e015478e833f00fa250c19c8765011e028c1a085310a22189c013836d06960ed42c68ded0b66333c1f487b90a1e019c025cbcd072a0bdc34b86ae804f007c3cf8531011e06cc30f832503a232ac7168e470e2a0f7c2c4863105fa06a43dc80270096143c033801500be2ed2033cbfb00c1012e0338c5118b22ee45fc8c2d183a319c1dc804b0312107a013cc5f17aa31f46178c2317f600b401341d18bd614c41ad81a7874a1b5a0c0c035030104862c1858500ea0372071c56d1171008601080e3024205361fa8dde81c7334c01080e3026e0af42538e8f1b720a340f881390c562dd40a680b5047a001c0c0414d851a36e40d981f112860af4253804101fe1d942a680b319c60df42d5816f029a04542114137858217b431280eb03660714251809c81d703ac19d41299cea0a92071c02101c60884090c2c3026e36e2071c0211d1e36e4146856d0ae2128c0d9809d01c635c4072c2bf053a22e2071c1f503ca00842b888bb062a3a3c5ba856d0ac203c40c0847d0bfe247469485a315d9027668a812880bf0b44508405b866a367201bc03705a20b3460f40379836314a015ce4706b50086010802b00b6017c01b8afc80bf008411082231d2900ae272876c8043334c0158e8d038a03ac07f809d0f5a338424d8765082e0af42fd802119c6069c1b283a309c60392015ccd300b6122402f84a30056048411e81f503e20ff419282ab053600846718ddf1e26038c7608c270532193c34a82f705e20f740e8423d83ea0ff419282ab058a345417886950c9e0a64047870b04a61454119822a80bf00ac02d805f0c5500ae669838900b62bf411e83250556016c1c482f70d261a1c10f8d270912015440285af005609f211ec21f1a4e137c25141298922050a02fc6250bda0b040788415062a11f202dc05f00b604a401bccd3000e187c19282ab006e087410a8d2716ea128c0fa823d0eca028c00f8245066e04dc6ef424598c633843cf824505a2309a11ec215064a0aac1628ce10489016e02f805b1ae200d20d0cd27066e128c0d041298712017a02dc05f000e187c19282ab0712016c0d981c1038a2dd425183dd03f207c40fa808f0532193c34a82f1058a1d94051801f0252309c0e8c2d10422318a02dc05f0712001c30f82ab07ba07c41c98145047a016c0e88b7480b72f6c02d8c42847b08ac16c833680b70c941298213180208f402d824518660b14717439380be0f741c943a38a1a01ac2cb43938c3e128c7468315090a0e4a1cbc31b03410e4e0038f9b1a510e2630f83dd0ae5017e02f8cd283a3126c20b405f80be074214ccbdb1ad63002121c3f9019d07460fa818190fe0c4c48c41678f921f4c70687cc81d70b04075813e80fb344c14c86170301017e02f86250bda0afc16083f500f902d6108822a80fb017c24186250bda0afc0fc82c100fa07c42f485eb1da61d943158f1d0952250c09c80a30422338405a8389084a1e842458397060e0d6c07283d51bd902d619282ab05ee1a5432780b51ad6018405d80b717e102d619282ab05ee1a3c33c86910d5a0afc670833f058216bc782802106ca03941f484a5074612ac05a816707be005455b8ab50ac62aca05ac34106b60db41da83930a7e2edc0e88bba80bf139402f80559e3a0e2425483fd00aa1094245862701560fdc2f585e9014612741ad405f816a00ae19282ab07fa250c17b86950c9e35ac02f80610056090c228808e848702ec5fd821f17ed02d602a8243043e090c0fa83250672338431385ed05820cfc385819703f21d9478e85af0556250c05182f706821a4434c86ad0d36338c1b280e507d212941d184d3016a0ed41b68014816b0e4c5e880b51781144610f84de8a1f193c34a82f689cb0884121813b0585015602a84df867e04e468444d397ae2f2c2bb8bbc89572f3c5df857717c109f65e98bc304fa2f7203ec70b00fa023a1f1c3e3194231cc2de8c968953349c1f084a10486087420b449d87aa0f4c38d448b819e228c19f448995a22b0c2438ae688fb2b445618e0d15cd0fd609b8e6482ff041c0bf42859c661a24142432b8c02180c542430b8656170a15dc30b0721061e2ed82ba817b103c413879b1e5e17141fa826b030e02f2238c8ed14f5027e1c88471013d11261ae8448836b06d43ab4479892610e4468447585da1ea2238c4510721119642d864910b1117e4cc8489132d0fce1f989bb091626fa22ec1690f35115e183878101c905fe0dc84c702fe021c71184a9093a3ad449f444983ca10d2223ca69148a29c218ccc21063205ea21ac7af0fc50fb62ce82891e02247c1f685c085af10d445942918b220a42136c48d04d900be266802e80d3164c3ce406780d2019a075c2d701d5111621e86cc86ff18741bf441f84d616ea1b2c7650cd107567358364818f) (ReplayFast.packedGroup 6 0x6141358d36817b3aac39386e30e4a191c02d81a30e7a1cfc05e88188243077c062831110ea3aac39386e301c604840b3815b10e504860628311061e22f440740c59d561c7465787250c8e038c02d8325018a08cc09087830f0a26dc11f83ed001a268a119c0c51d561c94323871f00b608f413f87f90465031614680e300b6077c6dc88bb062a113c11e859305f6056c062817501fe22b211ec05b03e505de2c58176843f162c4d081778ada169a0b3cd171bd5038e0bb80e30fae036449940e382ee077c30f86db02ee038c02d81df02ce0c44401888104fe1fe47558e39043d059e0bb80e303be016c4f289f3136220f44e08eab1112059a0bbc0e302ee036401a4177847a077c127823d03be038c02d8325048609fc1888875047e17fc75587250e3a191c6578177110e1d343a587f907da0b5a0bbc7270dc61c94323871f02ee22543a9874f0179090e188830f034604bc04a8818847b038c02d8b3300b6038c30f81df174a016c0ef803f064a3aac38f87250e3a08f437486fb0c8e32bc11f827f0ff2268c1218d990f060fb2127c3110f89038e45e805b051a250c0f9859305f600841af8d8301c5091e02d824683bf25240ef424d9f4e11a4773423d847a04ba123c507034508f604a812083bf00d427e8cd303e5049600f812480a314c4028407f80fe0a5c0ef406d8bee01b2094c6090d3d032e0948874818f118c0238258807f08f44db403b86ba000a006c239018e00fc01d800d002221a412385f101963722123c58708060eaa122c31b173905de374817684671ba44d18eb30a3a1bec11989a484871d1c11e87e7137d08f64f5826d138d08ce2ce85be843f22a445a87e71165061e2c5867c82ef0d840c3400182ee084400084b3081617942e3863280030e9c00042118cda1b5c19c417780e201d425b40d78016035c0bb4087810e0e620fcc5990c310706311871f0e3a1bec65781c083eb329c177878883e31d4443441d9898613c20e8cda71345070e7a583d10f221e2c7148f0083833d2c1ab83d08367180c30082690655043e30f810e8353048c24b8142834f132c47441a189e212f40c4418f8812174a0c4c4390926187409184f28073048c0a1847f0072093a0c0c225046604fa074c31b047603a416e4173890a2dd40db8640818b098c062833e82cf1c9c371871f0d86123422e8f6a829b232c1898838826f0c441878812825f04bc188881a825f231c1898834824304844194129862604a2095c9a3062220ea094c3111199048618983111189025e04b8d6a822b0f24177845e807f031c01f882a821302047de41058c061b2a07fc49308c103c6295875480f32f6c03c8c0081d722cc2ce88b481cb01ac66540cd8472115a05dc5ef0a6239ea05bc5391c7e146c5bd403b818e00ec41540b58c461c7c374891d1c362bd2051c6230e3e1b0c374891d1c362d2c58583291661028618a8d28813b048403980dd0d82008a047c46b0c6a13b203ec61f16e901ee28d854880cf0c043c0832280c30d5466a8d4080b7339402d405f80ca070c0a2405b802a1f3a01bc28d1bf200dc02f40558c0e234a028c39f1ad9009e0cd8ca2802b377c00a83f519a500566728027038a01440138015092e1902028c0271a4e0a340138d27004e334c028824d04aa372c25d805b1bbe0af40138015092e0514452830680a3009c00a84950301010e24787c70692010a013c01519fe009a020c01b06e201bc0208b86804f023c013404180ea028405587b307bd009e6ef8051008201ec07281f500ce37dc0308339067e1d94013870b07be108420c86d680831d946ef801500c2014403d833f027204ac03e82bd008216446f6816f067217ec04e8cc903b2015203ec339067e16446f682bf013a17ca03dc28d00a3014403d87651bbe005403380510bf601f402082bd03e201542a58553045501f61168551044901466ef80611a02019c12180a300a201f2051c00b00de01d438883de80fb37dc13f824700fa07e438883df0f42195204ec5911e22142c2e94067813a01842c88ded002a36e414688bb1bbe16440338f110566335a04ec05105360afc0f2803515fe2be40098af280c30184047c0150636375a030c06119fe005203ec573011d018603e827f00c20602047c2bf04520a74108407d80c2014403dc07b01c90146028801480f707c42b980b480c30a340304067825604e423d4061867e070419c8197002a1d9414d83831bbe334c084813902560184033837b0145019e23d8653081213ac1f8850106390186394817308f5017e2c585d680ab0e740c78022804f16446e583d30bae153c2e9401580aa009c00a82c3043a34e202ac1050029012e57f8ab9081e2baa01bc115067e033419c4027802a06dc08280ea802b340400a40218252369200accd3029a334c01080150b1636e445d8e8f128606cc18a8027026e375407881670e5d009e6dc81b312863a3c146858b07fa15c4251809d01fe1d94051872f01ba220c77b83f105c900560f883fd0042009c00a8d27045600dc2518b75009606843b281c10366028c2988211016617d41be83a50aaa3bdc2f587b0809707c401b877500bd00de7698f1d016900560138213002a012c02a81c503660cd45ba809d057a04ac0308037006a288a030cf2100bf1f0411e405580960e5c19d404b802a07d4391849b0301)))) (q (q (ReplayFast.packedGroup 6 0x16c04d853b03ca3acc1b68115041a22c411287f9026a04b44d182b9181d026e08a8509148a026a0b8c9a305de0ae422a8a7a818f0204063811f81b2016c0fa8eab0e3a32bc38f85090fe6291418a8abb1a8e2af204dc5e10135031e040805b03ea083430d80d101b2041c26581d3014605c408f80f102c2089475588450e3e094412b86e9018e0d7429d8eb3056a268a0b0c20d03a617e430d818b00c60a840b08284823f132c083811f033a0b720b8c0d903ca07bc0fb800306ba1af429d40a38996041c0da408181a2187c2b98593050607cc05184c71b5a037410b825d04c6020440886bb0836063c29440dd8b2607542638dad03720f1c02d80ad0506036406e817103ca089417182df026a0c8428b41d58bce06320b8c115036602d206ec4c70b2636b40c58df901ba179c1f882e305be047c190852909ee054c6e440a380b607cc06c8171022a06cc28481d50c92026c56180a3056a0c9c2578d2882e3187c0f984a30ae6039c30f85730506034411082a10e1a05c46e441f381a2187c42f857283bb016c0fa81070366036403b891d0ec207941ae8225102a24fc09a88ee81e3163c3bc85f501e10346068861f117a075e47d857281a3016c51840858b2a03c42d6806b01660edc04280d08083002c0204095822a142442d80950f21075631187610e3e268c0e886c305de30a453d408b8dee00340fb81ef041a186c0c585f90ece10fc16340478116042c1b5804680570da477b839f0055065e0fa800d03ca06cc0a5c6230e3e1ba40a5417b82f60bbc4f589d511da271a0bdca9d14fa23b4544403f8e4a191c38f86e914f200fc53e41778de61ccc1264051938e270c01fce1b08923b6a003c1b301b202ac31187270dc61c7465787250c8e1c7c361803f000e014432489ab181626ca028c03f1352260c2ec805082af016c0d980d90156188c38e8caf0e3e1b0c177844702ae0adc3cc415794f229f40ab8a7482eb0ad40ac416d89aa351c1ff850482cf279c4e889c3107e13544558e1682b7036448e86e51345056636186e91c3614dc2ee8311056e114c44841579816013a0a5ce1b07a1035e0d9846501570c1417783f280371334038801b0156035c1f2414783f6075c38c411983ae07ea06bc0d706e100060008be50069013e75587250c8e1bb438f86e90bfe146c70d8edb0ace229c2cf85490a8e013c101875e8207002413c86450d49038e13f8d38813f112c39084fb02f501fe081897280a300fc49089a8800f27344df83ad135d000602d80510002001c2b285690c3e23740a583c50472055c028c01500020ecc000856500a20bac01a821f000d01460008569000e0c942b280e30626236a000c05b000211d41b18001800208cc0ad400180b60004028815b0002184c01a4001806a3aac392800100b617fc0ad807f05d6268c48e81e502ee07ca03fc15b0b2201fc73a8b9d1b4a0c540cb8d290b320a4444184190421000602d809f0002014630f81188003000404f815b0b1a016c755871f0e3a1b546578051029a032c097843302ea17c431440518b1a09fc11c87f906b2014434081f70fc20b9c1cd83150b9a161204fc15b00b6059c0f9400182b6000404f82431cd610ec0b685a1028e07740ac810b0fca0752121c001013e056c02d82430152055a121c00100b6027c0ad8e7702da055a119c759006907e621d8e6b0eb217e42c68dc30b4218bc0ee8159090203240ea41cf9d561c94323871f0df617fc48e859d051236d40e785c08003056c0008034826f02a40f9407f80b604dc4168313117d000602d84bf0b2236e445d828d0c66065c2f2865b052601fc44185d70ada16d47628409080e00020a3c445087621a4403814683bf10747c241dd887611b467540a9897e02a40b641678b2a131473b86330bce178c0b34193909e0d6a0bbc5951cea0a1c17d82d3010a1664280855d08320f642e586d70bce368c3b5830282eb1b1c0fc8e9e82db0e842c3842f0bde01fa0a6c14d06220efc0a641678472367c20186810dad056e02d815a813b1cbc04e415b82ce0bac0ad8a1082cf26540adc15b05de207c0adc15b0aca059c1758a03006a0bac00381771439059e4bf815b0aca001c10f8b32808b0694022415b88022124188800d1092056c4d181670326079473886e7195e1a8435f816d134207cc0ba8034832717fc00681e5121624720bac56d004105b62d1852302da1984725838d071e133c166819312e1056e4248311109205d40ef81dd03e600340f28e1b0dce32bc01a8b9d02b60c544cd863b1339077600681e5046607744f3826d138508ce30f8e1b0dba1c945d28eaa83bf26840eec177006905d618987ad1185059e3d6886a824313541e740e3908e21440bb8854818b082468e400d818a35c40068a308087010c26040c58576003600687d7017b0c4443b401991520c444f2400d817a003400c40bd847a187c0068573006f09fc11682270672360c12d831b0ce1006647d8034801b0034242823d05f6360c335828d1b4a2e74010822502ea15b40ee82d90285003607185f9001a158400c80070ad200dc123400d81c6077c1928eab0e4a1c743238caf018a0c441878875024202f40b388870e9a1d2c1f6800d1109059e1928311061e02f4283887d1d561c9c371871d195e1c94323871f0d6617fc3f383c109ae1e6c49088270eba) (q (ReplayFast.packedGroup 6 0x1c027861f01b217fc0238b750c461c7c37484a304fe190c11f853b06ba014c0ae808d0106308403c80650e59014e06c86230e3e001c0ac815a809f09fc023861f16ea03642518c73004210941b68c971906227402785bd01420cf2023c27f0042190c0d080530b2a13245c380d90bfe09fc01f80f9090a188c38f86e9008d017e5b5816d1699011e13f803f01f213242fc805f008e089c116843f026a04ec09e84630f260d7416d82d50779017e13f803f01f217e40f281f70a6e14ec21f851906ba3bc409c83fb02021d4419b82db05aa01840c9405384fe014c13f8643034217fc01080d9001a0794027805f0c461c7c3748e1b15ed017e3c4831110f9013e00681e50bfe09fc06c804f0c461c7c3748e410fd1013e3c384ed08d607f418a8131045500fe10481ef044d001e003801b041a00fc141822703ee013c056837e809f1bdc003803f0b260a0c00d80d90c3608340c5864b044e07940fb822b009e175c20d8065061a02ca027c61f03ea3aac38f871d0dd232bc73881d113460bbc5c087c312460ea201fc007041a0f34003861b041a062c00d803f146206e472d817f009e01fc34483d719561c44041404f946200fc0bf836d009e07dc0318086809f001c01f8a311cb605fc08a861b041a062c00d80d90d120ea41eb8407061a3aac1db812d0e3d00fe003861b041a062c00d80d90c3e00fc0278595099a02345c3805f094601b43bb405f899a186c3be8815049623d4297404f807e001c00d811f0c3608340c5877d03a6041c2658815034a013c0b08228809f17e43b3878d069900fe003861b041a062c29e801b047e036430f82c503ea00fc2ca804f094601b403b804100bd01de6318229189a018c0e68113040a305433d86771a69017e106861b003607dc3b3868907ae0a841aa404f854e00fe003808b0129001e003803f0246125c02f8a310372396c27381b109d202ca01fc007007e164c00d80d9050617442cc804f0402045406e81fd0109013e003801b007e0a0c3e581b301b2013c08a8464809f001c00d803f0506164c2eb841b0ba2061c2da403f800e28c40d9801b01b205fc08a8eab0e3e1c9437486ed0c8e00fc0f28155051e167c03d87a5111900fe0aa8e41051d007e0fb8046800f00fc003804f015a01dc14187e303de0f1c30e881101de0a4c00f831880ef001c01f8d03009e03642ff810f0c461c7c3748509051e3b3c04f404f800e00fc681810f08ce03640aa804f051d00fe37b80070246187400d80d900ee020401f8283054220441708293062a17342ea4085851e17fc2928eaa807f020400d80070246187406c803f0702021415083cd1022072409f82190ff2070a042c01b000e01dc01f83810102187406c82a1102202cc6c080cd038500fe04080070246187406c803f05420f344088215042604fc05386b70e1a070a01fc0d9000e00fc04081f7120a2e540f08dc903850206003803f021d01de003803f01b200340f2810f0bfe052a01fc03f00a31324278403f801a07bc3b484bd00771ac4260840509260624787819902be085432040078dee06cc06c861f007602ac03b80070b260a0c01f808d0fc607940288eab123a07444d182ef08e22e02028c283011a1c3201fc03b0156006c06c861f1d561c7c251836d0136320a003c077007602ac0d980d90c461c7c39286e90daa191c0038595011a05ec01f8de506ba308421a840d03ca17147208537065e1774028891d15510146041808d09a20e7c3b380fd095a2a4201fc7250c8e1c7c374803f05de0142003c157000d01de01d80ab036603640e0803b01b2187c06b84a301520a846e480cd114a050201dc1b301b2020408384cb010a0a0c1e381f50c461c7c374809700ee077475982090075025e04080850506028c083801b012e388c0d78293063d025e0408085078e164c0518107012e21a40a781a50482027204bc4cb078e02ec04b81ef00060a846e4858702a20b3a04bc0d9036607d4311871d195e1c9437682830b26006c113826303fa082400182410e560d3c2cc807b041618da042c4cb0bf206cc06c81f50c461c7c39286e90df6191c6c680770a3a39c475981e506ba098414781550b361422040c0d9054e065a023c063008d006e00d8081012e0a0c2b68593092e048c092805f01a20764042800d04ba32dc0ef8823024e1dca068c49703720754320821b1a3902162c9805b03ee085c1108d1d035207540894081810222f4040861f03ad020600d80970ada016c040810f01b23aac39286ed051e0f340fe82170a46039c03b40818102165400d84c908f2130435884f106d20dac2a884770ada2e1c0f0408180b6021400d80d9012e15b40408509013f016c08785ff0c92027c15a8996813f039c05a40978036048c30f8573041a22c2042c0851a06006a042c01b001a020610b83cc8037034400d806b84fe014e18d833c80370204068805b0c3e031c08a809700360a0c029401b8c3e02040688595018e006c02d8115012e06e471180fd00fe02342b9861b041a1a24186808500d61f8c04f855f01c901ae0f7806b0631025e06380f1011a0ed411f84a30eee2e3c04b8b8281e3088c11087e2818f16542668d208103034407180d100b60364040861b041a031c0bf81151d561c7c37486c3061a026c29d85351d661774096828101e205c2096c6e901b2) (ReplayFast.packedGroup 6 0x30a2016ca8306122732014c8cf0dde1b2402d8029187606ea014cc2908b20adc4cc402780b6009a012c617004a0a84014402b8bee016c17f87908047158c572401f8dce1ba465787070b3e007a00ec00700b61c0a006c00300b6007430b8023113a218c00682a100520d845298309132900a64cb82b5011d008e00e805b10c6008c67f80270ac6233c37386e9195e1c1c014866714b500a670c832f1816295a013ca5f06122682012ca790612270a011c05b14c60c244d2401f86163d7200ec003000e06ac1b68425009600742b987c118fd00760038003041a00741e684a2803b10941b6884b100a00460d58b75009631ea006cab506c22b02001c0031292001c001800d07c2016c0bf8762801b001c00183e1006d000e00e88bd001a007428f8007058a0c9417a86950c9e000c13f801111f6009c2d788d90f8215cc01f80f90276116c09c8be1190a31140168ef88023147c3728010802f109402587c10ae6326a001c0030479003600e88bd001a007428f8007058a0c9417a86950c9e1a3c33c865d0d2219dc012827f002e111400f802b0f8215cc2d788d9007e306463c80f9004600a408d8be1185604f40268c44805713243f8801f088a08fc162853d0c3608340c580410ece008c277819b039608146068d35188d0096003801d0a3e0034162832505ea1a44356800300b600ac1da84c9088a1fc447d87c10ae616bc46c8387192200942528869068e0d746f9812a8057003400e8007002f147c008c8fb002d003600e88bd003a1b9400e851f000e003426487f10b1a1114162832505ea1a54327868f0cf2000c02d88fb0f8215cc1c3802b09de066c60b8011189e00c45ef8063043a08540a38c7718ca1d0c1338c8d040d00c60148d6b18ee094c601402b8b1a132421d8dc3074202942408236801b0074372801d0a3e1094003804b005623ec00687c10ae6066c2778c9a8057001c0258425058a0c9417a86910cb2113402d8869008a23ec3e085731826312c78482b7006203ea013c0510a66009c21e802a802f16bc21287c10ae6236400b40278202042c3a8876703c2078a012c4ef004d0076001805b000e147c3b140118f82079415c804f11ad00360218439092603fc092803880070034071800d018e000a007c49f09ba03e40f782350761000e006800f03de07dc21f8e07090a041c26584dd03ca340c2fc800700220074265800306ba10fc0038441016e1b9c3778caf0dc6067c0cd82310662299200ec4250ae61f046c688d90b5e005e0258c9c8023041c26581f703de000c1b7843f0bf20b1a007c3af001a340c26585f9000e014c277819b001e217c2b987c11b1a23642d78ca2801f340c08384cb0bf2016c1068161044a18cc128825702fa0a841808149062a3d444eb8a3913c5003602d803b034e003c006801d1e810036083800f088a00ec0d3808903c2001c162832505ea1a4432c8be5075e340c0ae86fd09de066c00b80d3023600342b987c1189e1cc460b400f8076069c007803d008d003e01d8107036e069c0618007058a0c9417a86910cb22f941d78d0302ba11340c0828b0126394c0078011004a07c4277819b11f615cc3e08c4f182e0ae407d40539a0610ec0cf404f89de066c2b98c4f03d2269a01dc05b018100de02d8992800f001c0388741006d00361068870800f00dc00a8037129200dc003803b113e01f2003c03b009e00dc00380d91d56003409780cb029a0a8444f89370785003644f80d91d561c9c371871d195e1c7c37d86e9000e23ec15080611c3623cc0f2800d026e04aa01dc04f006e001c01d8053090a015c18d8741114a017c16e8209042a03e40064057890a036425c835d11f616941178057001a07e43c380ed0b461ffa02fc8a5028a05bc0a14053800e00ec027803701b2014c02f88ad196223ec45e81a30b3e19fa02fc0d91d561c7c36a874102920c3c18880cb029a34f440e405381b23aac38f86fb000e00ec027803700a623ec45e85a5045e015c00681f9134627e46cd405782ca0462029c0d91d561c746578325000e0c3c47d88bd0b4a068c0e7805303f208ec006816503f5014e4ad894f181624e2027c867006d007600e8016808f069c0db80930636071a00bc107088a06dc03f86a904121694074801680870a8c062403b8076014402b82a3041e347201dcd03021a1874021800d02f200ea020c5f90876010416384b10ea101062fc843b100e0a841424037800e0924060800780b6001a00dc07300de097a003c0071292001c47d8007009e048c00d804704fe00fc3218021006e16540208053070208b405980631b023eb430e812509e6110c0114053800e013c00d804700a500de003804f0036011c02980e3006d014e06c85ff0c3e09fc32181e500a61b9405a405382461214092851500a608540a181731e19014e0918d1d11de17cc23f82ad06f60e12027c01b000e011c30f802104fe0c9411f80d9058a17fc5ba84a30c4631cc392871d0e4e1bb465786e3009e014c1138c4d03fa017c03d826b04f61a1c349879680a7013c00d8007008e008413f80d903ca187c2ff8b750c461c9c371871d195e1c7c3748e1b00bd013e00d8007009e1654023861f01b217fc5ba86230e4e1b8c39286ed0e3e128c13f8ba900a6079411382630fc607f4030807b0b321bfc1f140618d8605d40b340538036))) (q (q (ReplayFast.packedGroup 6 0x1400a8003006a269a003cf1d000a00340098027002a000c4b489a10c1e158430f8325133e167c00786e70e0a233c72085c3006609cc67f8d3905ee004441886910d1a349c4ce88271816009400487351a9605a437580071c2500360068cff0021003678e8027000a004c00682950052007c01180130ac2009c250849f157a10c400e8ae280471284572401f801a13e400f849f15da008c560401f864a12142b0802d003e127c55f401f8b3e302c39b8647104e1ce437187350d9e1ccc361802d09aa184414a84311c2e30a400f84730a0a00c407b80f5068a045c05f8367035a19cc3514029804e00ac0028015005e00a456083af0fd100a627c8028805f004c01584f9000a009c0068561005e00dc0148abe806f0ebc05e402f864a00b628d8611052a1354605859f001e009400f85450e6a1b9c3828431081e104c37588cf1c82170c03d81e903d607fc081402b800a00ac57287ad0de20162015c027000a004c00686110b3e00140098561004e00b431c831506220cec0e2802a805b1cdc32383110b8609cc693833f005706dc43a400d8ac2000c3d387ab143a00ac0068a1a80573e9c60584cf09b6286450b81c5094202ba006c59f0a36183439987350e6e1ba437586471c823b9c2a485c3055e079c0f58377001a1c4c21b867a802700143128615002217f4315848518aa0054001802711fe387400989691342265c4ce859f0862135460582650e660b2c389851b133d004e00288ff18aa009c0158abf00262b02015ce1d0c4a18540088c550053008c0158ae2804710c4001802b1432008c5728295003b146c00f4005804e016c002802d005200bc3dd87b71c3a296c52e8c8f002228c4060830f056a0adc293801d14aa297c70f85990b3a0a7a017c309000900b600181110006280c1758a648053158400280030612280c2b78a5d14be003c37382b51c81003e2cf860b195e1a840078f5c803f167c30586f50d161cd41668f5c801f0b3403d4005800625fc3bd877f12d20bb44d383170c16267c01485610ade26842cf8ee50a3611ac02a801f1db6001439a87370e76003c01986eb0c8e0b2416881cd03fe07b477385c30dea19d41a183eb066609dc353869d0c7e0de427080e1032100a6001896905da269c18b8e1d133a00b424f84990052265a016ccc702d62684008859f0a36158c23584d50c7a003c0f287a4805300a40084027800600b451089a5004e0054531402d805a2bfc001893a805b00f4574803715e200b443e8cff0022351c39986c3005e2adc7278038805f00b443e8af10bee00ba01ec03d10fa00b60168a63002a0c444d2403d8006288401e802714c500f625086f080730ebc56240378006288418b8a63002a269401b830f122d00de0018a21062e0174531402d80062884013c05b05d22692008c01100b62662008cacd00222b3c0018a1505d60ba456a8a5700422b4c009c2b5002500862a085711b7204f40df40198ae2008200bc28d0ae2036c319401180b626640018a1505d63c7456a400d84ce3ba2001c6f700b600340088003113e0472008c00315e633fc006c003001a1ad442988bd0019003e30388c8801b00340078038801b003400182c5002e009c0088b67169220245848b7912522cbc06c85ff0c4610c4493882f089e1c7c1e7842d020a09c41f786c30822061406a86568023009c00b800d00062dd400880d9159a2b8c00c8120804f000c5788003159a000c571800d005a20142428026805b1354001800d0032005c5768abf090e00c2013c003003204a418a87f28033103c55940178006147c429800315e200e4006851f11f609fc00187c1002e1214576802706e6133c00c4017800600b42778573084a076c3fb8016805b15cc2128003097a1b9402085af07c5005e3e084ef03b632c400b402783b600662cf8fa70e6e191c57188271565003e001800e801b000c01c800d001f1eb41f08852801b000c578800300720064035885300062b340018ae300720064035800f10c60ed4001860914ba267c3ec87d515da2afc2cf8c0b090e10c4016800d0e6603cc07b82b1006d0066001801910a6006428f800315c62b3452e8abf1e0600b200cc0390006009c01f86e511f6128c5ba85730f8216bc650801911b200f418880ea807f00e401386e511f61324001827f0ae600fc07c8af100832bcc24285af0f8215cc0ca86230e3a32bc57688a71f4e0c540ed8337008204cc2cf8fa7192230ac2378acc808338b41a8838706a612ca01ec9f3139e13fc4f7403980061b644cf403785521c4a018c5031c1e3e9a016ce0d065a341a015c2b71a9500a61938e20803b158c70d859f08d613b437386e904de32bc3838fa70b82170c26c83ca800f386c03d82b905e5000e37b80031292001c02d800307c21c0a002c70104e9000e0018005003a009e689861705420c6c384849a803b23ec003801d048a1b9444f85730f8216bc46c84a316ea328200ec05b000e058a008c42506da128c0084005800e016c00286b50e0500360c1856a800b001c002805b19fe1c0a002c007003a0d74006805b018228c4266808d010630841fb87a10856033c45184f50092042474d870d06ea07bc0a9800505fa1ee47df80df05f22992012c4d50af5007600e8cff00060074006805b0056218c01280270a36158c46786ef0dd21b24014802d02ee) (ReplayFast.packedGroup 3 0x5c14180690d6a07dc2d4800f000217dc31982390e1a019c00483d901920034003800b0379006e073801580760014000853d0d6a0082007c05b002a009c2c9800f0181004e78e8000801f00540138003001e00060098001000a016c4d3870317ca0c4443f40018006000402d80030721005e2c9857107cd00562db80048027016c4cf80031436001417482eb14ba003c579400781320324003872c802317dc00b400f9e3a0082006c3f9001a1ca40c68090801b0f6c2148dee80170f4c3da8426801318c4039800b00ea006c38c40078162109c05c838a800b000c01a800700120014188830f10fe038c48c4009800e)) (q (ReplayFast.packedGroup 1 0x4c0038a1d0002297c00382e900b62682000c0070fbe003c00080110009001e00380150a7a000400280171a4a01a2003c0050036000400a805b0032) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24061 : (runProg 6 (evenMask 217) (s24061,get4 s24061 0) p24061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h63 h64 h76 h84 h87 h93 h94 h100 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),Z5415,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2018 71),Z7032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z287,(R Z5006 u114 114),Z287,Z287⟩,⟨(R u84 Z1220 84),Z5617,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2240,Z7812,Z2240,Z2240⟩,Z3519⟩,⟨⟨(R u76 Z470 76),Z5243,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5715,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2472,Z3808⟩,⟨⟨(R u7 Z707 7),Z5341,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,(R Z2766 u125 125),(R (R Z4268 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4930,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),(R (R Z5451 u36 36) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2072,Z7262,Z2072,Z2072⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z318 71),(R Z5030 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5638 u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u76 Z2287 76),Z7851,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3633⟩,⟨⟨(R u76 Z526 76),Z5264,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1591 93),Z5765,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u57 Z2516 57),Z3860⟩,⟨⟨(R u71 Z748 71),(R (R Z5358 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,Z6318,Z1905,Z1905⟩,(R u63 Z2833 63),Z4306⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4948,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5482 u114 114),Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z7483,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨(R u7 Z344 7),Z5195,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5667 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u126 Z2384 126),Z3707⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5286 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1659,(R Z5796 u114 114),Z1659,Z1659⟩,Z2620,Z4057⟩,⟨⟨(R u76 Z801 76),(R Z5376 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6833,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2899 u54 54) u64 64),(R Z4445 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4984,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1127 u94 94),(R (R Z5594 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2186,Z7627,Z2186,Z2186⟩,Z3427⟩,⟨⟨(R u1 Z405 1),Z5213,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1390 u92 92),(R (R Z5685 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u63 Z2420 63),Z3760⟩,⟨⟨Z654,Z5307,Z654,Z654⟩,⟨Z1729,Z5832,Z1729,Z1729⟩,Z2666,Z4110⟩,⟨⟨(R u65 Z856 65),Z5394,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1973,Z6883,Z1973,Z1973⟩,(R u121 Z2949 121),(R (R Z4498 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4683 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),(R Z5437 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2023 71),Z7077,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z291,Z5010,Z291,Z291⟩,⟨Z1224,Z5622,Z1224,Z1224⟩,⟨Z2245,Z7822,Z2245,Z2245⟩,Z3550⟩,⟨⟨(R u76 Z480 76),(R (R Z5248 u36 36) u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5740 u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2480 u46 46) u64 64),Z3828⟩,⟨⟨(R u7 Z716 7),Z5345,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u100 100),Z6038,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2771 u125 125),Z4274⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4934,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5465,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2079 u100 100),Z7291,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u71 Z324 71),(R Z5036 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5643,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2318 u46 46) u61 61),Z3645⟩,⟨⟨Z545,Z5270,Z545,Z545⟩,⟨(R u30 Z1608 30),Z5771,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u57 Z2525 57),Z3866⟩,⟨⟨Z758,Z5363,Z758,Z758⟩,⟨Z1914,Z6694,Z1914,Z1914⟩,Z2854,(R (R Z4322 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4954 u36 36) u100 100),Z88,Z88⟩,⟨(R u30 Z1087 30),Z5491,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2128 121),Z7543,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337⟩,⟨⟨(R u71 Z364 71),Z5199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1343 28),(R (R Z5672 u36 36) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u126 Z2391 126),Z3713⟩,⟨⟨Z599,Z5290,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5804 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨Z808,Z5380,Z808,Z808⟩,⟨Z1954,Z6866,Z1954,Z1954⟩,Z2914,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4988,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5599,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z7683,Z2194,Z2194⟩,Z3446⟩,⟨⟨(R u65 Z424 65),Z5217,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1395 28),(R (R Z5690 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2434,Z3776⟩,⟨⟨(R u30 Z664 30),(R (R Z5315 u36 36) u100 100),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1743,(R Z5841 u114 114),Z1743,Z1743⟩,Z2677,Z4214⟩,⟨⟨Z882,Z5399,Z882,Z882⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,(R u121 Z2955 121),(R (R Z4508 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4921,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u87 87),(R (R Z5443 u36 36) u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2045,Z7164,Z2045,Z2045⟩,(R u57 Z3034 57)⟩,⟨⟨Z295,Z5016,Z295,Z295⟩,⟨Z1228,Z5627,Z1228,Z1228⟩,⟨Z2271,Z7832,Z2271,Z2271⟩,Z3582⟩,⟨⟨Z485,(R (R (R Z5252 u36 36) u100 100) u114 114),Z485,Z485⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5754,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2503 u128 128),Z3833⟩,⟨⟨Z728,Z5349,Z728,Z728⟩,⟨Z1885,Z6090,Z1885,Z1885⟩,(R u126 Z2812 126),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4940 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,Z5469,Z1027,Z1027⟩,⟨(R u57 Z2086 57),Z7392,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z331 71),(R Z5042 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1291 28),(R (R Z5654 u36 36) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2339,Z3671⟩,⟨⟨(R u76 Z577 76),Z5277,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z5779,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,(R u121 Z2550 121),Z3881⟩,⟨⟨Z788,(R Z5367 u114 114),Z788,Z788⟩,⟨Z1922,Z6725,Z1922,Z1922⟩,(R (R Z2875 u87 87) u127 127),Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,Z5506,Z1106,Z1106⟩,⟨(R (R Z2157 u46 46) u58 58),Z7585,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z386,Z5203,Z386,Z386⟩,⟨(R u28 Z1349 28),(R (R Z5676 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2402,Z3722⟩,⟨⟨(R u93 Z631 93),Z5295,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1698 65),Z5814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,Z4082⟩,⟨⟨(R u1 Z823 1),Z5385,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,Z6873,Z1960,Z1960⟩,(R Z2926 u128 128),(R (R Z4486 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4993 u36 36) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5608,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,Z7724,Z2210,Z2210⟩,Z3471⟩,⟨⟨Z440,(R (R Z5235 u36 36) u100 100),Z440,Z440⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,(R Z2450 u127 127),Z3784⟩,⟨⟨Z680,Z5319,Z680,Z680⟩,⟨(R (R Z1762 u100 100) u114 114),Z5848,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u84 Z2710 84),Z4248⟩,⟨⟨(R u84 Z892 84),(R Z5404 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1990 7),Z6941,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121),Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4926,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R (R Z5447 u36 36) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2059,Z7172,Z2059,Z2059⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z302 7),(R Z5023 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1265 121),(R Z5632 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2278 76),Z7845,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3587⟩,⟨⟨(R Z514 u12 12),(R (R Z5256 u36 36) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1571 63),Z5761,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2507,Z3840⟩,⟨⟨(R u71 Z740 71),(R (R Z5354 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,Z6138,Z1899,Z1899⟩,Z2825,Z4299⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4944,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1058 93),(R Z5475 u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2112 121),Z7463,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z340 7),Z5051,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1302 28),(R (R Z5661 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2346 u125 125),Z3677⟩,⟨⟨(R u76 Z585 76),Z5281,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5786,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2585 u54 54) u58 58),Z3885⟩,⟨⟨(R u76 Z797 76),Z5371,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1928,Z6815,Z1928,Z1928⟩,Z2884,(R (R Z4422 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5590 u36 36) u100 100),Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),Z7620,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u1 Z395 1),Z5209,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1384,(R (R (R Z5681 u36 36) u100 100) u114 114),Z1384,Z1384⟩,(R u63 Z2411 63),Z3738⟩,⟨⟨(R u93 Z644 93),(R Z5301 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),Z5821,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2662,(R Z4098 u114 114)⟩,⟨⟨(R u65 Z845 65),Z5390,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,Z6878,Z1965,Z1965⟩,(R u57 Z2939 57),(R (R (R Z4491 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z268,(R (R Z4997 u36 36) u100 100),Z268,Z268⟩,⟨(R Z1203 u20 20),Z5612,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2236,Z7732,Z2236,Z2236⟩,Z3498⟩,⟨⟨(R Z461 u12 12),Z5239,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5700 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2454,Z3801⟩,⟨⟨(R Z701 u94 94),Z5323,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5860 u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2740 u54 54) u61 61),Z4263⟩,⟨⟨(R u84 Z904 84),Z5409,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2010 71),Z6968,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2997 121) 126),Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R Z5431 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2019 71),Z7034,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z288,Z5007,Z288,Z288⟩,⟨(R u84 Z1221 84),Z5618,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2241,Z7813,Z2241,Z2241⟩,Z3545⟩,⟨⟨(R u76 Z477 76),Z5244,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5717,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3823⟩,⟨⟨(R u7 Z710 7),Z5342,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u100 100),Z6014,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2767 u125 125),Z4269⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4931 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1015 84),(R (R Z5452 u36 36) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2076,Z7284,Z2076,Z2076⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),Z5032,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5639 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u100 100),Z7852,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3637⟩,⟨⟨(R u76 Z529 76),Z5266,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5766,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u57 Z2518 57),Z3861⟩,⟨⟨(R u71 Z749 71),(R (R Z5359 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1908,Z6334,Z1908,Z1908⟩,(R u63 Z2836 63),Z4307⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4949,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1078 30),Z5486,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2123 121),Z7484,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3323⟩,⟨⟨(R u71 Z361 71),(R (R Z5196 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5668 u36 36) u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 Z2386 126),Z3708⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5287,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u1 Z1663 1),Z5797,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z4058⟩,⟨⟨(R u76 Z802 76),Z5377,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6835,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2900 u54 54) u64 64),Z4456⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4985 u114 114),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1128 u94 94),(R (R Z5595 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2187,Z7628,Z2187,Z2187⟩,Z3428⟩,⟨⟨(R u65 Z415 65),Z5214,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u92 92),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2429,Z3762⟩,⟨⟨(R u30 Z655 30),Z5308,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1732,Z5833,Z1732,Z1732⟩,Z2667,Z4114⟩,⟨⟨Z859,Z5395,Z859,Z859⟩,⟨Z1974,Z6893,Z1974,Z1974⟩,(R u121 Z2951 121),(R (R Z4502 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4702,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),Z5438,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2024,Z7079,Z2024,Z2024⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z292,Z5013,Z292,Z292⟩,⟨(R u84 Z1225 84),Z5623,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2248,Z7827,Z2248,Z2248⟩,Z3559⟩,⟨⟨(R u76 Z481 76),(R (R Z5249 u36 36) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5743,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2489,Z3829⟩,⟨⟨(R u7 Z719 7),(R Z5346 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,Z6050,Z1817,Z1817⟩,(R u126 Z2800 126),Z4278⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4935,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5466,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2081 u100 100),Z7292,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u71 Z326 71),Z5038,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,Z5645,Z1288,Z1288⟩,(R (R Z2319 u46 46) u61 61),Z3649⟩,⟨⟨(R u76 Z573 76),(R Z5271 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1611 28),Z5772,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 Z2544 121),Z3868⟩,⟨⟨Z774,Z5364,Z774,Z774⟩,⟨Z1919,Z6706,Z1919,Z1919⟩,Z2857,(R (R Z4323 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5495 u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2131,Z7559,Z2131,Z2131⟩,Z3351⟩,⟨⟨(R u71 Z368 71),Z5200,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1344 28),(R (R Z5673 u36 36) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u126 Z2393 126),Z3716⟩,⟨⟨(R Z620 u29 29),(R Z5292 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),Z5807,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2642,Z4077⟩,⟨⟨Z811,Z5382,Z811,Z811⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,Z2916,(R (R Z4478 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4989,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5600,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z7702,Z2198,Z2198⟩,Z3447⟩,⟨⟨(R u65 Z427 65),Z5218,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1398 28),(R (R Z5691 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2438,Z3778⟩,⟨⟨(R u30 Z666 30),Z5316,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1756,Z5844,Z1756,Z1756⟩,Z2697,Z4221⟩,⟨⟨Z884,Z5400,Z884,Z884⟩,⟨(R u7 Z1984 7),Z6927,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2956 121),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4922,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z997 84),(R (R Z5444 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2050,Z7165,Z2050,Z2050⟩,(R u121 Z3046 121)⟩,⟨⟨Z296,Z5017,Z296,Z296⟩,⟨Z1235,Z5628,Z1235,Z1235⟩,⟨(R u76 Z2272 76),Z7834,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3583⟩,⟨⟨Z491,(R (R Z5253 u36 36) u100 100),Z491,Z491⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5755 u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2504 u128 128),Z3835⟩,⟨⟨(R u71 Z733 71),Z5350,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,Z6098,Z1893,Z1893⟩,(R u126 Z2813 126),(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4941,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u29 29),Z5470,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2089 57),Z7393,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5043 u114 114),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u30 Z1294 30),(R (R (R Z5657 u36 36) u100 100) u114 114),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R Z2342 u125 125),Z3672⟩,⟨⟨(R u76 Z579 76),Z5278,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1623 28),Z5780,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u121 Z2551 121),Z3882⟩,⟨⟨(R u76 Z790 76),Z5368,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1923,Z6726,Z1923,Z1923⟩,(R (R Z2876 u87 87) u127 127),Z4338⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R Z5587 u36 36) u100 100),Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),Z7601,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3375⟩,⟨⟨Z387,Z5204,Z387,Z387⟩,⟨Z1358,(R (R Z5677 u36 36) u100 100),Z1358,Z1358⟩,(R u63 Z2404 63),Z3733⟩,⟨⟨(R u93 Z635 93),Z5296,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1700 65),(R Z5817 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2655,Z4083⟩,⟨⟨(R u1 Z828 1),Z5386,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1961,Z6874,Z1961,Z1961⟩,(R Z2928 u128 128),(R (R Z4488 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4994 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5609,Z1182,Z1182⟩,⟨Z2212,Z7728,Z2212,Z2212⟩,Z3472⟩,⟨⟨Z450,Z5236,Z450,Z450⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,(R Z2451 u127 127),Z3786⟩,⟨⟨Z683,Z5320,Z683,Z683⟩,⟨(R (R Z1764 u100 100) u114 114),Z5850,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z2713 u100 100) u114 114),Z4254⟩,⟨⟨Z895,(R Z5405 u114 114),Z895,Z895⟩,⟨(R u7 Z1995 7),Z6943,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4927,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2064,Z7223,Z2064,Z2064⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z305 7),Z5025,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5634,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2280,Z7846,Z2280,Z2280⟩,Z3613⟩,⟨⟨(R u76 Z522 76),Z5260,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1580 93),(R Z5762 u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2509 57),Z3854⟩,⟨⟨(R u71 Z742 71),(R (R Z5355 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1900,Z6142,Z1900,Z1900⟩,Z2826,Z4300⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4945,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1067 93),Z5477,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2115 121),Z7464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z341 7),Z5052,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1305 30),(R (R Z5663 u36 36) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u126 Z2377 126),Z3689⟩,⟨⟨(R u76 Z587 76),Z5282,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5790 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2586 u54 54) u58 58),Z3886⟩,⟨⟨Z798,Z5373,Z798,Z798⟩,⟨Z1931,Z6823,Z1931,Z1931⟩,Z2885,(R (R Z4423 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4981,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1123 u94 94),(R (R Z5591 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z7621,Z2177,Z2177⟩,Z3415⟩,⟨⟨(R u1 Z398 1),(R (R Z5210 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R (R Z5682 u36 36) u100 100),Z1385,Z1385⟩,(R u63 Z2413 63),Z3739⟩,⟨⟨Z647,Z5303,Z647,Z647⟩,⟨Z1706,(R Z5824 u114 114),Z1706,Z1706⟩,Z2663,Z4102⟩,⟨⟨(R u65 Z847 65),(R Z5391 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1966,Z6879,Z1966,Z1966⟩,(R u57 Z2940 57),(R (R (R Z4492 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z269,(R (R Z4998 u36 36) u100 100),Z269,Z269⟩,⟨(R Z1204 u20 20),Z5613,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2237,Z7808,Z2237,Z2237⟩,Z3500⟩,⟨⟨(R Z466 u12 12),Z5240,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5702 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2459,Z3803⟩,⟨⟨(R Z702 u94 94),Z5324,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1802,Z5864,Z1802,Z1802⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4265 u36 36) u100 100)⟩,⟨⟨(R Z915 u114 114),Z5410,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2012 71),Z6987,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2998 121) 126),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4658,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),Z5433,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2021 71),Z7071,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z289,Z5008,Z289,Z289⟩,⟨Z1222,Z5620,Z1222,Z1222⟩,⟨Z2242,Z7817,Z2242,Z2242⟩,Z3546⟩,⟨⟨(R u76 Z478 76),Z5245,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5723,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2477 u46 46) u64 64),Z3826⟩,⟨⟨(R u7 Z713 7),Z5343,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),Z6030,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2769 u125 125),Z4271⟩⟩,⟨⟨⟨Z35,Z4932,Z35,Z35⟩,⟨(R (R u84 Z1017 84) u92 92),Z5462,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z2077 u100 100),Z7287,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u71 Z320 71),Z5033,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5640 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2295,Z3639⟩,⟨⟨Z535,Z5268,Z535,Z535⟩,⟨Z1606,(R Z5768 u114 114),Z1606,Z1606⟩,(R u57 Z2521 57),Z3862⟩,⟨⟨(R u71 Z751 71),(R (R Z5360 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1909,Z6674,Z1909,Z1909⟩,(R u63 Z2839 63),Z4318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4950,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1081 30),(R Z5488 u114 114),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2125 121),Z7488,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326⟩,⟨⟨(R u71 Z362 71),Z5197,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5669 u36 36) u100 100),Z1341,Z1341⟩,(R u126 Z2388 126),Z3710⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5288,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u1 Z1669 1),Z5799,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2632,Z4062⟩,⟨⟨(R u76 Z803 76),Z5378,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1951,Z6857,Z1951,Z1951⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4470 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4986,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1132 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,Z7630,Z2188,Z2188⟩,Z3443⟩,⟨⟨(R u65 Z418 65),Z5215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u92 92),(R (R Z5688 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2431,Z3763⟩,⟨⟨(R u30 Z658 30),Z5310,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1734 u36 36),(R Z5839 u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2668,Z4190⟩,⟨⟨Z864,(R Z5397 u114 114),Z864,Z864⟩,⟨Z1975,Z6901,Z1975,Z1975⟩,(R u121 Z2952 121),(R (R Z4504 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4714,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),Z5439,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2030,Z7104,Z2030,Z2030⟩,(R u57 Z3032 57)⟩,⟨⟨Z293,Z5014,Z293,Z293⟩,⟨(R u84 Z1226 84),Z5625,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z7830,Z2254,Z2254⟩,Z3560⟩,⟨⟨(R u76 Z482 76),(R (R Z5250 u36 36) u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5748,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2491,Z3830⟩,⟨⟨(R u7 Z720 7),Z5347,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,(R u126 Z2806 126),Z4282⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4937,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5467 u114 114),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z2082 u100 100),Z7329,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z327 71),Z5039,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 (R u28 Z1289 28) 30),Z5648,(R u30 (R u28 Z1289 28) 30),(R u30 (R u28 Z1289 28) 30)⟩,(R (R Z2320 u46 46) u61 61),Z3663⟩,⟨⟨(R u76 Z574 76),Z5273,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1612 28),(R Z5775 u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨(R Z779 u12 12),Z5365,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1920,Z6715,Z1920,Z1920⟩,Z2863,(R (R Z4324 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4957,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5501,Z1103,Z1103⟩,⟨Z2136,Z7562,Z2136,Z2136⟩,Z3353⟩,⟨⟨(R u71 Z369 71),Z5201,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1346 28),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2394 126),Z3718⟩,⟨⟨(R u93 Z628 93),Z5293,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),Z5808,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2644,Z4079⟩,⟨⟨(R u1 Z814 1),Z5383,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6871,Z1957,Z1957⟩,Z2920,(R (R Z4480 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4991 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5604,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z7720,Z2204,Z2204⟩,Z3467⟩,⟨⟨(R u65 Z431 65),Z5219,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1401 28),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2440,Z3780⟩,⟨⟨(R u30 Z669 30),Z5317,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5845,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u84 Z2699 84),Z4223⟩,⟨⟨(R Z885 u20 20),Z5401,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1986 7),Z6928,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2957 121),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4924,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),(R (R Z5445 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2053 u36 36),Z7168,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3047 121)⟩,⟨⟨Z297,Z5018,Z297,Z297⟩,⟨(R u57 Z1239 57),Z5629,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2274,Z7842,Z2274,Z2274⟩,Z3585⟩,⟨⟨Z493,(R (R Z5254 u36 36) u100 100),Z493,Z493⟩,⟨Z1553,Z5758,Z1553,Z1553⟩,(R Z2505 u128 128),Z3837⟩,⟨⟨(R u71 Z736 71),(R (R Z5352 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,Z6118,Z1894,Z1894⟩,(R u126 Z2818 126),Z4297⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4942,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),Z5471,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2095 57),Z7441,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z335 7),(R Z5044 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R (R Z5658 u36 36) u100 100),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,(R Z2344 u125 125),Z3674⟩,⟨⟨(R u76 Z581 76),(R Z5279 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1640,Z5783,Z1640,Z1640⟩,(R (R Z2581 u54 54) u58 58),Z3883⟩,⟨⟨(R u76 Z795 76),Z5369,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1924,Z6761,Z1924,Z1924⟩,(R (R Z2877 u87 87) u127 127),Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R (R Z5588 u36 36) u100 100),Z1115,Z1115⟩,⟨(R Z2160 u58 58),Z7602,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3382⟩,⟨⟨(R u1 Z389 1),Z5205,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R (R Z5678 u36 36) u100 100),Z1378,Z1378⟩,(R u63 Z2407 63),Z3735⟩,⟨⟨Z638,(R Z5298 u114 114),Z638,Z638⟩,⟨(R u65 Z1701 65),Z5818,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2660,Z4086⟩,⟨⟨(R u65 Z840 65),Z5387,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1962,Z6875,Z1962,Z1962⟩,(R Z2929 u128 128),(R (R (R Z4489 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4995 u36 36) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,Z5610,Z1197,Z1197⟩,⟨Z2222,Z7729,Z2222,Z2222⟩,Z3488⟩,⟨⟨Z459,Z5237,Z459,Z459⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R (R Z5698 u36 36) u100 100),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,(R Z2452 u127 127),Z3787⟩,⟨⟨Z689,(R Z5321 u114 114),Z689,Z689⟩,⟨Z1765,(R Z5855 u114 114),Z1765,Z1765⟩,Z2719,Z4261⟩,⟨⟨(R u84 Z901 84),(R Z5406 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),Z6951,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u121 Z2964 121) u125 125),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4928,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),(R (R Z5449 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2070,Z7224,Z2070,Z2070⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z310 7),Z5027,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1270 121),Z5635,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2281 76),Z7848,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3620⟩,⟨⟨(R u76 Z523 76),Z5261,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1582 93),Z5763,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2512 57),Z3858⟩,⟨⟨(R u71 Z745 71),(R (R Z5356 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,Z6158,Z1902,Z1902⟩,(R u63 Z2827 63),Z4301⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4946 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u87 87),Z5478,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u121 Z2117 121),Z7465,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z342 7),Z5054,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1322,(R (R Z5665 u36 36) u100 100),Z1322,Z1322⟩,(R u126 Z2380 126),Z3691⟩,⟨⟨(R u76 Z590 76),Z5283,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5791,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2613,Z4053⟩,⟨⟨Z799,Z5374,Z799,Z799⟩,⟨Z1937,Z6824,Z1937,Z1937⟩,Z2888,(R (R Z4424 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4982,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1124 u94 94),(R (R (R Z5592 u36 36) u100 100) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2183,Z7622,Z2183,Z2183⟩,Z3422⟩,⟨⟨(R u1 Z402 1),Z5211,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1388 u92 92),(R (R Z5683 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u63 Z2415 63),Z3756⟩,⟨⟨Z652,Z5304,Z652,Z652⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,Z2664,Z4105⟩,⟨⟨(R u65 Z849 65),Z5392,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,Z6880,Z1971,Z1971⟩,(R u57 Z2945 57),(R (R Z4494 u36 36) u100 100)⟩⟩,⟨⟨⟨Z270,(R (R Z4999 u36 36) u100 100),Z270,Z270⟩,⟨(R Z1207 u20 20),Z5614,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2238,Z7809,Z2238,Z2238⟩,Z3503⟩,⟨⟨(R u76 Z467 76),(R Z5241 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u93 Z1487 93),(R (R Z5703 u36 36) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2461,Z3805⟩,⟨⟨(R Z703 u94 94),Z5325,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1803,Z5866,Z1803,Z1803⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨Z917,Z5412,Z917,Z917⟩,⟨(R u71 Z2013 71),Z7028,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3018,(R Z4627 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4666,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),Z5435,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2022 71),Z7073,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z290,Z5009,Z290,Z290⟩,⟨Z1223,Z5621,Z1223,Z1223⟩,⟨Z2243,Z7821,Z2243,Z2243⟩,Z3547⟩,⟨⟨(R u76 Z479 76),(R (R Z5247 u36 36) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5730,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3827⟩,⟨⟨(R u7 Z714 7),Z5344,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u100 100),Z6034,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2770 u125 125),Z4273⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4933,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5464,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z2078 u100 100),Z7288,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z322 71),Z5034,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5641 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2316 u46 46) u61 61),Z3642⟩,⟨⟨Z538,Z5269,Z538,Z538⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5770,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,(R u57 Z2522 57),Z3863⟩,⟨⟨Z754,(R (R Z5361 u36 36) u100 100),Z754,Z754⟩,⟨Z1911,Z6690,Z1911,Z1911⟩,Z2852,(R (R Z4321 u36 36) u100 100)⟩⟩,⟨⟨⟨Z87,Z4953,Z87,Z87⟩,⟨(R u30 Z1084 30),Z5490,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2126 121),Z7498,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335⟩,⟨⟨(R u71 Z363 71),Z5198,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1342 28),(R (R Z5670 u36 36) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u126 Z2390 126),Z3712⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5289,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u1 Z1672 1),Z5800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2634,Z4070⟩,⟨⟨Z804,Z5379,Z804,Z804⟩,⟨Z1952,Z6858,Z1952,Z1952⟩,Z2905,(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4987,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5598,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z7631,Z2189,Z2189⟩,Z3445⟩,⟨⟨(R u65 Z422 65),(R Z5216 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5689 u36 36) u100 100),Z1393,Z1393⟩,Z2432,Z3775⟩,⟨⟨(R u30 Z660 30),Z5314,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1735 u36 36),(R Z5840 u114 114),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2671,(R (R Z4206 u36 36) u100 100)⟩,⟨⟨Z873,Z5398,Z873,Z873⟩,⟨Z1976,Z6925,Z1976,Z1976⟩,(R u121 Z2953 121),(R (R Z4506 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z5440,Z958,Z958⟩,⟨Z2044,Z7148,Z2044,Z2044⟩,(R u57 Z3033 57)⟩,⟨⟨Z294,(R Z5015 u114 114),Z294,Z294⟩,⟨(R u84 Z1227 84),(R Z5626 u114 114),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2269,Z7831,Z2269,Z2269⟩,Z3581⟩,⟨⟨Z484,(R (R Z5251 u36 36) u100 100),Z484,Z484⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5753,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R Z2501 u128 128),Z3831⟩,⟨⟨(R u7 Z725 7),Z5348,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z6086,Z1879,Z1879⟩,(R u126 Z2807 126),Z4286⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4939,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5468,Z1023,Z1023⟩,⟨Z2083,Z7389,Z2083,Z2083⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z329 71),Z5040,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1290 28),Z5650,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2330,Z3668⟩,⟨⟨(R u76 Z576 76),Z5275,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R Z5776 u114 114),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,(R u121 Z2548 121),Z3880⟩,⟨⟨(R u76 Z785 76),Z5366,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1921,Z6723,Z1921,Z1921⟩,(R (R Z2873 u87 87) u127 127),Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4960 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5504,Z1105,Z1105⟩,⟨Z2151,Z7564,Z2151,Z2151⟩,Z3355⟩,⟨⟨(R u71 Z370 71),(R Z5202 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1347 28),(R (R Z5675 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2401,Z3719⟩,⟨⟨Z629,Z5294,Z629,Z629⟩,⟨(R u65 Z1695 65),Z5812,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z4081⟩,⟨⟨(R u1 Z817 1),(R Z5384 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1959,Z6872,Z1959,Z1959⟩,(R Z2925 u128 128),(R (R Z4482 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4992 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5606,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z7723,Z2207,Z2207⟩,Z3469⟩,⟨⟨Z436,Z5220,Z436,Z436⟩,⟨(R u28 Z1407 28),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R Z2448 u127 127),Z3782⟩,⟨⟨Z679,Z5318,Z679,Z679⟩,⟨(R (R Z1761 u100 100) u114 114),Z5847,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u84 Z2701 84),Z4246⟩,⟨⟨(R u84 Z891 84),(R Z5403 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1987 7),Z6929,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121),(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4925 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1000 84),(R (R Z5446 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2058,Z7170,Z2058,Z2058⟩,(R u121 Z3048 121)⟩,⟨⟨Z298,Z5019,Z298,Z298⟩,⟨(R Z1256 u29 29),Z5630,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u76 Z2275 76),Z7844,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3586⟩,⟨⟨Z512,(R (R Z5255 u36 36) u100 100),Z512,Z512⟩,⟨(R u63 Z1560 63),Z5759,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2506 u128 128),Z3839⟩,⟨⟨(R u71 Z739 71),(R (R Z5353 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1898,Z6134,Z1898,Z1898⟩,(R Z2821 u114 114),Z4298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4943,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,Z5473,Z1056,Z1056⟩,⟨(R u57 Z2099 57),Z7458,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z5045 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 (R u28 Z1300 28) 30),(R (R Z5660 u36 36) u100 100),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,(R Z2345 u125 125),Z3675⟩,⟨⟨(R u76 Z583 76),Z5280,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5784,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2582 u54 54) u58 58),Z3884⟩,⟨⟨(R u76 Z796 76),Z5370,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1925,Z6812,Z1925,Z1925⟩,Z2878,(R (R Z4421 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4979 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z5589 u36 36) u100 100),Z1118,Z1118⟩,⟨(R (R Z2161 u46 46) u58 58),Z7612,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u1 Z392 1),Z5206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R Z5680 u36 36) u100 100),Z1379,Z1379⟩,(R u63 Z2409 63),Z3737⟩,⟨⟨(R u93 Z641 93),(R Z5299 u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1703 65),Z5819,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2661,Z4094⟩,⟨⟨(R u65 Z843 65),Z5388,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z6877,Z1963,Z1963⟩,(R Z2930 u128 128),(R (R (R Z4490 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4996 u36 36) u100 100) u114 114),Z247,Z247⟩,⟨Z1202,(R Z5611 u114 114),Z1202,Z1202⟩,⟨Z2233,Z7730,Z2233,Z2233⟩,Z3489⟩,⟨⟨Z460,Z5238,Z460,Z460⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R (R Z5699 u36 36) u100 100),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,(R Z2453 u127 127),Z3789⟩,⟨⟨(R Z699 u94 94),Z5322,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1779,(R Z5858 u114 114),Z1779,Z1779⟩,Z2735,Z4262⟩,⟨⟨(R u84 Z902 84),Z5408,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2007 71),Z6954,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2992 121) 126),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4929,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1009 84),(R (R Z5450 u36 36) u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2071,Z7261,Z2071,Z2071⟩,Z3071⟩,⟨⟨(R u7 Z317 7),Z5029,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z5636,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2284 76),Z7850,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3632⟩,⟨⟨(R u76 Z525 76),Z5263,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1585,Z5764,Z1585,Z1585⟩,(R u57 Z2515 57),Z3859⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,Z6198,Z1903,Z1903⟩,(R u63 Z2830 63),Z4303⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4947,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5479,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z7480,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3317⟩,⟨⟨(R u7 Z343 7),Z5193,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5666 u36 36) u100 100) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u126 Z2382 126),Z3696⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5285,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5794,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2619,Z4055⟩,⟨⟨Z800,Z5375,Z800,Z800⟩,⟨(R (R Z1945 u46 46) u54 54),Z6827,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2897,Z4434⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4983,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1126 u94 94),(R (R Z5593 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2185,Z7624,Z2185,Z2185⟩,Z3424⟩,⟨⟨(R u1 Z404 1),Z5212,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1389 u92 92),(R (R Z5684 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u63 Z2417 63),Z3759⟩,⟨⟨Z653,Z5305,Z653,Z653⟩,⟨Z1720,Z5829,Z1720,Z1720⟩,Z2665,Z4106⟩,⟨⟨(R u65 Z854 65),Z5393,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,Z6881,Z1972,Z1972⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4496 u36 36) u100 100)⟩⟩,⟨⟨⟨Z286,(R (R Z5000 u36 36) u100 100),Z286,Z286⟩,⟨(R u84 Z1219 84),Z5615,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2239,Z7810,Z2239,Z2239⟩,Z3505⟩,⟨⟨(R u76 Z469 76),Z5242,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u93 Z1490 93),(R (R Z5705 u36 36) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2463,Z3806⟩,⟨⟨(R Z704 u94 94),(R (R Z5340 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1805,Z5869,Z1805,Z1805⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4267 u36 36) u100 100)⟩,⟨⟨Z935,Z5413,Z935,Z935⟩,⟨(R u71 Z2016 71),Z7031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3019 57) 63),Z4634⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24061 ok24061)
