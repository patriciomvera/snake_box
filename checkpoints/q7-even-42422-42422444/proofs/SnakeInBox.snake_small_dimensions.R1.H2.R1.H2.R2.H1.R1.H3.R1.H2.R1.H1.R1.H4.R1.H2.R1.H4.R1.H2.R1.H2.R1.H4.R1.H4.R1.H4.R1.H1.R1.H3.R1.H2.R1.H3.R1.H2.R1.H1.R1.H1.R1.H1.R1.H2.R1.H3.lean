import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19147 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 963869282075738164) (lf 548883) (lf 548883)) (node (lf 3288702993) (lf 134701314785302) (lf 3288702993) (lf 3288702993)) (node (lf 53332287348809) (lf 999889283538255904) (lf 53332287348809) (lf 53332287348809)) (lf 3539307)) (node (node (lf 1433739) (lf 954863185017077814) (lf 1433739) (lf 1433739)) (node (lf 66524816023605) (lf 101158828032008) (lf 66524816023605) (lf 66524816023605)) (node (lf 1603336999258325028) (lf 7674737338654227218470) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1008906381149601846)) (node (node (lf 10330573028832359645192) (lf 8265105220901695832128) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 125908377182341) (lf 909834881834975240) (lf 125908377182341) (lf 125908377182341)) (lf 2007219) (lf 1117015861950873696)) (node (node (lf 1368103) (lf 8412724220483030745172) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 6789194534027151147028) (lf 16040714443) (lf 16040714443)) (lf 3227943) (lf 9150395803058917769260))) (node (node (node (lf 7158066364012550996100) (lf 8412679166894570913844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388643) (lf 1103496268921569316) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 936857579513495584) (lf 136904298930391) (lf 136904298930391)) (lf 3416479)) (node (node (lf 14027202705) (lf 963875879145439290) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 118753161641992) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577847527) (lf 7969876242132420296752) (lf 16577847527) (lf 16577847527)) (lf 105562176553024)) (node (node (lf 10537353356) (lf 1035933475868033088) (lf 10537353356) (lf 10537353356)) (node (lf 1035945575395639430) (lf 666609712812425228) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147447) (lf 9329164394)) (node (node (lf 3825524745) (lf 1026938371241181270) (lf 3825524745) (lf 3825524745)) (node (lf 5839167571) (lf 101158828113942) (lf 5839167571) (lf 5839167571)) (lf 3522869) (lf 963864884029227052))) (node (node (node (lf 1368199) (lf 1116991671688314932) (lf 1368199) (lf 1368199)) (node (lf 1098977826827436180) (lf 1103496271203270726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321423) (lf 7231952429390097743908) (lf 15101321423) (lf 15101321423)) (lf 85771236130844)) (node (node (lf 117108525670533) (lf 1008923970718318650) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 882796790993436680) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1941733) (lf 7969885257028256448574) (lf 1941733) (lf 1941733)) (lf 123154362794056)) (node (node (lf 87046201075363972919820304) (lf 1117010363385823304) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101460473106039078920) (lf 7453277316283856453644) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16712130745) (lf 85770363158556)) (node (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 891803990382395414) (lf 119311307530389) (lf 119311307530389)) (lf 3490121) (lf 963864886713696300))) (node (node (node (lf 112709673787525) (lf 8486367065097252634678) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015642841255) (lf 738671705165299720) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101313232) (lf 7453277330577507614758) (lf 15101313232) (lf 15101313232)) (lf 963869285364187188)) (node (node (lf 2214780937) (lf 1008911876090298432) (lf 2214780937) (lf 2214780937)) (node (lf 14161584323) (lf 936845484885409800) (lf 14161584323) (lf 14161584323)) (lf 16040730801) (lf 963886877818667092)) (node (node (lf 3557072931) (lf 9150548943038434689100) (lf 3557072931) (lf 3557072931)) (node (lf 1062963875027697804) (lf 792714901499150356) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3514795) (lf 954848891365916700)) (node (node (lf 3288719399) (lf 134703328296968) (lf 3288719399) (lf 3288719399)) (node (lf 122610110882003) (lf 972886377069330454) (lf 122610110882003) (lf 122610110882003)) (lf 3408215) (lf 8486322028001467220020)))) (node (node (node (node (lf 1204357) (lf 1116991671688036404) (lf 1204357) (lf 1204357)) (node (lf 12953460909) (lf 134703462531094) (lf 12953460909) (lf 12953460909)) (node (lf 8120901719) (lf 972868784883023904) (lf 8120901719) (lf 8120901719)) (lf 3359091)) (node (node (lf 1695879) (lf 8412724203990356328502) (lf 1695879) (lf 1695879)) (node (lf 532537) (lf 114354578178056) (lf 532537) (lf 532537)) (node (lf 15906676933) (lf 6789194546121779052586) (lf 15906676933) (lf 15906676933)) (lf 100064887128118)) (node (node (lf 10671595675) (lf 963875881829974080) (lf 10671595675) (lf 10671595675)) (node (lf 1026937276495052932) (lf 1071964470836232200) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1859795) (lf 125351439925259)) (node (node (lf 88859811120685952352403462) (lf 8486529211176512684116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 7305739396888977145876) (lf 1712209) (lf 1712209)) (lf 3522857) (lf 819749698637578284))) (node (node (node (lf 4630814725) (lf 963869284760207412) (lf 4630814725) (lf 4630814725)) (node (lf 1387139475112869924) (lf 1103496269055787046) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136354006221012) (lf 6494001601647080685604) (lf 136354006221012) (lf 136354006221012)) (lf 126452897726475)) (node (node (lf 12013707411) (lf 105560230330426) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 792723697592205320) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 7231979461982978293816) (lf 16577781927) (lf 16577781927)) (lf 1008911876090232843)) (node (node (lf 4228128799) (lf 1035940071326974024) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 7010456379322219577356) (lf 48933166964805) (lf 48933166964805)) (lf 7986798679) (lf 6641602571436743295004)) (node (node (lf 3825606665) (lf 1117010363385987158) (lf 3825606665) (lf 3825606665)) (node (lf 14295916739) (lf 118753161642006) (lf 14295916739) (lf 14295916739)) (lf 3522871) (lf 1116987273641525292))) (node (node (node (lf 221195) (lf 954863182198292534) (lf 221195) (lf 221195)) (node (lf 34638441930775) (lf 1103500669920936016) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967038159) (lf 7969849213937586257956) (lf 14967038159) (lf 14967038159)) (lf 94567060275244)) (node (node (lf 954848892909928580) (lf 1026943867054456890) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624272048) (lf 972868784883023880) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676909) (lf 7969885260326791331908) (lf 15906676909) (lf 15906676909)) (lf 7114129419)) (node (node (lf 3422871587) (lf 1035953265466703944) (lf 3422871587) (lf 3422871587)) (node (lf 13758980291) (lf 747678904554274836) (lf 13758980291) (lf 13758980291)) (lf 1999084) (lf 954848888547246108)) (node (node (lf 26941055082509) (lf 1117018060370149476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109332) (lf 882806686598234134) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3375437) (lf 9150611975841031946284))) (node (node (node (lf 112711552966797) (lf 954863182198407222) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 855765297221763080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6913040483) (lf 7010591501604692099110) (lf 6913040483) (lf 6913040483)) (lf 98963160465419)) (node (node (lf 5972877321) (lf 1116998268757803072) (lf 5972877321) (lf 5972877321)) (node (lf 15235342531) (lf 882806686598234120) (lf 15235342531) (lf 15235342531)) (lf 1712305) (lf 1026937272333533268)) (node (node (lf 6778429477) (lf 1008918475173527628) (lf 6778429477) (lf 6778429477)) (node (lf 5436465223) (lf 891794094777696276) (lf 5436465223) (lf 5436465223)) (lf 3162383) (lf 9150611967044938924060)) (node (node (lf 7449600047) (lf 134705073340424) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415303) (lf 765696601867157530) (lf 135804250415303) (lf 135804250415303)) (lf 3391845) (lf 1116991671687921716)))) (node (node (node (node (lf 1335431) (lf 9150503893848021368884) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 134702522892320) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 891813885987192864) (lf 66526426865737) (lf 66526426865737)) (lf 3375481)) (node (node (lf 7600842271574581133446) (lf 1026920779055136822) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136901614297269) (lf 90162369658888) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 8191264189316566958122) (lf 1892455) (lf 1892455)) (lf 9328721978)) (node (node (lf 18143888236565) (lf 9150593972437638709312) (lf 18143888236565) (lf 18143888236565)) (node (lf 47833655337027) (lf 1071965570347876360) (lf 47833655337027) (lf 47833655337027)) (lf 2040053) (lf 125352782102539)) (node (node (lf 1035923583015338118) (lf 1035944470984310868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502292496) (lf 7674728321559367811092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3457325) (lf 7527136367765052981292))) (node (node (node (lf 11074183301) (lf 9150593965840568942644) (lf 11074183301) (lf 11074183301)) (node (lf 1387139475112755220) (lf 1103490772168654896) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14966939803) (lf 7453250307880231714852) (lf 14966939803) (lf 14966939803)) (lf 864776894657298443)) (node (node (lf 3557007381) (lf 123151745351738) (lf 3557007381) (lf 3557007381)) (node (lf 69823216705591) (lf 909817289648668680) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711999717) (lf 7674728341350577111096) (lf 16711999717) (lf 16711999717)) (lf 1116998269764829248)) (node (node (lf 6375596055) (lf 1008922871206674504) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 6272631652368769122316) (lf 48933166964745) (lf 48933166964745)) (lf 16712130775) (lf 8412526031313100505116)) (node (node (lf 1400875) (lf 9150612004428334268512) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 792723697592205334) (lf 1728707) (lf 1728707)) (lf 3473723) (lf 8412634126500250615852))) (node (node (node (lf 1269899) (lf 1035927976698921014) (lf 1269899) (lf 1269899)) (node (lf 65424633159703) (lf 792710503452475400) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690018385) (lf 7674737337554715590692) (lf 53332690018385) (lf 53332690018385)) (lf 94565113888779)) (node (node (lf 5838659603) (lf 1117018059967332410) (lf 5838659603) (lf 5838659603)) (node (lf 12953518256) (lf 828755793682972680) (lf 12953518256) (lf 12953518256)) (node (lf 13503516619794991923246) (lf 8191327255104513048646) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954875280248963148)) (node (node (lf 12013838499) (lf 126452293746760) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 855765297221779476) (lf 42336231399437) (lf 42336231399437)) (lf 1040481) (lf 7822338307344378200092)) (node (node (lf 1351106279510409228) (lf 136347898544234) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775720983) (lf 999900278654697494) (lf 52232775720983) (lf 52232775720983)) (lf 3211601) (lf 94566456573996))) (node (node (node (lf 7527046286980775231620) (lf 100064014434358) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825655861) (lf 936830091722391560) (lf 3825655861) (lf 3825655861)) (node (lf 15369789635) (lf 7969822193439333613606) (lf 15369789635) (lf 15369789635)) (lf 98964502642699)) (node (node (lf 5972959253) (lf 918839885556187200) (lf 5972959253) (lf 5972959253)) (node (lf 55530505183301) (lf 972878680487821320) (lf 55530505183301) (lf 55530505183301)) (lf 974899) (lf 1035945571099918422)) (node (node (lf 99517413499013) (lf 9150621000632472748108) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 6789140490831622602772) (lf 6375989319) (lf 6375989319)) (lf 3211543) (lf 85770363551772)) (node (node (lf 11745452199) (lf 1103496267310956556) (lf 11745452199) (lf 11745452199)) (node (lf 1108004270019068102) (lf 6494019610548032061466) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3539301) (lf 7896071253637961613364)))) (node (node (node (node (lf 1597579) (lf 8486457135990288580660) (lf 1597579) (lf 1597579)) (node (lf 3691405331) (lf 1103478676735262756) (lf 3691405331) (lf 3691405331)) (node (lf 8120967257) (lf 891820483057057824) (lf 8120967257) (lf 8120967257)) (lf 3506553)) (node (node (lf 3288473609) (lf 100064014712886) (lf 3288473609) (lf 3288473609)) (node (lf 1116998273120780468) (lf 104457765650440) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13208400238163494748198) (lf 8781478938181588418608) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 136348502523962)) (node (node (lf 1279039888305635340) (lf 9150611986836148224064) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127008023044291) (lf 1071971067906097160) (lf 127008023044291) (lf 127008023044291)) (lf 2023543) (lf 1117019160754192486)) (node (node (lf 3825524773) (lf 8486511197877514797142) (lf 3825524773) (lf 3825524773)) (node (lf 14027432081) (lf 7969930269934786052116) (lf 14027432081) (lf 14027432081)) (lf 3391797) (lf 864785693569187884))) (node (node (node (lf 73735) (lf 1026919679543509044) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 1103490773510832196) (lf 101716973625493) (lf 101716973625493)) (node (lf 14094516378) (lf 7305703376888051138596) (lf 14094516378) (lf 14094516378)) (lf 1116978478555529244)) (node (node (lf 99516339626131) (lf 8456306746) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115691372703) (lf 1071946878649925640) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076604459) (lf 7969930289725995352120) (lf 61030076604459) (lf 61030076604459)) (lf 105561572507659)) (node (node (lf 4362346525) (lf 116556688949320) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852041) (lf 7453232280287582666764) (lf 48933703852041) (lf 48933703852041)) (lf 16577650871) (lf 7822239228152575868956)) (node (node (lf 783720904639398026) (lf 1035951068054077536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531272257522515988) (lf 999889283538255894) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3547567) (lf 8265096202707324796972))) (node (node (node (lf 42334217805837) (lf 7822284278442500816950) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957927) (lf 936825693675814920) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223393) (lf 6789167522324991524902) (lf 6510223393) (lf 6510223393)) (lf 819754097556504628)) (node (node (lf 2214780949) (lf 136347495776314) (lf 2214780949) (lf 2214780949)) (node (lf 5570617411) (lf 828759092217905160) (lf 5570617411) (lf 5570617411)) (lf 1958125) (lf 1035940071326973963)) (node (node (lf 15235080355) (lf 8265096220299510841420) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 6272586620770541846548) (lf 114912724082885) (lf 114912724082885)) (lf 794689) (lf 8412670146501176623132)) (node (node (lf 1062946280693907620) (lf 134701180551176) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 65426780905495) (lf 936856480001851414) (lf 65426780905495) (lf 65426780905495)) (lf 3473749) (lf 7527091336166825705524))) (node (node (node (lf 1302673) (lf 7896161326730020814902) (lf 1302673) (lf 1302673)) (node (lf 8120639543) (lf 2147663880) (lf 8120639543) (lf 8120639543)) (node (lf 1876069) (lf 7969849215037097885734) (lf 1876069) (lf 1876069)) (lf 918834388602028086)) (node (node (lf 3825475593) (lf 8486457142587358347328) (lf 3825475593) (lf 3825475593)) (node (lf 117111747289283) (lf 891817184522125320) (lf 117111747289283) (lf 117111747289283)) (lf 1666396739890462770) (lf 117657073336406)) (node (node (lf 1026915284114751620) (lf 8265105231896812109908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448519) (lf 6494001592850987663380) (lf 14027448519) (lf 14027448519)) (lf 3195163) (lf 810742495758942252)) (node (node (lf 16040452263) (lf 1103489670777962516) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 792723697592205344) (lf 53332287348821) (lf 53332287348821)) (lf 3391851) (lf 9150449850652492824628))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1026919677798449204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 134702522892310) (lf 11879702701) (lf 11879702701)) (node (lf 6510288983) (lf 792724797103849504) (lf 6510288983) (lf 6510288983)) (lf 3309935)) (node (node (lf 1695883) (lf 8412679167994082541622) (lf 1695883) (lf 1695883)) (node (lf 466997) (lf 104457765568520) (lf 466997) (lf 466997)) (node (lf 195719848296484) (lf 7969885243834116915238) (lf 195719848296484) (lf 195719848296484)) (lf 1008906381418037302)) (node (node (lf 10330573028833030733832) (lf 8412679173491640680512) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1026937276964839618) (lf 936856480001851400) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2023651) (lf 123154363039840)) (node (node (lf 6912532515) (lf 8486511196778003169364) (lf 6912532515) (lf 6912532515)) (node (lf 14966972615) (lf 7305703368091958116372) (lf 14966972615) (lf 14966972615)) (lf 3309863) (lf 810742499382820908))) (node (node (node (lf 2483101701) (lf 8486466143189543338036) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 1103500666968145956) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 972886377069330464) (lf 136904298930389) (lf 136904298930389)) (lf 3383707)) (node (node (lf 114361021636748) (lf 1008911876090232890) (lf 114361021636748) (lf 114361021636748)) (node (lf 1414164371814629418) (lf 122052099178504) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16040911047) (lf 7674737344151785357360) (lf 16040911047) (lf 16040911047)) (lf 105557948629003)) (node (node (lf 86321998758028) (lf 1116998268758081600) (lf 86321998758028) (lf 86321998758028)) (node (lf 1035945575865442438) (lf 6272559594774731063308) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8523800679) (lf 136348502573176)) (node (node (lf 3825606693) (lf 1035945569153761366) (lf 3825606693) (lf 3825606693)) (node (lf 5839151171) (lf 104457765650454) (lf 5839151171) (lf 5839151171)) (lf 3359031) (lf 1008900880974020652))) (node (node (node (lf 1630343) (lf 98964503085108) (lf 1630343) (lf 1630343)) (node (lf 1098979476296204436) (lf 1103500669249847366) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321375) (lf 7305739405685070168100) (lf 15101321375) (lf 15101321375)) (lf 810742494416699403)) (node (node (lf 117110136348821) (lf 117654858416186) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015575691422) (lf 891803990382395400) (lf 105015575691422) (lf 105015575691422)) (node (lf 1941709) (lf 7969930293024530235454) (lf 1941709) (lf 1941709)) (lf 125353386082376)) (node (node (lf 2617548835) (lf 117656200593480) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 7969849200743446724620) (lf 1663051) (lf 1663051)) (lf 16711884985) (lf 8265006121918684200988)) (node (node (lf 26941055131685) (lf 1035953267077333092) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 972868784883023894) (lf 117112149942421) (lf 117112149942421)) (lf 3195211) (lf 8412724198492798189612))) (node (node (node (lf 95118293082253) (lf 864791191127326774) (lf 95118293082253) (lf 95118293082253)) (node (lf 855785096552530086) (lf 747678904554258440) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123709958062288) (lf 7969786164642314584102) (lf 123709958062288) (lf 123709958062288)) (lf 963869285632622644)) (node (node (lf 3825475607) (lf 1026926274868215872) (lf 3825475607) (lf 3825475607)) (node (lf 15235326147) (lf 972874282441244680) (lf 15235326147) (lf 15235326147)) (lf 1941713) (lf 1008922873824018516)) (node (node (lf 3557138469) (lf 963882478899740748) (lf 3557138469) (lf 3557138469)) (node (lf 1062962225558880396) (lf 828743699054985236) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3547567) (lf 9150548916650155622428)) (node (node (lf 3154468903) (lf 134703462531080) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 999907975236206614) (lf 119311441748167) (lf 119311441748167)) (lf 3318163) (lf 9150404814656219037748)))) (node (node (node (node (lf 1335429) (lf 98964502806580) (lf 1335429) (lf 1335429)) (node (lf 11879686289) (lf 134704133701654) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 909820588183601184) (lf 53332287332425) (lf 53332287332425)) (lf 3424627)) (node (node (lf 1433759) (lf 8486511180285328752694) (lf 1433759) (lf 1433759)) (node (lf 8120705081) (lf 118753161560072) (lf 8120705081) (lf 8120705081)) (node (lf 15906676901) (lf 7453277332776530870314) (lf 15906676901) (lf 15906676901)) (lf 1116992772206690358)) (node (node (lf 10537361555) (lf 8412724209487914467392) (lf 10537361555) (lf 10537361555)) (node (lf 8412670172895966150788) (lf 936857579513495560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859763) (lf 1117018060974129252)) (node (node (lf 127005875298467) (lf 9150611997831264501844) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412361) (lf 7674674278363839266836) (lf 53331750412361) (lf 53331750412361)) (lf 3326251) (lf 94562832302124))) (node (node (node (lf 10000375941) (lf 8412724202890844700724) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112869908) (lf 1103500667102363686) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136354476007638) (lf 6789149506826970382372) (lf 136354476007638) (lf 136354476007638)) (lf 810733704162213916)) (node (node (lf 14161191059) (lf 1116998268757737530) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 828752495148040200) (lf 35738356244535) (lf 35738356244535)) (node (lf 15503777959) (lf 7305766438277950718008) (lf 15503777959) (lf 15503777959)) (lf 1026926277217255488)) (node (node (lf 6375612447) (lf 1117004865827602504) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 765688905285763084) (lf 40136939708425) (lf 40136939708425)) (lf 7986798647) (lf 7822194192156302082076)) (node (node (lf 1333096279248781348) (lf 117656200757334) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 14295916691) (lf 122052099178518) (lf 14295916691) (lf 14295916691)) (lf 3359035) (lf 94566456295468))) (node (node (node (lf 352267) (lf 963870381587251254) (lf 352267) (lf 352267)) (node (lf 31339772698647) (lf 666609712007053320) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038111) (lf 7305793448880598712356) (lf 14967038111) (lf 14967038111)) (lf 918828887084204043)) (node (node (lf 954862087519248530) (lf 1035951066443415610) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953567416) (lf 999890383049900040) (lf 12953567416) (lf 12953567416)) (node (lf 15906480301) (lf 7969930296323065118788) (lf 15906480301) (lf 15906480301)) (lf 136348502523976)) (node (node (lf 6644097059) (lf 1117018059967332424) (lf 6644097059) (lf 6644097059)) (node (lf 13893198019) (lf 765693303332192276) (lf 13893198019) (lf 13893198019)) (lf 8523735103) (lf 963856087936204828)) (node (node (lf 1351106279510458404) (lf 1117019159479009382) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1098995421161226388) (lf 891813885987192854) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490125) (lf 1026915281496997932))) (node (node (node (lf 6346382602072256233604) (lf 963870381587365942) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974220161190) (lf 882786895388639240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181475939) (lf 7231952430489609371686) (lf 7181475939) (lf 7181475939)) (lf 1116991672695062580)) (node (node (lf 5973155863) (lf 105561572573248) (lf 5973155863) (lf 5973155863)) (node (lf 14161633475) (lf 891813885987192840) (lf 14161633475) (lf 14161633475)) (lf 130857723101360) (lf 1117009265149542484)) (node (node (lf 55528894341157) (lf 8486529206778466173004) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 972858889278324756) (lf 7449747535) (lf 7449747535)) (lf 3211535) (lf 1026906485403975708)) (node (node (lf 11879702699) (lf 1103472078054785036) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 855768595756744730) (lf 122609976631495) (lf 122609976631495)) (lf 3424613) (lf 98964502691892)))) (node (node (node (node (lf 1597575) (lf 918833288486420532) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 134704133701664) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 936849882931986464) (lf 5973385289) (lf 5973385289)) (lf 3408249)) (node (node (lf 3288473613) (lf 9150620988537844842550) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 91262015504392) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808136231) (lf 7010591507102250238000) (lf 61029808136231) (lf 61029808136231)) (lf 117657073008698)) (node (node (lf 18143888236557) (lf 1008911878103760960) (lf 18143888236557) (lf 18143888236557)) (node (lf 47834058006599) (lf 936859778536783880) (lf 47834058006599) (lf 47834058006599)) (lf 2007269) (lf 126450951569419)) (node (node (lf 1035927981061849222) (lf 1117009263874359380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448525) (lf 7674737328758622568468) (lf 14027448525) (lf 14027448525)) (lf 3506477) (lf 7822284272944942678060))) (node (node (node (lf 13221666949) (lf 1008905281033994292) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740197) (lf 1103503966308384816) (lf 101716973740197) (lf 101716973740197)) (node (lf 14899888330) (lf 7674611236765148987428) (lf 14899888330) (lf 14899888330)) (lf 85770967253020)) (node (node (lf 5704491029) (lf 125351037042746) (lf 5704491029) (lf 5704491029)) (node (lf 69823216705583) (lf 936838887815544840) (lf 69823216705583) (lf 69823216705583)) (node (lf 2040039) (lf 7674737348549831868472) (lf 2040039) (lf 2040039)) (lf 1116998268757737483)) (node (node (lf 12819095707) (lf 1035944469373550664) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 6493992581253686394892) (lf 48933703852101) (lf 48933703852101)) (lf 16712130743) (lf 8486313007608072929308)) (node (node (lf 58827831877675) (lf 1026943868799320160) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 828752495148040214) (lf 1728659) (lf 1728659)) (lf 3522875) (lf 918828889097732140))) (node (node (node (lf 1400971) (lf 1116992771199549494) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407855654) (lf 882782497342062600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338129) (lf 7969885242734605287460) (lf 6510338129) (lf 6510338129)) (lf 94566456066059)) (node (node (lf 5838725143) (lf 125352782102586) (lf 5838725143) (lf 5838725143)) (node (lf 1597507) (lf 882798990016725000) (lf 1597507) (lf 1597507)) (lf 16040911055) (lf 963882479503720524)) (node (node (lf 15235063971) (lf 136347495776328) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 882786895388655636) (lf 44535388872717) (lf 44535388872717)) (lf 1040449) (lf 9150503880653881835548)) (node (node (lf 97318390292645) (lf 134700106678280) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 891817184522125334) (lf 48934106488855) (lf 48934106488855)) (lf 3342673) (lf 1116987274044571692))) (node (node (node (lf 81605370723245044590002182) (lf 7822338321638029361206) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 66524279136309) (lf 972858889278226440) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369789603) (lf 8191183122324250886182) (lf 15369789603) (lf 15369789603)) (lf 100064886734902)) (node (node (lf 3825377289) (lf 7896161332227578953792) (lf 3825377289) (lf 3825377289)) (node (lf 55531042054213) (lf 999900278654697480) (lf 55531042054213) (lf 55531042054213)) (lf 811091) (lf 1117010364392734806)) (node (node (lf 125906229502117) (lf 1117004865827848268) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 7231862348601457147924) (lf 7449731143) (lf 7449731143)) (lf 3227927) (lf 1116978477951549468)) (node (node (lf 12819226795) (lf 134700106694676) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568621101254) (lf 7010591495007622332442) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3359079) (lf 8265006135112823734324)))) (node (node (node (node (lf 1335443) (lf 954862084163272756) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 1103483074781839396) (lf 12282405043) (lf 12282405043)) (node (lf 8120901705) (lf 936856480001851424) (lf 8120901705) (lf 8120901705)) (lf 3539321)) (node (node (lf 5436088337) (lf 1116992771602710582) (lf 5436088337) (lf 5436088337)) (node (lf 136351858475188) (lf 107756703186952) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911075) (lf 7969849220534656024624) (lf 16040911075) (lf 16040911075)) (lf 136347495383051)) (node (node (lf 1279038238836817932) (lf 1026926276613275712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127008023109831) (lf 999917870841004040) (lf 127008023109831) (lf 127008023109831)) (lf 8523817079) (lf 126452293746699)) (node (node (lf 2617548809) (lf 9150593984532266614870) (lf 2617548809) (lf 2617548809)) (node (lf 15101206673) (lf 90162369658902) (lf 15101206673) (lf 15101206673)) (lf 3424565) (lf 9150449846254446313516))) (node (node (node (lf 188423) (lf 1035926877456089140) (lf 188423) (lf 188423)) (node (lf 1098979476296319140) (lf 1103496271069052996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 7453277329477995986980) (lf 1826911) (lf 1826911)) (lf 1116978478823964700)) (node (node (lf 117108525670547) (lf 1008918473160097850) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550638) (lf 765703198936973320) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545429098570) (lf 8191327247407931654200) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 112159246352456)) (node (node (lf 6509830173) (lf 1008923970718318664) (lf 6509830173) (lf 6509830173)) (node (lf 12101460473106039095364) (lf 7453250294686092181516) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2039929) (lf 819740902544556060)) (node (node (lf 95669055742090) (lf 1117015860944126048) (lf 95669055742090) (lf 95669055742090)) (node (lf 1531270608053633044) (lf 792724797103849494) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227975) (lf 954857687458938924))) (node (node (node (lf 81000833945388945089052676) (lf 7896071254737473241142) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 81365337014280) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025179345) (lf 6789194543922755797030) (lf 123710025179345) (lf 123710025179345)) (lf 98965375107124)) (node (node (lf 1543675913) (lf 136347898544186) (lf 1543675913) (lf 1543675913)) (node (lf 6644359235) (lf 882802288551657480) (lf 6644359235) (lf 6644359235)) (lf 16040960209) (lf 112157300195339)) (node (node (lf 12013887651) (lf 8486457149184428113996) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 7010456383720266088468) (lf 130305886871749) (lf 130305886871749)) (lf 3195139) (lf 8486457122796149047324)) (node (node (lf 1062946280693907596) (lf 134701314785288) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151174) (lf 972885277557686294) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3490133) (lf 7822239241346715402292))) (node (node (node (lf 1433745) (lf 8265096208204882935862) (lf 1433745) (lf 1433745)) (node (lf 8120639543) (lf 90162369576968) (lf 8120639543) (lf 8120639543)) (node (lf 195719848542276) (lf 7305793449980110340134) (lf 195719848542276) (lf 195719848542276)) (lf 954863185889493046)) (node (node (lf 5972959241) (lf 954868681233039424) (lf 5972959241) (lf 5972959241)) (node (lf 125908377182403) (lf 936853181466918920) (lf 125908377182403) (lf 125908377182403)) (lf 2023669) (lf 1026943869403299936)) (node (node (lf 1026919682161262724) (lf 8486466160781729382484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966989007) (lf 7305658332095684329492) (lf 14966989007) (lf 14966989007)) (lf 3490077) (lf 7822230229749414133804)) (node (node (lf 16040583343) (lf 1103490770289606676) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 882795691481792544) (lf 48934106603593) (lf 48934106603593)) (lf 3441003) (lf 864790092957876276))))) (node (node (node (node (node (lf 1106053) (lf 1035926877187407924) (lf 1106053) (lf 1106053)) (node (lf 12953460911) (lf 134702925594646) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 828753594659684384) (lf 66526426882121) (lf 66526426882121)) (lf 3342703)) (node (node (lf 1302663) (lf 9150548930943806783542) (lf 1302663) (lf 1302663)) (node (lf 8120639541) (lf 107756703105032) (lf 8120639541) (lf 8120639541)) (node (lf 15906676963) (lf 7969930279830390702118) (lf 15906676963) (lf 15906676963)) (lf 1026920779659116598)) (node (node (lf 1269787) (lf 8486466149786613104704) (lf 1269787) (lf 1269787)) (node (lf 954875284410613892) (lf 972885277557686280) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023635) (lf 123153758814219)) (node (node (lf 3691372583) (lf 9150593983432754987092) (lf 3691372583) (lf 3691372583)) (node (lf 16040714439) (lf 7969786154746709934100) (lf 16040714439) (lf 16040714439)) (lf 3408169) (lf 819749695013699628))) (node (node (node (lf 4630585349) (lf 963869283418030132) (lf 4630585349) (lf 4630585349)) (node (lf 819754100241744018) (lf 1103478676869480486) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1117015867454570708) (lf 972891874627551264) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 9060286475)) (node (node (lf 1543675923) (lf 1026926274868150330) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629402) (lf 747687700647411720) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16040911015) (lf 7969885249331675054128) (lf 16040911015) (lf 16040911015)) (lf 954868683179196480)) (node (node (lf 10537304204) (lf 105561572851776) (lf 10537304204) (lf 10537304204)) (node (lf 8486466157489704943750) (lf 7010429357724455305228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523800663) (lf 136347898544139)) (node (node (lf 3288637449) (lf 9150621006130030886998) (lf 3288637449) (lf 3288637449)) (node (lf 14430150867) (lf 108856349032470) (lf 14430150867) (lf 14430150867)) (lf 3408183) (lf 1026915279751938092))) (node (node (node (lf 598025) (lf 1116991672091082804) (lf 598025) (lf 598025)) (node (lf 1499191) (lf 1103503967784779846) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 7674674287159932289060) (lf 123710025162959) (lf 123710025162959)) (lf 94561892663307)) (node (node (lf 117110136283269) (lf 1117010363385823290) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 909818389160312840) (lf 1581121) (lf 1581121)) (node (lf 1941677) (lf 8781623061066245931070) (lf 1941677) (lf 1941677)) (lf 126452897726536)) (node (node (lf 2885984291) (lf 1117015860944044104) (lf 2885984291) (lf 2885984291)) (node (lf 12175202411205714526218) (lf 693635708220522516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1121531563521802424) (lf 9150449837458353291292)) (node (node (lf 26941055131661) (lf 1117018059967381604) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 972874282441244694) (lf 119311307415701) (lf 119311307415701)) (lf 3244363) (lf 9150593961442522431532))) (node (node (node (lf 112710479126669) (lf 9150449851752004452406) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287311026) (lf 792714901499052040) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101264080) (lf 8191147093527231856678) (lf 15101264080) (lf 15101264080)) (lf 1008905281637974068)) (node (node (lf 5972959255) (lf 1035933474257174592) (lf 5972959255) (lf 5972959255)) (node (lf 13624729795) (lf 1071953475719790600) (lf 13624729795) (lf 13624729795)) (lf 1941681) (lf 1008922871206674443)) (node (node (lf 6778363941) (lf 8412724216084984234060) (lf 6778363941) (lf 6778363941)) (node (lf 1062963875027648652) (lf 855765297221861396) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3178765) (lf 9150593952646429409308)) (node (node (lf 4228243499) (lf 134704133701640) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 972891874627551254) (lf 122610110881991) (lf 122610110881991)) (lf 3514795) (lf 819754096684089396)))) (node (node (node (node (lf 1597573) (lf 7822338320538517733428) (lf 1597573) (lf 1597573)) (node (lf 12953460881) (lf 134704670638102) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 972874282441244704) (lf 66526963769429) (lf 66526963769429)) (lf 3506547)) (node (node (lf 1695903) (lf 1008906380545622070) (lf 1695903) (lf 1695903)) (node (lf 991289) (lf 122052099096584) (lf 991289) (lf 991289)) (node (lf 15369543845) (lf 7969849217236121141290) (lf 15369543845) (lf 15369543845)) (lf 1116992772475125814)) (node (node (lf 711654513434574986) (lf 8486511185782886891584) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026937276964839556) (lf 972886377069330440) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1728691) (lf 1117018059967332363)) (node (node (lf 127005875364007) (lf 1026937271729553492) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 7969822183543728963604) (lf 53331750395977) (lf 53331750395977)) (lf 3375405) (lf 94566456180780))) (node (node (node (lf 11074117765) (lf 8486511179185817124916) (lf 11074117765) (lf 11074117765)) (node (lf 11363446580124630417428) (lf 1103503965637296166) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136354476007636) (lf 7305658340891777351716) (lf 136354476007636) (lf 136354476007636)) (lf 819740903416971292)) (node (node (lf 12013756563) (lf 105561572507706) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 882795691481792520) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870067985174806694) (lf 7969849224932702535736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026926274868150283)) (node (node (lf 4228112411) (lf 112158642372680) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 855760899175350284) (lf 48933703852103) (lf 48933703852103)) (lf 7986667575) (lf 9150359765465805717532)) (node (node (lf 1333096278577676296) (lf 1117010363788755030) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1761491) (lf 747687700647411734) (lf 1761491) (lf 1761491)) (lf 3391803) (lf 7822338316140471222316))) (node (node (node (lf 614411) (lf 1008906378532044854) (lf 614411) (lf 614411)) (node (lf 30239992635415) (lf 738667307118723080) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926440472734) (lf 7674728330355460833316) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 1008900880973791243)) (node (node (lf 954862087049461892) (lf 1117015860944044090) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953567408) (lf 1071947978161569800) (lf 12953567408) (lf 12953567408)) (node (lf 1957999) (lf 8781623064364780814404) (lf 1957999) (lf 1957999)) (lf 9060728904)) (node (node (lf 11208532131) (lf 125352782102600) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 792714901499068436) (lf 927853687049044106) (lf 927853687049044106)) (lf 69826438225983) (lf 1116978477548503068)) (node (node (lf 1351106279510458380) (lf 126452293779558) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1098997070629994644) (lf 936849882931986454) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3539277) (lf 9150620983040286703660))) (node (node (node (lf 7526974222789667537028) (lf 1026920777310076982) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515577) (lf 891794094777597960) (lf 1515577) (lf 1515577)) (node (lf 7181492323) (lf 7305739406784581795878) (lf 7181492323) (lf 7181492323)) (lf 1116991671687872523)) (node (node (lf 2214764553) (lf 8412634137495366893632) (lf 2214764553) (lf 2214764553)) (node (lf 1613893) (lf 909828284765110280) (lf 1613893) (lf 1613893)) (lf 974947) (lf 1008923973335646294)) (node (node (lf 99517413499043) (lf 9150611993433217990732) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302214727) (lf 6125057704176870785044) (lf 5302214727) (lf 5302214727)) (lf 3244303) (lf 9150620974244193681436)) (node (node (lf 11879702695) (lf 1103489670241091596) (lf 11879702695) (lf 11879702695)) (node (lf 999917878962176198) (lf 6272631660065350516762) (lf 999917878962176198) (lf 999917878962176198)) (lf 3457381) (lf 864790089333997620)))) (node (node (node (node (lf 1204363) (lf 8265096207105371308084) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 134704670638112) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 972878680487821344) (lf 8120901717) (lf 8120901717)) (lf 3449251)) (node (node (lf 5435957261) (lf 1035927978309894198) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184565) (lf 96760244731912) (lf 136902151184565) (lf 136902151184565)) (node (lf 13208400242012121219142) (lf 7453313364872084783152) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 123154631229498)) (node (node (lf 15944730714125) (lf 8486529200181396406336) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 972891874627551240) (lf 56630687899719) (lf 56630687899719)) (lf 2007253) (lf 1117019160485757030)) (node (node (lf 1035927981531652230) (lf 116556689129556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206735) (lf 7969885233938512265236) (lf 15101206735) (lf 15101206735)) (lf 3522861) (lf 8265006130714777223212))) (node (node (node (lf 13221798021) (lf 1026919678201331764) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 1103486374658949176) (lf 101716973740181) (lf 101716973740181)) (node (lf 14899888282) (lf 8191120070829955956772) (lf 14899888282) (lf 14899888282)) (lf 954848892238331932)) (node (node (lf 5704687637) (lf 7114129466) (lf 5704687637) (lf 5704687637)) (node (lf 96114251527134608588390430) (lf 972867685371379720) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2040037) (lf 7969885253729721565240) (lf 2040037) (lf 2040037)) (lf 1116998270033264704)) (node (node (lf 14966579355) (lf 116555346772040) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 7453223273088327909388) (lf 44535120437257) (lf 44535120437257)) (lf 16577781975) (lf 9150395794262824747036)) (node (node (lf 90068884478223274941366282) (lf 1035951066711900256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369477) (lf 882795691481792534) (lf 48933972369477) (lf 48933972369477)) (lf 3244351) (lf 9150503889449974857772))) (node (node (node (lf 1663115) (lf 100064014319670) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 891789696731021320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332689952801) (lf 7969930278730879074340) (lf 53332689952801) (lf 53332689952801)) (lf 94567329153068)) (node (node (lf 5838921751) (lf 1117019159478976570) (lf 5838921751) (lf 5838921751)) (node (lf 4765294659) (lf 909820588183601160) (lf 4765294659) (lf 4765294659)) (lf 16040911023) (lf 1026932874287022156)) (node (node (lf 11476983971) (lf 8456585288) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 891794094777614356) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 991329) (lf 918820094346887196)) (node (node (lf 97318390243469) (lf 16441851912) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 972881979022753814) (lf 47834326425623) (lf 47834326425623)) (lf 3375445) (lf 7084369478396991160372))) (node (node (node (lf 1187979) (lf 8412634131997808754742) (lf 1187979) (lf 1187979)) (node (lf 4362543159) (lf 999880487445102600) (lf 4362543159) (lf 4362543159)) (node (lf 15504007363) (lf 8781478932684030279718) (lf 15504007363) (lf 15504007363)) (lf 864791193073483830)) (node (node (lf 5972860937) (lf 8265096213702441074752) (lf 5972860937) (lf 5972860937)) (node (lf 55530236715013) (lf 1071957873766367240) (lf 55530236715013) (lf 55530236715013)) (lf 811059) (lf 1117010364661170262)) (node (node (lf 125906229436549) (lf 112158642618444) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 7453223277486374420500) (lf 7449862223) (lf 7449862223)) (lf 3408153) (lf 6715425585324827770924)) (node (node (lf 16040452267) (lf 134700106776596) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 747687700647411744) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457383) (lf 8412580087702768582708)))) (node (node (node (node (lf 1597587) (lf 9150539922645040398388) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 1103489671851704356) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509781) (lf 972885277557686304) (lf 123709622509781) (lf 123709622509781)) (lf 3187075)) (node (node (lf 11879456909) (lf 105557948629050) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 108856349032456) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007367) (lf 7305793455477668479024) (lf 15504007367) (lf 15504007367)) (lf 8456192011)) (node (node (lf 86322065875085) (lf 1035933474525855808) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 1071975465952673800) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147495) (lf 136347495776267)) (node (node (lf 3825606695) (lf 8486529212276024311894) (lf 3825606695) (lf 3825606695)) (node (lf 1008921229322190992) (lf 91262015504406) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3473717) (lf 864785694911365164))) (node (node (node (lf 319495) (lf 9150620987438333214772) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 1103500669115629636) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701911) (lf 7969786163542802956324) (lf 69825498701911) (lf 69825498701911)) (lf 85770967695388)) (node (node (lf 117110136283283) (lf 1008922871206674490) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565935550622) (lf 792724797103849480) (lf 105565935550622) (lf 105565935550622)) (node (lf 1630363545429098538) (lf 7969876249829001691198) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116557292929096)) (node (node (lf 6509830161) (lf 1026938369496236104) (lf 6509830161) (lf 6509830161)) (node (lf 12101460469257547055112) (lf 7231916387398939181068) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1693419988264353848) (lf 1008892084880883740)) (node (node (lf 94569476931722) (lf 123153758896224) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522401300) (lf 828753594659684374) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3408201) (lf 8412679162496524402732))) (node (node (node (lf 81000834017446539126980612) (lf 8265006136212335362102) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 693635708220506120) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709958062288) (lf 7231916401692590342182) (lf 123709958062288) (lf 123709958062288)) (lf 98965106786356)) (node (node (lf 3825393685) (lf 954868679756546112) (lf 3825393685) (lf 3825393685)) (node (lf 13356277955) (lf 891809487940616200) (lf 13356277955) (lf 13356277955)) (lf 1958097) (lf 1117004866834595916)) (node (node (lf 15235113123) (lf 9150539935839179931724) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 747678904554356756) (lf 114912724033677) (lf 114912724033677)) (lf 3318163) (lf 954848890023739420)) (node (node (lf 1062944631225090188) (lf 134701985955848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 999906875724562454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3539285) (lf 7896026217641687826484))) (node (node (node (lf 1695889) (lf 8412670160794827784246) (lf 1695889) (lf 1695889)) (node (lf 4362543157) (lf 91262015422472) (lf 4362543157) (lf 4362543157)) (node (lf 195719848542244) (lf 7674728331454972461094) (lf 195719848542244) (lf 195719848542244)) (lf 963870384875814966)) (node (node (lf 5973155873) (lf 9150539929242110165056) (lf 5973155873) (lf 5973155873)) (node (lf 125908377247941) (lf 972881979022753800) (lf 125908377247941) (lf 125908377247941)) (lf 2007267) (lf 1026943867054456843)) (node (node (lf 8412526040113556504708) (lf 9150548947436481200212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198023) (lf 7453232284685629177876) (lf 13893198023) (lf 13893198023)) (lf 3178785) (lf 7896017206044386557996)) (node (node (lf 1450033) (lf 1103500665894404116) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 909817289648668704) (lf 66526426882133) (lf 66526426882133)) (lf 3457387) (lf 918833285130944564))))) (node (node (node (node (node (lf 1138821) (lf 98963160629300) (lf 1138821) (lf 1138821)) (node (lf 106114751766673) (lf 134703328296982) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 909818389160312864) (lf 5973401673) (lf 5973401673)) (lf 3482023)) (node (node (lf 1433735) (lf 963870384271835190) (lf 1433735) (lf 1433735)) (node (lf 8120639541) (lf 108856348950536) (lf 8120639541) (lf 8120639541)) (node (lf 15369789637) (lf 8191291208715307974694) (lf 15369789637) (lf 15369789637)) (lf 1035927978913873974)) (node (node (lf 10404098780955983101962) (lf 9150548936441364922432) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026932878448541828) (lf 999906875724562440) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023603) (lf 1035953265466703883)) (node (node (lf 6912663591) (lf 1008922873220038740) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 7010591491709087449108) (lf 16040845519) (lf 16040845519)) (lf 3457321) (lf 8412535047308448284716))) (node (node (node (lf 4630683653) (lf 9150548929844295155764) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 1103490771497566246) (lf 1482805) (lf 1482805)) (node (lf 123159866687700) (lf 999917870841004064) (lf 123159866687700) (lf 123159866687700)) (lf 123154362793995)) (node (node (lf 10403094675) (lf 1035933474257109050) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 765702099425329160) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577781959) (lf 7969930285327948841008) (lf 16577781959) (lf 16577781959)) (lf 963875882433953856)) (node (node (lf 2214846487) (lf 1116998269160849472) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 6272586616372495335436) (lf 44535120453701) (lf 44535120453701)) (lf 8523800631) (lf 136348771008632)) (node (node (lf 3825508361) (lf 1035945570495938646) (lf 3825508361) (lf 3825508361)) (node (lf 1745107) (lf 114354578259990) (lf 1745107) (lf 1745107)) (lf 3424567) (lf 1035922479140896812))) (node (node (node (lf 106507) (lf 100060390441014) (lf 106507) (lf 106507)) (node (lf 34638441930791) (lf 1103512763877933126) (lf 34638441930791) (lf 34638441930791)) (node (lf 123710025162911) (lf 7969822192339821985828) (lf 123710025162911) (lf 123710025162911)) (lf 864785690750451723)) (node (node (lf 810733704834072708) (lf 117656200593466) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115691389105) (lf 936839987327189000) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676941) (lf 7674737355146901635140) (lf 15906676941) (lf 15906676941)) (lf 126450682888203)) (node (node (lf 2886000675) (lf 123153758814280) (lf 2886000675) (lf 2886000675)) (node (lf 13893214411) (lf 81366008119316) (lf 13893214411) (lf 13893214411)) (lf 2007277) (lf 864776898818342940)) (node (node (lf 24741897609229) (lf 125352782151780) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109380) (lf 855785088431357974) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3342667) (lf 1008900882987483180))) (node (node (node (lf 112711552868493) (lf 864791192469504054) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107986675685277862) (lf 828743699054886920) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1859683) (lf 8781442903887011250214) (lf 1859683) (lf 1859683)) (lf 1026919677798285323)) (node (node (lf 3825393673) (lf 105560230395968) (lf 3825393673) (lf 3825393673)) (node (lf 14161600707) (lf 855785088431357960) (lf 14161600707) (lf 14161600707)) (lf 15906513073) (lf 1008922874092453972)) (node (node (lf 3557072901) (lf 9150593979034708475980) (lf 3557072901) (lf 3557072901)) (node (lf 5436465227) (lf 882786895388737556) (lf 5436465227) (lf 5436465227)) (lf 3326221) (lf 1008892086894460956)) (node (node (lf 7449468967) (lf 134704670638088) (lf 7449468967) (lf 7449468967)) (node (lf 135804653084887) (lf 999917870841004054) (lf 135804653084887) (lf 135804653084887)) (lf 3375461) (lf 1008905279020417076)))) (node (node (node (node (lf 1204359) (lf 918833287144243252) (lf 1204359) (lf 1204359)) (node (lf 864788446912544912) (lf 134706147213334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 855785088431357984) (lf 6510288981) (lf 6510288981)) (lf 3252619)) (node (node (lf 1695919) (lf 9150611981338590085174) (lf 1695919) (lf 1695919)) (node (lf 106115288719541) (lf 765696601867108360) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003074083391570215076) (lf 7674755355251759988778) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 100064618856502)) (node (node (lf 1286173) (lf 1008911876761583680) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 999907975236206600) (lf 1630279) (lf 1630279)) (lf 1108019663920054450) (lf 1117018061242564708)) (node (node (lf 819750800901554310) (lf 9150621005030519259220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750363153) (lf 7305793440084505690132) (lf 53331750363153) (lf 53331750363153)) (lf 3440941) (lf 864785691287486508))) (node (node (node (lf 13221601413) (lf 1008905279691817012) (lf 13221601413) (lf 13221601413)) (node (lf 1387137825643986964) (lf 1103483075184492586) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967005339) (lf 7969741127546529169444) (lf 14967005339) (lf 14967005339)) (lf 85771235573788)) (node (node (lf 1220629) (lf 117653516124218) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 891802890870751240) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 7305793459875714990136) (lf 1892581) (lf 1892581)) (lf 1035933476472012864)) (node (node (lf 4228112407) (lf 963886874261880904) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 6125057699778824273932) (lf 44535120453641) (lf 44535120453641)) (lf 16712130791) (lf 774704906270769180)) (node (node (lf 1333096279248764936) (lf 8486529217773582450784) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 14430134419) (lf 765702099425329174) (lf 14430134419) (lf 14430134419)) (lf 3440955) (lf 7896125292435443646508))) (node (node (node (lf 1155211) (lf 1026920777309962294) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 765688905285599240) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 7969876235535350530084) (lf 1843297) (lf 1843297)) (lf 1026915279751708683)) (node (node (lf 954862087519248516) (lf 123153758814266) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115624272048) (lf 792726996127137800) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826438324327) (lf 7969930297422576746566) (lf 69826438324327) (lf 69826438324327)) (lf 8456306699)) (node (node (lf 11476967587) (lf 1117019159478976584) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 828743699054903316) (lf 1679437) (lf 1679437)) (lf 1040505) (lf 85770363273244)) (node (node (lf 1351104630041640972) (lf 1117019159881777254) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 972878680487821334) (lf 1761367) (lf 1761367)) (lf 3178833) (lf 1116987273641803820))) (node (node (node (lf 7527046280383705464964) (lf 1116992771199664182) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825655861) (lf 909808493555515400) (lf 3825655861) (lf 3825655861)) (node (lf 15504023779) (lf 7453313359374526644262) (lf 15504023779) (lf 15504023779)) (lf 98965107228724)) (node (node (lf 3825475605) (lf 9150503900445091135552) (lf 3825475605) (lf 3825475605)) (node (lf 46734412161093) (lf 936849882931986440) (lf 46734412161093) (lf 46734412161093)) (lf 974931) (lf 1026938371845161046)) (node (node (lf 125906229436579) (lf 1026932873683042380) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731147) (lf 6493992585651732906004) (lf 7449731147) (lf 7449731147)) (lf 3293455) (lf 1116978477548781596)) (node (node (lf 12819243183) (lf 1103490769752735756) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621101266) (lf 7453232287984164061210) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3506533) (lf 7822284277342989189172)))) (node (node (node (node (lf 1335435) (lf 8412670159695316156468) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 1103473179177041956) (lf 3959873587) (lf 3959873587)) (node (lf 6510288969) (lf 999900278654697504) (lf 6510288969) (lf 6510288969)) (lf 3473785)) (node (node (lf 2214731785) (lf 1116992771199942710) (lf 2214731785) (lf 2214731785)) (node (lf 105565532897460) (lf 101158828113928) (lf 105565532897460) (lf 105565532897460)) (node (lf 13208400242012121219110) (lf 7969822198936891752496) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 125351036928011)) (node (node (lf 18143888187405) (lf 1026926275271098432) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 999913472794427400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007221) (lf 1117019159478976523)) (node (node (lf 3288653861) (lf 1117009264277127252) (lf 3288653861) (lf 3288653861)) (node (lf 15101206733) (lf 8191246162823429537812) (lf 15101206733) (lf 15101206733)) (lf 3375413) (lf 8412580083304722071596))) (node (node (node (lf 1105927) (lf 9150611980239078457396) (lf 1105927) (lf 1105927)) (node (lf 99517816152213) (lf 1103500668310323256) (lf 99517816152213) (lf 99517816152213)) (node (lf 14899822746) (lf 6789194542823244169252) (lf 14899822746) (lf 14899822746)) (lf 1116978477548142599)) (node (node (lf 46732801187861) (lf 136347495497786) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691372719) (lf 999889283538255880) (lf 106115691372719) (lf 106115691372719)) (node (lf 16644882660) (lf 8191246182614638837816) (lf 16644882660) (lf 16644882660)) (lf 105562176995392)) (node (node (lf 14966841503) (lf 1117009263874179144) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 8781388846397831544844) (lf 48933166948361) (lf 48933166948361)) (lf 16577781943) (lf 810733703289798684)) (node (node (lf 783720904639398026) (lf 9150621011627589025888) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531272257522516036) (lf 972867685371379734) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3350935) (lf 918828890439909420))) (node (node (node (lf 1155085) (lf 864791188845625398) (lf 1155085) (lf 1155085)) (node (lf 105015777091763) (lf 909804095508938760) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288977) (lf 6494019617145101828134) (lf 6510288977) (lf 6510288977)) (lf 819754097288069172)) (node (node (lf 84023517546408279781031942) (lf 126452293746746) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 972870983906312200) (lf 5033746499) (lf 5033746499)) (lf 131407076245678) (lf 1026932871938015243)) (node (node (lf 12013854883) (lf 136347898544200) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 972858889278242836) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 991297) (lf 7896161312436369653788)) (node (node (lf 130304007577741) (lf 16441933832) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 891820483057057814) (lf 52232641372183) (lf 52232641372183)) (lf 3391829) (lf 819754093060210740))) (node (node (node (lf 1187975) (lf 918834387998048310) (lf 1187975) (lf 1187975)) (node (lf 466999) (lf 1071938082556772360) (lf 466999) (lf 466999)) (node (lf 15504007331) (lf 7305766428382346068006) (lf 15504007331) (lf 15504007331)) (lf 100064618414134)) (node (node (lf 5973155861) (lf 8412670166292385923136) (lf 5973155861) (lf 5973155861)) (node (lf 55531042086981) (lf 882809985133166600) (lf 55531042086981) (lf 55531042086981)) (lf 679987) (lf 117656804900950)) (node (node (lf 1026919682631049378) (lf 1117004866230616140) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14027448523) (lf 7674584206371291693076) (lf 14027448523) (lf 14027448523)) (lf 3490073) (lf 7084360466799689891884)) (node (node (lf 12819226791) (lf 1103483073708097556) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 765702099425329184) (lf 1777753) (lf 1777753)) (lf 3359083) (lf 8486367063997741006900)))) (node (node (node (node (lf 1597603) (lf 954862085505450036) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 1103490771363348516) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 999906875724562464) (lf 136903762043093) (lf 136903762043093)) (lf 3219847)) (node (node (lf 14026940557) (lf 954868679756480570) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261812) (lf 114354578259976) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504007335) (lf 7674728336952530599984) (lf 15504007335) (lf 15504007335)) (lf 9329164346)) (node (node (lf 10537353364) (lf 9150620994035402981440) (lf 10537353364) (lf 10537353364)) (node (lf 1035941177349128326) (lf 666609712141336588) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147479) (lf 136348770959466)) (node (node (lf 3288653833) (lf 9150611998930776129622) (lf 3288653833) (lf 3288653833)) (node (lf 1728595) (lf 96760244731926) (lf 1728595) (lf 1728595)) (lf 3506485) (lf 954857684640268332))) (node (node (node (lf 581639) (lf 1035926878798266420) (lf 581639) (lf 581639)) (node (lf 9002839869819446395028) (lf 1103492972668338246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321431) (lf 7010591500505180471332) (lf 15101321431) (lf 15101321431)) (lf 85770362912779)) (node (node (lf 99516339626117) (lf 116556688949306) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935485086) (lf 828753594659684360) (lf 105565935485086) (lf 105565935485086)) (node (lf 1630361895557480490) (lf 7674737351848366751806) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 117656804573256)) (node (node (lf 6510092321) (lf 1035945568885194824) (lf 6510092321) (lf 6510092321)) (node (lf 12101460473106039095304) (lf 7305703363693911605260) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16712130777) (lf 1116978477548388380)) (node (node (lf 95668988559498) (lf 1117015861346893920) (lf 95668988559498) (lf 95668988559498)) (node (lf 119311307530437) (lf 882796790993436694) (lf 119311307530437) (lf 119311307530437)) (lf 3457353) (lf 9150548925446248644652))) (node (node (node (lf 86321394720901) (lf 8412580088802280210486) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669479) (lf 81366008102920) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101313240) (lf 7305703377987562766374) (lf 15101313240) (lf 15101313240)) (lf 954862086377865268)) (node (node (lf 5972877333) (lf 963875879145504832) (lf 5972877333) (lf 5972877333)) (node (lf 13624713411) (lf 909823886718533640) (lf 13624713411) (lf 13624713411)) (lf 1958065) (lf 112159246762060)) (node (node (lf 1351717) (lf 954875279644983372) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697860) (lf 765693303332274196) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3326211) (lf 9150539909450900865052)) (node (node (lf 1062946280693858444) (lf 134702522892296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215052822) (lf 936857579513495574) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3359063) (lf 8412535051706494795828))) (node (node (node (lf 1302667) (lf 8486457137089800208438) (lf 1302667) (lf 1302667)) (node (lf 4362543157) (lf 96760244649992) (lf 4362543157) (lf 4362543157)) (node (lf 1603336999258325028) (lf 7969876236634862157862) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 963870385144250422)) (node (node (lf 5973155849) (lf 954868682575216704) (lf 5973155849) (lf 5973155849)) (node (lf 117111747289221) (lf 891820483057057800) (lf 117111747289221) (lf 117111747289221)) (lf 2007251) (lf 1035951068658057312)) (node (node (lf 1026919682631049348) (lf 963886876946251860) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14966972619) (lf 7674593213570546450452) (lf 14966972619) (lf 14966972619)) (lf 3211553) (lf 8264952087519248678956)) (node (node (lf 4362477613) (lf 16441933846) (lf 4362477613) (lf 4362477613)) (node (lf 5973401685) (lf 972867685371379744) (lf 5973401685) (lf 5973401685)) (lf 3506539) (lf 954862082686779444))))))
set_option maxRecDepth 524288 in
private def p19147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1445948b2516ca045459646418a9e1902594cb2917d5158e2b1861a9b4b145c2a44da380aa01446d0c3ad087109ce290821704e608ac2f5c5eb04a92d6e298854496532d6c08b8b28964b04440898b249b3f07c40aa81909b3b00bc0374d9b87060c5a0aec15b02ba143a6ccc14d0321365e1b782d7092606226cac3850645364e00e82b5080203226b0c41d0dab0e946b046c388d6120235dc0351a81171e2e386bb05e61b522e3c2f705de1b0a001c5c70005364602183ec97b70ce419a8bda9b1f00c40664581806a008215ac4750a6e143a0f2c1e5028e093c01e85810569363610384cb00ce076a6c5c383064536261be8d888e3714cc148854483af075c38bc09d00dd1c4e0f782c281430b4405084648e0f061c13a8c688db311a423e46c78be6179a067c3ad0869029e053810c8197033c00480ca8bff1c6c38b8511009a011c2a484c10e26130c38385ff0db2172c1ab82f10d8d3626172831e9b0f13242a44d858a2235426c1c3a7078d36062dc85fa9aff011c025830d82ca073a181c303001a0c326bec09f00dd35ee2d082289af30e9c1e44d778bae17a423d84f3076d35d61d383ca9ae70e941e4458d8bee16326b8c47308e200826b7c3a7086534d61018d349adb030c1204d6b8b2a073a6b4c20909d5359e10a82a69acb01340258d628e37153c38d4713809a012c26087070e26358e23584be9ac3030c1e44d5f85ba0c726aec239006205ea6adcd5b194a0cdc64e4d5b86560cc4650444988920eb421940ad815a04326acc3ad087e10ca6abc17702f2087411e4d558a2a15226a9c04f02453546262854885d30ba4173850e9a9f0de418f4d4d83de083a6a5c21b0475352600d80c69a8f13942a4439d811e0e72273c4e70a91351626281dc814307bc09b80a099b704dc66d4d43898615222dbc5b709a13506170830899b707ec66d4d3f87060c7269ec2150545338e00f817a8c470de418e461f89460c9230ec3790739185627185488c1b01ec03c82be8c17007c183415182a205e2304c5110a91173e03985ce8c0f113c2164605813e0d74037460385ba0c22170c2e305c2143a2f5c5a30b2d09a6245854884c7098c2838268862f010c671405d808e01720dac04b0369041e0248106831300fc18b403d807a062206bc03b01ad0d1602683448bcb185430545a78c2a169a2dcc6150bd501ce30e80728b6716e42d945a18b7216822cac5b90b2916262dc85888bb717942ed45cb8bca172a2e0c5e50b8115ee2f2857a8bfb181c2fe45f58c0e17d22dfc6070b7d17b630385ec8abf188c2af45f78c4617da2f9c6230be516de2db86048bc7178c301455b8c3e156a27cc60d09f1157e30484f88007157c001455b8ab6000a696c0411a5934262988d0899d3014c67441b780a606da038c04f00e101be027806e847f145c11f42418a2e09020c7c041031d0d3602a834c832701040c94191808206420cac041032906fe02981be8373014c0dc41bb80a606ea0dec05303790f2628a83c8863f010c18f406d809e01b2035c04f00d5123e289848e879b14541e643c78a2a0f1a1e5c515079508f628b823c8487145c121423b8a2e08ea2a2c5110a890436028810c8643010c190432380860c8a18ec043063933761728cdc9a6f16742c8c6070b21183e26385488b9f173c1c8432580860c922dac19d1a6d16062c0860f0b6934de0d08ade8b8f16dc2e341f9829a07e40208d369a7705340bc40a181420dec0484d3989d2119269bc4a50321170e30f85c29a6b082c0484569878a10b2039c56900e534ce10482cc8ad7000c039856b0ab5343e0298d0e83a7053c0e94d079a0e348a0e9c05303a606f2310c555128d174e0f782be8b5b18842d645678ba616dc2b34d318a9e210a697c25b05991d7605880b50eb934b60f6818e9a5716742c3c6070b0d347668e89d08adf15bc03945d78c42175a694c2150455349e10a82a49a4b0e5c2754d23842a08a2690c54f1081347e09982c29a3b15544de4d1b8aae274268cc21705620a9268bc72f0a9e1cb2689c2151a2534562ab879c8ae700ec039857301ad344e1148cfb054916ae31185aa9a2302341614923924615962a7892480b701cc02d85690c3a15922b6c56d00e516ee30785ba8ae715cc307856c8af3187c2bc4d0f829e06fa2b5c61f0ad5343615d82c303de0b422c1c079041d05fe029817e8abb15742c145f98c4217e20bfc1f3037505de0bb800b02fd342e03c807b05850af602081f7029a064215dc2bd01160aea2d4c08d057d158e2b185a899f733ec2d54d098a2a107c2a2415982ae05642874d078c26166631085989a07145c6814d058a520c541ed4d03843608f2680c137057e023c2264cff8a661444149854499fb054401045a38c46168a67dc6230b2d33e606a82548c17182c27c4577873213aa2b0c5610aed33de0228407151533d6018817899e7150c2324cf18baa177e31185de8b3718542cd4cef859a33b61068205012133ae26c854880cb019409041b783e606da674c1f10371339e1fd8ce587420eda671c31f19c31274253850e99bf020c044802082a305440a9850e99bb010c1be831c99b70e1c0484cd98a0614241f743f386ce0e421f6c3f30a0a0fb266bc04305ba0c7a66ac17502de00822f4c6210bd1334e265854888030ea41d58020867710041c683150675) (ReplayFast.packedGroup 6 0x2c3c0738be288af12c4377845716ba3022258c4b108ae178c00280111812066c2c58da689631bbc22b8b1b19e212c46098aa089630a5467f804115922a2c0028011096205ec55a819715c60b1c57e824f0cae05a434246ef88ae0fb463a8c270ddd31d60218b1b065e3342632c043065e317e5f080e11845115e22b8c5f052a31d262fcc5f01f603a463245e38a660a442f14c6598ca2eaa62fc3ed0086317c5438a79065a304a62fc0e518ca2a8a22bcc5f07da14440218005002212d40bd8457065a0ce455781971a8e2b7262fcc5f07d92eb61e98bac98bf319c22bc4570d8130b661681a518bd31ce2988c7298cf010c020832d06722b0a5f3c1690d112e76115866308f52d762598b5c896312c45ae4acb832e066c57146898d121b62377c089010a010c5f3844c87db2b2c63383ed0dde30245ce8a8b162a2a8406c8a73047236b46d34b9d8dde30245ce80e101da066c5ab82391b4d2e766048ba901b62dac11c819b1b4d1bbe02086ef01d203d407d8b47173a08e40cd8b9a8ddf010437780e501e229f45448a5b047229ec0cb84e914fd1bbe0208a93153e29e406f8a5f04722a440cb84e915290fb625a83ed184e319c002801102f61bbc6328da703362c546d6c19709d22b8a6d3cbb7156a03845ff4c6598ca309c6d346ef800a00440bd800f18122d246d680cd18e61bbc201866502d21bea604c04115922f0c0708c08969301046d78a7d01ea2d226d7c04101d2037c5314dad808236b2377c005002205ec02086610dde05a46d6caa501d22eb26d5cc651b4f31cc643cc870dda105c35f4c878806101c3604c7380860e941f84c6598ca104c20786c098cb1b8c20b86bc984f0224042853108992f9e1d683f087db319c6398be707da31940708c2698e7319c1f68c7318ca03ec5d54c7387da319c0748c6580862c6c54683d3161d0fb6633804307da3162565cc670086010467883ed18ca2c6c5798a8d15962c3c12583d30cfa14cc2a24c6598ce33c46398041034206a464384e918c931ce02183ed008232ec65b8bd118e60f4c2a2852f0a6635ee37881870cf933c6044808519e131d6044808518ea35ec6d380e919e22f426d3cd7b011202146788cba9af731d4044808501ce03fc5f38cf196b6113263ac089010a2d6c2268b1b15e603ac5464c6f94f203ac54b40ef96c631bc0778a6701c6296a077c0ef01b22a02637cb6314f2297c06e8a9696c72d8c07c80e101da2d3a5b1cc6f16c6039c5a34c6f81b603cc5d04c678a86144430a85b6979b03cc06d8bcc982f038460b4c598dee15443764c378d9a15443604c138d8204fc3504ba7816a34a42cf85db0dd52d96265817896c31b145b0849316be2bd25b0c041157e316c0d28c2a96bf067c0cd8c3696bb19dc0c386c4969709dc14186568bc7010410d82668b6f16dc5e68aef01c2304a2dbc5b71512038c54f45b781f2039c5d3458b896a05ea268c385063d080603e807b09ad06d60ac818e828f00fc249804d0972051c10081b50b6e162a100c2010bc6134240bc5f70b2d1d662d0861b0a791cc639880b1016a1d62398c7310166205a5a2c5390a1d2cb61d4830696570bcc1de85d90bba17b42d0848109ea08b2592c2f3164711ac23d46f989de13c46d546e7875a10cc6c483f48dc30bc423d469f8242047c015806e8d2b087c05e82408d2700bc038469198b231bc25c8c748d1b11ac23e86899af617c2341c4b918cd19fe0798bc88cf714546a1465582ca120a31dc42116b513e62ed83b684ab0ee42ed84f88223095431d81110cbe153c32a41178986045a339c47d0cc717b42ce465f809e014c1048b2c8cb7084c115411184aa18ec088854f0d3d196620e8d728bc7178c2b74641882a14f231ac2c30599045e02a804f072e0d82089c1651651044612a863b17d618d432081110366020403f82c30d122c92088c053022e0444089811516bd044608b804f00a62c8c0888b2a8c6b0a846d6425597d60952317c4c10a9118b623581b30979048e0278015000e014406681228c57107c6b9425584aa0a8602a80511b4d095600a8007052a031c13682a104aa19cc31686590cf60854115859f0bb61bac33f80551ab21a3434142a1854202cc058865e854318ac05a863484ab095400a8007052a031c0408017031e18d402780510df2198c06a80e501c204ec3708a7308421b9a12ac015000e0a540638081002e063c136807f00a6014432d862f0c56085c11585970b3e168c2ed866304aa298c52d824f058629a212ac21701c203ec150825509de0ee2331cb5d14be2d1c127819f16ca0b1c5b0465b802a001c14a80c704da198c32d82130456167c2b0869100aa013c02886f901aa356434946918d2a103c09d8103008a1a4237ccb45163e044c5a342a196960a845a246f58a5a33e2331c015000e0a54063808104da01fc02a80511b4610dc21c843b073e0b0c10b8cf10cc61be411582b10b3e2d4453485db01d20ee2375c3a107fe0ee2346c40f0276150c5b5463b97d618ec346805500a2368c21b84390dea10ec1cf83a70dd633c629680d507fe02cc1ee8cf1077136b600a8007019136ae1dc8da9845616842ee4da7874e10e25f5c04f17d301440904b598936143a596c4c503b51c860b286d8822f013c0298051164e2fa408b8b588d131a241588720965311ac23e4b25809e)) (q (ReplayFast.packedGroup 6 0x278c0078005058a0a3c33580c7021e05042a4857f09ca15e456e82cd020e065c1548d130d310f6e16b8043150e0fdc0008aeb03c22c3c54e8543087e0354214851f0a7a184c30885990bbe0f6c2a7822b0d1e19bc061828f0c7a04e435b42d783c20b5c195833500860f6422d8a450c290f660218bdf01c2308216bc00105ae07821eacc19065e306a128c3c504a10b5e009800505ae0f14182c309060a0b6e289860e85af010c16b832f17c50b5e16b82d997b2038460d42d788b62f740708c1e84a30c2418284c7146d084628a862e83c309a41f687010297153c381403d808601046418c6719010006000804314da2d540708b6880030004195803d13f2185201ec32b13f20cbc5c88013000a004422b4001807a00041f6842114e60ca40a58a6a800300f453a826900020ca4535814b08361c020a5c9d30cb231d2000c3cf13a629cc1f083e70002196422d8a7118ea19e2000c04114c6296c01b86270e0227dc538867906d2052c0f0824d14ee000424884df14ca010453184b7032e123453040018c4e000437f41e18136297a0a5ca5b024e297a000c1e10082298c52d89d3006e09340008a7704222d6201eca75007a0fb4643842b14e500f60208a6314b6299c01b8a5f01ca29cc22d8a710cf20da4193809b0a86062418a83d507b2052c0f0803d009a0124537843114b907860208a6303ce078453b84df14c900f6093856f0aba00f20a5ca7314ce150c0208a630286052c0a48a610bce1844246847f0a7a1c2a01ec0d5007905260a581490abd062616b86f2800315b42dd818900020b6c16c857304a21bda126c49303ce15b42dd818900020b6c16c857304a2093437bc53d0abe18422b4ca73065a29c216bc54f0ded09a622782d70ad209a453889f789c6274c2a44269889e315416b856913ee00140088b7b13ca2acc11c826902f5315616b856913be2e3e30a8aee93ef15a44fb8b7b89c62e3c51bc00f000a369406646198b8218624fbc2d713ca27dc6a38ae093ef01040cb8ac68ad30b5c1f68a3713ee15a42168b7b065631545c780e117b131561f6842d0a2a15a430a8c1a96f70fb42168b7b008630841f6842d171f145430a4b7b8a2a185402180e117bd27de2aa8b7b06620cac51b89f705ae0fb4020801118aa1c545c78c65184e12346ae4c65999613746664c55808200442578d5d184f309c0cd81a5190a13a46314c27985e31540cf84e918792e3e1988041092628ac30a8c8496f7105c5bd4b838aa21c8a5bdc2d7008601046678c8309d2067c6524a3785ae28dc020804316f62e4c274819f170528de16b8013000a004419589f90c2a2e4422bca37060e2e3c22b8b76971f01040cd8b7e946f01045bf848d03362dda4fcc013000a1454289830913f127de16b8a37171627dc30a4a3785ae105c5c78a370c2a32e25c7c3ed008610b41e285150c2a32cc5c4c32b19610b5e5c78b89066a0ce416b83ed008610ac5218cc90a92130c02180411906004c0028307091a066c62943db89ee13c41ed4b8f97120cd419c82d707da010c5c78c650ad22f8e5eb80e118312e5e289862e971f2e2419a833905ae0fb40218b9701b628245f08bd7085a0efc5c74b9785ae2e2419c83ed008619e45cb89fb172a0f842168b8f971e2efe2448548974b010c5d280db16d12e3e28a8013000a0f2c2a484c3060d2e2602182d708b22a721c6c4cb00d20d9216bc327065e0cb41c5838d07da2d945828b8913c22c1c1f683a708560f3c16b84390a921716044801316950b5e4f08041158210c458082d7068a17142dd8d9719d62c225c4c327065e0cb42168b0496cb004c0028b650612144c5b04b6596ba35525b1c1691a452d862a48b5d802600142618489060d2d2e261834c8ddf12c457546e384ee061c5de467f88d211ea2c5c20905a112c61978335195d115e5b2854887db115c1f685110086003c00285430b16178c25880cd186e152432b86790cfe1a1c1938aeb01ba2a1a343cae901ba2a1233fc33501b619fa33cc0430cf21a161978335171d19e6021863394da0c9c53544b188ae150c1f68089010a107c2268c3709620cbc1938af3151a2c1c06e83c514e9162e22b854307da010c37186790b160cbc19a863301e6039c5aa83c517ad18ce0218bcb195e036c1e28b888b1719e422b86e3083e150c2888043000a004433b86bf01aa12d42c58bcb0a9218cc25984d909ca05ec5b046338c66030c5b146338d8218cc09d8ba08cf3115c2a180410d0a115c371841f0cf219dc5ae86be8cf3115c371841f0a860fb402186ef071a2efc5ae86790966130c343831515d636945a54b5d81aa2d725dfc4b31af52d7622b841f011202142268a8c8ddf1a045df86ec8dc7115c2a18013000a1bbc25a8b5d06122f8c34086c10dc6309c37d4be388ae0fb42a18be2984f0bcc574824b15092f8e25a85110966004c002830900862f8c13b818715d22bac19386c497c719dc1c68d430cf12efe06a827715012d761f686ef096a115c2a18013000a0c245ae8043065e0cd46578bbf01ce010c5eb832f0b152efe0098005184d1bbe22b854307da144402086ef17c631ac0738bbf18eb195c2a44c6b8082004c0028c6b184f12d41844be380820cd433b8277177a038460246ef80821a1655f8a7d01c62a4a32bc013000a1224184458b84ee19da258c043196e) (q (ReplayFast.packedGroup 6 0xddc0dc85c98b1a012c26085c90b9a30d4619846117ee115437e82f70dc917360b481630c9d1726026804706ae17242e685ab0b2a18bc30746118b1a0134023804b0c2118be024804b1acd18a60158d748c4f01ec03e81b9003e0d32308c61109821c240b581cf0b26172c1ab82f10d9110c626284c10862189c0bb84e5009601346188c8b034a2b52313c4310b8a13141ba862f00f606e4005814f09ca0b5e026804705ae16341a78049009a01c4314811d0c4d18be2e284c506ea10c4260862f09ca05dc023804d05af2cd416b8197168118be1ba858d069e01bc005802d005606e40f586268c5318a45f74627809a189c314c6291562067c61d4629832e066c56f462796fa301c0768ac488631714260858d098a0d3c024804700960dfc1a6801f001a10c40be81bd164e2fb40eb8bf1034a2a3a308c4c50ca1183e023804b0d2e19142eec16b039d1636260858d09861b5a2c6c4c30b19173e6b2816b1ad618022c6c4c5008e012c325816b0db6073c2c68d648b8f02d437545c5898a190c26086670cd235942ddc5fb0b72044a0f6c1ed032916160d686d90aff17a42c24579803600240bd425984b2064a2b9c14d032515be28682668adb0bdc36140f781ee296a2b4c5390a6e0c82268c3a70869131e09a80a6890b11dc010445185ba188a1e8c4a309a10dd60aa8ce8828f30b40cf814680d700bc035425194e6039c5ab424d87fe100c09ec4091309000e0768ba88003000409e824d04a20cac30a8003140d0946000813d13aa15245ae8250849b000409e824d16ba04f4000824d00061522126c45106560cbc5ec41e38a2a00f6288842c8003000406d8b65049a00040f180d9007a0dd422d8aa313ae12121bac00116ca03642b442d989fe13ec1fa403d8a8610ac0578543007a10b216bc047009a2ce2126c00101b6000406f89e7027a093458283270c2a2c52126cb5d098d078e000813d03c62a04501832f0c2a2f320f1c00101b6078c4ef8001027a1a1c1938b8e83c7000406d89df16c104f600081e3015e2e9409e41e3800203b409e4147833630e209ec00100862a1c06c8a9c8003051c00084e305b100f61d283ca8003051c5b2804300022bac574832715dd00065b2814707a20b5c01e80010876010c02080370a8610b421581e3078215a41fa85350ada04f45888aff15862c2c1ba81e70136115431382110df60bc42e7413d96ca051c1e8803d0a86000421d804305ae10ac21683c107ea14d42b68569079e078c1fb804106e2114409e832708aa2b0458484930dfd04f60208037158e2c6424986ff0e2a18a409e824c8adb022404384d68ad3010c2aeca9b153e0c9c54e44858876185423042d7800210ec16b814705b30b642a44451950a0f661938a8887a319e453842d9801e001428b8515019a274a16bc4e308c109464ea8a85064e1854544414784a20b5c021814713f6152216bc2d7066a094427183d885af09445b280431832010c0708bd684a30cbc1958b6504a227e430a8b9084a30cbc1958b6516f60b620f1c12b026229e2093c5dd0b4208c201ec00108760b5c128803d03c60f4422e812687a310ec6c8845d190d078e021843b1b222c2c5868a8708a20f4422e86ec807b010c0f1803d090a0ce40cf8ca2890b010c62f42518aba121419882508abb010c020855d144e18522aec2d7090a010c2ae8d5b14622d822aec19f0909094619582510c29131e4f38548890b2dec000843b1b22010c5368a5b14e60f5c1948a6b190e0104531804314da004c002839709ba0c1c53b84af09090b5e16b84e90086131c2ae8b9506722e4a2aec331065e2e62263c0430ad229b2242c4930de1115e1978cb887cf0ce465942d784d2351a0f0ca41066a28e2093c43b1b222a8458a8a8b08aa0f5c3764001824e078400082d687b705ac1b6c23106d3198c24142d786560cc4128861503c509460018a3c83c70cc4195832f14922d8466541e18002049c02181e103c60ce40748bde83c7010c6678a43066a2d8466441e1824e00040218c5f024e0cdc0f0804314721852093c0010086049c0f18b0d16160ccc57f804313c62d820f1c1e313ce2c541938b611609078e1968329160627945b041278002049c0f0c0030c29049e30a804313ce278c19489e0820f16fc1a040038026001428a8513061100060f082d70002116c4f4861480030b5c0008013000a041c0018b17064e0944583400380020b5c0838003064e049c0208013000a09445604127824e051e1348548824f0da41b68a851536049c1ed8ad303c613642e284e516122c040a38ada87b7021c00884c503710db61e2865684d3003c00285170a2a0332001c2d713ca1524261810705ae00040f08aef04d20f1458183c1083a150c5448041158e022403b8013000a0f6c061823900da2acc52c80290286000c1a68b128007011c16a803706da0d44369834501a2000a1edc00f000a031c1ed83e708620474589835114b10f9e0448013069a10e21edc6dd0a9e1b7a134c54313ca003c00280cd0852152411a83e707c2195c2878b03090a130c2e386d105e21ba2083c2d70086041c5854189832e2b72083c2d700862bac2a181e1161e10fc0c482d700862a1c0008aeb03c22c3c54e809b0a8610fc214826901a203541ed868b020e1ac409c863901860a7a083c043150e049c0208ac315d6) (ReplayFast.packedGroup 6 0xbc30242818502153c3fc4ad999ce2b62277c22300410ede27783b697a32bcc60b8bd096fb22ac1588864930b090c120821b05390ff61fe8b7d130933a634a8241043a0082431c863099e2182673c1a5032e2afa62dc0c3048530ce6748ce696bf14e41d782230a1d103e200802101760f22205c40b07f3103c1fc428196be0a04619884496bf249c14387fa85030a045af484b855a0abc425440b92ae265c20589be881f104420689468807103c2014ad998b607ac56c47f985061fe268ec28904ee219268dc89f0562216267dc2af055a214a67bc54f0d9902a605480ab0a1d33c610a8213109925fe04282bf04c51976143865c840f018c10381da91e723cc2098cf091e725fc203893891bb23742098cf691bb23cc20388dc99cf339c47e4ce9882a33a267bc3ff11bd33c61ff894299d31024479497d92fa104c1ff894099cf0ffc4834cd1872e119249ac415083624d24bec97d080e24da5ecc36904512f5e13d87e4950b2f64542832f17ad333623586e08c9300043244cb980f601e41604cb78f9a05ac41e4ca585ba0c8225dc46b09751b2e00086ca992314ec30741ef83de0b02647c6130a7931ce17b8c729917011455a4c838aa61eaa595c0b5165531d63cd85530fa523a64ab855311d131ce179892a98d70bc432a4c6780021a8260ccc1904511c2e0b5870b0d85319667682d098bf14d4287848588ea121262acb130041310617c83ca987700d41838c35803e05e2619c27d124d30c60228aaa8ff30a243fc4c2d89860d9260fc16b17f9306633186c289f30bdc1d084f90ad9302e27282d0974b01145d28654980f17042f74bfd82d21e0a5f8c2f312bd2fbe02b812097db11ac25e4be38b2a17c25eec16b0d1915d62cc8574979b061c24b4bbf82d629125d2c5ef0b820d025cac2e906491a6634c848294db02d45364b8f896a1722201c417080624ba49dc41307fe24ea5bec417126d2dee1a182ed06bd2a3e1098163151d2dd621d83ec93f302d44fc499b86fe0d324c3c2ef19cd251625789b88cbb09ec14587d487fb103c209894487f310644c3424d8002197209ec13d07f21064126897c827b04f41fe899a827b04f44bc43fd87fa104449d499b928a0fec4cd4b65979e2bc406d8b8c96c310ac1e34b5f85161fea5acc513177d2cd60288d52966713043044b3182c608a2597c3a5083e0f1a417c53b0dfd18e631c882e964f007400680c6962714dc23b850e8207011408144818b3616e41178b1309012c660198306962f23c402c879c96270bb405783ca962319cc1184b0f874e00d401883ca835715fc0d54b0989861822583c54318812c064c087210f712b7e2628d6895ab13340fe84ea95a70e841798b2509f313e42f74ab18aaa26ca547c26f045127de4fb8736951315444a246f188621bc253bc035061129d617b8d768dff34742a786fe94df01f4047820e94db36a41de47038e0617ba535c2f708f52046409854f102129762ce85ed0db11af600086bc948b084c1144a378a6e099a37bc5c50ded27ee235867293f336a42e349f78a9e1cd24ddc7d30aa21f124b3c2f31259248e2a9883886af01641ab44318aaa10c2485c54f107123be0b58059039d17162aa85c49087259c2a889768fe727242a889b08e2b00b4036470b8cc608ba37ec6fd0cf3155c33c47098bde17c42d085db0e1208ba1bbc37708b91c2627b83ba8e07176c1de45c98b9215442aa89968dff15444dd46fd8ee6154c3a246fb91de154c4bb46f78ee615443b246f1908a154441846ed82d21b62374c2e506fa0d32372c5590aa21ae2307c6e50aa6183a372c8ff0aae265a36fc9230aa6346a36dc6db0dbb15542ab854f12251b6e36d85530ab226fa36dc9270aa2244236bc6d703cb155c0f246d7908a154c3fc46d3803a003406646d1801a05ea364ccfb1a791a662ed85ee8d2f184c2cc85d7045613dc1dc468b8a862a5a343c0d519ed19e62a787468cd30e4c1c084ea8ccf199c2a985591365199e48d8551121519462a9855711b5193e4568551114519366b38cfb1a451916322864b8aa615644c3464591ea154447f46439212154448045cd8b9a20cc2a987f28c7b0bcc67346398aa2210a314c39708c1189e69088428c23233c2a788cc8c1f153c47e45cf8a9e246a2e6c5590aa21fea1fcc40b081a0fe44a045c9930a153c4c345c58a9e1d9a2c6c8310863153c41942eb8a3614843f242d78ff207962a787fa825f04bc0f2425987ee36aa0f5c1a116bd055e0ab8258813f107c639409d813a027c023804d098a13042e281eb02ee2cd20f5c4c1098a17320dcc34d074e0b7c1e5409f813e0274023804b0b8a131426081770b9a2cc204fc5c5098a16341a7809f001600340dc808f0699027e2e284c50b1a0d3c04f801f069a023c0dd409f8b8a13141ba84c1013a011c0dc817d03d617345268b2f033e2cca04ec5c508620bac2e4809f08c2027403d8611098a16341a7804d008e012c260860f00be0b5c6488c8f1816115432685cf0df90b5e03d83750372053c16b460f809a012c038800b005a06e42e68c308b9313142c684c1069e01bc015802d0b9a01345588b7501da2ff2175c5c5086216341a7860f00fa027c1a6801f001a0b7c1758435098a189c038811d07961714260817d0b91183e2c6834f098a3674037800b001a00b4314834d011e)))) (q (q (ReplayFast.packedGroup 6 0x216a5abc16916ae08c2549cbd115262a540cd8c02952706940cb8a9297a32fe4548819f17e92eae2628c6e8013006c004817885ff0bfc1e54b578cc611fa5a7c1690d192a8e26581de81ef2d5c07b8aa3169e03d45404aa381d2037c5334a8d97a22a345d580e715452a3607c80e31519361e282850d04c92c762898d868a9b2c6c58e854d15f9379660a833516192d1e0208de481fb03f45a34ded8992123a6f5c1b31b6137a610989f89bcf102429e425182e2031412040f784a203ac07f80f69bcb05342c04d9587ca06462518d9482b305640c84b2185ba0f420dfc15d037d2c7e255819094972c8452580e1163d332e17383ca89bb1374051458185c21602637c4c30d3d305660a8b05065e332a60ac32706562c525d4c0310191235e46b89d701ce27fa46bc0f901c62752430c86111ae0aac44a4b7d9122246c15588d2909f213c42f82b11149213e15782ad109d214643082af055a21425a3cb47154230540738ba8968f31bc07480ff1741226e5be889a943b217415888a293d703a407a80fb168d26ee5108a1d06a627aa3bdc9bb0a9e1cae2aa87c68e531dec39580b50e511dee05880b30ef5378e288851508c210b26f0c4ad096d37166e28a489bbf00d41854ddb8a22145c104829f0a2e144410482811bb6377650180e11421376e104875f8a22145c14f828113bd1d6e017875e8e671d6c05a87329bb302d405987368eaf0ab4157884c8e97064413547498e921d5c209874a8e93101c1ff874891e723cc2a988dc908f0abc4234dd7910222fc15588fe918f231c44382ab1211375640585530fd9251e6ea88eb0ab2251a6eac5530aa223826e9c00b003e0c226a2c0c31669014e02780531a89071e003801702f507160e381c516dd303e60780e1178d34de6908d3703952b366958d22839307240e1cacd149a070c5284acd838a071c5544abb957612e45664a4f878a0c220e4ca4f154e07245674225803e00741124dd1803a0ec4086c439021a10ca6e7c347088210ca6e6c54f1341372e1978a1e9b9314542144dc78a9e24226e2c32f1485370e41581650efd338e01a8ce306111f0e0b481630f8513d627a82289b830cdc19c8a3a9b7f02dc3a6475f8a26145430147358ebe02d439a49ad8aa626b26dec53704d536ee10a82a783660a9a5e6c52b1799018e03181de84c305a413782130d1906d625681b504c2143a6dcc3e519b906d60fb81b4898f10e426384328c17002c3054071805601c26dbc1f704b606d2650c21d0475094e19a8ca0807f061c10b8252807300e401d803f150d36d632c841d1b6700cc1e34db18562085c1514bcf872e0d7a430c921114e0ac4430418f83ee063a1bcc37906451e1e0b18165106d1dd63ba87df02c61e1a3bac16902ca1dd25e1c19f178503f65e780fd01ca038c57840fd979e2a0407e8a8a979f03ec07c80e1179d31de63b80fb01c22f1263bcdb114fd1a0663b80fb0d0136c60728ae298ef2ad40728a7a84bf06540c8825f02b131b600c830694b7138c232437d81ca296a192c307003a031a127c4c509861ea402c892a84930024124424b842e0a92086c1350219092600e830683e307c4636824f195507c6125824918ed05560aa81f1031d0b961be82e506491d9e0bb8d3b04360a3c018823c8e8f1d9c489813b0e8d1d9e09f81390ecd36be26281d886ef11041bb84329b5b02dc32d417d806a05f26c8c0c31a05316628b8d90976f10041e34b83875e0fc2380c28f1a051bce1478d4a8d8311ac2f685fd1b5a11f2347c15903251a060708bb68cdf052c2aa8c5902961c0421e866f0d1e0a0c000467d820a349a335c14b0d620fb429886b7087a1a9a330c14b0aaa1a040a5867d0cd619841f6843d0cdd19f6340814b0cfa000436083ed0d1f1afc21e86cc8cfb1a040a5868f0de614cc137867c8de71c8c21e86f28e03052c347c3ed170519f633e843d0d1d1a0629886810d832e0c0a546818aaa052a332c2150abd052e0a580010d81052e340814b0e02178c3324dad97da057c0d881d89b57145428783c10481199614186648d0309dc3404d93803e364a6d4c7591a51369e1f88d539aa60fba35ac5530d69365e09b82be889310cc21c8449026a0242634c033019910d66d184350041226e44d8926840731a40cd8ae683bb07740ef8203037d30c60ba8c309b23086c15a4d7b8a9e155c20d88ea839706cc0e540cf887e033a6bbc0450679205e0d98d21102e12f26b5c43f08bd29ce17d83a90795015602a8a7280eb01d4040820e968b0eb45a24d4d83660a8a2c1c1ff035d022e045858296d718346a64b65829e06f25abc25116c91f8e13b82830fc5094612880f301ba2a2a539c2df0041000e0018b6b14e603845ab4d69830e260a001cce700062a2a673c0d901b62a820f9c1f3037d0ff6205854f07f9325e673878098e32bc464b819f18e1359e1cb8d7c9ab707dc0c844d783f6135a6a9c383063d226e46d82ab1135328e5708c9f0656328a21ac3b3021610d44cd8438886b10cc21a834d0216337a67dc109086930c666a897f1861323629b84ef0a1d2df667d8b7c986302e411e4847855a211a615c8ad0366249256cc163186107ae56c8aab03d630aa624cc9b1892070c6464d2182c6348a673c7e90366210260bc0b9004125fe10e821f004113be11084ee8ff30104043897e8c0b) (ReplayFast.packedGroup 6 0xcac6104001800209b400888d7001f351c168400580b20742000c001000a33dc365400580020224002863b186d001600986bd00021afc1d08625011200440218041006e0ffc00285e30cee03542968bbd17962a0407780af0c121bac16586570baa2e841548bc90b46177c0a4809705aa009437a83dd04320dc409581850ad500160078005019a03ba044c01300020044149829501121afc35e86771bd20932044c5310086004c044842107e20e7c0028011001e0a54066829300021af433b824d042602d4115859f0bb612cc1dc86c5030e2d22044c011052a010c1f6866f0cc210ec1d683f4802714442a4808900262d745a58d831ade108c5ba409f87fe3392043c50d0791021606183ca802302140088543058101de5498c7701f60394340819714f90046042826d0002004460980771542000c604809f03362ffa03bc14b010a09b412c8419190e14c436540119a7200443af8d5100ed004603b8085002207c410780db09921abc0438b84899301dc020819f14563542107c04117862f120f8c077008203a40f8819f140235420f8c0e901ea021400886af169a021e11c8d5d09920a7a03bc08504da07c40438077041e19240ff8c77152a2e7c0748c0c8d5f010435780e9187a066c63146af80822ec4355c19b1775027e042800f0472206404f829e8d4f14341e546a594f2037c52f46a180d22a8a264c4c90c1119d606183cb0a1a08f2042c08505831c8c0f840858ff207c40438085058219d425986a1055e1a92350c6a100821c1c36246a58d9a1a8613a80008ceb19dc000828903e1027e04f866e8cd70674554452f8a5e1512123c4c51b4907c60f8854f0d6d07c65c38087010a010c02086b118ce1a84335863b0d4e1a94297853305821abc33a831503e22f4c1238bc08d4b2e1c358866b0c761a9c3508043002600142a28423096a12cc35283090d561abc02282f3062a2bfa335cc670d622e1c02180410cd60fb421d82770cea178c2b783f50cdd2ff60d28ac8970f09b46334b51806a355a2fac4690be92ac603e806e94d3153c55847c38f86370a4b5c4b91929217e2ca81ca8723153c3e3405d80ba0e422b3c07f057d146e28f851a80bb159c02e43b388020f2a1d8c3b307620082145c96b111e0a2c42f496b84f209d448c45f58bda16fc2fa847f067a066c24c40dd92d62b9c06e8a6892d7036c0738b8681e72d445e380f3150502b609980ac92b724a44ad82f312d52f3e234816908fd2d8e683853c949705945fe41c5838a292a52ecd2b035d0d7e17b870314d501ae1b0806b06bd25e60b48a5d12f106e659381b88dc311a43704b2f9be212b24bcc27d16c5040e09d8283020515d625a8531074a107c597897904d20be46a94103816234a42ba841702052df642388b89627001c63647238aa6155c3914b0f94d203a45a847619bb21d84058881e9617361c0fb856e96071fac3a080b7117d180e01a848d0c0520761d283c6893b127466b47358e6a02cc058881c949f10746b5464f8c9e154c2ac88ce949b142c26e4987842a2d3a4bec28905061fd239ec13f02721cf24bcc53107e1221e21f8460909f213c5be41bf8a0e140428681be8a37148428d888686930d246e8493b89862f3a498c2091b5d24be1d28db4908300646c94449875a11220eec4c503b920ee1138c1e906b037c67347858f0a25f2110c221162519a62618668904b0b74665445199ba11441b047a7806233f22b7c5050add0ca63d38c1506620cb41948b028f4f1e9c412833706662c2a412ccc706722bfa3d3c7a719911bbe3778cb29037030405d8484901f07dc0ca433b980e0cea295c52b007d201e2c881d08c73041421c4107820e18e2313c2170de9028605082ca81a7132c6aa40d181a603442b545e182ca2932083cd311082189c40788070bc2118422f838907ee10842118045104a206c1778987020e1762313c5e10c51158e29e85630de91786313843f09662094497842310360e8440383f7087620ec68285e10bae12d431e8834925f201c49784b5106924be412892f19a2203a497c4b310760c5423482f10dc217bc2e084071aed1e9e6f28cce82a30e9c58781508f430c0c184802f06c11e7e6078ae68f1714d41f8444b889633ea3c2c41b081210544974403880624ec498840712f11de61e28df48dc700cc5274225844a0ba2347c215045d095612a8779096a12cc3d281690f4e0a0c05784f594ba08c212ac6e304a91376132826703ee056212ac4dd04aa1e8431d84f484ab1e143c582170d1e1e7c05783a10a5a08ec283854507ee12d425987a50f4e11a412a4abf980a2ef40708abe8dc70a446a5468f99061e3c14a86f30f4608ec68487850782141c3d080d50f0a144425987a70d1e1b8a5f4c3070a820b823d1c29517d113d627a87a297d308ec283854489eb15443d544dd852a0e1e641878e84d30e946b983c700660c1c16e83f083f705ac2f4859909ea11f2028c387026e04840fd826917d2014467684dc84d304941348cea83f707ec6cb4be997d2336a5ecc21517b137d601986d3061137ce144827710ad37c6174831c8fff002c00d80c88ffb1ff417b87fe9bdf00cc6a048198472363a399c733016602c440c4c6f85560ac44754c59824200ac08f4c558436316462a4c03898a35525fcc2e906412c460b48b1097eb15544b44bd19096)) (q (ReplayFast.packedGroup 6 0x6fa015c02b0ac9082e0b48a44805700ac3a741dd845213c429e41d98cea351417d84c680572e5c2ab802a80db067c649402b8a4214ec015828b0a7a184c2d6806d0e9a246a0dfcc5b01862d4433a406d848e1972015c5570056148413d853d0c2617a42fc8b2916460bb42aa806d037e24b449d83431ac6153c42041bf8a4209ec29e86130bd22ca429d829d0aaa01b459182ed077a09cc0df839712763374377832706562bba0dfc273199a05943c8406d82ca1e52015c65d1036148429d829d04f614f430985e91652057c4c2823b043a077401581bf07ba01b20dfc4c500f6082c0df81d89037155c32e85210a760a7413d853d048e184c2f485ad103524b60b2879306e21e4240dcb2902be316c29d881b164a00fa32ec5570cba173c290853d0c2617a42cc892d098a2ca46aa81690f4e2c943f7492d925a1e5c54787f4925b2ca4495c16902ca1dda47dc0b30e0523c6058823090df153c47843198a6a0e9420e831890c30b9c1e342a78a1a0a9a2bbc4c30aed1c5e53487f2875735141d540ab878602aa33cc397185919be1d48c4081a300ec0684625850a2c42298c5170c49054628a8150898f14c440e434d8a9e19e2053c4c7069a0234053866e861700cc18545678102159a1d6cda3075a1922153c21d049e0bfc296410980f2042210bc217054d07560ea87169037206c47f485f978e03a4573485190a22182423c4151319004e00f801d001a05e4009484198561e72206c88d081a220240ec23b048602fc29642c380f601e403e82c30bc5206e3c9889f1bd623ea3fcc23b047a00245d443b3843a0eca3a7c5570a9e219a0edc1db03b1169e18082fb00410eae0618a73010e0f241d583ec8633169c18c83f08e9b1e5c48b8deb11491c8e0828bee8e2b119430281248e27154c4a1470b8a9e1554446470781520322018c02d00620492237c2fb08dd02ae0558c6888df11bc180827e8cf3155c58b86788887110c23043998a72369a0edc71503b50e4e1cc83930121173e2ab85ce8deb007c006817882b3361c0ac466f89a20dfc263410982121a7a225c3ad0895131e1d384c68c4f1dac3e5805912dd18862aa87c28bd714541d3850e84ff145413f85c68833003420c424f818a093a226c44d026a10e2045cddb0115169e49785a68bcb36cc1e445d7925e10742d3c3071039158e20d89428a4f0a3c6c8424f817a0082115c2b9012100fe139895710de158c01f8a89116e085c4ab82b10a4e252c1158c03149e1ea44a080d5049e202413885eb177d093e45b822b0e9a300c3d483a71b4a093c4a981b31b6216c42c885fd0e46073a115c74d042e0ac449b85a7101208ac2eb87a90cde08bc2cb85ab1a7a06cc4a945d78b4e202413885a71012085c1588dad0b2e16ac69e81b11262057c34689528b4f145c6a1824712561ea44a981b308d636c42d785b914d500fe13989571512158c13988b712ae252c099803f05350ee62d58d3c807f21bc4a9846b04da085c15885270bae16bc2d385e50c4e00fc1cf8941129e356421f85350c520ee22ebc9531a3236c408281b10366047c3d482391261158e4748273851a153c13943bd883a2072139c70704e60ef43108563129a148460187ab191e17a40898954877b24e44a684150e9e24e42908c8f0b32175c6d6880b0a2e02cc1de82f71a8624b2139c28d04e504ce16882cb0b161c4c09b813308c218a40908c591af909ce139835f8a9e1882139c7a70ff21c1c2a788b9129a25541af82a904e6158e2048a4f12850d7e1668d3303fa1eac0b282c084e7085c4aa8563101609cc4a18659083a207405782ed0e16300c3d54273842e035437a82730b4a02bc1af45638a4235842b189428ff31c1c2a785211172253449c84150ff2202c0b48b628ff30dc4044892c8f4f153c2ab88ea8e47057c6b1869506860432383c54f10e1117e2a7894c81432fac050845e8dd71bac42b86eb18de2272375cb7d0556211c43841b98372266a0aec15d03791b3617483168aef08342bb4639868618e2365c4090a3e1b160588da88bef179c2fb8bec8d7f06cc6b146b78796052c1d583a902e205b401046818d021adc5ff80e917351af60b1816510051ade3408a908d6308545ee46af9afa1192353c0c3010e0f341e48035165919f60b58bd88cdf19bc40446778a121434597466f82d61ea21d9c7ff0481000600083b2876300041d8466180021e9a32bc0011035028600080a0890b000424246498002317a312c00118a9178e0008cee8b0300042c045c7800232322b6c0011ae115ae0008bb6886b000421a44498002112202ac00100a914c60008c30881f0004207452d800225fa277c00119d1132600084ee88770004632441980022102200c0011a690ffe0008cda87eb000467643ed80023352048c00101210086000802084ff000420041278b8e09fc09343dd89963692152c2a50ad90ee637483f486e329d4647435f8b5a19f408f42d583522b02160cb29054b217c2f8425985520a92126c93718e6252a115cdbf126d086600080bf182d083e1958c7c83e308543444185842608b20a5c6a70481052606186a71ad9021e06180871ad904ae0cb89da81f72a5c579845515dd03365638ab3032e2b82044c4c31b49010e04382408083038406c89d2806f1054059835e804b2de4532819b16dd004e06482408023) (q (ReplayFast.packedGroup 6 0x2d9c1958b68831f03b40708b5306562d5202acb9700a902b6530819714c5015628b8d430a2e01540db8295051e000405683b3007e0c0c0c7861508c20f9422b41b780aa052e52d8da4815b0154000841d19a201540008295063212da02ac089052a093c0888253085a0bf41278241059a02b4147821d031e0a5412983f70a16141c000803f02960bb46d28a93148a0154123830f005e06dc6bb81c90aaa154426341c98b7a17a40e485c7136231ac3e241c983920e4202ac241043a087c02a8da082970a54129842d049e052a129c295049e094c12fc3fd0005094e6bc824f852a094c21680c50d2a00041d282350222093a129c28f04a60ecc0c7829507fa08da129c0c50d2a00041d2823502220a54127c5170c9204320fbc1f704bd04365cb84b6810f2f945ed8a8a80030434043824f096a04340008087049e094c584830284a70a546a28c5b04f6361461d424f800210a40618125172e00bc33d830705ba2e5c28b824f1aa230ea127cb9701860494017830705c61c04305818f1ada141c5228d5482df030c1814087821a00045cb824f0186021c0b783c8849f2e5c086817581120c0a086c001021a05d41278295096619d46c5837908c2109a127ccdd000210a42158d4501860524412893b0d6e04940188ab1063905d60868517000205d414a84b30cea109c16882cb0aca139c23081371a1905d60008429172e3514061814907961adc28285090062369469d8a44825f117c4a5410d825e369427282c902ea0434259871b0b6904360ba812f1b4a13941648247172e04341298d03049d094e0ba812f0002369427282c9021a091c5cb80bf13a6093e37a897e82eb04bc00086750142369427285170c2a091c5cb810d02ea12cc38d85730f2105d61948767007d04be0868517058a0a3c14a8239172e0f3425b878509223694123861509ca136437a803f16ca0ca4255831d12d60e0c25d812f033e094a086c5170002052437987a30f0a2e5c6d2861509ca00fc009c329096e12ac11b4001935e0444009810d04720004127416f875200d433d8306800305bc24681750001093e0098c03002604345158013135e043411c8295051e145c1e583cd1b4a1854127814d031d093e26c842b0a12141425b8a450cee0e0c230410d849e12c408689af052a0a3c01f424f821a26bc0888295051e004c01f8473049d043600989af052a11c40868247172e19ec349841b0cba011420389610ec6267c02c85e0821b11c400989af051e1a5414a8485078a0efc25882410a0e142c10e8da5091e3374086448f831e2912242c4710026121433d8b970c15121623880130d2a26bc08885a7002626bc088850d08e21a5414a8517096e17946d283c90042139411a82e1095208da238c51708e2004c4d78485052a185410e8473096e11dc6d28dab09ca12a4253845688e71304239848e890b11c44d7801f051e145c6d2861509ca0ca418e84bb059911c64d782950026044412784b70a1a1a5428b814b018a08d42428d55096e1394271881b0a1e12a422bc20f08ae1e540cb852c849f1304247850b08e2093a22bc14708ae067c1978c9e8a1b14341d4824f849e090222bc32b028d0f9e1f3845693a734ec4e94a4589b237821a5c34b012128ae33d8c3a8ddf1dcc17c43d9950a1bbc1ec4a0189ca35523b3c76713a724b425b43d987b22a1a494c49312511dce107819d0ee614b656e8ca3064e2b6a279c52d09e518d603d8079041a18d222bccb508ae2bc23c8c4030f21063e696818f059908de11b8acb156a067c61e423798c62ff46174013972e25bc4d7829508521e1412382370de612dc01f8a0100260b3414a84290f0a08dc37985170652129c25d89d31be128064d7829508521e141238a010027000c11a803300260c22500c9af052a0b1c2148785046e0ecc3798d2d09be00fc12381bd12de0b1400184b708520ca4253878512d6124428b82351be20e0c0978c2703360cd462749d3846a000a4dfc033061126be168899b89ca36924bfc4bb063925be28b861484a7094c653423792de0a5411b87850852000a4b7c0ef046f08e411b858b0ff212d421480fc92d72b2463f8335190924de24689368b6b12ec19142fb8b6a06740cf82fa8b6b16d4644896b193116d60d085b48f2331c43c8819d03422b8a3c8cac90352318a107c20f0f2124de61a83088a9b007400680c8825f2b5c5648a8b15fa1534097492d843628da40dc4a705d2337c6f847bf8352069c0d08c288f2b2abc559832715591e465638ac1064e2b0a2dac5b515ca12e456747738342083e1078335065e31ea107c20f19011d3e5298a59064e2952341cc570d0631823a6cadb064e2b72381cabb15891bbe19a832b17bd1a2e4d785511385197620387be8bf30e0c6af4111851e04422e3c7b5039301140e444b18912369217cc6ef09622e24577427b878a0be413d43e787ce2bbc1968aea87cf0cc41f34565852a1bcc10d8533056e366413344f3849e08f2277c2f30e062c92263c9bf02761dca258c4b1064e2ba225dc08f1a2110063458aa0876b17a42fc8b2316f612ea15ac2b5090a171a180c4f30775018e23684cf1799014e029840100c6024217eca7302960c0427742fb95da2bd425c8ad0854f0bf46ba428b880a2b4a13dc2a7047909ce20a8c9083b30ed4591402b9af6155c01541bf83b2) (ReplayFast.packedGroup 6 0xa1e143882e861b11e425b4287861a0254083854f19a20fdc20e851b050e14f430981fb0f1a1b2c3e043478a5a2202186c54f020e1d7444c85210cb6168430d89350a790a1e39787370e82146c0b58b628453132c10483970451045e1cb8443022e130c2bb84eb00d60d1c1fa409588f200ac0008095050e0db404a830d02be0dc4109854f0d1a25d21b8c54f10ed0db604a854f102502562a780950a9e0dc4186836d0777300c0bb417d8c1605f21b8c54f061a05dc60182eb103e0dc44058411103d0c361ef8b970b9e0a34186434d85ee0eea186c30d07be155c437430d87be14ec273847d0dbe2c8c2f8859507be091c2a78557069a2104186879c89cf155c1ef854f0ff605a42a788ad17b211f617887a6850f0a1414344098aaa20ca202c2f112650f7e1468036864b0f242f28325078d049e05a812686ff12cc2ba424f8032093a105c26f041506e61bf81b887570eac35343b78aaa04421afc32b147906f62a78760806f06f42a78037172e29a40e1c1690a760edc10a868d0dfd06f60de8037044e0d7a0dec1c3180606f42a7803707be1d544af8975016e11ac31243df82d2089c1ef899508d61d8431243df844e0bdc24185f10b4214320dec54f006e070c5cb8c0303790ede2aa88ce86db0db40b4821f17b10db61138b03117e05a417b836c806f000429d86f1006e0d7e5cb81c30a761314104858b1a660a6c15b82b900a612dc269839509d508a656f84cd0d8100de2a788130e6e2e5c41c81c3006e300c40f41c387be1bcc0e1854f076e142441d835f0f6e07ec309855512d210142f885a1045208c427880af0a7a19642048962880b2ca44ba435f8a12070c2a7883b080a1cac2aa835f0be2168469188ce86bf31ac1af44058a9e070c284883b07be1bcc1db840509ce07ec309847d0be21684114823109e202bc29e83f70e2a0f3223ec48308fa0bb427683bd09b214f2273c83b09ce17c42d08d230f1910161ef86f30386153c1db8509107614d40fd8613080a17c42d08229046213c4057853d0cb21362202cb29090611f417684ed077a101429e453590761cbc27385f10b4223c2273c4e7090514261ef86f30a761bc42a783df0de6204c3c181c3076e14242f6861710160bc420d853d174a147c1c48829083a1192284ca4b09e72ca408343b789e620ec1db895f0a1217c42d080b5046114264b38482876f13cc41d83b703f6184c28485f10b4208a427884450a790ede3dd82f7076e120a296c41508e514363b082308a13087c32a44f3903e1e0c40982f70caa0ede2f785db082a0bdc1db837083872e5c1ef854f0de620e40e187cb02c6271c4698d21036616743268591020a2fbc0e741bd931a211c0de41c3972e0f7c379854f09e6189c3b587cb1072058c03880b1046216742c881d1039e07f40e18045129901c634980711ae913ce3b58839131a211c23943df80020f7c29d829b14020b42273c2f10f550f7e0008b970a9e14ec1ef8a4b0536115e1688a1b1a8d0f7e41c88910f96263422b84111299087e17b82f112710446088821e87470c5468283df07460342202c54f135610144aa44d98812158a263c54f1a2912ee2a788fe8963023c2d444a7828e0624557448f8a122932242c41b06bd11c60538d74837b02d4238415b82fe0dd40de815b1b790e661d28d73164e0e62239c0b708e31be434b853c88bf201c2ce44578a421d64547428784f21f62053cb27014d02561438bd680bb025402e444b85f61bac18a8850889329bc2754447872e221a222c41b082a24e201bc037082a13b41b84203840630fa1d8c3b10a6110ae24f8706884f086c1204189828e062456141d58bee2ca2016c02d03a9014e262805287b316942f4867e87ab064c2b98ca084a3094411d816d09e50876651821d0e990bf618a82fc849b03ac12640f381e6271218cc0bd018a145c01082e106310efe1de860e85570aac3ab8a1c81f303e41df813f0ec90efe07c874480230f5419a8010875b0f141a54391983a309419a8aa0869715344df4319818a15aa079c8d103661f2206ec0dd01e50bf623484950d8e11f2155c8cf12260aac44642fb918e2f44158884b114104ee48f8553139d03ae075813b13150b8e2a989c88587375c68d82ad055e2122129c55311c504ee17782f312d903ae17882f312b9039e07380eb10bd03fe129899081f304ec09c891081cf2f5457e80e7195903ae07580ff1505038e3cf82c301f2038c54142c39746039c54c427b9086153c5fa425f8aa226da129c5511305093e225834b0891087e4c082ef12c9044617882f312b1021617d86830d2206a43814055891a12da009c32b18a100064cd82d10112266c5cb805500020c0c0618111051e091c09282c31b39000602a8013052a0004042842d12de221a042c3a50109004e14a896f096e000402a86d508ca0ff41478517043e128c56f803f002608cc00480310759087e14a828f065200fa0a5c447088a0fd202ac99b011201540a5848b1b49052e14a828f007e015428b821f0296185400082390cb20c0c23083e5031d052e0a5821f972e015411c8295043e10b412f421f80020a5425b853500aa08cc0888517043e09243058580843f00041d2805504720f2a0dbc68517220cac5c9418f87b2087c06d818f036d087e2ae80d90391087619a832f193907263198a70836f))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec03a829f01820f1430a830705ba0f9c3d340758176030c28a807480ef030c33d836d014611e429d807700fe0eec01b407f878e0ea406080c3053e15bc0c5840f00fe06a203bc0c106da028c03b80c30a7611e433d83c101060a7c28a822102f61854064818d163e0be43d340c98a2a030c29d829f0a9213940f540838182030c0518037038e05dc130817b029e195c2628adf031612b410386230bae187203bc51506da02ec1e080c30cf611e429d807501860a7c1e08077010618341ef40838032134c26a80c10a2a020c5b0801f049d020e048854909b62eac09a846080ef2fac05d80c1099200840c58a3680eb028c01b8053838e0a1a021c04300a601d40cb818907a629f203acaaf07a629ea029c147034a067c5d64003800627ac029883501e229e2029c9eb06fa297a021c1d907a62ec43558a7e805b01dc11b400780020a742598001053a150c0168001000e2cd411c8d4500fe020400b81930106014c03a82370762100a003c02d00020a741508015000e03242a181a2805b000414e830d008608e4584802d180630ec6ba402d80020a742a1804300020a74584830d060608cc28b80f500020c3415d86eb00860a745848303046615cc28b854117f20e8c2018cbd15fa31e4660819f193600b427484df1686330c66283531251010e000829d0a8625bc000815500860a74186816f01be000a0b7c517046a03141318b0917d1037e15d80df080e0bea0aac30d00020a7458483030086150c28b8615034e0ca20a4cd8b06f2118a07ac61504c5010e1238149061a05d40aa8001053a150c02140df961e03d406f8a8282ab05241868001053a0554584816e82ab052411a830d00020a741d6834b1612182c2a083188293000414e854300020a741ce814902aa09040ab80010c1213941c74155873a0524000829d04aa0ec420183b5000205540f6880f0dd631221dac5171a8e08da1d8c001053a0e8e52d8608873b360c1d981930002145c6a3838f91e608da186c001096a0a7215fc07b0739098e194854117f107660c48c388347000c46e89eb0e9204e435240a3834612bc05181d9034612cc13141a3834607645cb82be85cb000436d42bf814609b40f38263851a0a2448c41e7843614cc0f38d4a83b300040d14085810a24920dec1bd0e6906a658582be83470a345cb81a3014625f20d1c0a30352068a0d3cd8b05ca0c84173843283470a0c41b4171872630b205cc1a3034d028e13184790172005c003826d051a028c6a581790e4e197c35a40b9861a14dc131847904da05c46a58d03017202fc0ec816d076105c6186838f076a09b4131821b0a6e340c6a58171074628da1dac263071e09b410d830d1a06145c20c8250871f098c10d847904da0e3c3fc43a38a2e10aa1c7c30d04c6086c23c826d1a06352c51b80c51a750c36051830c87171c2424142fd931e02dc3b6426381460a04136858b051a028c141878102ca0a0413687e9020e0ed4168418385062022051c53308f209b40c185450846028c2598262814736140c1826d0a66151421181a901460e3c17984b307ee18ec27886550bde17041448283008a0bf41c5831506790e3e14484e684c7086c131847d02da352a051c2830145060e6c2818281470a243f7406780ce028a1c5c2890fe10bf614187f685eb18f42fa85d884c7086c0ec84cb047e079e13382bd04c9076610d81d88307098c0d4853304da14242a284b303060bd414483f708f2238447a890d03ce0bcc36c88fb0e850bd613682891a1212cc470890d1202244c29482fd099e243a0c1c50904da060c10d84790ff2079e10d853303b3352c68180bf1a76099a0c1c1a90ab2251c0d4826304da3424299854507ee12cc2a880450dca076449089090bce17bc2348529062a177c2f985c105fa0cf419f849905ea0e3c1c5845303ce060c1d1450983520a0c2e644f185120a0c3bb44e785061fb2131c26d02be352c0d4847904c5132e3ff847d84ca356c1334263925615643e141a98a2209b400741598a6614440ac8262834f2dbc0d48a608347068c0d38a64833306643df866b154906660d18199034e2af2239cb2710490746058872c839316742cb85910b5607443918d26836f06dc0e4445185e6203221ac5e90db10cee178833b0dc110564d6890686c7337422883628823312c626832f0f29087e10f8bf0880b11e44ad82f7080910362618393012219a4035440984be273a1efc4a504c50ed60fe82c0849f093c21a42bf857e361a1b6c1c300550d7e36e81c380020a340e1428784c219820e1c2870a76153c0e186f0868f284450180e113bd0bae1af8a42850f0254099c53b053604ca130c01f0da108a60bb8036812b0a3404a41d992421c843ce409580560004143809503b2098438541d98a9e025420441d58c72358a04ac09503b2145466981d5050e153c13087890d6221520eac095050e153c3c184c3072e1fac0d98a4b05822b540ea41d984520a1c29d82eb0b92153c1b681d90b890bae218822985d608a4143854f04c22202175c229050e153c17582610e750bae2a781d9068d08a62a7881f012a0a1c17583b50452185c32043b5882a0e5c261853d0c26045c26683b483b3084c290846b1b5a11cc2ce85970bda07642af43718f860752143c095050e132c6aa81070a9e2654296877086db1cec20684731101) (ReplayFast.packedGroup 6 0x151428283c8816702bc2a2850507922c2425a8cff016a21f4434852f10fe2d6c43c8873067605fc05080b30e710a1e1fd82f305e9016e050805a8167151428380af047a33fc059405b8aa2016a142c473063909f62a9890482c7058c3de40ad8a9e1362012c025015a06940cf8b6c83ab09dc0ea417382e608ea067c187019d06861c88a9f066e306a0cec19d15b6068462e419d833a0b520d4c0a30352221213ac5510415033e0ff8165019d094e1ea8abe823705a41188b570236167a0e5c29103cd04fe13e813e825f140c09741b1814637ca097c4fd091d04b601a8936822b154c42b40f181e2028c436811504de200a08ac0f1014621b4000827511c503c6459894d01e2200c000825281e304bc288811510da03c44718293001d0456113894d056203c447181cb0b2e348c0af812d0b4a16b469e81b112620452096c12d1299072e12285a3039504b6096812e839704bc4a6886d025b051c2598948822b1af43d240938b1a016e6c2805b105a10c4259883080b710c4418805b096a20aa02dc479020e1dfc41984cf00b6082a031c7210d8e018a02dc1b306e1009e0b5846b042a06cc691864d183216742cb80270b2217f42d585dd039612f425f8d3d012604541a881e906de04b402d4279842a05ac691859d0b2e17f42d5862d0a963532131ca5d1a4508b60b484830cc608b212ccb8b0a862e62105c611096a184458482630fce096442688b11192082c45d425984b2233445888c911760bc413187e7014605a424185ef0b8212cc465864f19fe0a4c1fb8b2b008a05fc19e8d09062a2302105c2f102d20da41054263850a09e42598262850b000414242798146000445188b1052209e46c8873d008a2a5a13cc29111622324051817f05e6011457482910a66086c28b8def0d7608fa131c8cb096a232413182790fcd0a164518557119909e600088a30aa6233a131c84d19e209bc5f3425f82d210d212cc54f119d0956118868f0146214a127c0a3038602ea123c527038505c6051810704de225a03cc46d102d01b60368ae680c301ec03c806102e108ce52587cb02c620e2117c1f5000202ea10bc0a305122162102c0a30512219a0fac0a3051a1f8a059c0b301621f6a0f9cb0916660c0a0eac187157d074e272860883730a0c13b82890fa906ae13680fc82ff19142e481ab02fe1ee4149858a835721ec0d5881504de084c0dc8983171e2f9c4c041ab90f606e46b486450b920a541ea81aa837312cc2e441ab84ee2afa0bfc5c9171e07040bf8815035621ec05184b3117a260c6908663160106ae5c7898102fe20540b28a8f0b3a17b425986d9130505fe325800111e905560b2877c829f18840bd40b981722dc45c081a514cd04ee244830282070fa41f186cc819f06ac39040898276022458e84b68113040c0448893000220f41098b97138232dc4e580cf05fa0552067c9cb00022e5c4e080891126033c46a411b8bb60c02081c2330f9a040c4e587cd0b5e08bc46a41038112224c2cd8a8e819f1f340d9883d04260e9c2358cb7090216bc2fd81d5042d022611989cf04be028c46a82150112263c06789f91349033e29c843f0dcd022646a80890a4e20f410a80a3172e27045a789ca811323543b6808912e2000441e8215029e046c2cb85ab0b3e15ec08181050146273c2a889b7019e26944fc898f074e13440dc8438829f1db400080b11079046e08d87cd11aa000441e821501462cc208dc8d5000220f410a808912e21db405180b11a52165c2cf85ab0af6040c0828c03131e2e9c4d280cf0811040e12c811a811323544e5814f0f9a1db4044883d0206028c40b846b05b627020a7c14f1a65040e4e584cd02fe1f340818ade82ff273c46a80a30366058c69185970a960ee20a7c2b70572053c4e588d501461c64261839302fe1f340d981d309d60b1c5178d4283a7080426b838100d505fe15c8719056e0e4c15488d5014636344988adf0122057c1ff838102fe344c044883c82ff041421b414f9396235405187190362053c41e81d305520ae415b817f1a7a0e4c2d785b115be166c2fe84cd1a522fb405782fd054e27020e9c4c3029e20f43b681d3040a07d42758103872e26dc4a7810311a9074e69981ba829f0a3c379814f03a607cc167411b8236016469987cc8467000441e422f842a06cc6dd82a3020a0aa416682cb023e02bc090805704da07f410487cd02c6117c11841f1800223a20f5c0010f4d07666428ca7033e2c520e3c48d060502de05b838a8087010c11b41a9850a1f720d1c26f04f2209a0c6c3c518d106266528379010d01460058d48809f0ffc027805082f705bc3c381690f0105be3c387c882b71b24694415593f608ba07ac0f51002000438988de82a30a440034147856214aa07ac943028e03d209fc1ff027d051e0a384b51279051e0b48147115e05440f8893e82a3250c2a784b31281051e051826f10d504fe0b18d3681eb153c4a040f18aa6253206fc4071915032626c83bd0889030614d8001053902ee051828d1a3902163e1813f010724ac3fa81630f2d01fe0cc81ea80ef0db429b807580ea0db423c853b00ee1c044c28c0302a101de601853b0cf60db4051847902ee00dc14f85150a9e155c495861519d615243d38c4509ca2aac1978c4302b61ba4255808480eb01dc1e1851506da028c061853b08f2)) (q (ReplayFast.packedGroup 6 0x159c2c080210066090200dc00d05ba000410d85690006007400d80b2803b0b742b4821b0002007200cc2dd0ad2086c0008019003b357c04784b1163e09aa00cc2dd0ad2086c00080190037023c258831b0e95006628b849d16bd000e00682dd0ad2086c28b800b002e006c00184770ada054c6c4831f1a9e35043058d6d00fa300c261806a8007006c00b800b05ba15a410d8517000617ac18483ed1a960a445a284288007002c16e85690436145c001850f07860c12006c087003a145c006821b00320b9c15a82e9011b14cc0864087810e000405f84b10436145c081831c810f02744b780bf04b60a4410d85170186023409b831d062e05542318cd9074a0ff40438003047208dc1fe80010ace2dac6f680f9076603fc0708b15160a2c6c22a811081f3086407c40c38ad2086c28b80c30226366c1f741138186000c1f5896f08ba027414883a507fa08e405f825b0002174c11b40c3813a25bc00082911a7e117436d40bf8ad2086c05f8321095609aa05fc09d052202cc18d810c81670c7c10d84ab1b79027604e80b30956353a059c92d1a9d027610d809d01660f4410d8001096e0c7c0b984c1089102ce2b4821b0a2e12cc38d832107c6137204ec4ab146d025617b81690166012e13b804a80a31ff417884508097003c02580010361012e007822f00a2012c0e9819880970004025826d0c7601440d58423042e145c02684b3034e351c0258b97014606743b982f305de0e5c43a40518966028c13683d4809b04b41ee81c68097003c02580010409012e025855101460a2442e404b8002003a024c41314d9011e211802c8063068c0d44015802a155c02880150092012c01880a30a9e19c45cb804702d2193434e4031972e0054026803080a300040184047808e0052026c1c3008f153c3884031802a153c35c40158062005404a804d0c8e2e5c25986ad0bfe35fc5f18720802b013404e8047009607fc00a80510399005609c801480a300542c9857b0092011c08c4015812a005431885530c7d01366c28031812a00c200ac095002a00c635985530e49005604a80150dca1aa42a98704802b361404a86090986013400a860900a210840a88243091600c46ab4051802a18241d58113027602fc28884b300a211946b3800d1a9d02fe092804d809a005406181f2809b182458480bf023a044c02684e5024101360268045008e138c3a7404d809a011c02586e91676295c1ba819f167104860268047167a2d04528832b0dd22cfa089c6a30aa61b3a05fc1211612005405f8609009235f40eb806f0d5e10840a884b3034e072c1ea86ef19721bac0d88bf2813b154c3294095812a1c74000866d172e1c346b286010b6618bc34d409580020056288809d0a91002600a801d04a2002203bc0950a761bdc29d824f0372153c089855500ee26e20dcc1130a7606e412386da837310c40b586890aaa085410541138dba00042a7835f014614ec218816b03f6184c20581a0812b14ec36d80010aaa153c0878095137a044c2f885a10146024c690820a8343028c29e81dd09da19ca0c2c2b70455003e0fa851104da003c0c24189898634920c2c0a3037105560aa8391066606820aac1551535058e0e1871681ff0e3427486a0802710443ca83350025031e07f80c682ab0e4419c81a081f31d1c2a780f881ff00745cb89bf0dc6145429c8b83017a0e641d7822319c103de39881650e51037e69782d081ab07443c0402d896600b205cc48d0d7502ce05984f7045902860508155104102860b4816280a31854194402d8c1213940288b97052a36140bb82cd00a233fc163880f0059016e2bc881880a333fc5ad852f01ee03fc0008051050e1f72028c001096a03fc07b805b0a5e33fc06a8093014236140bb805103aa1f5c3ba80de80a3064c02880b881ab154400080ff01ee14bc5ad8cff10161f9406a8315080e06245f040b98ae607b405c40ff830a15142828b5b04de03fc1e3840281ff03fc0b484b5030a089c02d85450a0a02841e38d85019605dc1418b7084df03fc25a818500b605a41138283171a311c6c185791b1d03fe25a80f101ee1514282852f16b633fc1378d8501fe0ddc191426f896a03c407b852f16b633fc13788831122222418a843d080e0a0c65a8d8b197509be15380f6830b12d40c280f116b614bc6528cff01ee361407fc22702ee03fc44187bd04ee2b6207fc227062a03fc0bb8775080e314a0c2cd8519fe03dc2348185044e11e43ba82ed08fe016c2f885a1047b0a0c118418584e2084c07b846905da016c5ce40ff84e2101c65a40f7896a03dc2978cff01fe22542a8888a81ff03dc07f805b0a5e08f40b481850b3a17b459489b501fe08f40b4805b030a16742f68b290a5e15444e6423d81ee14bc345418584de061207bc5450a0a03dc05080ff044e12d4584832481ef03fc11380a1019603da07fc0010a5e201429780ff19fe1a1c3f040ff8a5e2d6c000882281670bdc34c834c80b702cc2a28507015e08f429782a30e6614bc07f85450a0e02bc11e80b300b620fa07fc2a30166151428380af047a14bc39980a1016a03fa15cc55113310a8e05782a2816702cc2978cff050f0a1c0ea42a78a5e33fc0c3826f157e0a1e40781ed059102ce2a28507015e08f428c852f16b633fc25a80b30fba1f843eb87df062a0a8c14387da8547) (q (ReplayFast.packedGroup 6 0x128c25b40318022151c27585130a22145c0358177010200c404185110a26267c28b88271352261c46240838a263734266854f06da002400885470c2e1b044d540818022151c27585170a2601ac130808303f202044f48a33033e28b2040c3d70101020e1c2861e8103004451889e3033e289a035c0110a8e13ac03184a500d501de1fb845d00eb144428a83fc80e70ce4005406b80d601cc4ec819f142d01ce0d2812a80d700444ee8a190336289202ecdcb144101060ef8066804710a44f340119bb6144c28b81770022144403a401189d2004401185130a2214542a385171bb605dc03583630606010403389ba8083010400580110a26144428a87ad0f6a1ec43d9828b0f5d008e020800b0022144c28885150a2e13a403b8a4103c20ce41818a43069e10946ed84df089e05dc5238a1f00e60dac011805c80ef13a400585130a22145c1978ddb02ee019c51040418a26145c0e08177008101d603389d880e7002c00885130a2a151c03589f1065e0cd44f789ed06c60c0a035c5130a2212dc0358a2100e612ac0cd8a2880e7002c00885110a2a29041988429149101ae00580110a2214541978335067201ac2148a4280d7004428885150eb610a451e404189d201040e080110a26144428a851708ca04f40a78a22808314440088dc8807303845064013942a03b44fe401191ae0044035807300c613ec2808267058e36f2008c073058a018c27f84a509561e2c01c8347058e010400989ff01b627d428985150a2e002c6fa84e90021004e28885150a2e025c07680e113e628245078a0501960dcc0f48129021e004c2be86070281010603184ff0f160b6403985110a2a145c4ea89d70082032c091814b085901ae28885170536144c28b8ddb02ee1444035407380e6376c04585170a220a64140851302ee286c041877503de08cc1578a3480e7028c28b8511053e37743af406b9436019e00d817a80c7144c28884b680b7226c15d829d146a354202ac525056233e201fcab7180203845dc400b80161824262805b00aa00fc0318386807f00fc001805b022a21c202ac05500b625442a988e480c7012c00584b501e2016c06788e7007e002c0018055096a03c402d88eb10ae018c47240558966002a01fc05b1baa002c01f805500ce016c47587ab12aa04fc45c406780b60154025855311ce1e3c13c889c80b7002c0168543181501566c2800a807f2ccc078400b972e03c401f800b03861e9a005cb97007e002c078403f80aa00fc3d44055916e07c44048183172e03c44ab827912a500fe58e803f116e000c40482150146254c5a780f0809f2e9c468403582ca2722013c9a704fa269c4d182b90002208c01a802d07ee108c4bd80f5016a13bc013403780962b340d640358112153c4d34027972e267200ecb9711ee00d447e801d02d2009c3f7401d806a23f401b88590012184c2f48b9711ee007436c88f8806f00d447e8b9711ee09141b640359b0a012c5cb88f70f2600d43f7801d11f21c842f885a11a42227a01acb970f2623dc00e88f911fe012c39085e70b46000c42c8147113d009e001836c803b12cc25d88fc8037153c11940098a9e155c2aa800912260024051801b0aae153c01a401b8012155c2a7801b04e62e5c48d80a3180619641de879d015e0bb41ed80030ff5006e2ab854f00122e5c48d853b004d00262a7801d0036162c601865f172e028c1478055006e016c004839b072a06146994009972e028c01b8c0304c2377c0af84c515be34cc15b8d0f0012081c027846080132b7c10484c518062e5c3b081db00fa135c25181b7001203c202ac3970412197c69980670019006e00e8b970036028c0018447045100860008228803b121429d85550146153c00e87c700ee1c5c29e851d128900762aa80a30a9e300c0bf80210a7a000400e80928043300c1fc401b815a028c00d854f0a7a147c00080211051006e5cb854f0036268201ac01b1211009e00186d7004305a40d0401d816a1be200dc51f1bcd005600a8026803300540684017802a156a009c01500e5002e001800b0a9e05a4405400b8006153c40580a312aa1a3410a88b8801314dc00180a30012184c2a7880b034202b422280c900ea196449780c6801317a42cc84f31652348c45a400380120a440014009800612cc0f340038006000447481eb000725bc28b85490012000c0058291003608e4272821d002e2e5c25b85370a2e004c00c821b0002118400e83c11b56031405e849f0a6236f40408d96803b10a41f0850f093e065c107401b8006002428b8615031d0066004800312de0ca200bc00b05220b92005c0090146000c4b782f880130024148810d002e002c00c821b1ada14dc28b84af1bdd00660008019095e0d2a00cc0330a6e086c28b80bd0786006413585670569006629b821b0a2e127c28740178016109a006c62907fe0622005c0090522002c29b8054801700241488055006a086c28b848d1a821234001800b006a145c69d817908ee33ac256400b891a002c10d851702da034c1248580801700d400b8b1307ba05e2004c21b0002002c29b8a3704ca159c11d818b0a6e086c28b8b470172086c23780088017086c005808d04c9002e0008567021a04bc10d85170a66099c1708d5b057a2074005823f0e360f1438340038006003416e85690436000428b80190036) (ReplayFast.packedGroup 6 0x3ce3cc891d11521bb43318d2081e3004418f40eb8ef203ba010c21504260082070cbb5155a03845fd40c582d627ec062403f815a1b6c6ac8343087e03ac01f80050d8617bc2e580c906aa0e2423040eb8db6002c17682f3077d0396328808a807f059405980d2800b001436f4009801200fa02dc00900b501d60048074806b002401a40d58012035206dc00904a90226004808881b3002464b40d3801231d2068c0090829033e004824c8193002437d40a7801218da045c009115501ee004875280cb00243f440618012219202ac0090f35013e00487d2808b00244934039801225da019c00911b500ae004899680430024429401b80121cfa006c0090f010016059802b001223643e78001020e2e5c01f816b001a008400d8d230b3a16443b7897300e200144778471014e07f4058817d038900ae0048001020e1f3c5cb803f02d6236400d8d230b3a17b400686ff00421b640448a4f13520e9c2cb85a3042a274438f83970692045c6e7844309aa0fd402a840d112e126c250808b04fe01ec0198060804300243e78001020e2e5c01f816b001a1dbc01c8992803700240008170801b1bfc00480210002041c3e78b97007e05ac46c871f008a348c689859d039204142f681fd001a006c4b9400d859a019400640218012000408387cf172e00fc0b588d90192028c691859d0bda006c0568972803731ac0054009972e00242e780ad01660a3401040098166153c00d87d10056013c0e1801b0146002430981fb020d006e02781c30012184c2f484791652057c379801a80f70e9c1508d750cde0bfc17684c9019e11ea027c4c70056013c1b680a303f60792027c61300120db2024c2ef00150116113800e807f0b8c01f807b123100fe38b803f131623440688215044e01144cf843f001e002c024862901d5011602580d1007e013c4c5403f98061f240e080d1044e003c4688769016234a42ce859102de05dc01f896d00b203cc0e7403f8e2e0344113800b007e011453040d185c62464000883680f71fcc162807a807f20dc007800b015e0114069816f02ee08c4555859f053e1584162807b074e373c5278285133e2abc2038ab502021de41eb879508b600fa03dc0b3123202b44688109138a1f240d9870f01a201ec03e820d0c6a0b340dd843b01460aa4147816f02ee20dc5fb8baf01b2056a068c7c903661c3c34f810501a2118422085e3030a0aa4447824b0b5e166c0008a8f106d0346387839508760004136883702f61932067c4670bd5016e001805a8193225c46c82b113a1031e0258ab9155e124c2c240c582d608c2061c3290015020e0418b18813b0ea423a809c804f012c32180c501861fc4001885b0966009c0c3815104a5030e06380c309660312063c4b5018900ae001802a818b371c48340c3920605a402580270186241c344821310b6002412f86128187009c48181690096030c00e8423018a02bc1e682ed179e17c42d08d23114103164818169009613d401340c3804e02fe234804b016a2c42008c0110449014e0088052817b00440fb40b980220ad205bc01102b902ce0088d50815b00446a140a9802237ba04ec011036902660088db6812f0044054408d80222e52045c0110441021e00886148107004417040818022152203bc0110a1d01d6422821511b500ae5cb802a80d7087c005402b8056002c20d854f038622442908075051a01ac46980770d8a1daa03bc001026501d629d816280d700040e1890a80c72c3402ec321194a2182020c417001500f6178800a800f000c0034039816e008e179800a8027012c0b28582802300440118013001600e41988337067201741cb8a408023004c0058039066e144c28a802300220e5c18180e9140d0046008854709d62c846e0403993aa004c07289d6804701d4009c01313ce008c28a851100d6278c005803913c20c9c04089e48073018c28985150026145c01c8ce30022144c28885470a2e01044ec40398a261454181801113ba151c28b835d005e13ac18484a504c2276c0cb89d88027144c28a803d007201ac51e82dd137e004a035c0230022151c1f2807708b606442754039807a002c19a803900d501de288851507ca1092035c0230022151c2758d95149100e6011803d00d600e450a406b870613fc6dc83e508b6113201ec00b0046144c2888515007a0c0c03b805d066a0cac0758a4108b60eda02ec00b0a261454181805d00ed00f600580230a22145401e807700d60cd41958081148101ae00580770a2a01760118511010201aa01ec0230a22145401e8a4300ba020622d842c80bb1454288842d002228c428a85130016020451f82df14ee069402e4081889e29040088547146202642898515069e0d0c1b383f30f42174416985c3068900f6005832f007a0e5c50980e1141500f628a800b065e00f401184fb09fe29241bd839706b20fc4226407785d60cdc1988a388047008c018c0450015008e27d84ff0046279c1f780308047144428a842907ee008c1c485130a22145428b82d9061e002c0f183970606235c4f089df049a0a6c0048619067d00c628885150f09008e03b80231bc6279a011c023006200442a384eb14160b640058b21066a281a011c0770022151c27585110a2a0644011800b0a2214542148dc480d728e451d832f13c100c6008854709d6144c288803105b2)))) (q (q (ReplayFast.packedGroup 6 0x29c2034c0210ccd019e00285b704da096408c81211722335c5c94065822e008c09b406180420aea02fc3a700ca35e202ec015001d016e191831f00361b4a02cc18d0ef2001429f8057890e025a020c117008205fa004c01b0bf2002202ac0070029013e2ce85870062040a026c559008b001425a89b3008a024c105810f137901160108005002a000c0008151055600c400d817f0a8600f608b8afc8073006c02e402d8256129a010c005005a150c01040338096008c08d402b863e0142012c0b302ed008601782d0802b000c00a800180020aea00ac0e30002000c00284b5000a00542598850802b213c025801500360b0c011803102ea2ba200ac49100960054155802500620de46c580fa802b001400a80010006008431d82fb009604540188af108460b0c5cb884f0046013457440158002000c15d802f004200540028d8501ba008467a814d009601b455f4021800a12cc002800300020aec31d802108460524073802580060004225804b00622baa010c0050006000431d80210586112c025803115d632945748023096a213a010c00100060aec1ea8100802b122c040400d896600165cb8004801333746b74005802a1b6c0068025002a089c1178009007a00341138039000a08bc01280690cf20bb40224005802a03940068009005605ac11782150d1a0012006c021006602cc0064033804200ac00a80328043008401c804f038206fc00d8006809f005436b4039845e00e201ec0c9007a0116004813b17b100e600a80b301a602cc00a800902ca001459485f10b1200e40228031002500e60028009002a059459485e70b56154c01c800300ea018201cc0150dfa001400486d701620312015c01501a50096072801580420e9c0128015021a0004059802b048a14dc05b8b9700ce05dc004800500622ca455385f101b2168406d402b8002003c059829b172e0162012c10d000212bc00280090de2043c02f40218042172401280b50056008437880210b9202b4027402580561bc4010c0ad00aa00845cb802b016600e40bb801500ae047c04084e309ca11841668025085e026425480bc80af2e5c01586d306162e5c01580b302ee019c06780e080ab02b45cb802b004202cc0bb8067002a033c18180cb16e500e6059803900562e5c0bb404f84f6025409c4039805600840258b970276115a015c001004300e4027802b003a011416b808b004203441d08525172e002402a85d50cca11ac00240558042027c068404f807200745cb8023001100e630780b300561b5c0158b9700ce008409380d0806b0f64082402b805600ce05d805a805700ac069855303fe2e5c00480350ca20b04002402b8272015401581650116001401980570db6130c1cb836506c20bb41a180ff0d8500ce02a8165003a022c0d981cf0b1e16e401186c2805701c401c8045009e00ac01981ff172e002401a82a5000901d604580551bd60012038c0d3004203442a980c90c1e2e5c00280091866059427c4051807e0142037c401153e04ac54e403f807e2ba40918cae807f04b408e8aea804300fc09c401b8166084400d806f02ed006e037821106fe006c00780b300421074060806717662aac0748c46804301bc007821106fe02cc033800900360084002406f86fe0844037800880431bc4010868c80df000401f406596320f1a02fc275006501466588aef025232ca00dcb970006006a023c9c70aa6245a00dc01b083e14e41348b090037293c00d8c03015e1dec00480a30de20314002401b803618ac1d283cb05da002432c80a3008e1bc42a8816b00ea306400240478012028c049867d0415006e315865918061dea00ac001003600540de800f005a02cc5cb80f702ee02b439881bd06062c1c0118051007a02c43a8401b810e02bc092801b005e0b441668beb008e017c6798441030a0302023c047015e00bc1668125016602b40378d0b0e022e5c0bb80af024a02cc08f801b005e0b4416680ad00de01f45cb8beb085e342c21f82930e02037c12e82570012019c05c8a930112023410080ed018d011e057810b023d00be27280808037021c2304015815e02cc00a8125003611843028d748037011c0578015024a196408f8b97085e0f2c2fc802f01de000405980ad053604346ce83070a6e006c106809d059900560238015045e02cc5cb800100b3019c0bb803115550056023810d172e000402380b302ee019c00480ad00ca00f406a801b090617bc2f885cb0b2a011c5cb8009007a02cc0568071000a005402c8357039e12e459b4065902202c403d401b89a61354057801b024a2fac08f806508c210bc09a83cb0122178c01786350216095c05c406597d613841cd8397059a0614084401b8002006c05880148037011c00284cd172e0024059800d00ca16ec31640158002011c4fb80470166345c0538b97001200141178015003504260848d1f059904ee059806682732e5c004400b867e002a09bc341001504ce188800a825f0c4c005412d864e002a095c32d001504a6195800a82470cbc00541218662002a08ec3350015046619b800a822f104c0054115880e002a089c315001501e602580788223012c131410f8096261a084c0b30d3d0416025852a8207012c0d740538af2014a036c04b00d90406025820281ff360435f40f98fee24544538987123903d660885431845) (ReplayFast.packedGroup 5 0x6c01d801c807f00c408b801515f900ae01584cf020d00f66e98192807700c401e40398036008c00e402b844e0914007400580960012014c04b01a9009602580d2803f012c691401780060002007c089001d005603e800e8023044c031400f801e028c00880390055004600880b1001a007c1914011801a00c407e8011079e2e5c012803f07ca0104021801f001e028c122801500b60c7c1698ae915022bcc5338029007604c405280d70ae2005c0a18145157e367c5684043801e028c5554041802a098400f831e807f009400780a30057021c02840258022003c5cb80310036028c00a8ce3155602cc0428a96803f003c04780cf01950046043801f0022023c191801501fa11e400780a301d6014200fc5b7001e028c06580cf003e0c8c01f401f802a03f4008847901d500465cb8068801f00345cb8015004a2e5c07e801501d6003c056805d172e004403f84e901fa0274028801f016602ea00fc01501e100460ca8193011e0afc00f860b0055003e07e8015001e01c4058804108b600e400880c7006203bc5468a810da60f5c3118aea8023018405880fd002a2b9c65481291956188c04e8010807300e40774041802a003c020800d00c202c4652803115d60344573404181fa16dc00a800f007e02c404e80111a7e118201cc0fd002a0162017c039005e01cc0958af880732bec65f8121198500be57e812319810016023807302460012016c02f005a08da003c00d000d00be0ec84a702420332003c0430142001c06180390081001e2db809f00ce001c02a823500362e5c054400780ce16dc04f8057172e001c285867b0105001e2db809f0142019c02b8039172e006c055805300ee055c059802f000d015e06c805718d1028603e85b6808716dc03e8464800f16dc00381d90086129c05080c481b337d411a80a880a7123402940c582422aca04ac0bd00460312037c01d0046012404a40418062010458a400581ea0012023c06f00090086010804681ab008407940d3804203e2042c02101090346010844a819f008425840cb82b20012064c0211255031e01082fa818b008442740c18042214205ec021058502ee0108a6e8173008446e40b78042218a058c63b0009029e0108d00813f1504002409d8a7e001204cc5330009025e0108916804f0084013401d8042007204ac02111d9024601087f6811b00843fa408b80421fea044c021052d01f62a1800480f700843cb40758042246a038c423000901b601088a480cf00142db826d04b2019c5c9812114e1019e002806d0b6e150c538800d00ce00e4047860316ee066c5bf8b1f096a374a036c0050b6e09b412c8b910232)) (q (ReplayFast.packedGroup 4 0x2c00a8cd08017154c0264009801a0094000c0b3000a00240038001172e1f2c4c68075046602d40ff804f047900062a98b970012001c03d800100da01e404b4009800a002400e8553000e0024002801d12f222fa004c0bf000f2e5c0048923000d002605980050012207c01180070f0600c432a857f002500262a98007800e2e5c0464007801a0244045800508d2007401180b30192120c2f885890bde17042f385f308f205dc2918001092a125c187818100620194081838903fa00540164005810e00440058045001e000c049820b074e026400d80151af20f1c05780530012001c002809b003e029c01782ad0566009c01881150d022a2c586816102ce04cc0978018803f0e9c00a83c71ade0b7c5ac808106b6017a008c015010e0e9c6bc83c7015e002400384590009003e00d8055001d002e03884648003000400584910aa602da005c015099e1244005801f0036230c01881150021007e5cb8003020e154c04b80bf0039002e2678003020e12445cb800b0042154c014400b972e133c0018107002a148c26684c50aa6025c018846902d200dc00f8111092616742cb81fd0bda16fc33284eb08fe0e7c1c482ed00720f1c05c800a8003154c0158015172e01541228001003600741228491030e00ec04a8031022e2c1401e8ac88077) (q (ReplayFast.packedGroup 3 0x45c056801f0052005465e4003972e00040018005022e00c400c80ad003d001e006800b000e00245cb8001000600842a980110026003c0138034801300040018b97003e00240028031022e006600a8b048013000400b803e800f000400180c1002e001c5cb80310036007c0128af6800f000400180c1002e2e5c00f800700622bda003c049004500065cb800d0012000400385530031001e00380b5006600044e18553001100160028094805300140374027800a01aa012c0050809008e002895a8043001405e401f800a0c0a00ec0050039006e0028988803300144c84013800a2202008c0051319003e00288be8017) (ReplayFast.packedGroup 0 0x70002005c00e8003172e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19147 : (runProg 6 (evenMask 217) (s19147,get4 s19147 0) p19147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h68 h75 h76 h80 h84 h93 h94 h100 h109 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19147 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5354 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1194 20),(R Z6182 u75 75),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2247,(R Z7408 u80 80),Z2247,Z2247⟩,Z3809⟩,⟨⟨(R u71 Z325 71),(R Z5472 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1407,(R (R Z6754 u68 68) u75 75),Z1407,Z1407⟩,⟨(R (R Z2585 u54 54) u58 58),Z7613,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4342⟩,⟨⟨(R u12 Z570 12),Z5618,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1758,(R Z6857 u68 68),Z1758,Z1758⟩,(R u121 Z2953 121),Z4666⟩,⟨⟨Z917,Z5768,Z917,Z917⟩,⟨(R u71 Z2019 71),Z7118,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3501,Z5206⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1276 121),Z6382,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,(R Z7469 u80 80),Z2274,Z2274⟩,Z3875⟩,⟨⟨(R u71 Z370 71),(R Z5512 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,(R (R Z6789 u68 68) u80 80),Z1461,Z1461⟩,⟨(R u116 Z2644 116),Z7708,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4422 u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5646 u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1815 u100 100),(R Z6886 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z3022 57),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u20 Z978 20),(R Z5806 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u57 Z2086 57),(R (R Z7192 u75 75) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3570,(R Z5249 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5413 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1339 u94 94),Z6634,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u109 Z2429 109),Z7523,(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R Z4120 u127 127)⟩,⟨⟨Z484,(R Z5552 u93 93),Z484,Z484⟩,⟨(R Z1604 u127 127),(R Z6810 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7778,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4486 u100 100)⟩,⟨⟨Z782,(R Z5678 u100 100),Z782,Z782⟩,⟨(R Z1844 u52 52),Z6986,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z3106 116),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z1076,Z5855,Z1076,Z1076⟩,⟨Z2166,(R Z7220 u75 75),Z2166,Z2166⟩,Z3658,(R Z5284 u127 127)⟩⟩,⟨⟨⟨Z286,Z5438,Z286,Z286⟩,⟨Z1378,(R Z6734 u68 68),Z1378,Z1378⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z7582,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z4278⟩,⟨⟨(R u12 Z551 12),(R Z5591 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1694 65),(R Z6834 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2914 120),Z4556⟩,⟨⟨(R u20 Z866 20),Z5723,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1974 u110 110),(R Z7071 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3337,(R Z5020 u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z5998 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2216,(R Z7274 u75 75),Z2216,Z2216⟩,Z3718,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5361 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1223 120),(R Z6206 u75 75),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u12 Z2252 12),(R Z7419 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3833⟩,⟨⟨(R u71 Z329 71),Z5488,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R (R Z6759 u68 68) u75 75),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u116 Z2598 116),Z7633,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u109 Z629 109),(R Z5624 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1762 u100 100),(R Z6862 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2961 121),(R Z4679 u117 117)⟩,⟨⟨Z943,Z5774,Z943,Z943⟩,⟨Z2030,Z7130,Z2030,Z2030⟩,Z3515,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5389 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6430,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7490,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3955⟩,⟨⟨(R u65 Z421 65),(R (R Z5517 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z6795 u68 68),Z1553,Z1553⟩,⟨(R u116 Z2648 116),Z7733,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4443⟩,⟨⟨(R u7 Z713 7),(R Z5658 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,Z6923,Z1820,Z1820⟩,(R u57 Z3032 57),Z4921⟩,⟨⟨(R u20 Z987 20),(R Z5812 u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u121 Z2117 121),(R (R Z7198 u75 75) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3579,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5421 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1347,Z6674,Z1347,Z1347⟩,⟨(R u109 Z2438 109),Z7535,(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R Z4206 u100 100)⟩,⟨⟨(R Z488 u76 76),(R Z5566 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6814 u68 68),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2816 126),Z7799,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4499 u100 100) u117 117)⟩,⟨⟨(R u1 Z825 1),(R Z5693 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u109 Z1902 109),(R Z7040 u75 75),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z4992 u100 100)⟩,⟨⟨Z1088,(R Z5862 u127 127),Z1088,Z1088⟩,⟨(R Z2185 u110 110),(R Z7249 u75 75),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3671,Z5301⟩⟩,⟨⟨⟨Z293,(R Z5444 u100 100),Z293,Z293⟩,⟨(R Z1392 u75 75),(R Z6739 u68 68),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u57 Z2509 57),Z7588,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u12 Z555 12),(R Z5596 u100 100),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1701 65),(R Z6840 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u116 Z2923 116) 120),Z4566⟩,⟨⟨(R u20 Z879 20),(R Z5737 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1984 7),(R Z7075 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3382,Z5045⟩,⟨⟨(R u7 Z1149 7),(R Z6018 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2223,(R Z7295 u80 80),Z2223,Z2223⟩,Z3776,(R Z5338 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5371,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R Z6310 u80 80),Z1235,Z1235⟩,⟨Z2256,(R Z7446 u80 80),Z2256,Z2256⟩,Z3858⟩,⟨⟨(R u71 Z333 71),(R Z5498 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1424,(R (R Z6779 u68 68) u80 80),Z1424,Z1424⟩,⟨Z2613,Z7675,Z2613,Z2613⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z653,Z5636,Z653,Z653⟩,⟨Z1767,(R Z6868 u68 68),Z1767,Z1767⟩,(R u126 (R u121 Z2992 121) 126),(R Z4691 u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z5782 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2054 u56 56),Z7147,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3531,Z5236⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5401,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6506,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u109 Z2336 109),Z7506,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z4071⟩,⟨⟨(R u12 Z452 12),(R (R Z5525 u93 93) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1566,(R Z6800 u68 68),Z1566,Z1566⟩,⟨(R u116 Z2694 116),Z7743,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4462⟩,⟨⟨(R u7 Z723 7),(R Z5665 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,Z6947,Z1827,Z1827⟩,(R u121 Z3047 121),Z4946⟩,⟨⟨Z1023,Z5841,Z1023,Z1023⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7204 u75 75),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3594,Z5262⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5426 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1361,(R Z6720 u68 68),Z1361,Z1361⟩,⟨Z2459,Z7547,Z2459,Z2459⟩,(R Z4239 u117 117)⟩,⟨⟨(R u12 Z497 12),(R Z5575 u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6819 u68 68),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2848 u56 56),Z7827,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4514⟩,⟨⟨(R u65 Z845 65),(R (R Z5701 u100 100) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R Z7044 u75 75),Z1931,Z1931⟩,(R u64 (R u62 Z3267 62) 64),Z5002⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5871 u117 117) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2196,(R Z7254 u75 75),Z2196,Z2196⟩,Z3690,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨Z298,(R (R Z5453 u100 100) u127 127),Z298,Z298⟩,⟨(R u12 Z1397 12),(R Z6743 u68 68),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u121 Z2541 121),Z7593,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u12 Z559 12),(R Z5607 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1724,(R Z6844 u68 68),Z1724,Z1724⟩,(R u57 Z2941 57),Z4602⟩,⟨⟨Z907,Z5745,Z907,Z907⟩,⟨(R u7 Z1995 7),Z7085,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3424,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u71 Z1167 71),Z6082,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2239 u75 75),Z7332,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3783,Z5343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5377,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1251 57),Z6358,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u12 Z2261 12),(R Z7461 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3863⟩,⟨⟨(R u7 Z340 7),(R (R Z5505 u117 117) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1442 u84 84),(R (R Z6784 u68 68) u80 80),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2637 u52 52),Z7696,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4414 u93 93)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5641,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1805,(R Z6877 u68 68),Z1805,Z1805⟩,Z3018,Z4704⟩,⟨⟨(R u20 Z972 20),Z5797,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u120 Z2072 120),Z7163,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3564,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5407 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,Z6602,Z1328,Z1328⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7515,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z4114⟩,⟨⟨Z472,(R (R (R Z5531 u93 93) u100 100) u127 127),Z472,Z472⟩,⟨Z1585,(R Z6805 u68 68),Z1585,Z1585⟩,⟨Z2735,Z7759,Z2735,Z2735⟩,(R Z4467 u127 127)⟩,⟨⟨(R u12 Z770 12),(R (R Z5671 u100 100) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1836,Z6965,Z1836,Z1836⟩,(R u121 Z3060 121),Z4956⟩,⟨⟨(R Z1072 u117 117),(R Z5846 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7212 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3620,Z5270⟩⟩,⟨⟨⟨Z267,Z5433,Z267,Z267⟩,⟨Z1369,(R Z6726 u68 68),Z1369,Z1369⟩,⟨(R u64 Z2474 64),Z7568,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z4256⟩,⟨⟨(R u12 Z547 12),(R (R Z5582 u93 93) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1674 1),(R Z6829 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u120 (R u116 Z2905 116) 120),Z4535⟩,⟨⟨(R u65 Z853 65),Z5710,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z7056,Z1951,Z1951⟩,(R u64 (R u62 Z3280 62) 64),Z5015⟩,⟨⟨(R Z1124 u94 94),(R Z5974 u68 68),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2209,(R Z7267 u75 75),Z2209,Z2209⟩,Z3712,Z5316⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5464,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1403 20),(R (R (R Z6749 u68 68) u75 75) u80 80),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2560,Z7601,Z2560,Z2560⟩,Z4326⟩,⟨⟨(R u12 Z563 12),Z5612,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1743,(R Z6849 u68 68),Z1743,Z1743⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4620 u127 127)⟩,⟨⟨(R Z913 u84 84),Z5754,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2010 71),Z7096,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3443,(R Z5196 u100 100)⟩,⟨⟨(R u71 Z1174 71),Z6138,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,(R Z7400 u80 80),Z2243,Z2243⟩,Z3803,Z5350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5357 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u120 Z1212 120),(R Z6194 u75 75),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u12 Z2249 12),(R Z7412 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3824⟩,⟨⟨(R u71 Z326 71),Z5475,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z6755 u68 68) u75 75),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7614,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4344⟩,⟨⟨(R u12 Z572 12),Z5619,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1759 u100 100),(R Z6858 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2955 121),(R Z4670 u127 127)⟩,⟨⟨(R u20 Z921 20),Z5769,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2021 71),Z7121,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3505,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5385,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1277 121),Z6386,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,(R Z7470 u80 80),Z2280,Z2280⟩,Z3881⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z5514 u93 93),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6790 u68 68) u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2645 116),Z7713,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4423 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5648 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1816 u100 100),Z6889,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3029 57),(R Z4730 u127 127)⟩,⟨⟨(R u20 Z981 20),(R Z5807 u117 117),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u57 Z2097 57),(R (R Z7193 u75 75) u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3572,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5414 u117 117) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1340 u94 94),Z6638,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u109 Z2431 109),Z7524,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z4191⟩,⟨⟨Z485,(R (R Z5555 u93 93) u117 117),Z485,Z485⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6811 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7787,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R Z5679 u100 100) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z7005,Z1871,Z1871⟩,(R u116 Z3117 116),Z4984⟩,⟨⟨Z1077,(R Z5856 u127 127),Z1077,Z1077⟩,⟨Z2171,(R Z7223 u75 75),Z2171,Z2171⟩,Z3663,Z5292⟩⟩,⟨⟨⟨Z287,(R Z5439 u117 117),Z287,Z287⟩,⟨(R Z1388 u75 75),(R Z6735 u68 68),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7584,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z4280⟩,⟨⟨(R u12 Z552 12),(R Z5592 u100 100),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u65 Z1695 65),(R Z6835 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2916 116) 120),Z4562⟩,⟨⟨(R u20 Z875 20),(R Z5724 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1975 u110 110),(R Z7072 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3339,Z5027⟩,⟨⟨(R u7 Z1141 7),(R Z6002 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,(R Z7275 u75 75),Z2217,Z2217⟩,Z3756,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5362 u100 100) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1224 120),(R Z6214 u75 75),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,(R Z7428 u80 80),Z2253,Z2253⟩,Z3837⟩,⟨⟨(R u71 Z330 71),Z5489,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1412 20),(R (R Z6760 u68 68) u75 75),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u116 Z2599 116),Z7637,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4362⟩,⟨⟨(R u109 Z632 109),Z5632,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1763,(R Z6864 u68 68),Z1763,Z1763⟩,(R u121 Z2962 121),Z4686⟩,⟨⟨Z958,Z5777,Z958,Z958⟩,⟨Z2035,Z7132,Z2035,Z2035⟩,Z3525,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5397,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6434,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7491,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z4060⟩,⟨⟨(R u65 Z422 65),(R Z5519 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,(R Z6796 u68 68),Z1554,Z1554⟩,⟨(R u116 Z2649 116),Z7734,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4446⟩,⟨⟨(R u7 Z714 7),(R Z5661 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z6934 u80 80),Z1822,Z1822⟩,(R u57 Z3033 57),Z4927⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R (R Z5813 u117 117) u127 127),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R u121 Z2119 121),(R (R Z7199 u75 75) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3589,(R (R Z5257 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5422 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1349,(R Z6713 u68 68),Z1349,Z1349⟩,⟨(R u109 Z2440 109),Z7539,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z4211⟩,⟨⟨(R Z489 u76 76),(R Z5567 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6815 u68 68),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2818 126),Z7808,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4506 u100 100)⟩,⟨⟨(R u1 Z827 1),(R Z5696 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u109 Z1908 109),(R Z7041 u75 75),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u64 Z3220 64),(R Z4993 u100 100)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5864 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2187 u110 110),(R Z7250 u75 75),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3677,(R Z5302 u127 127)⟩⟩,⟨⟨⟨Z294,(R Z5445 u100 100),Z294,Z294⟩,⟨(R Z1393 u75 75),(R Z6740 u68 68),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u57 Z2512 57),Z7589,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4306⟩,⟨⟨(R u12 Z556 12),(R (R Z5597 u100 100) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1703 65),(R Z6841 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u120 Z2928 120) u128 128),Z4584⟩,⟨⟨Z882,Z5738,Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z7078 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3384,(R Z5046 u127 127)⟩,⟨⟨(R u71 Z1158 71),Z6046,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,(R Z7298 u80 80),Z2226,Z2226⟩,Z3778,(R (R Z5339 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5372 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1239 57),(R Z6330 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2257 12),(R Z7448 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3859⟩,⟨⟨(R u7 Z337 7),Z5501,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R (R Z6780 u68 68) u80 80),Z1427,Z1427⟩,⟨Z2632,Z7688,Z2632,Z2632⟩,(R Z4388 u93 93)⟩,⟨⟨Z654,(R Z5637 u127 127),Z654,Z654⟩,⟨Z1770,(R Z6869 u68 68),Z1770,Z1770⟩,(R u126 (R u121 Z2996 121) 126),(R Z4695 u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z5784 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 Z2059 120),Z7153,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3533,Z5237⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5402 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1316,Z6522,Z1316,Z1316⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7507,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u12 Z453 12),(R (R Z5526 u93 93) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1568,(R Z6801 u68 68),Z1568,Z1568⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7749,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4463⟩,⟨⟨(R u71 Z745 71),(R Z5667 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z6948,Z1829,Z1829⟩,(R u121 Z3048 121),Z4947⟩,⟨⟨Z1032,(R Z5842 u127 127),Z1032,Z1032⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7205 u75 75),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3596,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5429 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1363,(R Z6723 u68 68),Z1363,Z1363⟩,⟨(R u64 Z2462 64),Z7548,(R u64 Z2462 64),(R u64 Z2462 64)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u12 Z500 12),(R (R Z5576 u93 93) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1659,(R Z6821 u68 68),Z1659,Z1659⟩,(R u120 Z2857 120),Z4518⟩,⟨⟨(R u65 Z847 65),(R (R Z5703 u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R Z7045 u75 75),Z1937,Z1937⟩,(R u64 (R u62 Z3268 62) 64),Z5010⟩,⟨⟨Z1103,(R Z5958 u68 68),Z1103,Z1103⟩,⟨Z2198,(R Z7258 u75 75),Z2198,Z2198⟩,Z3696,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5454,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1398,(R Z6744 u68 68),Z1398,Z1398⟩,⟨(R u121 Z2542 121),Z7594,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u12 Z560 12),Z5608,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1726,(R Z6845 u68 68),Z1726,Z1726⟩,(R u57 Z2945 57),Z4614⟩,⟨⟨Z908,(R Z5748 u117 117),Z908,Z908⟩,⟨(R u7 Z1996 7),Z7087,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425,(R Z5056 u127 127)⟩,⟨⟨(R u71 Z1169 71),(R Z6102 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2240 u75 75),Z7353,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3784,Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5378 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1265 121),Z6362,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2262 12),(R Z7463 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3864⟩,⟨⟨(R u7 Z343 7),(R Z5508 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6785 u68 68) u80 80),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u116 Z2640 116),Z7701,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4415 u93 93)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5642 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1808,(R Z6878 u68 68),Z1808,Z1808⟩,(R u57 Z3019 57),(R Z4707 u127 127)⟩,⟨⟨(R u20 Z973 20),Z5800,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 Z2076 120),(R (R Z7188 u75 75) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3566,Z5245⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5408 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1336 u94 94),Z6610,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2401,Z7516,Z2401,Z2401⟩,Z4116⟩,⟨⟨Z473,(R Z5535 u93 93),Z473,Z473⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6806 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7763,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4470 u100 100)⟩,⟨⟨(R u12 Z771 12),(R Z5673 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1839 u52 52),Z6976,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3071,(R Z4965 u127 127)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5848 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7216 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3645,(R Z5276 u127 127)⟩⟩,⟨⟨⟨Z269,Z5434,Z269,Z269⟩,⟨Z1372,(R (R Z6731 u68 68) u75 75),Z1372,Z1372⟩,⟨Z2485,Z7578,Z2485,Z2485⟩,(R Z4260 u93 93)⟩,⟨⟨(R u12 Z548 12),(R (R Z5586 u93 93) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1675 1),(R Z6831 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u120 Z2907 120),(R Z4539 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5712,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,Z7059,Z1956,Z1956⟩,Z3319,Z5016⟩,⟨⟨(R Z1126 u94 94),(R Z5978 u68 68),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2210,(R Z7268 u75 75),Z2210,Z2210⟩,Z3713,Z5317⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5466,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u12 Z1404 12),(R (R Z6750 u68 68) u75 75),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7605,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4332⟩,⟨⟨(R u12 Z564 12),(R Z5613 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1746,(R Z6851 u68 68),Z1746,Z1746⟩,(R u121 Z2949 121),Z4650⟩,⟨⟨(R Z914 u84 84),Z5756,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2012 71),Z7100,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3456,Z5198⟩,⟨⟨(R u71 Z1175 71),Z6142,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,(R Z7403 u80 80),Z2244,Z2244⟩,Z3805,(R Z5351 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5358 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u120 Z1217 120),(R Z6198 u75 75),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2250,(R Z7413 u80 80),Z2250,Z2250⟩,Z3825⟩,⟨⟨(R u71 Z327 71),Z5479,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1409 20),(R (R Z6756 u68 68) u75 75),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u116 Z2587 116),Z7623,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z4346⟩,⟨⟨Z599,Z5620,Z599,Z599⟩,⟨(R Z1760 u100 100),(R Z6859 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2956 121),(R Z4671 u127 127)⟩,⟨⟨(R u20 Z922 20),Z5772,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2022 71),Z7124,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3509,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5386 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1282 u93 93),Z6406,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2289 u100 100),(R Z7479 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u1 Z389 1),(R Z5515 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6793 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2646 116),Z7714,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4430⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5649 u117 117) u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1817,Z6892,Z1817,Z1817⟩,(R u57 Z3030 57),(R Z4731 u127 127)⟩,⟨⟨(R u20 Z982 20),Z5809,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2112 121),(R (R Z7195 u75 75) u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3574,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5417 u127 127),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1341,Z6642,Z1341,Z1341⟩,⟨Z2432,Z7526,Z2432,Z2432⟩,(R Z4199 u93 93)⟩,⟨⟨Z486,(R Z5557 u93 93),Z486,Z486⟩,⟨Z1606,(R Z6812 u68 68),Z1606,Z1606⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7793,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5691 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u45 45),(R Z7037 u75 75),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z3120 u128 128),Z4989⟩,⟨⟨Z1079,(R Z5858 u117 117),Z1079,Z1079⟩,⟨Z2177,(R Z7244 u75 75),Z2177,Z2177⟩,Z3665,Z5296⟩⟩,⟨⟨⟨Z288,Z5441,Z288,Z288⟩,⟨(R Z1390 u75 75),(R Z6737 u68 68),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z7585,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z4286⟩,⟨⟨(R u12 Z553 12),(R Z5593 u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1698 65),(R Z6838 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u116 Z2917 116) 120),Z4563⟩,⟨⟨(R u20 Z877 20),Z5732,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1976 u110 110),(R Z7073 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3372,Z5040⟩,⟨⟨(R u7 Z1143 7),(R Z6010 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,(R Z7283 u75 75),Z2220,Z2220⟩,Z3763,(R Z5326 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5363,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1228 120),(R Z6218 u75 75),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2254,(R Z7440 u80 80),Z2254,Z2254⟩,Z3840⟩,⟨⟨(R u71 Z331 71),(R Z5493 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z6761 u68 68) u75 75),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u116 Z2602 116),Z7656,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4364⟩,⟨⟨(R Z646 u93 93),Z5633,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1764 u100 100),(R Z6865 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2963 121),Z4687⟩,⟨⟨Z961,(R Z5778 u127 127),Z961,Z961⟩,⟨Z2041,Z7133,Z2041,Z2041⟩,Z3527,(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5398,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1312 u58 58),Z6438,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7494,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z4064⟩,⟨⟨(R u65 Z430 65),(R (R Z5520 u93 93) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z6798 u68 68),Z1557,Z1557⟩,⟨Z2665,Z7737,Z2665,Z2665⟩,Z4447⟩,⟨⟨(R u7 Z719 7),(R (R Z5662 u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z6937 u80 80),Z1823,Z1823⟩,(R u57 Z3034 57),Z4935⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R Z5816 u127 127),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7202 u75 75),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3591,Z5258⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5424 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,(R Z6717 u68 68),Z1355,Z1355⟩,⟨(R Z2452 u127 127),Z7541,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z4227⟩,⟨⟨(R Z490 u76 76),(R Z5570 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6817 u68 68),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2825,Z7814,Z2825,Z2825⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5697 u100 100) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),(R Z7042 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3231,(R Z5000 u100 100)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5865 u117 117) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2188 u110 110),(R Z7252 u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3679,Z5305⟩⟩,⟨⟨⟨Z295,(R Z5448 u100 100),Z295,Z295⟩,⟨Z1394,(R Z6741 u68 68),Z1394,Z1394⟩,⟨(R u57 Z2518 57),Z7590,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4307⟩,⟨⟨(R u12 Z557 12),Z5602,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1712,(R Z6842 u68 68),Z1712,Z1712⟩,(R u57 Z2939 57),Z4594⟩,⟨⟨Z895,Z5741,Z895,Z895⟩,⟨(R u7 Z1990 7),Z7082,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3385,Z5049⟩,⟨⟨(R u71 Z1161 71),Z6070,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u75 75),Z7308,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3780,(R Z5340 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),(R Z6334 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2258 12),(R Z7449 u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3861⟩,⟨⟨(R u7 Z338 7),(R Z5502 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1433,(R (R Z6782 u68 68) u80 80),Z1433,Z1433⟩,⟨(R Z2634 u52 52),Z7691,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4396 u93 93)⟩,⟨⟨Z657,Z5638,Z657,Z657⟩,⟨Z1773,(R Z6874 u68 68),Z1773,Z1773⟩,(R u126 (R u121 Z2997 121) 126),Z4702⟩,⟨⟨(R Z968 u84 84),(R (R Z5785 u117 117) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 Z2064 120),Z7154,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3534,Z5240⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5404 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1317,Z6534,Z1317,Z1317⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7509,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z4084⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1578,(R Z6802 u68 68),Z1578,Z1578⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7750,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4464⟩,⟨⟨(R u71 Z746 71),(R (R Z5668 u100 100) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z6953,Z1831,Z1831⟩,(R u121 Z3058 121),Z4950⟩,⟨⟨Z1046,(R Z5843 u117 117),Z1046,Z1046⟩,⟨Z2138,(R Z7207 u75 75),Z2138,Z2138⟩,Z3609,Z5266⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5430 u93 93) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1364,(R Z6724 u68 68),Z1364,Z1364⟩,⟨Z2463,Z7557,Z2463,Z2463⟩,(R Z4252 u127 127)⟩,⟨⟨(R u12 Z503 12),(R Z5579 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1663 1),(R Z6823 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2858 120),Z4530⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7046 u75 75),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5011 u127 127)⟩,⟨⟨Z1114,(R (R Z5962 u68 68) u75 75),Z1114,Z1114⟩,⟨Z2204,(R Z7261 u75 75),Z2204,Z2204⟩,Z3707,Z5314⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5458,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1399 20),(R Z6745 u68 68),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u121 Z2547 121),Z7596,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4318⟩,⟨⟨(R u12 Z561 12),Z5610,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1728,(R Z6847 u68 68),Z1728,Z1728⟩,(R u57 Z2946 57),Z4616⟩,⟨⟨Z910,(R (R Z5749 u117 117) u127 127),Z910,Z910⟩,⟨(R u7 Z1997 7),Z7089,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3433,Z5193⟩,⟨⟨(R u71 Z1171 71),(R Z6110 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2241 u75 75),(R Z7398 u80 80),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3789,Z5346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),Z6370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2269,(R Z7464 u80 80),Z2269,Z2269⟩,Z3866⟩,⟨⟨(R u71 Z363 71),(R (R Z5509 u93 93) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6786 u68 68) u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u116 Z2642 116),Z7705,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z683,(R Z5643 u117 117),Z683,Z683⟩,⟨(R Z1813 u100 100),(R Z6880 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3020 57),(R Z4715 u117 117)⟩,⟨⟨(R u20 Z975 20),Z5802,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z2078 u100 100),(R (R Z7189 u75 75) u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3568,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5410,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1337 u94 94),Z6614,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2407,Z7518,Z2407,Z2407⟩,(R Z4118 u127 127)⟩,⟨⟨Z476,(R Z5544 u93 93),Z476,Z476⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6807 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7772,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u12 Z776 12),(R Z5674 u100 100),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1842 u52 52),Z6984,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R (R Z3095 u52 52) u58 58),(R Z4972 u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5849 u117 117) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7217 u75 75),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3653,Z5279⟩⟩,⟨⟨⟨Z270,Z5436,Z270,Z270⟩,⟨Z1374,(R Z6732 u68 68),Z1374,Z1374⟩,⟨(R (R Z2501 u110 110) u128 128),Z7580,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u12 Z549 12),(R Z5588 u100 100),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u65 Z1689 65),(R Z6832 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u116 Z2910 116) 120),Z4546⟩,⟨⟨(R u65 Z856 65),Z5715,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,(R Z7069 u80 80),Z1963,Z1963⟩,Z3326,(R Z5017 u117 117)⟩,⟨⟨(R Z1127 u94 94),(R Z5986 u68 68),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2212,(R Z7269 u75 75),Z2212,Z2212⟩,Z3715,Z5318⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5467,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1405 20),(R (R Z6751 u68 68) u75 75),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7607,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4334⟩,⟨⟨(R u12 Z565 12),Z5615,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1755,(R Z6852 u68 68),Z1755,Z1755⟩,(R u121 Z2951 121),Z4651⟩,⟨⟨Z915,Z5759,Z915,Z915⟩,⟨(R u71 Z2016 71),Z7101,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3469,Z5199⟩,⟨⟨Z1182,Z6154,Z1182,Z1182⟩,⟨Z2245,(R Z7405 u80 80),Z2245,Z2245⟩,Z3806,(R Z5352 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5359 u100 100) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1222,(R Z6202 u75 75),Z1222,Z1222⟩,⟨(R u12 Z2251 12),(R Z7417 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3830⟩,⟨⟨(R u71 Z328 71),(R Z5480 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u12 Z1410 12),(R (R Z6757 u68 68) u75 75),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u116 Z2589 116),Z7624,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4350⟩,⟨⟨(R Z621 u45 45),Z5623,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1761 u100 100),(R Z6860 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2957 121),Z4675⟩,⟨⟨(R u20 Z926 20),(R Z5773 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),Z7128,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3512,Z5216⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5388,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1288,Z6422,Z1288,Z1288⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7483 u80 80),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3947⟩,⟨⟨(R u65 Z418 65),(R Z5516 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6794 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2647 116),Z7723,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4434⟩,⟨⟨(R u7 Z710 7),(R Z5652 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z6920,Z1819,Z1819⟩,(R u57 Z3031 57),(R Z4732 u127 127)⟩,⟨⟨(R u20 Z984 20),(R Z5810 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z7197 u75 75) u80 80),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3575,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5419 u93 93) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1346,Z6650,Z1346,Z1346⟩,⟨Z2434,Z7527,Z2434,Z2434⟩,Z4203⟩,⟨⟨(R Z487 u76 76),(R (R Z5558 u93 93) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1637,(R Z6813 u68 68),Z1637,Z1637⟩,⟨(R u126 Z2815 126),Z7798,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4495 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5692 u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1899 109),(R (R Z7038 u75 75) u80 80),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 Z3204 126),(R Z4990 u127 127)⟩,⟨⟨Z1082,(R (R Z5859 u117 117) u127 127),Z1082,Z1082⟩,⟨(R Z2183 u110 110),(R Z7248 u75 75),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3670,(R Z5297 u127 127)⟩⟩,⟨⟨⟨Z289,(R Z5442 u127 127),Z289,Z289⟩,⟨(R Z1391 u75 75),(R Z6738 u68 68),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2507,Z7587,Z2507,Z2507⟩,Z4291⟩,⟨⟨(R u12 Z554 12),(R (R Z5594 u100 100) u117 117),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1700 65),(R Z6839 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2920 120),Z4564⟩,⟨⟨(R u20 Z878 20),Z5736,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u7 Z1981 7),(R Z7074 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3380,(R Z5041 u127 127)⟩,⟨⟨(R u7 Z1148 7),(R Z6014 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2221,(R Z7287 u75 75),Z2221,Z2221⟩,Z3775,(R Z5333 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5369 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1229 u84 84),(R Z6230 u75 75),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2255 12),(R Z7444 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3854⟩,⟨⟨(R u71 Z332 71),Z5497,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1421,(R Z6767 u68 68),Z1421,Z1421⟩,⟨Z2611,Z7673,Z2611,Z2611⟩,(R Z4366 u127 127)⟩,⟨⟨Z652,(R Z5634 u117 117),Z652,Z652⟩,⟨Z1765,(R Z6866 u68 68),Z1765,Z1765⟩,(R (R u121 Z2964 121) u125 125),Z4688⟩,⟨⟨(R Z964 u84 84),Z5781,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2048,Z7145,Z2048,Z2048⟩,Z3530,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5399 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6454,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u109 Z2334 109),Z7497,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R Z4068 u93 93)⟩,⟨⟨Z440,(R (R Z5523 u93 93) u100 100),Z440,Z440⟩,⟨Z1560,(R Z6799 u68 68),Z1560,Z1560⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7741,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4450⟩,⟨⟨(R u7 Z722 7),(R Z5663 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z6946,Z1825,Z1825⟩,(R u121 Z3046 121),(R Z4936 u127 127)⟩,⟨⟨(R (R u20 Z996 20) u52 52),Z5838,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R u121 Z2125 121),(R Z7203 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3593,Z5259⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5425 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R Z6719 u68 68),Z1358,Z1358⟩,⟨Z2454,Z7542,Z2454,Z2454⟩,Z4231⟩,⟨⟨(R Z492 u76 76),(R (R Z5571 u93 93) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6818 u68 68),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2836,Z7823,Z2836,Z2836⟩,(R (R Z4511 u100 100) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5700 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z7043 u75 75),Z1924,Z1924⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5868 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2189,(R Z7253 u75 75),Z2189,Z2189⟩,Z3689,(R Z5308 u117 117)⟩⟩,⟨⟨⟨Z296,(R Z5452 u100 100),Z296,Z296⟩,⟨(R u20 Z1396 20),(R Z6742 u68 68),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u121 Z2535 121),Z7591,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4310 u127 127)⟩,⟨⟨(R u12 Z558 12),Z5606,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1723,(R Z6843 u68 68),Z1723,Z1723⟩,(R u57 Z2940 57),Z4598⟩,⟨⟨Z899,(R Z5742 u127 127),Z899,Z899⟩,⟨(R u7 Z1993 7),Z7084,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3388,(R Z5052 u117 117)⟩,⟨⟨(R u71 Z1163 71),Z6074,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2238 u75 75),Z7326,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3782,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5376,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),Z6350,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2260 12),(R Z7450 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3862⟩,⟨⟨(R u7 Z339 7),(R Z5504 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z6783 u68 68) u80 80),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2635 u52 52),Z7693,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4399 u93 93)⟩,⟨⟨Z663,(R Z5639 u117 117),Z663,Z663⟩,⟨Z1791,(R Z6875 u68 68),Z1791,Z1791⟩,(R u126 (R u121 Z2998 121) 126),Z4703⟩,⟨⟨(R u20 Z971 20),(R Z5788 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u120 Z2070 120),Z7155,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3563,Z5241⟩⟩,⟨⟨⟨Z88,Z5406,Z88,Z88⟩,⟨Z1322,Z6554,Z1322,Z1322⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7512,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z4113⟩,⟨⟨Z459,(R (R Z5530 u93 93) u100 100),Z459,Z459⟩,⟨Z1584,(R Z6803 u68 68),Z1584,Z1584⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7751,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4466 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5670 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z6958,Z1833,Z1833⟩,(R u121 Z3059 121),(R Z4951 u127 127)⟩,⟨⟨(R Z1070 u93 93),Z5845,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7211 u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3613,(R Z5267 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5431 u100 100),Z247,Z247⟩,⟨Z1368,(R Z6725 u68 68),Z1368,Z1368⟩,⟨(R u64 Z2471 64),Z7567,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z4254⟩,⟨⟨Z519,(R (R Z5580 u93 93) u127 127),Z519,Z519⟩,⟨(R u1 Z1672 1),(R Z6825 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2877 u117 117) u127 127),Z4531⟩,⟨⟨(R u65 Z851 65),(R (R Z5707 u100 100) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7049 u75 75),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 (R u62 Z3277 62) 64),Z5012⟩,⟨⟨Z1118,(R (R Z5970 u68 68) u80 80),Z1118,Z1118⟩,⟨Z2207,(R Z7265 u75 75),Z2207,Z2207⟩,Z3708,(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5463 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z6747 u68 68),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u121 Z2548 121),Z7598,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u12 Z562 12),Z5611,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1729,(R Z6848 u68 68),Z1729,Z1729⟩,(R u57 Z2947 57),(R Z4618 u127 127)⟩,⟨⟨(R Z912 u84 84),(R Z5752 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2007 71),Z7090,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3437,Z5195⟩,⟨⟨(R u71 Z1172 71),Z6130,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z7399 u80 80),Z2242,Z2242⟩,Z3801,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5381 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),Z6374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,(R Z7465 u80 80),Z2271,Z2271⟩,Z3868⟩,⟨⟨(R u71 Z364 71),(R Z5511 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z6788 u68 68) u80 80),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u116 Z2643 116),Z7707,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5645,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1814 u100 100),(R Z6884 u75 75),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3021 57),(R Z4716 u117 117)⟩,⟨⟨(R u20 Z976 20),Z5805,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2083,(R (R Z7191 u75 75) u80 80),Z2083,Z2083⟩,Z3569,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5411 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1338,Z6630,Z1338,Z1338⟩,⟨(R u109 Z2428 109),Z7522,(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R Z4119 u127 127)⟩,⟨⟨Z483,(R (R Z5550 u93 93) u127 127),Z483,Z483⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6808 u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7777,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u12 Z777 12),(R Z5675 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1843 u52 52),Z6985,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z3105 116),(R Z4977 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5852 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2164,(R Z7219 u75 75),Z2164,Z2164⟩,Z3656,Z5283⟩⟩,⟨⟨⟨Z284,Z5437,Z284,Z284⟩,⟨Z1376,(R (R Z6733 u68 68) u80 80),Z1376,Z1376⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7581,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z4276⟩,⟨⟨(R u12 Z550 12),(R Z5589 u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1692 65),(R Z6833 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4550 u127 127)⟩,⟨⟨Z864,(R Z5716 u127 127),Z864,Z864⟩,⟨(R Z1971 u110 110),(R Z7070 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3327,Z5019⟩,⟨⟨(R Z1128 u94 94),(R Z5990 u68 68),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2214,(R Z7273 u75 75),Z2214,Z2214⟩,Z3716,Z5321⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5468,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u12 Z1406 12),(R (R Z6753 u68 68) u75 75),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7608,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4336⟩,⟨⟨(R u12 Z566 12),(R Z5616 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1756,(R Z6856 u68 68),Z1756,Z1756⟩,(R u121 Z2952 121),Z4654⟩,⟨⟨(R Z916 u84 84),(R Z5760 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2018 71),Z7102,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3470,Z5201⟩,⟨⟨(R u20 Z1193 20),(R (R Z6174 u75 75) u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u12 Z2246 12),(R Z7407 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3808,(R Z5353 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19147 ok19147)
