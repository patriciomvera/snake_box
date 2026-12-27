import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452897726516) (lf 909831585313407038) (lf 57349)) (node (lf 1368103) (lf 1117009263874179116) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 8486529217773582450784) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7453250299084138692628) (lf 2023543) (lf 2023543))) (node (node (lf 9740205143287027277830) (lf 136347495137304) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452199) (lf 1144026463994478644) (lf 11745452199) (lf 11745452199)) (node (lf 12691900403601361141784) (lf 7231799291609604079624) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244303) (lf 101165136936982) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 17046683672) (lf 1204243) (lf 1204243)) (node (lf 104465954111648) (lf 15301640246) (lf 104465954111648) (lf 104465954111648)) (node (lf 6913024035) (lf 891787499989942280) (lf 6913024035) (lf 6913024035)) (node (lf 3309887) (lf 7453277327278972731424) (lf 3309887) (lf 3309887))) (node (node (lf 119857371897994) (lf 1026937269984591900) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933166964805) (lf 123158993305676) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 7010555458514021908492) (lf 131407411765419) (lf 131407411765419)) (node (lf 3473779) (lf 1071947978162110502) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335429) (lf 1117004867103031372) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 1035953265466703916) (lf 12416508041) (lf 12416508041)) (node (lf 15101173905) (lf 909801899371872264) (lf 15101173905) (lf 15101173905)) (node (lf 1693419988130267224) (lf 7969849205141493235732) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 81000833945388945089052676) (lf 426008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 1008926169741606964) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275482) (lf 6493974564656153624584) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 999881587628425238) (lf 3244315) (lf 3244315))) (node (node (lf 29139004465171) (lf 1144046255204073496) (lf 29139004465171) (lf 29139004465171)) (node (lf 42336097181763) (lf 1035953265466703926) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369781444) (lf 7010429357724455305228) (lf 15369781444) (lf 15369781444)) (node (lf 3195211) (lf 7969885240535582031904) (lf 3195211) (lf 3195211))) (node (node (lf 4228112411) (lf 1035951066443415580) (lf 4228112411) (lf 4228112411)) (node (lf 13490512009) (lf 119860995244116) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332299202606) (lf 909804097522712588) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473789) (lf 7453376411968333201450) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 123151745204276) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 5682227753418909384712) (lf 14698586323) (lf 14698586323)) (node (lf 140204243271902) (lf 5903651740395191353366) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1187979) (lf 136347495350296) (lf 1187979) (lf 1187979)) (node (lf 65425170161703) (lf 1117024657037197364) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913153249393756454942) (lf 7305658325498614562824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 738675008263716890) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 125351036878876) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 15033172026) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 675616916899020812) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 792723701350400036) (lf 3391835) (lf 3391835))) (node (node (lf 1318945) (lf 119852807651372) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918090) (lf 125358956118106) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452463) (lf 6493947549655459119124) (lf 140203773452463) (lf 140203773452463)) (node (lf 112159246352408) (lf 7453367408067613327408) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 13221798021) (lf 1117018060974129252) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 954873077803057204) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551708308) (lf 7010429355525432049672) (lf 118761551708308) (lf 118761551708308)) (node (lf 3482023) (lf 7453223278585886048278) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 1035940071326973976) (lf 1140957193) (lf 1140957193)) (node (lf 69823216672815) (lf 1035937872303685686) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 972878683709308936) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 7969885237237047148570) (lf 3391797) (lf 3391797))) (node (node (lf 18143619751945) (lf 109955995090972) (lf 18143619751945) (lf 18143619751945)) (node (lf 43435608825923) (lf 131954818023496) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500738633) (lf 7231844329804901122060) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 909828290939273254) (lf 3539301) (lf 3539301))) (node (node (lf 11476967587) (lf 139646432886828) (lf 11476967587) (lf 11476967587)) (node (lf 13758980293) (lf 131956831289446) (lf 13758980293) (lf 13758980293)) (node (lf 974899) (lf 7453205263087864905748) (lf 974899) (lf 974899)) (node (lf 116557292929052) (lf 972886383511928902) (lf 116557292929052) (lf 116557292929052))))) (node (node (node (node (lf 548869) (lf 1138742) (lf 7969885260326791331908) (lf 548869)) (node (lf 10847144912192639614982) (lf 15435874348) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714439) (lf 8634112179761805312100) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 7453277320681902964756) (lf 8523800679) (lf 8523800679))) (node (node (lf 106507) (lf 116553870049304) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 8191029983444245594120) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178773) (lf 7305793441184017317910) (lf 3178773) (lf 3178773))) (node (node (lf 5570256915) (lf 1026943867054456856) (lf 5570256915) (lf 5570256915)) (node (lf 5033746499) (lf 16643981366) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8781559980984648679432) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 909828290536620064) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 1144030862041055260) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 139651667968076) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 891813890684928012) (lf 130857655943338) (lf 130857655943338)) (node (lf 3408249) (lf 792726999885283370) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 981901276328181844) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 1080990361923141676) (lf 12416589961) (lf 12416589961)) (node (lf 16174882961) (lf 765696606900404250) (lf 16174882961) (lf 16174882961)) (node (lf 136905708208312) (lf 882786897804951572) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 918813498284261508) (lf 136347495333912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 1026943867054456884) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 7305631303900850290696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 6493974574551758274586) (lf 3440925) (lf 3440925))) (node (node (lf 46732801155093) (lf 116553870049308) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042054213) (lf 1144039658134208566) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369535652) (lf 7969660049559096819724) (lf 15369535652) (lf 15369535652)) (node (lf 3457357) (lf 909815092638990368) (lf 3457357) (lf 3457357))) (node (node (lf 6375858207) (lf 1117018059967332380) (lf 6375858207) (lf 6375858207)) (node (lf 119310502109321) (lf 131955623329876) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090799) (lf 6124994653782087483412) (lf 132507192090799) (lf 132507192090799)) (node (lf 3383707) (lf 8191264189316566958122) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 17046790270) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 136347495350324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 6493884492663606050824) (lf 14698569875) (lf 14698569875)) (node (lf 1148553160883421374) (lf 7453178242589612261398) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1695889) (lf 136347495383064) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 116553870164022) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862875) (lf 7305676339897124077576) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 828755800259641370) (lf 3326247) (lf 3326247))) (node (node (lf 10256632915856673923078) (lf 139646432870428) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907571875973) (lf 1026943867054456890) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 6272586616372495335436) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211615) (lf 7453367401470543560740) (lf 3211615) (lf 3211615))) (node (node (lf 10625756950164884652048) (lf 131948911951916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314800843) (lf 139652607492186) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762365821102) (lf 7305604288900155785236) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 125353386082328) (lf 891809490222497840) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 319495) (lf 1117021359777448042) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1035937872303685684) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 6494019608349008805910) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 1026937269984591896) (lf 3288473609) (lf 3288473609)) (node (lf 17114325167) (lf 1080976068271767606) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818464) (lf 7231979435594699227144) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522869) (lf 7453223284083444187168) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 918844280247222300) (lf 1269787) (lf 1269787)) (node (lf 12027628456416746422278) (lf 9371954905720602493000) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196222757368004680) (lf 720652913172807692) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342697) (lf 1071957877524906022) (lf 3342697) (lf 3342697))) (node (node (lf 12013887651) (lf 13422362668) (lf 12013887651) (lf 12013887651)) (node (lf 112713499443340) (lf 136355146301546) (lf 112713499443340) (lf 112713499443340)) (node (lf 13651122103079349665842) (lf 6493992585651732906004) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 128652189450268) (lf 111063023288394) (lf 128652189450268) (lf 128652189450268))))) (node (node (node (node (lf 548875) (lf 954873077803057159) (lf 8191327255104513048646) (lf 548875)) (node (lf 15503515811) (lf 17046683692) (lf 15503515811) (lf 15503515811)) (node (lf 16174932173) (lf 9150666049822886068324) (lf 16174932173) (lf 16174932173)) (node (lf 16712130791) (lf 891813891221798932) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155211) (lf 126450682658840) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795126800) (lf 14630469684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354006204616) (lf 6272586614173472079880) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162391) (lf 7969885235038023893014) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 1053967664244621336) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 1035947767908483126) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 5534689831825006821388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 7305766425083811184672) (lf 3162439) (lf 3162439))) (node (node (lf 1279038238836817932) (lf 15435874332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259970569) (lf 8486529206778466173004) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574827) (lf 7231979437793722482700) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 909828291207708714) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 1117009265149542484) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 1117024657037197356) (lf 101166211170440) (lf 101166211170440)) (node (lf 1080977173958426768) (lf 909820591069544490) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 69826438225983) (lf 891794097059708948) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 253969) (lf 116553870131224) (lf 253969) (lf 253969)) (node (lf 1387172460461703204) (lf 1080989262411497524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122060489244826) (lf 720650714149552136) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785))) (node (node (lf 83417800140907063963435012) (lf 136347495268380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97926681079912863791333380) (lf 1080992560946430006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 5682272791614206427148) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 828753601907441700) (lf 3473749) (lf 3473749))) (node (node (lf 14966595743) (lf 1117021358502264860) (lf 14966595743) (lf 14966595743)) (node (lf 50033081294923) (lf 9150566961834990714964) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735759) (lf 7305586274501646270484) (lf 140203907735759) (lf 140203907735759)) (node (lf 1879244807) (lf 891813893100847152) (lf 1879244807) (lf 1879244807)))) (node (node (node (lf 10000343173) (lf 1117012563684425818) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981793255562) (lf 475188) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308436063486623764) (lf 630578721601978376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227907) (lf 828750302432985110) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 981894675969933336) (lf 1302663) (lf 1302663)) (node (lf 1414164371814629418) (lf 126450682773558) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699612367) (lf 765686710423339016) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 7453277323980437848090) (lf 3260715) (lf 3260715))) (node (node (lf 10134634630) (lf 116553870131228) (lf 10134634630) (lf 10134634630)) (node (lf 125908377182341) (lf 112163608428616) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 7305604284502109274124) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408225) (lf 828755801064947750) (lf 3408225) (lf 3408225))) (node (node (lf 15100813457) (lf 116553870131244) (lf 15100813457) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 136354475212896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856913457) (lf 693635713455046676) (lf 62129856913457) (lf 62129856913457)) (node (lf 128652189450264) (lf 1071953475720249392) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 1368199) (lf 3489890328) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 954875276826345524) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 5682272789415183171592) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 8781415873493153955862) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 1144030862041055256) (lf 11879456909) (lf 11879456909)) (node (lf 1564849) (lf 1026937269984591926) (lf 1564849) (lf 1564849)) (node (lf 15101321377) (lf 855758702970912776) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 7305658338692754096160) (lf 3359035) (lf 3359035))) (node (node (lf 50031738740763) (lf 1026930672914726940) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736546106338197510) (lf 9150611991234194735176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801099) (lf 828753600296828940) (lf 61030076801099) (lf 61030076801099)) (node (lf 3162479) (lf 7453376409769309945894) (lf 3162479) (lf 3162479))) (node (node (lf 29140078338083) (lf 1080976068271767596) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449731147) (lf 8412724223781565628506) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 738671709728833556) (lf 1859795) (lf 1859795)) (node (lf 1138732) (lf 7305793463174249873470) (lf 1138732) (lf 1138732))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002668079775816) (lf 999917871512141912) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 1026943867054456876) (lf 12416508069) (lf 12416508069)) (node (lf 15101173961) (lf 9150666053121420951658) (lf 15101173961) (lf 15101173961)) (node (lf 66528440295513) (lf 101165002719252) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1155085) (lf 3624304664) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 15704342580) (lf 16174686383) (lf 16174686383)) (node (lf 52232909905947) (lf 7969687068957837836296) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 8191264178321450680342) (lf 3293463) (lf 3293463))) (node (node (lf 12013756563) (lf 1080990361923141656) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 1035951066443415606) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170628) (lf 6124985642184786214924) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3293511) (lf 7305793446681575456800) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 17046683676) (lf 2214846487) (lf 2214846487)) (node (lf 13490512069) (lf 9150621000632472748108) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 7453367388276404027404) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375485) (lf 7453340383171314171946) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (node (lf 25841543503907) (lf 109955995058228) (lf 25841543503907) (lf 25841543503907)) (node (lf 1728595) (lf 107759992111172) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 8781559987581718446100) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 385055) (lf 125351036895256) (lf 385055) (lf 385055)) (node (lf 34638307680295) (lf 1080990361923141684) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 6272631660065350516762) (lf 3293473) (lf 3293473))) (node (node (lf 14228299922) (lf 109955995041820) (lf 14228299922) (lf 14228299922)) (node (lf 125907571876035) (lf 1117002666804314170) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 6493929530858903093260) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227993) (lf 7969759141945038684196) (lf 3227993) (lf 3227993))) (node (node (lf 12819095703) (lf 3624304684) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 8855464092651374805076) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 675621314945531924) (lf 131407411994799) (lf 131407411994799)) (node (lf 9060122648) (lf 1071957878195994672) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 11074117765) (lf 1053965467436007520) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 126450682773556) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 6124985639985762959368) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 7969714098252183502870) (lf 3318163) (lf 3318163))) (node (node (lf 1695903) (lf 1080973869248479256) (lf 1695903) (lf 1695903)) (node (lf 34638576148527) (lf 954873077803057206) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621479582) (lf 7969786148149640167432) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211569) (lf 999900282681540634) (lf 3211569) (lf 3211569))) (node (node (lf 48929945346069) (lf 126450682740764) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670170696942895236) (lf 8634031099575349706824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 6125039685380314759180) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391845) (lf 8781442903887011250214) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 125351036895276) (lf 2885984291) (lf 2885984291)) (node (lf 182524098199620) (lf 131956697071716) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175186096) (lf 828750302298767380) (lf 16175186096) (lf 16175186096)) (node (lf 9060122652) (lf 891820490707484740) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 9739988966106397196292) (lf 119852807454744) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702699) (lf 1026932871938015284) (lf 11879702699) (lf 11879702699)) (node (lf 53332287234073) (lf 6272568599774962565128) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 1187977) (lf 15435874328) (lf 1187977) (lf 1187977)) (node (lf 1515697) (lf 1117009263874179126) (lf 1515697) (lf 1515697)) (node (lf 6913040483) (lf 882780300735184904) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 7453250305681208459296) (lf 3162431) (lf 3162431))) (node (node (lf 85232590957989897410068490) (lf 13690830876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1035937878814244998) (lf 9150666034429723279432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1630363545428901930) (lf 828755799320117260) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457393) (lf 8191264187117543702566) (lf 3457393) (lf 3457393))) (node (node (lf 10773348927598900822020) (lf 981901273039798316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695947) (lf 8855464095949909688410) (lf 1695947) (lf 1695947)) (node (lf 991349) (lf 747678908983590932) (lf 991349) (lf 991349)) (node (lf 425995) (lf 7969885257028256448574) (lf 425995) (lf 425995)))))) (node (node (node (node (node (lf 90117) (lf 136348502523956) (lf 8781560010671462629438) (lf 90117)) (node (lf 56628003266595) (lf 1144030862041055276) (lf 56628003266595) (lf 56628003266595)) (node (lf 14966972619) (lf 8634103170363527299168) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 7969759133148945661972) (lf 8523817079) (lf 8523817079))) (node (node (lf 13490004101) (lf 139646432673816) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 14227767348) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493385) (lf 7305586267904576503816) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260687) (lf 7305766419586253045782) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 1026940568519524376) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 15435874358) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 7969903241739952013320) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7969786161343779700768) (lf 3350935) (lf 3350935))) (node (node (lf 119857170497674) (lf 1035944469373550620) (lf 119857170497674) (lf 119857170497674)) (node (lf 57729259987013) (lf 125358016593996) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 7453277316283856453644) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539315) (lf 828759099868315690) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 1080989262411497516) (lf 12416589989) (lf 12416589989)) (node (lf 16174915729) (lf 666609718516678668) (lf 16174915729) (lf 16174915729)) (node (lf 136905775325369) (lf 8191210134026410508308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81000834017446539126980612) (lf 125351036878872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 1026940568519524404) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224209946) (lf 828750301493461000) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 6051252716781923729434) (lf 3277083) (lf 3277083))) (node (node (lf 46732801122323) (lf 3490021404) (lf 46732801122323) (lf 46732801122323)) (node (lf 46734412128323) (lf 1053967664244621366) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369781412) (lf 7231790286609372577804) (lf 15369781412) (lf 15369781412)) (node (lf 3293515) (lf 891800694129475616) (lf 3293515) (lf 3293515))) (node (node (lf 6375596059) (lf 1080987063388209180) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125705) (lf 123159530176596) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192090855) (lf 972854492306014220) (lf 132507192090855) (lf 132507192090855)) (node (lf 3506557) (lf 7969885246033140170794) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1409392645) (lf 15704612970) (lf 1409392645) (lf 1409392645)) (node (lf 58827831861283) (lf 125351036895284) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 5903588682303826657288) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271870) (lf 828747003898052630) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1187975) (lf 112155286781976) (lf 1187975) (lf 1187975)) (node (lf 65425170161687) (lf 1144046255204073524) (lf 65425170161687) (lf 65425170161687)) (node (lf 105785658228184424664121374) (lf 7453232278088559411208) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 30238650343447) (lf 126450682724380) (lf 30238650343447) (lf 30238650343447)) (node (lf 125907840344261) (lf 15435874362) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 5903651734897633214476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 909828290805055524) (lf 3473755) (lf 3473755))) (node (node (lf 53328528777241) (lf 123151745187884) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291233317385788735498) (lf 126458467762266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762366017742) (lf 828747003763834900) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 116557292929048) (lf 882802290967740464) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 1105927) (lf 1117018061242564708) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 13422362676) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 7231790284410349322248) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3547567) (lf 7969732112650693017622) (lf 3547567) (lf 3547567))) (node (node (lf 2214731789) (lf 1117004865827602456) (lf 2214731789) (lf 2214731789)) (node (lf 11732412989545260630046) (lf 954875276826345526) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018337) (lf 999900281473581064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 909811794104107034) (lf 3424565) (lf 3424565))) (node (node (lf 48930482233365) (lf 116553870163996) (lf 48930482233365) (lf 48930482233365)) (node (lf 56629748359235) (lf 136352864600136) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642313) (lf 7305631306099873546252) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424615) (lf 972878685722574886) (lf 3424615) (lf 3424615))) (node (node (lf 12013838499) (lf 475180) (lf 12013838499) (lf 12013838499)) (node (lf 13758980237) (lf 136354877866086) (lf 13758980237) (lf 13758980237)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091)) (node (lf 1105948) (lf 108864000032838) (lf 1105948) (lf 1105948))))) (node (node (node (node (lf 286727) (lf 119856096297014) (lf 891820485338775620) (lf 286727)) (node (lf 10847144912193109417990) (lf 15704342572) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040845519) (lf 8855473108646722584676) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 7969786154746709934100) (lf 8523800631) (lf 8523800631))) (node (node (lf 221195) (lf 360472) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1080980466318344244) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867454554312) (lf 675614717875765256) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195157) (lf 882787997316579350) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 1035951066443415576) (lf 10134659219) (lf 10134659219)) (node (lf 97322144410151951708749891) (lf 17046683702) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772475619) (lf 8191327221019652587528) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 972878685319921696) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 14630469660) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 9150566957436944203852) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207784521898) (lf 909828289194442764) (lf 129207784521898) (lf 129207784521898)) (node (lf 3424633) (lf 855785095679164458) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 1035944471588290644) (lf 1204363) (lf 1204363)) (node (lf 828759099600830600) (lf 1144040757645852716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16175079569) (lf 909811794976522266) (lf 16175079569) (lf 16175079569)) (node (lf 16711876792) (lf 7453376399873705295892) (lf 16711876792) (lf 16711876792))) (node (node (lf 112159850864778) (lf 139646432870424) (lf 112159850864778) (lf 112159850864778)) (node (lf 3959873587) (lf 1035951066443415604) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 7453205256490795139080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 828750302701420570) (lf 3473693) (lf 3473693))) (node (node (lf 29139004465157) (lf 360476) (lf 29139004465157) (lf 29139004465157)) (node (lf 55531042086981) (lf 1053968763756265526) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 8781559994178788212768) (lf 3490125) (lf 3490125))) (node (node (lf 10805829787) (lf 1144039658134208540) (lf 10805829787) (lf 10805829787)) (node (lf 14564270217) (lf 136353669906516) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735783) (lf 6493929535256949604372) (lf 140203907735783) (lf 140203907735783)) (node (lf 3441023) (lf 909820590197129258) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630683653) (lf 1026940571136852058) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 139646432886836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 7305541231908302716936) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7969687076654419230742) (lf 3162371) (lf 3162371))) (node (node (lf 1302667) (lf 918844280247222296) (lf 1302667) (lf 1302667)) (node (lf 2039993) (lf 475190) (lf 2039993) (lf 2039993)) (node (lf 123710025195679) (lf 7453250292487068925960) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 7453250302382673575962) (lf 3162411) (lf 3162411))) (node (node (lf 10256632915856606773254) (lf 3892756508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377247941) (lf 1035951066443415610) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 828747003226963980) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 7453376408669798318116) (lf 3277151) (lf 3277151))) (node (node (lf 10625756950164884619280) (lf 136347495333932) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8043708269824413548682) (lf 125359358771296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762097385646) (lf 7453178241490100633620) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 125351036649483) (lf 909823888732012592) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 581639) (lf 1117024658312331376) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1080973869248479284) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 8191020976244990836744) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 828755799991205910) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 1035944469373550616) (lf 3288604689) (lf 3288604689)) (node (lf 17114325151) (lf 1117004865827602486) (lf 17114325151) (lf 17114325151)) (node (lf 193520556769312) (lf 7305766411889671651336) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359031) (lf 6272640670563140157472) (lf 3359031) (lf 3359031))) (node (node (lf 32437673631771) (lf 954873077803057180) (lf 32437673631771) (lf 32437673631771)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 7453223273088327909388) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359083) (lf 7453340380972290916390) (lf 3359083) (lf 3359083))) (node (node (lf 15235113123) (lf 1035937872303685676) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 136355548954736) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 828752501322055700) (lf 2023651) (lf 2023651)) (node (lf 136347495137287) (lf 999917876880851032) (lf 136347495137287) (lf 136347495137287))))) (node (node (node (node (lf 286739) (lf 13422878792) (lf 972886378143219782) (lf 286739)) (node (lf 15503581351) (lf 1008926169741606956) (lf 15503581351) (lf 15503581351)) (node (lf 15101190345) (lf 9150639029324633423974) (lf 15101190345) (lf 15101190345)) (node (lf 17114783975) (lf 909828289731313684) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 131948911886360) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 15033172020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354476007624) (lf 828747002958528520) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211543) (lf 891795196571336726) (lf 3211543) (lf 3211543))) (node (node (lf 10403111059) (lf 1080989262411497496) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 1080983764853276726) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7453340377673756033056) (lf 3211591) (lf 3211591))) (node (node (lf 1279039888305586188) (lf 15704342556) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57730333745161) (lf 8855464088253328293964) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574823) (lf 7453340366678639755276) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539321) (lf 101166479114282) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 1144030862913814612) (lf 1597587) (lf 1597587)) (node (lf 101166882275464) (lf 1144046255204073516) (lf 101166882275464) (lf 101166882275464)) (node (lf 1080987069697327248) (lf 909823889604427824) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1720444884563640414) (lf 7969903248337021779988) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 385041) (lf 442392) (lf 385041) (lf 385041)) (node (lf 1387172460461703188) (lf 1117018059967332404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122060489179290) (lf 8781370829800298774536) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211553) (lf 7453205266386399789082) (lf 3211553) (lf 3211553))) (node (node (lf 83418980732527781374738436) (lf 139646432804892) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97926681115941660810297348) (lf 1144046255204073526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 5903633720499123699724) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 7453232293481722200100) (lf 3490133) (lf 3490133))) (node (node (lf 10671579287) (lf 1117024657037197340) (lf 10671579287) (lf 10671579287)) (node (lf 58829174317131) (lf 8412724220483030745172) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203907735727) (lf 7453160227091591118868) (lf 140203907735727) (lf 140203907735727)) (node (lf 9059926040) (lf 909828291610361904) (lf 9059926040) (lf 9059926040)))) (node (node (node (lf 11074084997) (lf 1144034161448697946) (lf 11074084997) (lf 11074084997)) (node (lf 128654538793098) (lf 119852807700532) (lf 128654538793098) (lf 128654538793098)) (node (lf 12544308434414017740820) (lf 5534689829625983565832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3252619) (lf 7010483406417541988374) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 1026930672914726936) (lf 1433735) (lf 1433735)) (node (lf 1414164371814629402) (lf 128649974464566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699612319) (lf 8781415865796572561416) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 792718203792261146) (lf 3309867) (lf 3309867))) (node (node (lf 10604437638) (lf 442396) (lf 10604437638) (lf 10604437638)) (node (lf 8412670172896167502018) (lf 9150503904843137646664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 7453178237092054122508) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440993) (lf 7453250308979743342630) (lf 3440993) (lf 3440993))) (node (node (lf 123156108132496) (lf 442412) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058124478159274122) (lf 139653010145376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713640) (lf 6051252713483388846100) (lf 202317723713640) (lf 202317723713640)) (node (lf 136348502523928) (lf 891817192172601406) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 1630343) (lf 3624108056) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 13690830900) (lf 4228243495) (lf 4228243495)) (node (lf 48933972287513) (lf 5903633718300100444168) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 7305703369191469744150) (lf 3178765) (lf 3178765))) (node (node (lf 1187981) (lf 14630469656) (lf 1187981) (lf 1187981)) (node (lf 12819308721) (lf 1035944469373550646) (lf 12819308721) (lf 12819308721)) (node (lf 15101272225) (lf 7305793433487435923464) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 7453232291282698944544) (lf 3473723) (lf 3473723))) (node (node (lf 85231410240267290920763402) (lf 1035937872303685660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127007486189767) (lf 8855473093253559795784) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 7453232280287582666764) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 7969885243834116915238) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 1117004865827602476) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 8486511200076538052698) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763)) (node (lf 136348770959404) (lf 7453367415764194721854) (lf 136348770959404) (lf 136348770959404))))) (node (node (node (node (lf 1106053) (lf 954875280517398604) (lf 1071975465952804952) (lf 1106053)) (node (lf 11208532105) (lf 1035951066443415596) (lf 11208532105) (lf 11208532105)) (node (lf 16174915785) (lf 9372063010803357253738) (lf 16174915785) (lf 16174915785)) (node (lf 13872496543863466164312) (lf 1071957876316946452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 24740957921293) (lf 3892740120) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 16107044916) (lf 16174686383) (lf 16174686383)) (node (lf 52232909840411) (lf 8191047997842755108872) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 909809595080851478) (lf 3326231) (lf 3326231))) (node (node (lf 14161240211) (lf 1144040757645852696) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 1053965465221333046) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 6272559594774731063308) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342663) (lf 7453367399271520305184) (lf 3342663) (lf 3342663))) (node (node (lf 4228128799) (lf 1026940568519524380) (lf 4228128799) (lf 4228128799)) (node (lf 119310502125765) (lf 9150639015030982262860) (lf 119310502125765) (lf 119310502125765)) (node (lf 110621361578709332567834670) (lf 882782499758440460) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3391869) (lf 855777394668585002) (lf 3391869) (lf 3391869)))) (node (node (node (lf 872488965) (lf 15033524320) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 112155286749236) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 108859503738950) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388927) (lf 972858890352525332) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 647199) (lf 126450682740760) (lf 647199) (lf 647199)) (node (lf 34638307680279) (lf 1117019159478976564) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034767) (lf 7453223270889304653832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 6493992588950267789338) (lf 3195173) (lf 3195173))) (node (node (lf 116558232961156) (lf 116553870114844) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289283) (lf 1117004865827602490) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 7305586270103599759372) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277145) (lf 765702103586127908) (lf 3277145) (lf 3277145))) (node (node (lf 14966579351) (lf 109955995041836) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 9150611997831264501844) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773485263) (lf 6051225691885624573972) (lf 140203773485263) (lf 140203773485263)) (node (lf 9328558104) (lf 7231979457584931782704) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 13221601413) (lf 1117015861950873696) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 131948912001076) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 6272559592575707807752) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326211) (lf 720658410730946582) (lf 3326211) (lf 3326211))) (node (node (lf 1695919) (lf 1117002666804314136) (lf 1695919) (lf 1695919)) (node (lf 34638576148511) (lf 13422362678) (lf 34638576148511) (lf 34638576148511)) (node (lf 9371954918371161129118) (lf 855785093397463048) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244337) (lf 7453340374375221149722) (lf 3244337) (lf 3244337))) (node (node (lf 18143619768329) (lf 128649974431772) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172895966150788) (lf 9150539933640156676168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 6272613637970259607564) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 855785095410728998) (lf 3424613) (lf 3424613))) (node (node (lf 2886000675) (lf 126450682740780) (lf 2886000675) (lf 2886000675)) (node (lf 182524098199564) (lf 136354743648356) (lf 182524098199564) (lf 182524098199564)) (node (lf 974965) (lf 7010483405318030360596) (lf 974965) (lf 974965)) (node (lf 9328558108) (lf 909834889216999492) (lf 9328558108) (lf 9328558108)))) (node (node (node (lf 79791760533807327459983364) (lf 125351036682264) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 1035940071326974004) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 6493929528659879837704) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 909828289865531414) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 15704342552) (lf 11879587985) (lf 11879587985)) (node (lf 1515681) (lf 1144030862041055286) (lf 1515681) (lf 1515681)) (node (lf 7181475939) (lf 7453376393276635529224) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 765699904562872352) (lf 3211583) (lf 3211583))) (node (node (lf 120407194820755) (lf 1117004865827602460) (lf 120407194820755) (lf 120407194820755)) (node (lf 1035941177416278150) (lf 8486457149184428113996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1630361895557480490) (lf 7453250294686092181516) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 909818391173873702) (lf 3482023) (lf 3482023))) (node (node (lf 15369281699) (lf 1008922871206674476) (lf 15369281699) (lf 15369281699)) (node (lf 1695943) (lf 9150612001129799385178) (lf 1695943) (lf 1695943)) (node (lf 958565) (lf 6494019607249497178132) (lf 958565) (lf 958565)) (node (lf 119855827861556) (lf 891817186803892286) (lf 119855827861556) (lf 119855827861556)))))) (node (node (node (node (node (lf 155653) (lf 136348770959412) (lf 972881980096708670) (lf 155653)) (node (lf 10846928735012479320070) (lf 15033172012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 8634112177562782056544) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 765693307493105684) (lf 8121147495) (lf 8121147495))) (node (node (lf 900799099506311300) (lf 3490021400) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 1008922871206674484) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930389) (lf 7453160220494521352200) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 7453340372176197894166) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 1035947767908483096) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 15704342582) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 8191264170624869285896) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 792721502327144480) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 1080980466318344220) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 40136939708425) (lf 126457528238156) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139978) (lf 7969786150348663422988) (lf 130857656139978) (lf 130857656139978)) (node (lf 3252619) (lf 7453277332776530870314) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 14228217940) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 1117018059967332396) (lf 11879620745) (lf 11879620745)) (node (lf 16175079625) (lf 891789699885613068) (lf 16175079625) (lf 16175079625)) (node (lf 16712122584) (lf 855765300040679444) (lf 16712122584) (lf 16712122584))) (node (node (lf 81000834017453136398098442) (lf 126450682724376) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3691421747) (lf 1080983764853276724) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 7010483398720960593928) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 6125039693076896153626) (lf 3293467) (lf 3293467))) (node (node (lf 29139004497941) (lf 3624239132) (lf 29139004497941) (lf 29139004497941)) (node (lf 46734412161093) (lf 1080989262411497526) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909249589412) (lf 7305577262904345001996) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342667) (lf 7969903254934091546656) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 1035953265466703900) (lf 4228112407) (lf 4228112407)) (node (lf 14564270277) (lf 125358553464916) (lf 14564270277) (lf 14564270277)) (node (lf 140203907735787) (lf 5682272796012252938260) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539325) (lf 891806191687614506) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2483134469) (lf 16644104312) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 126450682740788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 6051162634893771505672) (lf 14295916691) (lf 14295916691)) (node (lf 140204243140798) (lf 7010456384819777716246) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302673) (lf 116553870163992) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1144050653250650164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357932668928030) (lf 6494019600652427411464) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260711) (lf 7305658335394219212826) (lf 3260711) (lf 3260711))) (node (node (lf 84022336846697872777953286) (lf 131948911951900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377215173) (lf 16643981370) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 6051225687487578062860) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 101166076461092) (lf 3490139) (lf 3490139))) (node (node (lf 10625473221738958618640) (lf 125351036878892) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 120410416455883) (lf 131956025983066) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762366017710) (lf 7010456383720266088468) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 1105944) (lf 7453376415266868084784) (lf 1105944) (lf 1105944)))) (node (node (node (lf 73735) (lf 1117019160485757030) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 981894675969933364) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 7305577260705321746440) (lf 117112082825364) (lf 117112082825364)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 14227767320) (lf 3288473613) (lf 3288473613)) (node (lf 11732696719070832476190) (lf 981896874993221686) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 193520556818520) (lf 101164197412872) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473717) (lf 972862188887408666) (lf 3473717) (lf 3473717))) (node (node (lf 48929945329673) (lf 131948912001052) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630151028807) (lf 139651399532616) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044900) (lf 7453205258689818394636) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3228009) (lf 999900283486847014) (lf 3228009) (lf 3228009))) (node (node (lf 15235063971) (lf 126450682773548) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 139653412798566) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 720657311219318804) (lf 811059) (lf 811059)) (node (lf 1138716) (lf 1071965575314260038) (lf 1138716) (lf 1138716))))) (node (node (node (node (lf 155659) (lf 475147) (lf 972885278631592004) (lf 155659)) (node (lf 88859811120685952352403462) (lf 16107044908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214409) (lf 9150621013826612281444) (lf 13893214409) (lf 13893214409)) (node (lf 7986798647) (lf 792714905257377812) (lf 7986798647) (lf 7986798647))) (node (node (lf 352267) (lf 123151745122328) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1117009263874179124) (lf 1450033) (lf 1450033)) (node (lf 123159866671304) (lf 8781325793804024987656) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227925) (lf 8781532967083465801750) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 1144037459110920216) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1008926169741606966) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 972852293282758664) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 999900283084193824) (lf 3227973) (lf 3227973))) (node (node (lf 18143888187405) (lf 15033171996) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 8486511192379956658252) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 101164465848332) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 882806693443436586) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 1053958870366240852) (lf 1335435) (lf 1335435)) (node (lf 101166882275492) (lf 1080992560946429996) (lf 101166882275492) (lf 101166882275492)) (node (lf 1080987069697327304) (lf 909817292534661156) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3113076) (lf 7969885233938512265236) (lf 3113076) (lf 3113076))) (node (node (lf 112159649513604) (lf 109955995058200) (lf 112159649513604) (lf 112159649513604)) (node (lf 12013813906) (lf 1080987063388209204) (lf 12013813906) (lf 12013813906)) (node (lf 120410684874907) (lf 7969714090555602108424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7010483408616565243930) (lf 3490077) (lf 3490077))) (node (node (lf 46732801187861) (lf 119852807585820) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115943860034904130) (lf 1080990361923141686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273482279) (lf 666609717644263436) (lf 57731273482279) (lf 57731273482279)) (node (lf 3391829) (lf 972865487422292000) (lf 3391829) (lf 3391829))) (node (node (lf 10805829783) (lf 1080990361923141660) (lf 10805829783) (lf 10805829783)) (node (lf 972888033719779464) (lf 139652204838996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192058063) (lf 828744804740546580) (lf 132507192058063) (lf 132507192058063)) (node (lf 9328361479) (lf 8781559999676346351658) (lf 9328361479) (lf 9328361479)))) (node (node (node (lf 4630814725) (lf 1053962168901124186) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 109955995090996) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933972254741) (lf 7453115184498247565320) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 693636812966674454) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 954873077803057176) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 123151745237046) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 7969759126551875895304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 828759098794573850) (lf 3195179) (lf 3195179))) (node (node (lf 86871553228934) (lf 109955995058204) (lf 86871553228934) (lf 86871553228934)) (node (lf 117111747289221) (lf 1117018059967332410) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 7010456379322219577356) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 909817291662245924) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164750401552) (lf 139646432870444) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8634004080183119200394) (lf 128657893703776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372022478413690945710) (lf 7969687075554907602964) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 125353654517784) (lf 8781560002974881234992) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1122439) (lf 1144050654123114616) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1117002666804314164) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 666607518621007880) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 7453250300183650320406) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 1080980466318344216) (lf 9731940489) (lf 9731940489)) (node (lf 139650795946142) (lf 14227767350) (lf 139650795946142) (lf 139650795946142)) (node (lf 15101321433) (lf 7453340364479616499720) (lf 15101321433) (lf 15101321433)) (node (lf 3408183) (lf 828753601639006240) (lf 3408183) (lf 3408183))) (node (node (lf 50031738724379) (lf 13422362652) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736542807803314182) (lf 8634103157169387765832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196226605860028488) (lf 7969732107153134878732) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3441003) (lf 7453367402570055188518) (lf 3441003) (lf 3441003))) (node (node (lf 8338730055520019054755) (lf 1117002666804314156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 139654083887216) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635)) (node (lf 136348770959388) (lf 118759604682840) (lf 136348770959388) (lf 136348770959388))))) (node (node (node (node (lf 548883) (lf 1026930672914726923) (lf 972888577166475338) (lf 548883)) (node (lf 1035923583015338118) (lf 1080983764853276716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932169) (lf 9150666050922397696102) (lf 16174932169) (lf 16174932169)) (node (lf 139654621749478) (lf 972878684514615316) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1400971) (lf 136347495268376) (lf 1400971) (lf 1400971)) (node (lf 1369155862660497424) (lf 15301640244) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1117015867454554312) (lf 7305604282303086018568) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227927) (lf 8781541974282720559126) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 1117018059967332376) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 1117012562409111606) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264549) (lf 5903624713299868942348) (lf 57731139264549) (lf 57731139264549)) (node (lf 3227975) (lf 7969849211738563002400) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 16107044892) (lf 1302559) (lf 1302559)) (node (lf 12101532535098123534404) (lf 9150611993433217990732) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856897103) (lf 7969849200743446724620) (lf 62129856897103) (lf 62129856897103)) (node (lf 3187075) (lf 1071957877793341482) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 14630838362) (lf 1597603) (lf 1597603)) (node (lf 101166882259080) (lf 1144050653250650156) (lf 101166882259080) (lf 101166882259080)) (node (lf 1080987069697294480) (lf 111063023394890) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1720444884563640382) (lf 8191264177221939052564) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 647185) (lf 119852807667736) (lf 647185) (lf 647185)) (node (lf 11363716796102272647188) (lf 1144039658134208564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410617757850) (lf 6272631650169745866760) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 7969714100451206758426) (lf 3244321) (lf 3244321))) (node (node (lf 10000416900) (lf 3624304668) (lf 10000416900) (lf 10000416900)) (node (lf 97926681115943860034904068) (lf 1144050653250650166) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 6051207673089068548108) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 828755800930730020) (lf 3539285) (lf 3539285))) (node (node (lf 12819095707) (lf 1144046255204073500) (lf 12819095707) (lf 12819095707)) (node (lf 50032947060803) (lf 8486511196778003169364) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203773485287) (lf 7969669061156398088212) (lf 140203773485287) (lf 140203773485287)) (node (lf 9328361496) (lf 972878686393663536) (lf 9328361496) (lf 9328361496)))) (node (node (node (lf 13221568645) (lf 1026943869671735392) (lf 13221568645) (lf 13221568645)) (node (lf 128654337392778) (lf 123151745237044) (lf 128654337392778) (lf 128654337392778)) (node (lf 12544308436063486509076) (lf 5682263782215928414216) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260675) (lf 7305631311597431685142) (lf 3260675) (lf 3260675))) (node (node (lf 1695879) (lf 1035937872303685656) (lf 1695879) (lf 1695879)) (node (lf 1414162721943142426) (lf 136347495383094) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621479630) (lf 7305703361494888349704) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3457325) (lf 891813891624452122) (lf 3457325) (lf 3457325))) (node (node (lf 18143619768341) (lf 119852807667740) (lf 18143619768341) (lf 18143619768341)) (node (lf 7822338331541218279556) (lf 116561655005256) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 7969687071156861091852) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 828759099599880230) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 119852807667756) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 126459138850916) (lf 1679437) (lf 1679437)) (node (lf 202317723713584) (lf 6125039689778361270292) (lf 202317723713584) (lf 202317723713584)) (node (lf 136348770959384) (lf 909831590682116158) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 1122313) (lf 3892543512) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 981896874993221684) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865689) (lf 6051207670890045292552) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 7453277321781414592534) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 15033171992) (lf 10805715081) (lf 10805715081)) (node (lf 12819308705) (lf 1053958868151468086) (lf 12819308705) (lf 12819308705)) (node (lf 123709958062240) (lf 7453367386077380771848) (lf 123709958062240) (lf 123709958062240)) (node (lf 3506491) (lf 747685506053357600) (lf 3506491) (lf 3506491))) (node (node (lf 85232590831888008332066826) (lf 1053952271081603100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 927851487757353094) (lf 9150620998433449492552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630363545429098570) (lf 7969741114352389636108) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309935) (lf 891803992664358950) (lf 3309935) (lf 3309935))) (node (node (lf 10773132750418740527108) (lf 1144026463994478636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449731143) (lf 8634085152666482901082) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 7453232284685629177876) (lf 1728691) (lf 1728691)) (node (lf 116557292929076) (lf 882809987549134910) (lf 116557292929076) (lf 116557292929076))))) (node (node (node (node (lf 1138821) (lf 981896878281670732) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 1117015860944044076) (lf 12416589991) (lf 12416589991)) (node (lf 13758963857) (lf 9372063014101892137072) (lf 13758963857) (lf 13758963857)) (node (lf 1693419988264583272) (lf 7305766418486741418004) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 42334217805837) (lf 109955995041816) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450129) (lf 16643981364) (lf 1450129) (lf 1450129)) (node (lf 50033349713947) (lf 693629116385280008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 8781559988681230073878) (lf 3162395) (lf 3162395))) (node (node (lf 7748434236364146507923) (lf 1117021358502264856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 1080987063388209206) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 6493920523659648335884) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457353) (lf 882793494874718240) (lf 3457353) (lf 3457353))) (node (node (lf 6375612447) (lf 1117012562409111580) (lf 6375612447) (lf 6375612447)) (node (lf 110514274869385) (lf 9150666036628746534988) (lf 110514274869385) (lf 110514274869385)) (node (lf 110620845065368920025317422) (lf 7453376395475658784780) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3416479) (lf 8781505956480817807402) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 15301959780) (lf 1409359877) (lf 1409359877)) (node (lf 32438613270563) (lf 116553870131252) (lf 32438613270563) (lf 32438613270563)) (node (lf 5704933443) (lf 5460866824533992112136) (lf 5704933443) (lf 5704933443)) (node (lf 140204310257855) (lf 999880488116797460) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 647215) (lf 128649974431768) (lf 647215) (lf 647215)) (node (lf 30239992635415) (lf 1144040757645852724) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701915) (lf 7969732104954111623176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 828752501724708890) (lf 3227941) (lf 3227941))) (node (node (lf 116558232961156) (lf 426012) (lf 116558232961156) (lf 116558232961156)) (node (lf 125907840311491) (lf 14227767354) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 7453160222693544607756) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342681) (lf 7453277329477995986980) (lf 3342681) (lf 3342681))) (node (node (lf 14966841503) (lf 116553870114860) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 8634112170965712289876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485231) (lf 6125012668180596998164) (lf 140203773485231) (lf 140203773485231)) (node (lf 9060139032) (lf 7453340386469849055280) (lf 9060139032) (lf 9060139032)))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 136347495383092) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 6493920521460625080328) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 6272631657866327261206) (lf 3416479) (lf 3416479))) (node (node (lf 7600842271574581133446) (lf 13690830872) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823216705591) (lf 981894675969933366) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621381278) (lf 891813890416492552) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309873) (lf 7453367395972985421850) (lf 3309873) (lf 3309873))) (node (node (lf 48930482233367) (lf 131948911968284) (lf 48930482233367) (lf 48930482233367)) (node (lf 8412670172896167501956) (lf 119860189937736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 828750301761896460) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457381) (lf 882806693175001126) (lf 3457381) (lf 3457381))) (node (node (lf 6644129827) (lf 131948911968300) (lf 6644129827) (lf 6644129827)) (node (lf 1495237412451287052) (lf 139653278580836) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 7231844334202947633172) (lf 974947) (lf 974947)) (node (lf 9060139036) (lf 107764488405060) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 9740205138888510980100) (lf 126450682527768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 1080976068271767604) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 828744803935240200) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 972878684648833046) (lf 3162383) (lf 3162383))) (node (node (lf 1319057) (lf 16107044888) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 14630469686) (lf 1450145) (lf 1450145)) (node (lf 7181492323) (lf 7969885227341442498568) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 8781415878990712094752) (lf 3244351) (lf 3244351))) (node (node (lf 86871821664394) (lf 1144026463994478620) (lf 86871821664394) (lf 86871821664394)) (node (lf 1035941177349128326) (lf 8855392030659290234956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 7969759128750899150860) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359091) (lf 8781559997477323096102) (lf 3359091) (lf 3359091))) (node (node (lf 15369281669) (lf 1035944469373550636) (lf 15369281669) (lf 15369281669)) (node (lf 1827023) (lf 9150639022727563657306) (lf 1827023) (lf 1827023)) (node (lf 958549) (lf 828755799856988180) (lf 958549) (lf 958549)) (node (lf 119856096297012) (lf 7969903271426765963326) (lf 119856096297012) (lf 119856096297012)))))) (node (node (node (node (node (lf 286725) (lf 1105974) (lf 7453376426261984362564) (lf 286725)) (node (lf 10847144907794593103878) (lf 15301640236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 828759098391920660) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 3624239128) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1026937269984591924) (lf 12819226791) (lf 12819226791)) (node (lf 136903762026697) (lf 7969669054559328321544) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326223) (lf 7969849206241004863510) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 1117012562409111576) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 16107044918) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 909801898499457032) (lf 15369789635) (lf 15369789635)) (node (lf 3457347) (lf 891813892027105312) (lf 3457347) (lf 3457347))) (node (node (lf 18143888236565) (lf 1117009263874179100) (lf 18143888236565) (lf 18143888236565)) (node (lf 57730333745223) (lf 136353133035596) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857656139946) (lf 792710507210866700) (lf 130857656139946) (lf 130857656139946)) (node (lf 3375481) (lf 7969786166841337839658) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335431) (lf 981901276059746388) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 1053968763756265516) (lf 12416491657) (lf 12416491657)) (node (lf 15101141137) (lf 909804098395127820) (lf 15101141137) (lf 15101141137)) (node (lf 16712122552) (lf 7305793440084505690132) (lf 16712122552) (lf 16712122552))) (node (node (lf 79174300680324) (lf 131948911951896) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959857203) (lf 1117012562409111604) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 7231844327605877866504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 6272613645666841002010) (lf 3326235) (lf 3326235))) (node (node (lf 46731190542357) (lf 109955994976284) (lf 46731190542357) (lf 46731190542357)) (node (lf 55530505183301) (lf 1117018059967332406) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909249589412) (lf 7453151215494289850380) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391821) (lf 8191264183819008819232) (lf 3391821) (lf 3391821))) (node (node (lf 6375596055) (lf 1080989262411497500) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 126458065109076) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090831) (lf 5903633724897170210836) (lf 132507192090831) (lf 132507192090831)) (node (lf 3359103) (lf 7969903260431649685546) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 131948911968308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 6272523563778688778248) (lf 14698569923) (lf 14698569923)) (node (lf 140203706269886) (lf 7305604289999667413014) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1433745) (lf 475160) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 109955995090998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 828755799051681800) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 7453232287984164061210) (lf 3309863) (lf 3309863))) (node (node (lf 10256524826167014998022) (lf 136347495333916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111478853765) (lf 1117012562409111610) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846534) (lf 6125012663782550487052) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162463) (lf 7453340379872779288612) (lf 3162463) (lf 3162463))) (node (node (lf 87046200935750735069642768) (lf 126450682724396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129207314784459) (lf 136354072559706) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 7231817312605183361044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 196619) (lf 7969885249331675054128) (lf 196619) (lf 196619)))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1026930672914726964) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 7453151213295266594824) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 1008922871206674456) (lf 2214731785) (lf 2214731785)) (node (lf 96114251522628260181950494) (lf 1035940071326974006) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 1071957875511640072) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506485) (lf 7305649331493499338784) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233353) (lf 136347495383068) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630151012419) (lf 9150566955237920948296) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960349040712) (lf 7969714092754625363980) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309929) (lf 101166210678822) (lf 3309929) (lf 3309929))) (node (node (lf 11476983971) (lf 136347495383084) (lf 11476983971) (lf 11476983971)) (node (lf 13758931085) (lf 131957099724906) (lf 13758931085) (lf 13758931085)) (node (lf 679987) (lf 6272631656766815633428) (lf 679987) (lf 679987)) (node (lf 125353654517788) (lf 972888582535184458) (lf 125353654517788) (lf 125353654517788))))) (node (node (node (node (lf 286731) (lf 1138746) (lf 909835983359918150) (lf 286731)) (node (lf 11745419427) (lf 16643981356) (lf 11745419427) (lf 11745419427)) (node (lf 15101190349) (lf 9150639028225121796196) (lf 15101190349) (lf 15101190349)) (node (lf 17114800375) (lf 882806691967041556) (lf 17114800375) (lf 17114800375))) (node (node (lf 614411) (lf 125351036813336) (lf 614411) (lf 614411)) (node (lf 1369121227842879504) (lf 1144030862041055284) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136354476007636) (lf 5903651732698609958920) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326229) (lf 7453376400973216923670) (lf 3326229) (lf 3326229))) (node (node (lf 12013707411) (lf 1035953265466703896) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 1026940568519524406) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 1071931485487693832) (lf 15772442819) (lf 15772442819)) (node (lf 3342661) (lf 101165808025632) (lf 3342661) (lf 3342661))) (node (node (lf 1279039888305635348) (lf 15301640220) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166948361) (lf 9371954907919625748556) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 1071957875780075532) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 891813892698193962) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 1080980466318344203) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 1117021358502264876) (lf 96768164659336) (lf 96768164659336)) (node (lf 1008919579920498832) (lf 909818392046288934) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2089087) (lf 8191246162823429537812) (lf 2089087) (lf 2089087))) (node (node (lf 139275) (lf 112155286749208) (lf 139275) (lf 139275)) (node (lf 29140480991253) (lf 1035953265466703924) (lf 29140480991253) (lf 29140480991253)) (node (lf 122060489244874) (lf 8191075019440519381000) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522845) (lf 7231844337501482516506) (lf 3522845) (lf 3522845))) (node (node (lf 46732801122309) (lf 131948911886364) (lf 46732801122309) (lf 46732801122309)) (node (lf 97926090784102505085681668) (lf 1144040757645852726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 8781316788803793485836) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 999887085186564128) (lf 3424597) (lf 3424597))) (node (node (lf 12819112095) (lf 1144040757645852700) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 8855419056655101018196) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 7010438369321756573716) (lf 132507192058031) (lf 132507192058031)) (node (lf 123154362793995) (lf 972870984980430890) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 9463472261) (lf 1080983766665396314) (lf 9463472261) (lf 9463472261)) (node (lf 95668988559498) (lf 116553870164020) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544308436063486623812) (lf 7969624018563054534664) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195139) (lf 6125039690877872898070) (lf 3195139) (lf 3195139))) (node (node (lf 1695883) (lf 13422362648) (lf 1695883) (lf 1695883)) (node (lf 32439015923739) (lf 125351036928054) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862815) (lf 8191120055436793167880) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 7305703371390492999706) (lf 3244331) (lf 3244331))) (node (node (lf 86871553228934) (lf 112155286749212) (lf 86871553228934) (lf 86871553228934)) (node (lf 125907840311429) (lf 1144050653250650170) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 7231817308207136849932) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342687) (lf 972867686445547556) (lf 3342687) (lf 3342687))) (node (node (lf 15100813471) (lf 109955995058220) (lf 15100813471) (lf 15100813471)) (node (lf 8634058124478226456714) (lf 131956428636256) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974385) (lf 8191048004439824875540) (lf 1974385) (lf 1974385)) (node (lf 126452897726488) (lf 972874283515314224) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1237127) (lf 2953019416) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1144024264971190324) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332377) (lf 8781316786604770230280) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 7969759134248457289750) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 1117009263874179096) (lf 10805715085) (lf 10805715085)) (node (lf 1564857) (lf 981901273039798326) (lf 1564857) (lf 1564857)) (node (lf 123710025179297) (lf 7969849198544423469064) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 7010510433512864399392) (lf 3522871) (lf 3522871))) (node (node (lf 32437673615379) (lf 981894675969933340) (lf 32437673615379) (lf 32437673615379)) (node (lf 12027736546106405347334) (lf 8855464086054305038408) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 738667311682322444) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 882796793409601574) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 13690830892) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 139654620758136) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7453223277486374420500) (lf 2023603) (lf 2023603)) (node (lf 360455) (lf 130854232637544) (lf 360455) (lf 360455))))) (node (node (node (node (lf 548899) (lf 1035937874518523976) (lf 999910174930747466) (lf 548899)) (node (lf 11879637157) (lf 1117012562409111596) (lf 11879637157) (lf 11879637157)) (node (lf 16175079631) (lf 9372063008604333998182) (lf 16175079631) (lf 16175079631)) (node (lf 2039929) (lf 999900282278887444) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 139646432804888) (lf 1663115) (lf 1663115)) (node (lf 1450159) (lf 15435874356) (lf 1450159) (lf 1450159)) (node (lf 1794139) (lf 7453178234893030866952) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7969903249436533407766) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 1144039658134208536) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 1026943867054456886) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 6051198665889813790732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 855771897110446112) (lf 3260743) (lf 3260743))) (node (node (lf 2214846491) (lf 16643981340) (lf 2214846491) (lf 2214846491)) (node (lf 12101532535098123517960) (lf 8855473095452583051340) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 69826572574799) (lf 855760901994168332) (lf 69826572574799) (lf 69826572574799)) (node (lf 3219847) (lf 7231979454286396899370) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 14630871130) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 3892756532) (lf 1400875) (lf 1400875)) (node (lf 1080987069563076752) (lf 909831586185822270) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1720444884563509310) (lf 909808495569223700) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 385031) (lf 123151745204248) (lf 385031) (lf 385031)) (node (lf 1387172460461588500) (lf 1053968763756265524) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 6493992579054663139336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 720660609754202138) (lf 3277089) (lf 3277089))) (node (node (lf 116558232961156) (lf 3892740124) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111478853827) (lf 13422362682) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 6272568601973985820684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 7453250307880231714852) (lf 3178841) (lf 3178841))) (node (node (lf 14966579355) (lf 1144050653250650140) (lf 14966579355) (lf 14966579355)) (node (lf 58829040083011) (lf 8486529211176512684116) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407411994831) (lf 8191029990041315360788) (lf 131407411994831) (lf 131407411994831)) (node (lf 9060057112) (lf 101166881767472) (lf 9060057112) (lf 9060057112)))) (node (node (node (lf 10000375941) (lf 1035951068658057312) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 125351036928052) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 5903624711100845686792) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293443) (lf 7453205264187376533526) (lf 3293443) (lf 3293443))) (node (node (lf 1433759) (lf 1053952271081603096) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 918844280247222326) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 7453277314084833198088) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 909828290133966874) (lf 3178801) (lf 3178801))) (node (node (lf 13745439023113) (lf 125351036895260) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412634141899923931268) (lf 8412670170690432434248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 6051252709085342334988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 7453277330577507614758) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 123151745204268) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 128658162139236) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 6272613642368306118676) (lf 16175194289) (lf 16175194289)) (node (lf 139647037456408) (lf 972881985465417790) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 40133852274697) (lf 229400) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449600047) (lf 1008918473160097844) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 6124994647185017716744) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 7969786155846221561878) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 15301640216) (lf 11879456905) (lf 11879456905)) (node (lf 12819243169) (lf 1080980466318344246) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 7969876220142187741192) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 7305676353091263610912) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897477251082) (lf 1117002666804314140) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8486430125394151096454) (lf 9150639012831959007304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545429098538) (lf 747674510937079820) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342703) (lf 7969903258232626429990) (lf 3342703) (lf 3342703))) (node (node (lf 10773348923200854310916) (lf 14227767340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449862223) (lf 8486529214475047567450) (lf 7449862223) (lf 7449862223)) (node (lf 135255098540210) (lf 7969741118750436147220) (lf 135255098540210) (lf 135255098540210)) (node (lf 1105972) (lf 7453376422963449479230) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 1204357) (lf 1053954472319729740) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 1144037459110920236) (lf 11879637129) (lf 11879637129)) (node (lf 16175079629) (lf 747672312786239496) (lf 16175079629) (lf 16175079629)) (node (lf 1693419988264583256) (lf 7453340371076686266388) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 80999653353768227677749252) (lf 112155286732824) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1974449) (lf 17046683700) (lf 1974449) (lf 1974449)) (node (lf 1558297154224275530) (lf 6125039683181291503624) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 972859989864153110) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 1117024657037197336) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1144037459110920246) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 828743704692031500) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 7453376406470775062560) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 1026943867054456860) (lf 2080595991) (lf 2080595991)) (node (lf 14564270279) (lf 9372062994310682837068) (lf 14564270279) (lf 14564270279)) (node (lf 110621361578709332567638062) (lf 891789699013197836) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3441021) (lf 7453367404769078444074) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483101701) (lf 15436144742) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 442420) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586627) (lf 5534653800828964536328) (lf 6107586627) (lf 6107586627)) (node (lf 140203773386943) (lf 1071938082557460500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 81605370723245044590002182) (lf 131948911968280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 1117021358502264884) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 828753600028393480) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 7453223280784909303834) (lf 3162407) (lf 3162407))) (node (node (lf 14228299908) (lf 119852807651356) (lf 14228299908) (lf 14228299908)) (node (lf 125908377182403) (lf 1117009263874179130) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 7969669056758351577100) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 7969786163542802956324) (lf 3359067) (lf 3359067))) (node (node (lf 8191210140627843104918) (lf 426028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291179273090748661770) (lf 123159932829786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 6272586620770541846548) (lf 140203773452495) (lf 140203773452495)) (node (lf 109960223064088) (lf 855780693203468336) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 13221666949) (lf 1035953267681312868) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 918844280247222324) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 118761551708356) (lf 828743704423596040) (lf 118761551708356) (lf 118761551708356)) (node (lf 3449251) (lf 6493992586751244533782) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 1026932871938015256) (lf 1187857) (lf 1187857)) (node (lf 69823216705583) (lf 1026930672914726966) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915530023070) (lf 909828288926007304) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375413) (lf 7453376403172240179226) (lf 3375413) (lf 3375413))) (node (node (lf 48929945346057) (lf 139646432886812) (lf 48929945346057) (lf 48929945346057)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 7010483400919983849484) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506533) (lf 891813892429758502) (lf 3506533) (lf 3506533))) (node (node (lf 11208532131) (lf 136347495350316) (lf 11208532131) (lf 11208532131)) (node (lf 182524098150412) (lf 128658296356966) (lf 182524098150412) (lf 182524098150412)) (node (lf 974931) (lf 7305631310497920057364) (lf 974931) (lf 974931)) (node (lf 9328574492) (lf 909835988728627270) (lf 9328574492) (lf 9328574492)))) (node (node (node (lf 9740205143286557491204) (lf 131948911755288) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 1117004865827602484) (lf 16040468655) (lf 16040468655)) (node (lf 12691792317210304249880) (lf 7010438362724686807048) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211535) (lf 999900282413105174) (lf 3211535) (lf 3211535))) (node (node (lf 1450129) (lf 16643981336) (lf 1450129) (lf 1450129)) (node (lf 12416589985) (lf 15033172022) (lf 12416589985) (lf 12416589985)) (node (lf 6913024067) (lf 8191246156226359771144) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 7305703374689027883040) (lf 3277119) (lf 3277119))) (node (node (lf 981871590588432522) (lf 14227767324) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 765688909446594572) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424627) (lf 972868785957175334) (lf 3424627) (lf 3424627))) (node (node (lf 125355399856260) (lf 1080980466318344236) (lf 125355399856260) (lf 125355399856260)) (node (lf 1958095) (lf 9150666044325327929434) (lf 1958095) (lf 1958095)) (node (lf 958517) (lf 7305676346494193844244) (lf 958517) (lf 958517)) (node (lf 123154631229492) (lf 8191264200311683235902) (lf 123154631229492) (lf 123154631229492)))))))
set_option maxRecDepth 524288 in
private def p31903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f434087950f0a199c38a807b00120da21e9c09707a546b6038827b01b9469e0d0808b234d46ae1fe84dea3530afc86551a7820e469615f90f0a347092c0098172a34300ec051519fa2661b3a8cec0e907da194a8cdc0e907e614cc32946878d0e02fa8ccc0bf0cfa1e54333807ca32f01940ad8146a32b15cc1e15187818a032c8c346538716019432951938cfa02fa85ed0bd040d4646363874d0d32052a8c7c3e7061a11741aa518d80ba04d28c1c0652305462e16682e2a31344cc36d518787ce02a21bac30d06e946160328080a30700fc03c518182b6039c13390caa2ff0194873517d80ca01041c8807aa197019487f874d0d8e08140098007219543fe032866f0d3243fa877d0ef04151bfe3b986fea1ab02fc86a81caa2f7041c0cf808d059a0afc0b9916322f343cc35051778e9a1b4a8bac10b22e701bc0dd814e8e1b1e14386513d821644f238dc7030e3545c6380916f8e9a1a928b6c67f017d436e16680bf21b605ca8b5c0930202060a8b4d1350389459e03280e1013e01ec8b2d1330ced458e083814497232fdc1dc8b90848b023412251558bf245528b0d0f30d69457e3b986d0a2bb027c8adc6d30e9a19ea8acc09101e2447a8abc61d0f3718b43c4879d0f354556301861c8e831e743a05153a1e61b3a3c5c78d0f151a1634280be8e5b1e743965151854e0aca83dc6cb20f60a3a8a7c1db2237446c85c514d854e0ac62ff82b0a29706d4176501fa03e18b28a4c4f9228f154c819514585560b74169514381de43aa345c68b0f2e19a28a0c3ff01b944fe0768658a163031406590b0a27b01bc0dc814ca1b302fc86c86cca2771e54365513982b601e289bc7850d8544d635a91338f0a19aa898c1870389449e0349126a25f056c0e250f180ce02fc878814a8de31ea4378512d81b20bb2895c6cd21f60a42894c05120e1449e01e80788ceb1e5c33a50b5a16a0a4281cc5e90c5a40e43be51258bf218da891d06b0a354486079911f80b2029a88ec08d00d2076c883911b848e446636091178f2e1b32877d0ef0d8544560349106a227065c0c490ed817e028433e87950ce51966048804f014d193635f86c70c9a1964333871921d9444634080be8ca702fc33e86810c9a194c333871521db43b403e510f817e0dac340910d8f0a1c52885c6bf220d4426363874d0e31441e0ed8206a20b06e4881c06f02a544061848370a1ff01e40028144a1fb027c147867521f71e5c36c50f9812e43de1fc80dca1eb43c405f50f38f0a1a52878c69521df1e1434046dd8cb21b72876c00906d543ae04890b0a1d31e5434850d380ce434a873c079216702fc8598666a1cb1dcc351507da0fa0a3a871c28705d9431e86386bea1c3067c0a250df8f2a1afa86ec7970d3d1c463ca8710a1b71a7c86cc7970cfd435e35881c6a1ab42cc358418181260602869c10721a302fc34090cf8ca61a540a350cd8216053234bc6970ee61b12865c14500f2432634890c78f2a199a862c6b321871e5c34550bb812a42ea832c09720c9430632c86c6a17f13ec2ba86658cca1daa85ec6c7017e196434250bb8506094a0c2c093030942e60ed8204830b044c0c250b7851e42d605f86d721671e5433e50b180ae029a3bcc0c5018e0bb2330c6610ef142be3c3861aa15b1e9c31a50ab81260612815c603205542a62d586428ddf0d0422f46638cc61bba84cd0990de1429e84f84e4a14b183c851c2cb0c4d4286243862489cf070c27346378f4e18da81fc16d031d18de30186368cbb19743cd903e8dc31e7437047a78f4e199633287998f3218b284fd0970ea11cbe0f180368dd71ea4375465f8e5e197c3cfc79f0c594276396879d0ea1426e3d390998f521b7a834c2b30dc718b483486e2a12f19743cd862c8c3f17e430f477f8efe17a284ac78d0e5d3bbe7778ea5059a3baa39fc7a90e7d1aa635490938f1a1b8a848c2a305360372847c03100661442846c1eb050a0942845c283049d42261408250a10f17ac842c4850c4910de272878b0f1a1d4a216c42d019210da841c01f00660d52840c1e1049d413618a904c9733042c09a4b95972a42042a8855d173142065ce8553172d2e565ca8b930aae2e4283fc29120fb1afc83dc7950dad41e606280c909ad41de20381bb09ad1be63ca86f8a0eb032406c81d2a0e701cc1ba507180da03d4042506f8e2e41b63b98696a0d718b43ad90698f1a1e7a0f1c1e303ca17da833c07308020dd2832c40307a5418e03680fd07560212830c40b01b9417e1fe905d8362135a82dc0f520b306b40e9505781ea01b41d480848e8f1e543a35055821604da829c4890c5541463078628a09f13c41fe8434a09b025c20083caa08b025c187904489b30fec0398399061a0dda26ac4d901b21352825c1b109e20ff426d504980da0fec1d08376a08f01b407c83a7010941161f083f90795410e1fd83a106e9407e3cf865f0dc61e6c32e8789203d4106303847b0c3d40fe2fc862ca07b0ee481dc49f0c5a1cfc81cc7a90f3140de1428252a06b079c1274579877215e2819c5f90c3a146c3c487598f3a1d62818c62d0daa1dec3d0502f8a864072816c413084e0372815c61d205318d43c3c787204f1ea43d3417f823605fa812cbcf08da2ea2811c5f90c0e187a810c443088a00da80fc61f0bc20ac280ec1e70502085230dc5f90c35) (ReplayFast.packedGroup 6 0x2147fe83a3219e400287fc257044e3d1a161c1db04ce01a4161505fa0be364c87f910b9e8e089c7ea50ff84ce022c0ed8259048e1b343cb86d90d9e1e1435e80e5008a447414881f70aa2400282fd05f1fa9433e2998ff6a0bf013c07a826700da089c7a380852002095c88e85331ef30e847fb46958d2a3b447ab8f851cea3dde04581a1059a041c034827303b60afc8f6824a8d2b09a489f8f770d2a09a404681db1ef2392469e82cd04961b3c36687850f2e1af436186d91cf6096407281db00d2089c7308045220e0a440fb85511d353de615f81db011a01a41348f791aa6096488d4f79857e076c046806904d20b348f54f7784d23d4c7638d73011a0b34072825920f609227b8cf7907e61a8e1d08f708d2b3b2c73681a1057e3e440838069232201a411391c31e6d1a460d08069057e458a1b0c4f120bd077679982271ec102061b081dd1ed63ef476d8f9919da02047424597820e067c333837d8f2a1a448cb42bb89c2173c21a4081833e03a40ed808b04ce01a415d8f1302b60df488e82470a561b3c36687850f2e19ac33f8079010202fc0208365229d0df6048825722423d1a1bac06906ea0df4333852b0f2a442a1bac079010201041bf83751fe50aee07782bb02ae12668758e1e8577041c0cf81db0116099c03482bb05873ddc12342bb81de024412b911f1e8d081e045917083bb0d841038f571ea6330c7638e6704d20234166806501d20684083859705860aec3518179092e1a54779815b03ba3de424c86cd0f2e1acc37d81cb05ca1384380c62f09a9126613480f3219d0776083808d185e12647bb824b03ba40e234ac065011a09a407790cf0d9e1e1434a90ff1ef21c040a350ff8d9a1e5c37d867f23d1433e04680910496076488f8f329eef433c36746a381d20194166808d04d21a8435187850ee619ac368824b000e3ddc89c8ef29eef01948a191bd1be9165e08381a101d20194166808d04d2165c0bc84bf1ef23ddc0ad8ef301de1c027bbc1a101d20194166826922c61a443ca866700ca023487f874d0da646d4125470182be2c6c7bb44bfa1e2052c25f86990e020b9a2cbc0650d421e1434a916302b6055c77991431be9081e1b0809100d209cc88c82bf1c9239d46428e6d0116068407482cd03b6092c36786cd0f0a1e5c361867f0db21bec10380bf0a560fac14a82e5051e173c2cb862f04ae3a7473085cb00b2031c05351f389e610d288cc2732232325c7688e4901d206948c090cb1d66055c8a18dcaa23309cc034808b23e606847c28e6d1996460477c82fb1f212c6e0d884ef03a51b1e2f5858a86c30d843638497163644647ab8f5319863b1c6b98269011a0b3407481a10076096412486cd0da61e5c3a6867f0df619ec04f81891de647a47bc826905ca18bc82551e981d2019413480bf097e0b9288cc2bf23d2392258dc36122320d84363808b03422c6c7ab8f531986399c6b98269059a01940838259049247b68f686ce96370684045806904e62c6c66b8f851cea360c16681db020e038401d824b0d9e1b343c287970ca21b0c33f8019041a02fc8fbc30306ce14ac1f58fc523eb01cc1be4b1b84e601a40458b1b23e70b340ed91eb84961b3c3c286c321712c6e13981a10116125c7368ccb230203a477c90cb02be3e9c8f981a104e603a4865815f1f4e460477c8fa923d613cc7d48273234e0fac25d83f316363e848f780fd073e10d28f5c0e9034209cc865815f1f4e460477c84f323d547ce0d884ef23e6135a8f6c7850d2a052a8f5c273234e12fc25d8b1e86c33dac7de8edb1f3233b47428d9300d2099c04581db01d2067c083803b04b2091c88e86cf0d9a1b4c29587850f2e1d34328866b0cfe19ec00c807d017e028c1908361229f3fcc26c8ff68d8f47b436391199d8e3b446a98ecb00d209cc0448259229d1b1e8f686c7011606848f581a1011609cc88c8f851cea0b340ed810722e305e48afd15f0495446613981a122e21bf488c918105f63be28f9c06907d6101c20590ef1f4214d47d6518ba0ea13728b8c1a10116332c64282cd2316041c8b88178a23309cc034808b1cda34f416690b904b2446412451f18b1617ac32251ef8b4a191a8f6d1ed1d8e0afc72451ed811606848f491eb9eae3d4c7338d7304d20b34083825902f209248afd15f0d4547a60458273057e39d46428e6d1a7a03a416681db04b245be83d824a8d8f3b5c7ea91e30d8e3d82380c74d0e011bf613980690342462c37e90b88d8f09cc03481a101163e4473d82cd020e42e40bc916f0d8d479e13981a1059a42e417386fd8d861e1437e51e58bda19128f1cf6123c30afc73d51df834a432a392c7030e4947763ca869ca0fb42e411f907ca3b70224072825d008a027a8ecc7850f2e1af436186d903ee081c8ebc5510521475604981b7238d474e0868036a3a306b40a651cf835a037286cd0d9049540de04a9036a08f015482350b784ba039485b51cd80d2081a341c683017d45ee034917aa39703fc8e4c3fb01b9471e07f91c587fa03728e1c1d70409470614b80dca37f023487851bd82ae01e28ddc7110ccd46e607f80dca36f0c248ca51b5800e01e2877d0ef017d46ce13690b8a36303fc38a51af8e261c863cb87208e2b025413c80dc879f025c1e7467d80ca02fc33e87950cce01f400390bc8d0303ec0e94009817e)) (q (ReplayFast.packedGroup 6 0x28604480a0814b022405242b58bfe0ad2159c5ff05650ade2ff82b688ab17f422a44538bfa114a228c5fd08a1092e046824a8787023c1e1461d8bf21872310c5f90c41113e2fe844e8a3317ec28c451b8bf6146a3b8c78d0efd1d8e3c687628eb71e343ad47278f3a1c9a328c7850ca11d963c287648e731e1439c46bd8f0a1af2346c7850d191d5e3ca91928c971e54325471f8f2a1dc2382c7950e3d1bde38286f68dd31c1437446af8e0a1aba3aac7570ea91d163ab87448e671d5c399472b8eae1caa356c7570d590c2e3bd830a8edf1dec3b747298ef61ca238ec77b0e391d763bd875c8cb71ea432d476b8f521daa381c7030eed1da638187688e9f1c0c3a7473d8e061cf2387c7030e1d1d363a687748ecf1d343b3474b8ee61d2a39dc7730e751ade3b986b68c9f1e5c327470b8f2e1c2a35dc7970d7518b63d2862c8f031e8c316477d8f4218b22f4c7830bd11c1e3c085e88cb71df42f4430b8e0e0c2a00cc65b0031195e32b80188cab195400c46518ca20062327c64f0031192e3258018a09f039c032919085c70b340d0826f05c5410e03491b2a06b041c03390e09c73065c71c502f80b6461a80ec5ff22a13ffe04a908c9f7b02548444fa9812a422a7bcc09521011b4e03990428d9b03f482743cb812e0f2a056c09101591b0e038902e879b025c1e643d1812e0f4210ac0710429093e04a824e84a302541284253812a094a35fc0952069095604a825486ef01cc1bb408580da0212054c091015102ae04880aa829f01bc0a7417f812605fa0bec09302f9060e049818286f301cc1bc437b80e60dea352c6110c491a8e18a90668d3b015482b467f80e240720a6c28b228102fe03683eb01ba0a2c7be83f50d450206040814d1ed63ef476d8f9904ce022c0ed81531e2603ac05f8d9304b2062412386d30e9a19ec04f803b008a442c67640bf9f7a054c7898edb1f3230dc05f8ced02a21b5470f415181d6065c0ed808b04ce01a40828161030e00f489386670f2a192c34e86bf0032054471c40bf809e03b47de81531e2603ac76d81971f32076c045826700d201bc042910303763ffc05f867f0f2e1b3412390ff1fa902fe05f83f31ef11a5621e903882a305d488390b909fe10fc167860d207105360408695029a05447688f571f0a360c04581a104e60b340ed824b0da61d3435290b7223e3ea2124c167038d0546134815302a23b1c6a98ecb1d66022412c81db22dd05460d0824902a21b0c6655191a2d201e20a8c26900de076c8af81508493022c1348f5319863bcc6b982cd01d2062401d825904914486633818b189943360d6859580de43320a6c0810b2a3b447ab8f8501160684166827303b6092c369874d0d4a05347d4cf011c721b547044e39811604140c38172829b01bc0d6814d003e44e22cac695010216547658f53199606840a986c39df21b0c37dce010dab042c365c06f02a11b0e0748161030e45a4893466b8ef61b522cac6950102464403791b50b2a325c759866b237a372a335c0e903b60234134809102c2449c33387950d96091c12b91211d7d1656037866b237a1652335c269011a076c166824b0d9a1e5c33f86cf0f0a1b0c3358651034201a4082905f030e32ac074803d017e441c00c807d07d614ac181836306fe0ddc78f459584d202340ed82cd04961b343cb86fb0db219fc36787850d860684034806f18ce03a405f9107052a0b941f5852b0b9e16543178e390b96031c06b8fa9029946d6134806f19863b1c77980e903420b348da8df5237b042c0a851b582c2061c34f81c4a34703a4893519182a6020289cc0ef014d3ea600f80a78122029a34ac0810d2a3b447ab8f8501160684166827303b6092c369874d0d4a3ea46c190b7223e3c0407181892272096c79e82271f65447e03791d0a16f022c080810b02e6062c7044fa99f0a09cc04581db059a092c36787850d86013c076806900de02148838fcb0a660e847e24695810209a434a911f1d96022c0d081531df203ac89f8d7b031242dc7d48f90a16f00e40298f3704ba43f27d4cd7b1d96022c034806f2346042c0a680c5037602141138fa91e6e464485b51a39af638040218ef91d960624075808b21fa09741138f36a3230fcc1d08fa0a2e301a436791d90d99447e134808d03b6054c89f911f1aa63acc12c916f848e1b343cb86d92231447e0ed8269223e362c78480e504b2062489c516384b2362a8afc1010216417c8aed15d0312061c693515d9aca062c6f0511f83b6447c12c8257229f089c6b5511f84d20234166824b0d9a1e5c36c91191aca039489c818b223e01446f05139811a0b3412586d30e9a19ec82f8005013d44661349118a23f35940c58b991bc1446e78481871c254466075828ea1f73ca429983a11e3d41ee83d8246a19f096412b8d6a82a701bc0d68152a0bf02340d082cd22be05ca34ac2691ea63b1c16686951de603ac166826920be3d8234fc08d0d6e1acc3b987970da21a7c8d1505f811a089c79981d904ae45ba7fed0fb0d991a56046806f035a05340858df5058635cc07282590086062c124d15d04910b0e07a86588103020434a8f6b1f7a3b6c7cc8e8504ce022c0ed905f1e2603ac1618d9304b2062412386d30e9a19ec04f804522150b0e7ea8edb20be3c4c083819f011643fc02780ed04ce01b488e82c302ba) (ReplayFast.packedGroup 6 0x6e489e86ed01ba38243a0828b020a061c0998fcd0c9605d421e83f7093d3e860458f4d820e3d327cfc0f3007201048c38fc09e9b09b40ed806900f2199c86f87570c9647dc88a4c2b82c2056c704913d1ce91d160a386f5a0da19520fac3fb085d04c676f808103ea3d4c7658ccb0262380489e8e6d033e041c8a18ef902b63eac89e8e6d01d2447402b918522fa0dfc1c9838b1f3e3e9c8c78fa0857b44748c1413181d23b2c045826700d20b5c082803d05ea3be40cb818702c2468c33386690cda47743ab90c30d6e38e40ba81310266071c15382d1087612ec37a8745093d07d607991e903b6099476f808105ae47b407581f51856325c7a68dcb00ae44f4724815b0eee0af405483e71dba010403c8667227647fc12541f5a3da47a404081f523024222900c04100f147e6083877aa11347e48de9088a3ff0b4c8fec6f10f3147ee1869072a07700d41ab4f4d82c240ec7a68ebea11340ec84481871bdd47e60b0815b220a36ca8f6c0811ad63f1617a8eb29dbf3b7c7ab8f8504da013c0768085208e089c1bf83a11f823f2c79e8fc50a2e01342998305222a1b04054870b07aa0cc276fc04f01da3b7c7a9826723d945868b08146a0ff099c29885d120fe47328f6c085208e089c1bf83a11f3e3eac79b8fa103ae14cc18291cd23b31b2438d836c9dbf013c07691e923b2021411383a11dc63afc76f825723d714cc3b951e9817e3b1a8f3c75721ad476603a81f4a3a30a2c2e551cb806207fa8e1c44d026507d604080bf1ad646040fa51a1832e1b4488b90e50d6e45b40ba81c707d6125c25d84e11a0a44e60de84d683eb03cc0fa913918ce05548828c84a273089c83d8def02aa4414730507b81d63dc20fac1db04ca07d41238257227e32ec7a6c059014d30be37182b083eb03ac0cb86d10d6e07d48988c6683eb09943679137222a013c0428227074207d47a685331e9507d613286cf226e445412b8c2f030e04140fa4d6b817e076c0468d6b01d244e483d91a0a36b44748c2507b817e076c6b5808120f644e48da507b81d20994046825920f544e60799139010235ac8e191cb21d637828e5c157220a395a8e1d1391ad640ec77491bd80b245ba89ccd6b01020bd40748f7122723d0a8cfc1e303fd4656899807ca2c70c341bb50fb826243ec099503b81d2099412b903aa113076c0348265011a422412b8def185a04148d1803d0cce19a486f913b0c96430c1029115049613fc09881330c1a0b3c87dd14d087a196c36f508981d2076c132903b048e37bc3679133234535ae05f81db011a020487d8d6b1aca096407290889ad7458c0728c4d208e36646c581db04ca089c8678d6b048e013436786bd03ee145c6d0516383b602348b1919f1899458e07a82f5232a014c04283a122c646dc3b951a7855e021287dc0bf234e32ac78480ed044e43ec77451a7810244e48d351b79fd214cc7ef51b585ea362a87dc2570ee6013c87d8084a3670fec8fa51a785ea08b28d0cd65233f0964844519d833e041c0a342af83b6433c13282470ee60abc8a88da122e201348238d98a3370a2c8cbc40901b946560ed808d1ee2422412c8d6aa25709948958246a273016489c51678c7e13727b6d06b0a391a56821869720690abe7a6853307423d2a0fac1db04ca1b3c89b82050c1a1af4346917700d20234024865703ea04cc27f85ff055e1a52617ce370a660e84715473f8e7e12ec24f40bfa2ce3bcc0758081017e330c7b68d7304b2062401d809f0cee44cc61780791bea056c89e8e66a32744cc03c5191832e061c01e904e9edb30bc6fa913d1cce056c02b80eb0b2e01e40208f6d231b03cc8c3c3e70151460602b916f81e6029a8adc0790cce43a43bd503b83b200fc123919f00f130be03280eb032e30bc132808d030e0584082803d00f2199c334866d23ba1d5c86186b702ea04cc0e3843b03bb12ec81d40bfa2ce3bcc0758265010202fc6b98259031207748a8c04503b23dee04f915b048d02fe779804f01da03ac0cb80851ef637d405f8f609ee3023412b9150817f03b40488265011a089c89e8f331cce095c0ec8067048e445c8b680bf037a3dc28b3c08105ea3d828a8c1d92111449e18983110bed447633390e9028d444e16286eb0dbd3dee7bd8f60a20f1af43674f7b84ca089c7998f7b04ae076402482470d9e1af40fb8517208e3db2880c18b216d4206072804504ba420287fc0fd085d43f61ec90ef8e561e02870c6c520da052a85ec10b231942e60ad9034a16f04143d1508d8416422e884836a897f06a425f507d80d241f2844c26520f5420604490fca0cf01a485e505f80d243ba82bc0e322251ea6047919c8f4b099c8cd464d80d619323d1c26f20bd1e8603491e68f3b09a414a4797811e46523cac08f236d1e3613991a68f0b0fbc88047838112459a3bfc07323951dee0cc91968eef06648c04775811246823b9c26d223901f6032807c80f3019403c407f80ca01fa03dc06500f514762fd851c82e7022c0b9420580d20812051c0890145091e046824682eb022c0ba4179811605e21b6c06b06d90dae035836a813f022404f43bf811e0efa1b4c06b06d10dc6035837086df01ac1b74177811605da104c06904110836034820c841701a4105414b80ce052a0a3c067028d05260338148828b019c0a243bd811e0ef21e0c08f0781))) (q (q (ReplayFast.packedGroup 6 0x42415e8f4906ce3c4c61b849903bb09b40ed808d00d2041401e818700f2199c33691dd0c961adc0ba81c7087e07721b3c06f04da076c04680692286387c082803d00f2199c86f87570c9644541f5830306ce0dd47fb4f4984da076c0468069059a092c367911722b244cc89b916d230601e48c2911507d601041bf83650a563d248b18f4a985704140c5864b02ea028409984ff06ce10fc1918c2a9cc3076c6c590cd1a13440470942bd84da076c15e8e85059a092c3679133230601e4730803b1a110af61368fc121960afc7ea8107057a088c7a34d09a2b234f2084c6f9008e0424684869ea1cb16ec3204d099a1241ee1798cde9a13342483d50d7a1d2435a684c2f704da08a48728d08a1f7141429050e583123c22684cc33044a3d0a610c5a50b111cfe89f8d8a8213011c07f804702121a7e0bb8c9689770bfc76b417784523b5a084c6f904da076c0468069008e12ec6848fa7219e43ec6108ced19560b343d1869f049604240e386d1222e43948b687990e7e05da87dc26d186608941148f42a19f026413681db031245746558f1300a20b3412586cf21e61a4472b915f026934260ed8fdb1a1233b4880917b18ce43346424d0984da30cc885826d03b60b343d1824b02021b3c89b911f1a113f6e04c826d03b6062c1718ced22423ece166824b219e1b42171cfdb04da076c166824b0da21bfc17f82e31c25342611491e3208512ee37c826d03b6023403480471f663f147d390fb19da313465582cd22f6024434f824b190a071c368911700de1384872916d02ee0fac24b84bb1a0a06ec83b80dd19f609fc1fa8d08a1f71be40238fdb03b61e8c8bd81010d9608a473d50cf8dfe0b8a844cfd503b61e8c0828e129f67011c7e28fb320f744fc830c2291b153f6e1148fd49f9b01bc8e74fc585fa011a7e0c1a1033e3a127d9cfa118993e9e0d081971e253e8689f80a71956015c0c38c668df3011c37c82f31ec13dae27c851c9e670384763c03b00f135ce13891108df302946618f331ae603847a98ec71ed61be47d04f7d81b610ba37ccec71ea602946618f331ae6038401d804700f20624779818b1bea3dac33386f905c70bfc17190cd23c53cce02380f1012202946618ec71ea63e7c77980e71f4e3e847b5827d1efa00fc8ac8f329efb039c0cb8065011601e4333913321d23df48fc8e669efb01bc0dc80dd07d64444138814d1ef9077603281dd0ead3e867d0866700f2001400387a29f430b3413791dd22763e84009824a9f4f03c40c390eb1be93e8616681a102e53e7e02382ff1ec102960528f609f0b09f40de91c69ef706f42cb4f5783b2091c88381f69e9b0c141b445a78b4e0372052c229008f02940238fb29e7b01841aa414d837201bc0a64f01829e00cc8394edf838e0284768c6750d65011e05280471f2139d601d8189209d04c620581309ad7099c29885d10b3930ae18587068b2f0a2c830449f880e0dea0a8c5050b1502fe884836e81031a3433b4047814a3b5c05f81db04ce020412c80a51ad606247cf849f008e337c8238fda8103029476b80a51b1635ac05f80a5010244fc66f815102c2056c6158e1282a305442cb8c2a9c1344d40e3459781e6054402b80eb01520f9c2cb92011fb5360e1868cd7880e41ca0a8cc3502a2384a157c2af185744f473d42af82ba0eac7f341318c7e4742052c081026202947ab8ed11f0a360c04582f51e02065c0718edf19ae30ac01d82af1c1244f47a68e74855f30ac1574edf9b063d5c1368ed11e0206240718c33044e3cf2619c25b22a10abe61982ae9bdf43cc0a3449f807603847bd42af8316041401d80e103b6022c136806900f2199c33490df2276192c8619043222a091c125860d09fe096c16790fa814b04c404080bf04ce127c07580a51d96354c0ed8259048e1b3c89982af1b9644f47248def192e00ec0ad80789bdf03ac76581db04ce354c12c8247044e3afc02291711dc50abe075818d00863b7a052c0a5055e35ec681816102b6380489e8e6c9a0700ec0c48197209d309e15382d0855f099c0ed82af00763e7a157cc2702a2349c89e80eb1a7a041c15780411b32056c6d08597230a0dfc1c58d9d185b0fec8fd42af82b6456a052c0eb014a35ec6658189044e0abc0228f36855f099c1138fab1e6e075c12e809f0cee19ec35e91370dba07dc8eb91cc814b0abc7d080a5185a3f02052cfa10072076c075826702aa05746168c4d18ce340c12c8189008e091c67a917708ba19ec09d80a500660f541d28354985b37bc0c4804701d609640ed8267048e45dc33d80a522a20f64394877d044e30b26f7d07b229d0abe07581c11f4e3e8401c8fc101f237bc89e8d3d010a062411382ae9f8331346428043227a319a7d3c1db01d6099c0348fa100723f0407c8227010a433c8d383a10ee606246ce85331b4137be133915d1f4e453c02182271bdd3f06083808b01d6313412c81892342091a7d3c25722a201246934fa183b603ac1338f9f189a453c0ed826704ae091c8b88da09f3f03ac0c48edf84b23dea24fc0811f8a02046b582f51df102fe76380bf1ea504c60408edf02623d5c7688f8519ae0bd424f8f008e830fec839449f81e630ac0738197011609b40ed806901220b5c7cf80790cce19a48ee90df22761d5c8619043222a092c1f582ab0c1a3e8473a82c700de) (ReplayFast.packedGroup 6 0xfcc74e8e8f04fe175c3bf839f012210c469e83d50076062405042e5859a09b40ed8069011a395c1918f26840f3f147d38047015e029408481f905ca06ec160820702b606ec0b38e9703b609b4166824b0d9e44dc1fe8e9b222a14ac299830b1d1d0b962ca8fa704da076c16082cd04961b4437f820702ce056c74b83670c5e0b921b3c4ed05cf0ff426e420783b609b4166824b0da21bfc72b810702be0afc1038f2505ce125c2768700859f14e429f85f685833c4c0ad8e8483f30abc88282af04da076c03482c1059a092c3679133059e035c0dd81f902c200f48808f291aca0d9c03e41f983b609b416082cd04961b3c89b8fa700d205bc1f58de103f2059c7199115073e14ac1bd42cf9f4e0b040b783eb059a03fc157806f0d2205840b291011e4a359416780911e4e03741fb827f1e551a467d382c102de0fac16682af1bc2059c71982cf03f20e7c78042cf89da45cc26b8101092e081a160ce1f02c23c4a157c2af1cae05846d942af82ae056c6f041f99c3e38d471581a107e605ba084c0a503b6011c1638109192e05dc66f8c9703f20bcc67641f99eee1b54642417783f241ec1604109814a02bc023817701ee0b3c0288229010a0e8415781088cc735947748f291e3e096c8f542af81ee08a4157410984da076c8db8fd5222a0b3408486c0859f08941368229227e0b3a25fce131e12058c7f342af80a202141578f08859f457434842c7814a09b40ed8047058e0b3c34a8c968647041c15f84bf040d0b3e0528047208e0894136913f0cc6354c75f8edd1dc6011412d8322858f0b1c0bb822905ee44fc167469585ee3ecc67646919b1630cc7a14663a25208a4112913f0cc60bdc1368d931e8e4004022825b1eae1dcc28b85331fe60e747fb46639cc2478c37e40a5815e02946618f9f1de605840ad8df50daa399a18cc319062e17da2f4c08d04de436a0b7c08d04de0b3486c4109a22e092a057c047021202bc0b78ccb01ce126477c44bba18e473224cc2ff1f2110f615f86910d2e08120b7c047028202be084804702de039c05784bb1d6505ae15f810320861a5c0a240af821205bc07080e701661be402380af1aca05ac21e81db059a092c36790f30d22433469e416b82d610f617b8d9282d7076c17f816a815f02bc08480df21d502be084816f008e02bc07382f706eb0bcc784436781220e441c58f1b1e3e40bc3bf4363a24e0d52057c10902de039c37c81db015e02cc03483671e2637841668105007a092c3679133226e1944181807f222a0dfc1b1852b06f23c7a1b3c10902de02bc05986f9008e0bfc7098105007a3f540ed8069059a092c3679133226e194403f911506060dfc1b1852b06f23f7a0b7c04702de1a7a191c5171ead05be02382f102dd0c2e1cf837a85c7038c6c542b99b16038c784416f85c605bc37c81090166011c18586d505710c2e1148fd503b602cc16687a304960404367913720861b2c8f042e382de047c37c804705c6433c185906118990c2e02386f9021205bc08f82e301be3e82171c2e3058f0bfc66f416f8df2011c0b782c721110b3e7ea81db02d50b1e37c81db008e05bc11482c199da42dc63342b983b633b464282cd0d22454c125416f8572446c15c8cdf1fb605bc89f8e611b2505be39f816e85730bfc11481f998ce061c655416f99da321415f86948213011c084816f05e63e420eec5b10c8105be0848f9102121be40b780471d963e640ee8d7b007601e433490c30cea0684034808b04e6199c3ab90df235239b461882231e6e075c0fc91cd05720b0424c86fa83bb3e640ee8eca83f3075c8c190c704090776078809104e606848d48e6d00de022c03482231e6e3eac0eb91830cce437c3ab91cd07d614c47d6827f01ba06b477c91912162380205fc0bf041105be0848047199605061148f9082131be40238109028205bc1798ed682df0bcc0b7819705ee3c220b7c16f05ee0bcc6c58e751e1105be17b82f31e1205bc7098c3503b905be07890ea8283042437c804702823b6c0b782c7059e07e433342cf9d8e354a163c1090282011c37c816f1aa609b40ed8375048e096c75f82231dad05be76d816f03f2199c8c191591d7d07e613681db21be44ec82182db049505be0b78eb31dae07e48b4918304463afa0fcc0f103b6456475f91830cd202ac05386bb0e160f5402b805b1b963b74771803f0a2e0e440fc812d066905be76d826d2352054c724414182121be4023814101e203ec0b78d931e2606241368c331e8e088c7ea42bda2ca02820b7cfa704da076c1668375049505ae6848d8a8283042437c826d03b602340348047057a05041b381a11f4e30dc1638d93007601e4333866921be44ec33a90c320864454125860d059e05ac0b790cd0142192c70f84ff026610f41918707061614cc80042c7834230dc7d3826d03b6023403491431c3e041401e80790cce19a486f913b0c96430c8219115049613fc30682cf02d604cc21e85e90cc60b1a1b3c0470df2042415e826d03b60234034836706ea092c16682cf186e364c01d80790cce19a433690df0eae19d486186b7208644541f5860d0932387c8668f13031202840e383d509c210cc2eb90030a62400224cd1dd18550dd6136808d00d21b3c88b9133226e45b403c9185222a0fac020803b06fe0d942958d9922c636721b3c0470df2)) (q (ReplayFast.packedGroup 6 0x1462274c81b207210ec40e4087810e13a43ef465b83e64532274c5f9220e1ed204dc5f90e01021e4049125104a17e431686f70556390404382d302da20da043c2dd05ae390486787bb0fe2449404384e1019e032c04b80951092135c8f840878bf2021c155860709c2026c72088430f321dac15580cf019608fc27d907b05aa15dc16b816d0b1a202c16dc4d70c8d026e3cc8097012620b411f84fb05aa196c0b68439096a20a2043c5f9012e0244043809501261e0484b87550f12410404d884302a220f216cc09d1a95026e155823f20f63b247358d791f220b6c16c809b0312434c1f784e8a24b17e42368f9d101144862d185d8a237187c84487889d5337646e181891a3d1eee3dd87f09bb70fa420c83589b830acc614c6e90f26187a426c84d1bb60b346144d5f8906117a6a1c2a5024a0aca698c2a505651eee3dd880e8f9b17e431647bb85f61f94015801d026a433c04b8091012a00b4049884d047e357c6e08ea91a62350c0aa87d10f7605440ff87cd03e635126afc02b003a04d44268091059a0bbc6af510b9ba6062468b4ea984b2096c0c68ea904463a8a6e0c0910126344c12c825b1b82088c6dd46af8d5e18b2614c091012630a46ed4d8184b6095c6c051098dc645326ebc7890dc245326dfc23f05a9356e04b8093099212ca426c0951b7e21340c4818b1bad21366df8091012a346c0c38d5a8fd321343f44d3d8bf211b43c0879f0e6634f2883c79b20813e6611f85769c83025c0498e409ea7369468881891b4d39b611f83b91f3239b415f8f52a20313ec11f83b90af543d622890ef85663aee37487349d73024404a80931a8a3ae412c8eba9c83110425a4c2998520afc6d28e41031a34c2614c09101263a946de818d1a8d174e3be86610ba50b5604a809305aa30a48fe50c7847e0b542bb86f38ede1bca753c77d0eba14626dfc091012a024c6a48ea7031a36fa405c85305ba202a331c3ed0cc519963328576909b05b44264ead812e02546104ddb8122024c6a6cd4d1abf431c6ed818b1abd35366a68eac9b8b1ba46e250db8122024c7558d4b031a370a86cc2a720d1434625c82dd2249433e01580cb029d197e32f844ea19717e46154dc58f2618726a6cdc5031a3532863c1870312348285bc18b1acd42262ff9096a0f708fc3cc86f105a107a60f481eb0bed418626e80c508650f0e1f6830906e246bc1e1502f81fe10ca801c3f1061214d41b85001811e0fbc3ab4ffd84e606a48884ff781ca03ac6214ff3836a05f27f3c0fb1fb706bc06e4fd5896241127e2c1b101b93f06204837a9f6709e47bc4fad9b1a010c70c4fa780a602125b9c5610aba2dca5b7c5570ab6154c5b74fa189f614727cfc5f91f3b1e6c811432386460da27abcd2902be34427a5c53906dd3d2624d83bc9e8f017409d4f438a86085279bd1930ced3cae02591c29e4f025414180dc9e37113423f468b871e1134345807a9e27040c0838d128d171a2c0994f0980ce434277cc1030316067c0b99179028d0916132828f1ffa0912779c26503b2095c1234ee987ea14bc1b54e8588023a120a4c19921ea0522272c4e50ea21d4c396878b08aa11441c185df0c351aae04e83df0d560642771c0f101513b7611f85911f393b6e27c851a9daf0b2c315413f821a05f209cc13f003e04e2768c5910c693b2e1a185209d7f17c42904eb388821bba74ec44108bd3a5e1428f789d0b0c541bb46af8d5e064273dc5fd1ceb197c228435d8cbe11521a9c35300460d72733c30f06a939861528e578dd20ac2724c72907b938d622084609c3f43bc1ee465d8cba1e246a94e138e5a1d6428c85e3089d380622084649beb0a7c2ec4dcb868a119a6d9c4b90c6536663be876f0af50c462f885230a42018418883549b270d2c2934d8b8a0a16126b2c3c7095d354e301861e9a7b1e2c22885df0c3d34262848507006d33b622084ae986f16cc06e4c358a0a148a619c5ff18631e6415386f105a930ae3cd861a8f471ca43a14773854e0b5239fc5f90e0f1804380c79b0c3d1bfe1fe842b01b91bee27d857a8df30a0c8a546ab8e521aaa368c0690e3244348609111001e473234fc08f07e21d5a34ac30d073641ca348c05b015119ee33a87128cc70c241c5859586d614e68dd807c897f06c407e91c48953019c3c2906f0295126602080e9072201f21bac50b0b090d9e020838506d60c8e8dd807a86170c2c65580e11ac90c2e07380e318990b9602780a885c709fc2eb83ff0b8d0b1e089911e8583009485542b983660abe089817c82ff12a40bf4207813e3b440e341f9834a0afc0a24177821a05060d5817c815f05f40c0811b095d029612b81d92255011e02380af014a050466584991df205840ad8e010daa39b2084c0db0861029605780470212037c05280e701c20bf46b290eb055e029c0b7c01f0d950296023869f058e042405280af008e05bc0bb8cdf0212037c0528047044a014404283a1227e0b8c331417781be08a465580e321d631320b7c1db02ee08a40b783ab097d05be06f8085009e0ae2084c0af02123f140b78eb302c2372c0ad86d51c9105be7e28109014a02bc02381f902de44f41ba815b05e639ea0b7c047015e02940848fc503f2081c0b786d5037d05be2ca8fa701fe09b40ed806905820b340b7824b07d645dc33d82e502ce056c74b8e9907ee) (ReplayFast.packedGroup 6 0x1c2ca4dd98e1619a2671c06f00da338a1b3c30506cd36fe1698eda9b5346241484d918f8a20e423c88129b0333840ae8c7c90cf035406890a509ba219a671c86d19c6317c037806d1af3055463e4ce380de21b40368ca2995f009400d813690db21b40ad81611b5921b66ec81571ca11bf6037806d18a601c462c80d301a2009401382ef049e05f46308c5b18aa0afc37e486ba1c20832433c2cb0f8a01bc43488671cfe056c786486981a2030c0e9486780da338a431c06f00da3224657815518d521762eb823290b3338c73f81571c2d2156039807100de056c0b08da91b6214cc6dc4853857e3c5a3a9d0930ea5214603980710b56153a3ecc3b907b51f0e3ec87c2909f01cc038884d8a0615322c1c5810b06151a425c26720cd193632691cc90930c141c083689087075c41ec275239920ee02780ed010920de0118029005e00d48108462906710241bb46cf861e0f2a123c04504e2076412d86510d9e091a391c3bf0b3a1d343914831833e041c0a5482d80ce069c3424829863a17da412c26d041920860d2814a8a4f0d4402e8526903f10142be831d079920763038b068e871dbc3a1481b82da431a3fac76b0dbd1f863f087f510f604a44c047f5824a04b447447e1914625040938a868f871ecc3e1812d0f711f663fa87d902521f823fac127024a1fd240cc887013a21ca407c8bb0aa622e2405c60f0c4920262d588058c2619023ffc6050c351fce8d983ac8fe3121c37747ed8bbe178487a47e9888213c427984b102ee38d23f3c1af1e4d1f96301861a8fb714140a88e970b091eee1e383e88f6b140c29047618aaa13e428c83d90e561d7a398c5230a42018473346c7813a13a63be872907bd0d2619c8349006d12ee02d80ac896f17fc884449d997e3d741c28f5e85b33d447b085731ed10b5627d851b05a7395c3b040cd897601f2043c5f908ee1c02023cf931b1a09647db402d901e2024043802d0fe21f943dd804702da033431482d505a608fc42142d3812a024c76440cd80560074242813709e6436a023c7bb0f6a433c1698047047e210c16a8629090a033216ac097012a1b1a066c02b003a04dc41b90cf019a032c04b80931ab612cc17684ef10990b4e16e82d31ab62122169c2d70f6a202c30784e90c5213bc3224047819a032c04a8f8b05da356c41b402d810e202402387bb019e033406580950fe61fb4169841f10d600b44288e411ab61274176886d0b920b64434402d8fe61fb4155816d005a36fc434402d8fe6025c00e8095005a024c0a888630b161064285881910ce155440281ff03e63b02169c097012202540498821013a0b4c11f886902a20b5425b885085ab218c41080cd01960244017801d1c82356c418835b05da21b419582dd1b210b4e04880951af1021e02380870f76202415582d305aa390442887f30fda20840488093013a12de0b68d4a85ab390442887f3019e030404b8091003a025401682d510d205442c4886307d20d0421a85d70fda20140ff816d03e63ae216ac7f3047e390442882d502da1fb2169c047010e1fcc40482ab106217f425b87e705a61df43b7873110d208fc3ed907b10da0b5c3ae88670c26190c2c6857709ee13ec43180cf01823b2c21a475d8c1a13f481c4731812e02542c584f70a1640e4306886685a7011c04384b710ba202441887f308360b4c40c444f8c2642a2194c2d70c850b4e2358097012a37d422787310eba1dbc169886902a2162c2d1886309ee219c19485550a310b4e2c6823f0fb60b4c2bb444f8fce025c048844f063e0fa23f3c097012610e421d84b510a11f6e2fe82ab05ba41ea25bc047010e1fcc40480cf018210cc3f38869104220c43ed823f096e098404e87ec8fcf208441880cd0196025c048802f003a02540a88ead10c60d6c176886d0b120cac16e85d71f2e364412c8fba8fb7011c41088310fe6202406680cb012e0244017801d012a1f6c43481511d5a218c1ad82ed10da162419582dd0bae36047cb47db808e1fcc3dd823f1bea024404a85d70fb61f7e12e8d788fb702547c144b78bfa40c2169c4fd10da16ac43340878fca021c3dd82d3019e032c049883709ae12da043c7bb010e1eec313860f106e20ec25e88488fa3183c31347b5819a00b410a865b8c22189a274c02b003a04d442644b782da3b62169c7bb010f189c06780cb012e024c2f6860f09ba12da023c8090fe2433c3dd8047010e0aac2fc8091012613a40b6862d05aa352c72186f704b2096c1698ecd1d7a0afc10b8ec289d3011c7208836810f1f6c15586070bf218b484b86e90f124534159865b0c3e07bc08f87e708d211842f88522808f1fc43dd87e5008e08fc15580910056007404a82d51af2062c09b8dfc808f1fc404385f9012e0254023885902a2215431686e90cb61ffa023c7f10f761f9404b80910126011c416849d103602746a5816d1052356c25990d11065011e02386070bf2425c3c4861f08ea1f42023c7f10f761f9424e82ab0c0e17e404b8091012a024c2c4858b0b1a17c427b84b509d2011c04e8d4b0b4a1e640b6880b10a6409c31a449d812e02540a88091005e00746ed42d985ba3b72023c2ab0122024c023881f0fd20b62023c6070bf2033404b8091012a00b404981510b1613dc2858215008e13a404e879f2072352c3ad849d1052213c425855d0656)))) (q (q (q (ReplayFast.packedGroup 6 0x52437e815b1e391fee3e2838b070a052403787fb104f056c74547fb90d23c7237ec06f1d1505267b7837f01aa030c037802900361fec413814906aa117437e838b1b7210bc27987c502b6379237ec37f0052006c1aa845d0df905267b7886102910f96037806d033a069c63941498292209c1f987fb1ede01c403188551b22069c1f2838b1bf20f842798e371bca023c0ad900d05f238321f2c1a709c20f541f980d501a601c4036806318b20f9463683e107ce107c279853318ce30f462b87850612038c3898717221a1c843a59111077e131413a856f0c5e17246374d9180da01bc66fcc5319270e2c6dc48558292209c1bf8c930716324c1ea83f301aa030c038806f1bf236e41f083e7086a069c71b8d2d011e0c2401d80e119be0dc4801885499bf038404780711bf2034c03180270e2644343909111077e09b42b782511c09324e03683d507e601c40318c5907c2319c1848c6d0a661e143898721077a125c24d82c118a90f96044808f187a0f94633485783ae0812413cf6f0292209c430807300da13cc068806f004a006c6328db11bbe056c64980ad02fa215a649c06d00e631940378db1097203441ea83e107ce349464980af1b91324e0ad8d90904f3dbc1bf814909720354061842f10c20f842468457095e0f9c039806f1b6201b463282c110d2215c0ad8dde8ff70dfc18f8f6f08d205240398029003640ac1aa83e11926384476e806d00e63f7c25c80711daa12cc24d8827046207bc22a87fb0e6b1cd437482b699270dfc014801b20560d541f0806d029212e47dd8c5f19be3b7464984b320353eee7b788611f7540ae0368f6f00e611748548c5e8e9f1a6c3a784c4a037126c41a4d9181ce36427e4ce9107263a4a7e3cfc707263f22806c0e904ce1d5c7848667000a01e2804c387071a33ca7e1c2fb09e93dbe039806d18723dbc6328fb198d20e1c6364f6f98723dbc7c7c38b071238ea7b7c0731c5a0e4c718485b90b640241c9900a90b70e3c42d4ed9870a0e2c1c4900c9d7b076c8334e9784da445271fc1a523513406680838119f133de67e8cf707063432053c0c30036029a0a4cc39029132be0ae8199039521963038dc51a61218622e8cae90b70e4480947af8bc20aca391c7890dc234c20a4c72302921eba42bc0731b92377c4328d248f5f01b40398c651c5e0dfc06a80d1018638c41c98e2d09da219c42d84350ab6433c42b472382920dfc06a80c300e201bc391838507160e2471d8e291bf236e471e84ed0f5e10d421783e107ce38dc69683ed10c200ec07088570a6a215671f85d71c1a099c42a4d9183123b62432c1890f651c8e0368c6b06fe1c8c4338d91092631a2391c06d00de314c2788c570e4613b4634472382ba1f120a4c37f01aa0344061806d09c205244338e97187231ac6348435085e122c26b844108ca0d2c036807118b201cc6328c6d10c214cc39188649d2f13847d84c3b8b1a37d261cc025003604d242fc5030a451f5e17c82308e47156c2b0885e8ae3022c82b454f84e646a2272c6e31a610526272837f10ce0524391854f0fae3af42b847d786fe035406183892032218421a454f8e4601c4039854b0b1a0dfc43380d5018601bc2348e9718760e142a78f6f187210d42eb885110d23f0c3eb8f1c9877219c03880730a96163406a80c300de30ec7ba8e93086a175c42888691f923c8c3ebc0e904ce056c0cc91a90fa640ac3eb472386fe219c1c9838b092615c606a80d1018601cc80890cf08690526272837f00e605242b8839307221c8c7c788691e413e3e43380731d2e1ffe4348f188e470e441bf886700e601bc3ff8e970e463a223ffc39310ce01cc0378e910e47056c3e9855b0f9d15c64338ebd00e601bc749886710d23c8c0ad87cf0fa610dc3ff414986fe219c1c2838b07120524249900c82930e241c584e506fe219c74b814910d23cb20a4c38910ce0dfc2728e9707160354061842f07ce368c07083e1202a0fb404780711efe406403783850a9e0344031815b0ae214d40a4901b22ce40122b8cf8f10c9153e74f8e971d1513961bf886701aa030c038854f070a0e2c1c48df91c7a38a421a842f07c20f9c2e783d51c6e34b404783ed061200ec070886121a638fc13a85350e4621942b884e50c4220ac3c4834b0eb2146442f50d380de36e40388df910ce175c706826721a6215642a88691bc9215603188550332439a869c07100da2194117862103de1e2440090d18dc20ada430c0d501a2433a2a7c37f10ce035406880c300e638bc7188435085e0e4c1c88e2d1c4e21842a790cf90a21372430c37f0aaa156c430834b0929153e432856110be0d2c69e882a8a97153c2f5854aa15338447ddc38b1c313ec64338ebc9f233e441c98f9787123f8a7c8cfe107163fb27c7c4370c413e2e7c58391070a3f8a7c5cfd907163f72786c01106e13b76068813e9db73e3c12c8fb09db300ec79b80a0810306340404d519aa23ac40c58d629aa306340c38d509d9b01cc0378e5502ae377a764c6030c653b061e3858482930afc13981489d7b11dc4224eb983ae212a74bc45d0929214630988509cff180c380479b8f361882735c3090779399e0cf90d2858303441604e578f12385e37082b09bb7310462b8c3d03123152620cc411886062c6474c41831a061c6204081814202040994595802e) (ReplayFast.packedGroup 6 0x1654326482583b6209241fc32b1f4120f619586c69057355485b8eb49003157c2ac856318191ffe28185468fbb236c2ab88d48f9f299c5ab812d12e11c162a8855f0aba2dd22cbcb7116de2daa076c06d01da165a37ec3ab1075171607682e48b87014482a44db888212c21f2c1b7027d0ef630190af0c650d6623690ca8643079c7de42c1880612ac26d414983be085206ac5c301b61712069c2a52071029e29a883c80c701bc190835900c6029c1c4838b1d3d029e037806d190e0e1c645406386b20c84037806d00c60e146314063814e21a4037806d06b20c840a4837f01aa034c061807100c6009c1f28c7718e61f3c640842f1c4e0f541f08c3f190a010c1f683091ede19cc38283bd077e125c2b782c118e2415c136825118f10f961c5806f19aa1bf472d837f00de389c06a80c3085e0f541c5803d01ce058469d8d40814f0d641908149014e0e2c27684f300de0f943ee819d1d411f760378e5a87cb0e2c279806f1cb60e2c1c2806f07ca3a2c0378e271a810f960b080e7007a13840c687fe814f01bc0368359014e3cdc61f806f00da0d6427984ed19120f9463980e30fba322a3fdc49b19091f76036835900de01c463b83210a660fcc76687dd18ea3ae417c8c7a8fbb01b41ac806f00e231dc19083f31d9a088c3fd8c7a8f9f034c037806d004e02341278c7886b3052477883591dbe052419087c502aa01b466a8fbb0706329a1accedf1d9a0c840a4807100da3e943e281571f760d6466a8c9f0a6620fa1acc15701a2030c038806d004a006c1ac82ef05f6327c65280a902fa0afc62087dc86b314ac1bf815706b23f1c08f807100da018c2498cd5193e389c1f084ed188632ac43182f907da1e140d38ca10e361f3a1acc02900360d64400884f0c461242400c07100da3eec400853319aa327a400c82b025220027e3c07100da12144348c9f100e0bbc15f8ca49f7701b466a8cb09dcf3b9c3c84fa59f4a05223c3c6330f0e187a7d2c1550f8938260218e089f23427c2754f8b8b46152a7bac4ab21553dce0cc80eb1e113cde044808d01a601b401380a7049e311a6aac18d030e355276fc1491dbe3bc60ab87c49dcf1d542754edf82923b7c3e281491d9a01b40aa8cad10d213c47e14ecd829201b43e28ecd1dce055c0ac8ce09dcf3b34190806f00da31f41c48e7c9d9b1f140a4811f19aa338a748c2bf100d389e00d918c99e70664660c103028d193e0d38146864301cc660864f1f1633cc660814900de01cc3278e7902ae0c8401e837f01aa0344061802509e610bc1ea83e71b12038403c86690cea02840c5817d1da933ce66080731f22193e1908cc100e60bfc6798fc719e60c840a48cc11c4e040c0ab807300e2193c1c98f752346199c87481f905ea3fea327c15705ea193a71fc3e1208a38d41aa4e2780e601bc7e44cf38642335627988688c9f03a4039807100de3a447b98ff904ce38fa190ccc1029201cc6798f0719aa3bfc19080730186006c0548fa51e450c86039806f1caa040c0388ef1023e3b3401e837f00c600a400d8d630112038479b8e270cee02841ea82231dce460c0eb86690c9e430c19081331e32112c1aa4e2780e6358c070811f1d9a389a79bc0731aa20094068817c99ab05240398cf3198203440128cd51e6d3e961c883e71e313cde039806f1caa040c08f8ecd00e23bc48d18669218619d4074803d06fe04cc2258f371e320e447914f3780e600a400d835507aa0f9c0508d629d2706648274e8988961232741c19910ab039c42a4cf380e601bc6798199033639e41778e829c4f00f48c94d3b9e6e3dba679ce2706fe03540618cf3085e0f54660814902c2039c01e807300de01e4333866921d219d47b78e931a75389e06a80c306fe33cc2178cc102920584073803d00e6034c037802707ce0f8c03c86670cd243a41278e271d123a4e081877a9c4f00f4039807100de018c1c88f751d26403c7d281031f7533ce660814902c2039c01e8cf319fb464c35a4cf389c233040a4816101ce03440398025038e3356053817d1aa13306039806d0292337467e8ca919e6330407582f919a93306270806d00e601bc6418155198133ce036807300de320c0a48cfd195206640818155028e1a4c1bf806d00e632a406a80c3085e389c021804b18960f9c6794e2787aa19d403680731ede389a7ddc3071f753dbe0c68f6e9f7702340ed864e9edf038c0504cfd90d201b40398f6f09e633f27b7c06d00e601bc6418edf82b21f1276ec043031604ca718c68d0d413306036807300de320c0cc810300e2330471881c70d6a43cc0fc82ef19d538c6039806d031a389e0538c4a9c13063476f4e058bda1182040c04301c602026fcc5f108c936461a58ebf08c91fee299826701d61b441b88011002e212a3e7c08904ce039434341498f9e01cc0368149187231920a4c1490f9e1fea631c38319151fee3fd806d070630e463147fb80da30e463647cf8f9e0e443fd8073004a006c09a8e3090c30afc3bb485582b61ffe70480788fa7199c03c40a384ba028a3e7c07302921fec7ec8f6f00de3a2442a87cf02b61ffa3e7c07320161f3c3e986232145215603981490ff63dbc713806f1d12009400d84f31e32056c42a87cf0fa6121409d47cf8ab615843e787b50f9121560a487fb00e6402a3fdcf6f0ff613cc3e2838b070a)) (q (ReplayFast.packedGroup 6 0x183c5e3440f8842103c06e528788f623da73fc5f91cfe2ad2617c2a5185e446a923d2471f3949de08f923aa4b3157458e4c2f88d249dc23047438bf630ba251c5750e86128a90dd21b0a3514362869258a50b0cec2324fa188f6222a169c2d31f4114762fd81f30f3e1d6c84982b70562047c2f2851d08c947e63cf91f91611475e3038afc94672ccc9078a3295f3475c57c52838c0e2c027cec5f91f3a2c02940c5ab10123e142ec527f83e6283a93ec47511e949ee341874b098147fe21c91fea4d307cc934527982523f1a28ec31f0a3949de08f9068a4eb17ec84b5273897a23ca938c0c501b210d2937c4fb0aed0b560f982d4a4db100c26b50cf881a433a8cbc073232d30be0f98c2ea4d704a491d5269854a36fa835c1f3107f17f4835883ea49b493425a5029a052187a933c0d9085d499606d828505b5498e08b86ca879f100c1e752618bf23f7a3f2c5f90fc9430e8618712a4bf217c31380610a060d5418682190a9949762c8860b0c65496e20183cca4b308442a651e988ea47a292bc4370c3d4956010803506a9477e02a822ea35f07f42944bb588ee2ed23dfc0630f7d11ae8d7846b247e2eaa8d7cba3235e2f427ebd0730a953ed673e8f6319c23ed470a8fd704e60afc0ab80e923bd2f963018be4a4a7018c40952518136493e3038a3ea49b100c26e524b953e12f454852499526491e23d88a0a48b158c53452438bf21e6a920c40b20b948fe23d8477119d48f647a847d16bd48ee1529068a47323ec1dc88dca25744ac1f452378bfe139457f52358c0e2bfa862c133218a071a919c34b061e0f32918c2190c4d48be1dc83d8a45b11ec48047a78f4e18ca915c4871dad48a62348466a1a310e42f390d0a44f15342a49225881241ca868d0d108c9488e1a587b4a44311dc2b187e4a237181c88d521f8a06149290ec30f07a1385e81987890bca385a90dc5e105a548661a58520a42f0c3c63152158926117a909c2990455484625e8bc096eb02745ba50698bfe41a2907c1f323ad483625e8bd0a41714242904ff98bf23fe2904c46901352f963028be4a40f11a408f901aa3ff424c3ad82b523fe14725bac2a5024a2dd40c852058882117c71a830f00be0d5a901c50903f6148a7fcd11b0f3e17847fc52018d46152a0f6c2110a1a07b28ffc31f023e11923b1ca79013a271229bc76d0ec614da8fdc44100c2017423251f9a126463a8fbc74d0e3147ae37491eaa3e3181488d51ed8876197a709c32b1c2547ae2f082b0a3d304a43f648ab824e22aa8f1c5ef0be6151a8f0c3f9079d45260f9860d2291475e15285ff185d474e2ff879f2126474c57850efa1de11528e9c2a50fc20aca8e8c7670e31473e2f382b4a28f13e43029146a38711b455551b783de148a8d7c47116bd197e2fe865ea04707cc72bce572045114e15b82b30bce178422985170c39469e23a88a2a347183c32051a180b202b28c8c1f3231f0a941584829863620a28c3d00b18c545ee27e85990ae945e604e83da9cc339843164e49813a39243725177880a03728b8c5ed09613eee7dd825084c302741304e1f813a387a8b4c05901514576152915ca2cb0a342ec5163804602a28afc5e708a545760f782b0a2b3402c1e647ed8bfe1fb28a9c5ff025a1fb63f68700a2a30c5420083cc9caf0a9472b514f87c20fe422f844308820f4a8a5d01d05660a94567501ba036187a895c3f907a544960e18f90a23311f44845115812e117c230830f23a5441e2498460a1eb180c88d50e3821a04d2870c5f90bf62aca86dc17709e9200e2fc85ff1005434e2368bcaa1a3047c15950cf883a037285bc033004604ea830c5ff21b112963a184a4a0170c748304fbb84f23eea7fec1eb20151eae7fe87aa8c6b34c484d8634a15f158c30d50a986861ed284fc1b30309426607e8434a0c30c3c29050578f12187282ac55d0f351ebe84b879f0f12424c3d7861ca09f123431550418eda424c15b5031825a04a4441502b8b22166455c501ba1a21e223b9c77321324532807c7710eda15ea69ec12d1a79402e0f085229fff17fc0968e748e471c8c8114ffd8f1645527fcd09305653fde2fc85fd15193f9e0d580dc9fbf425c3c491549fb316342ec43bd8a660ef27e4c5fd025a3f1a3f2d0970f121f927e3c6e3056d3ef63c4861a8e6b04b439a84549f770a142ec4fa5873e152a7bac60f0c893dbe086813c88d711ac2368b629b3317ec27d8d989e87180c3038a4a9e6f1f948118a4a9b7f15446df42478112091a103c0e3040d17a60d085e89c13038c7044761864e1d82778c0691ff9092607382489dbb0ff483044a9834e12a20b5c1a502d510f6139843c81db02440764ed9820a3b72051c0450145216e76c885a9dbf069c0a54b738aa62dca766c27d1fcd1e76075879c8f2f0fc43cb479587da1e523c2c06b0f091e0e01d8782858306dc1604ea1836e3dd2745c0431edd389e0dc90e29aab03a47fb4d3b85123d0a3bac0e10ee933562fc904099430a0c7bc417f836e05fa2bfc57f1ffd1afe14086be84c340c41304c81879e0f34220830f08c9318e1fc83cc9883102c14280dc987f101c34a4b758d520aca5b8c1f304c10c8e30890a280130024001801106452dbe2f9854c96d7056c2a7497181d216521b6c30506d9218e07980aa909f095c88c464d880a0a142c085c68b2b) (ReplayFast.packedGroup 6 0x4d4085934122694d361778b991c894d2e01d807aa683059c0ae8c70a26b038c64c8e4b007606640ad913503953d4e7a98461090611a49a0809b0c0e2b6a9a4c0c501b210c27a9c1c101c6411c0c681890132138422b844509ea05fc62a8dcd0076059c03d866d0d6e32bc0e58f53032a053a9a0c18d0312411c0e08b63090a13d4230934302fe4d044675347813a225299fc17d266f007c99b4dc3a67e0ae46e15345836e05f29a1c1bb220536ae6d592d918b94d066d2815b18a94cfe0e0886ca67b018401b833f263d3526046808b1a914cee28f931e848b076412b82449ee3347468b8f711a354ce6507809d170d4cd60819334a66f00cc1ab4f779a4234446898d191eee346a893c0350066449a99ac19902aa063402190c4a24f0ab489353338c7a0bb2998c1551a3d4cbe1328294981b440c36580c5003e02125dbcc01176e11b4606532d88020c548fa532b8a62210c36487690acd4ca6368836b0023004400b9066a3ef0c3c92d46f5a3ee1672164c06700d20b22162c2c9058a019c37a5327878e12d2992c4c90961486e26383f9095d385e70b85dd2435385e70b861c9b5303a46d4807ca6470a240a453218b56151a98fc06103fd11560938454863b17c425884b5063a496a162c2c5059206940a349fb88060f2a446c9fb111a11b44444a1d94022874237889493f711ec23a89faa54f4a9c5074749898205d486e8748a4eb49d43c452bb8a424aec1f092c8a63b408422f531b853e217c2ec85230a520ffc28285cd256e0a241178055074e021287bc0611e7125c613389708cab06ac04980fd21ed0136183804d0ca946660329198a58f00f4082818701ce05d4963807aa633069c660484987e6212298bc0f900da06f48e25315812a0a0406e531387da0c241b453118732360a987c105032e05d20f5c253049e07ac2c2424989c60674124522b82263a82345c03d0d153a461d580f909da4aca731c0f307f20f8c0548023079536ae0b0815b1b5530e6282858690d307bc73048398b4a176241ac5a50b0d204e40988450fee201c41c87c508f6446a409c7f700c6204c3e28835090e208c094923b100d20d6405883490cf056c731484781d201f241ac83510ce211c301920890cf211443486270596211241ac869107230e441a88670c522112433c06f00da1f1423d9018906b20d461c80d1018601bc03687c503a6321a41ad22b1d2220e461c884510ce20d471a882308de1f12748cc3900de01b43fb884510ce20d471a88230f8a04a46da8c8700e21f1409482f51c423a446fb530d9a621aa40c7508b87ea075c845522ba45620e2984c581079921a641c930910d14c2e0968d30a61348ac39f5307854a4c1623d92e2a45711ec3e243bd8a6a0ef2434d22b10d22112981c0e7038a44d689a807a90d3009400d8ed70c4604ec3e2886919c520d641c8847097a20d2915c063108a48ac4095301868a148297fc46925714bf60969068a5f704b422a52f982ae055465850e1868a1ed2679c15519e503b60de80ec81470394051507d8bfe4382069c5ff01a537be0ac8dee8483090483e52f79ef24b2c0ff82851b1514e629c8368a11714d484580a6a5eb1b143368079000e4732733c08b1ccd4bce20f85a307990d762fe835ca5e3049c73a4137a10604da977c05101094bb630985c10c854bae290920306914ba602f8354a5cf03f48a0503fa07e1aa480e52e583a24b82971c1251b8130de2d88c36878b0f1425752e185d60ba406e50199c2a33840ab8e7c8b93031c06485c8a023024c04b84b499ef216c67b4d0ba03240441c58d0aa5bf17b42f7811ca5bb141c19f8520a5b714a4291850706a94b660b0815518f54b5e1a891aea58f43743344f8788ea11c44674f7d8a8217da6bcc0c71ef930c611f8c3084bf08fc12f486d90da328c6bc8c5e8feb1fd42bb4f83867e110c2324f3f8b46161a79ac6bf24011f7e7c187df1e693ce604b92c69afb0c448c384ae9adb35b47c38d8504b63cfa6b6cd6d04ae09746be4d6d9ada096479c52d584f2094a969c27904fe161a964d2c918694b4613c824ea59f08fc1685267818a499a966c0610a414b2e0f08254a593141439892bca5272f1c9498be8a58f0c3c01b52c5861e44b61fc83ca9cb34b04145912c990f321c6f18c6902b636d2643ccad190e058472c4cad82aa055c65652c3957e272a18dc31b079548369068bc6a51703149454ff78bfe3fda960c28b0b994afe7968d0d1f9e3a7c3bb8f7e969f2d3c51a52bd8a0a362c2c581e125754ad692d84b4a47f4ad42ec45e9820a17a291ed23f24792afe52e823f157d2d3e60d823f169d4aee2c585a9049d4ae62fc8be50e01463602d918ca56f031c06485cca56b0ffc21752b387fa10ba814c60320511e1e3018786a01b01a480652b1851208527fecffd04a149ce93988f4801301ac00452af821e04442fb528d8c064a32566c2a7054a2b3284dd09b0c654ab622484b08f571eac76452ab888e0f32954c5fb1fbd11ce5d588ff08e62d8a952c471254927a64f4847d11154a9e4fb847511154a9623e88e4a5472e842388b5ca543154c2ae8ab8a53f17b422f529d823e3f1a94dc30d06f14a6627d8574a52f08cc7d3822ca52b155460a529387722e1a948c43b17892fb63018beca0ab17ec82a528f88321242946c60b16114a2e06484dea513))) (q (q (ReplayFast.packedGroup 6 0x61bf805f01c60f9409a8c5b006200cc0cb81c90d661ae435886750dba476c000828f10a90d5e341815b0143057466c4001849e095497b8263050a00046c580a107aa0d5a42ac8790076059c42a8e6e98bb32f40ae8c7498ab00ec0b388551cf921e66668cc9070e3342000c089000200ec3ab8cb907da32ea3fdc03102691a0e73b8c7b071239ca04fc03b013d130e1498876876b14141da4457a55e04d216fc1c1039a117416f43b5a5a6471a16fd17509e908e60f4824e839b411c0e083b5039a058c11c84f518c2321a11cc4ed08ae120c1da81cd01c6411c14980430896138499a86830382022461682391912320c436819d00d60fcc0e486b30d62437433a87470eae027c16f8c710986194463f826905f236aa328c1b5015d130e0ce904505f2125c96c84c304d209643178c7f0df231e216fcc8902d24c3c7ea87fa8473120c6168457076a038c823829300861384341808905723f5411c819703921acc35890dd0cea4c3c71c80a1013e194443c806b05be1d5a43cccff093633ea328c3b11a0a0fcc67d42df84c608ec16f8ccf0936332a16fc24f00621b2a11cc0e3208e0ae41da868300860a4c04484e11936325464b819d00d60c240e486b50d661ac433a9001013e098c6db865103aa08e41278c90839b038c8238293076a010c22584e1266a1a0c0e081cd0d6a1a340998ed9020221e424184ed185a1b2c07181cd0d621d1c3d88089191231c4641819d07e61d5c0c18497098621d40be82df036a31fa43cc4f518ba3184638468389c2038c1da80430526058467e81cc876b411c14983b50d0600ec43c8c6b032e067462a82b91b9d31ae071904705260ed4341803b09c207248ca86b490f31e140e084ed18c231746da8da502ce065c98147858332056c981468383821a0c2768c6119bd1a0e27a848312d90ed60e080e3208e0a4c18f84e1076a0ae462e8469090a13b43418c55039221e435a86b118d644343a383f3098a265c2608603092e187c822878f18ce1c743c2855b072d21e6341838b057221dc39cc15b1b711a0e15c837f185a31946d8803b1d050ed61bf8c2d0382038c823829301121384341819703921ad435986b10cea1d1c6498c650076028404f83b509ea136c7178469090a411471583ef0e710ed61ea8065032e13b41fe8c6108c238d47168db10636059c0838e2b10f20ed41d886510eae075411c8263049e37fa649c0e3052613848238683032e072435990dd1b86324a66fcc6918a6057443b4c9399be041c0ba8497208a324c2768f8f1f61370e071829309c2411c341819703921acc86e8c6109b6411464981751b6f04043654c9399260e2c635849b18cd324e71e849b1c6d318627681bb08c211140a747398936267432e84c28d070dfc6168f52852707040c4818d0e720dfc6308c2d05261a0c62e8dcd07123722341c2930e720dfc6308c2d0312063427084ed1dc2063415c868318ab06740cc8db68d07063415c837f185a1a0c6498db08d0700ec071868285271ce41bf8c61185a07040719047052606240c684e118ca315415c81b518a6066462e84ed18d60fcc1778dc303961ad435890f30e8e051c2608101092e42aa147c25904ca0a3a189c31306ad36be0f48fa8995f46241474c618382117427a83e50e720dfc071904703120a4c270913d18b631840cc81cb0d6a44cc6168ec71933458464a4c619c9631c41c98e4c98b74d0464c815b1c950a4e39c904703820a4c62d845d09ea0f9422e837f031230b48b08ed498b70704149818d0312038c823809909c2370c62d8c551a9a00ec0cd8e4498b7070462d8c5d89ea05fc2304c5b8382411c15c873906fe30b40c4818d0526370c180845709da316c62e8caf02fa060c25783e118c132be1bf80e30112138400f803302020d5c1f080af032a072c35a86b121e638440358caf1b5e1d5c1378dfc9b5f0fb41f981471d3132be711864f1b5d317639c837f03820a4c180845709da316c1a58c5d015e318614f934898bb03fc1fc9217086214142eb858698b709e47d992d5049e00840188035030612bc1e38c3506ad0a4e17c81c1195e13d427080e3208e1ce4242845d06fe30b489a82b9031a31840cd829318ca36c401d868382b63912149c19b01c602240358e0d18a631ac6368c5d07e609a43ab86830dae1afc62d8259141e158c1494e0d80d6066c0718089071638f46dc8e0d07e6056c13490d498c3318470e838b1c491a0e035819b0eae1a0c358874b0396056c6358c59057e1304878849722d544d60c4818d1ea73154770cdc907163742722ccfd039532be39c837f031a062482384ed195e1184616817f1b9231541c48dcc995f0f9482381890e7213b41bf9135269a458419f805f17323914770934f007632ba770c15d02ce3d4a722cd831dc132be19f873906fe0624071904709c24d3c8c986b5039632bc0cd8e44a69f1d0464a534d80be0dfc1ab8033026944d602f8739208e062419d9135026945868b08389070e32728b0cc9907163b9289ac4ed06fe1384080810b0e82391c89a815b02ba326289ac0e31c8e06648b081ca9c8f31c472583891c8d3d4e5cc8c709c870e64616473983823d4c22e84f500be0624071904709c2112c1f2934f173244d47218caf0d6a1ce423f4e43a69e06240718c71269619b435b81cb03364d34721534f8312) (ReplayFast.packedGroup 6 0x348406e8fcd04e606c40d58d111a560afc7898edf0d32430442b910aa32b01b4630486b805a14cc2988d25233634ba106c1a500ce0afc435911121e244dc009820c90d70034007886a909702340ed884aa327098c13d827d1a3234840ed82bf1063083434b8830a2eb457c0e5516ba2d603e461e516b83b207bc2a18d251a5a14ac06f80c9007e0e2c03e86630cce19a4693913b01fe1aec68e82571de607dc2b78dcd061e0f841e6515f82b63b5289ec26504ae324a89ac2f31a3d44be68f82191a2d442e7858d16a1ab066c1348756a18b099c1368d1d2362346a85fc3ff0c7e13b426e509b86321b4a846c3150da5417607a8b1a855f06540cc81971a220abc689503b8a6634b272fc1a70346397c688459b87e6166c695503185fe347a7fccd1d1fab08a468f429184ae0a427d8c52f1a4637341c18ee923a2159a7acc6a31a493af60468ebc9ea7348c75cc3e1242d328603680f90c6f00b47bd459b87da349c04b93168ad70b5c2e88531005a099c6b5859b07ee34ac2b5800703b6346c1419317187a01f433786dd052915ae2e8853104ce308c8e686c90ed218dc2b542538ba214c41338ca1011a003c68d91cd05061b2412987030ade1672650c26720ce3ae40ed8d171942346a757c531019a3aba79fc40100e6174429882671e4e346c0ed8e9720fe1b2486f82570e06199c68b859d0ade45441f08d23093230f4785c2271a3d3bd68818d10819b000c00780cc9dc301cc01684bf0b8206c420384f109b93b6e6888f5723513b560a78d109d93086468f4ea9832a440a72fc2b91a25394629a830507ea0dc26d3c2a101f208d269cc47d08ee239a5d9c47508f62eca0e6c1cd1d5134d60a4823499473c2c651815f1ca128760af816502ce369a491c0e7225d23c6478825b04ae34e2478cd3504b2397a446c88d1439230640788c0911322ac4784885910a2224494812912452226092812713792216444886f025a2212763c3051dd13abe13a867c9d5700541b4498390fa260c09489429d470e2c6dd48aba06222ac4a448539cb6214c77a4e99823205f273ec0f925dd2d5e28b8b569cef121476b4e73a1360ada737d2d31c9b16a42ec4e4b80aa0212722c73106a538f6096915f20d1033e28185ab0c26033c2a34e2f842a08ba40dc4fd103538b628a9038905717c42f69320803b00ac00e8134898720ac2614e25824a3fe26e5c4831b95388e2ef809a9c3b207404d4de984b609646f440cf819e00bc21290729c1b17ec85f4dd3807646ec4b44dbb807615b44b48d598ed219c26abc09d07bd35468858dba996f355c751818b1ba531260c58d58988f3b6c6c443579aa20d5a622cc47196e311412b8c48996f096412d8cb69bff140c308854d2462217a6fcc22f10be08525b7c5ef16dd37561d5862a9b9f095c68e4dcd9a2e145c6914cc58756021265ac189038d311e6238cb504ba331265cc6130a1632e2156c03500660ab26e4c021010937161a58df91b25370e25a9345095d36f604a809702a10aa61548121056536e644c88b1025a21ca6dbca83024e24f26d5d2a1155e155c5584da589362a9a6c0c4ab20b935863038dc5231d35762f282b08f471c4439b44a18f4612826a7c6f506dd352e8dd93129a8f11d44504cff8cea3a2a67ed1bb00fd337e0d28cc099b713e475349138aae244a66cc46d08ea242a4c3c9870252251a668c5b30bb1333e23a88f6999b16bc9734579914221dc09688e4894b49cc48044a389460ee42bc85e30949128e1dc84a28c17182c16e90ac999717ec8ab4cc989f6034a663c5b50a16184c2a44cbd896a0f9425743298b1a0ca265dc1f31c2d32e62da8546995f008481d4c9b80ae02b264bc34b08bd2ade1bf923c94b3271c52c823f156d3256138826d04ca3d62649ccaf230532462ae89a4991312f47644c7b820606648624c7980be117a63ac2dd05560b4262ec5910aed0a4e2858f3e839b31740e6829298e3043408884b098d7168c1ba4c61812a0a149734c5d831a0a4a62dc18d030e351a62ac273041525d62998273211925be2c0825092d3038403e4961850a0942493c3fb06f5219e970864490ab0c9c28c46b981fa13d2341c6830316061c6b046839a9e0634757435786ae349216fc2df1a31130e6948dcd0312378a1abcddf0312372216fcdbd03123752149cd5d030e352a0e6c18b1d5507260c6818b1d6d000682381cd08ba0b7c26180a10002072442a40a19b02059c0ad8e7c8003138407190470526073422e82df09860284022800106ae056c0ae82f919c10d5e1ab82f918f90d5e0b38e7d05e601f4743866d03361a0a050c4c305be073422e8293208e138405086b90382411c0e6845d09ea017c0e48301037a04d4018933b04664abc1439332839300040e682df08b6017c14981350062043498f821906960d144a6896906ae249c97b84b512c21f6c177896f1cda25d2000c1c1208e073422e82df098613d414984e106fe0d5c0e48c2d00010286050816702b639da050c0a118f5072602f80e305f20bc409a83e50062040462d819703921acc86e817318aa4b4466382cd19b50d5e0e080e3208e073422e82df098613d402f829309c2411424b84ab18b6065c0e481350d66040486e817480030d5c0e084f509c2000235cc6b910ab31740b388668d73038c8ed90810cf202e4341c6b70391)) (q (ReplayFast.packedGroup 6 0xafc299838b12ea005c05f426d8e96079c68c819504da3494299838b265209cc69087d31f6243248c2426d83ce34643a5819504da349c047833505c6034469787d31a42215c688922500661b2a42bc273057e417c2958fc08fa706bc0dc8d1502b63442171c33504da349c04781e71a322dac695874b032a03643e98d2f05c634a44b7917d10ad25be04781e71a3201a40ca80d9018a199c336913320021adc77882671a4234740d785d71a2a10d427081ca85c7079c68c8b6b1a560e4c171433584da349c04781e71a322dac695874b06fe0e7c2d082e3a30a199c89990e91de23ec4690426d83ce34643a581950d460dfc1cf83990b42348c8c280410cd219bc38587670ad234bc4b7826d04ce346c68e8581066a0b8a4b7c5a103ce3464034819521ce022c68981b3036a25ba2b4c2751d5d0cd629583991a460e7c694837f22a20f5420c90a9192607846e6856921a60cd2649c0d704a11d2e06c80c5016a324c6978b6b1a560fcc1f78d251a4e0c543a5837f07223a1469183e124ce4bcc218474b992634bc05a8b6b1a560fcc692874b0cce0fbc6939185105a16825b5c1e71a3206540dd81bd036234445b58d20992702d405e81e71a3206541fb8c2d1a5606ec0de896f9db63482105c0bd03ce346429983f3041634ac0dd81bd1a220afc690474ba1be43a405e81e71a321d2c2958e97239a082c68d81d5002625bc68882bf1a4206bc3bd8d1492df035c0dd8d2b07de1d364b78d268e9702d40f38d19032a1d34690874b1a5606ec0d88d1116d72dac68a474d837a34ac3a5c3ef265a349a0f3c19503ce1d3468a8209035a06ac0d881af187a3d5c6898d2b1a4203440458d2f1a3e087410c8d2d1a3a345c07482690e951d363a681e7032a056c06885a101ce34446978d1f037206cc0dd8219043a34846898d2b1a5a345c68e826901161d2e01f874b1a4a0e2c1f991988e97150c1cf892683cf3ddc0f3869581d603a468a82091879079e79f819501ae347c1108219187a34b468b80650d2a1d2c3378d2b0dba40d469082692002349c6498d11035a34544278d6b1a3634bc0f3896e9927347c11090351a5a1d2c6958f3f21d2324c68a81ab1e26193a81acf3f21d23ec60ca81b9036a344478981469e7f199c34a874c9ad709ac6b546959a5a3ddc06c80e9093246146918393071634a434a8d249ccf01fc1c8838b1a4613646924769835a06ac68890351a251d2e0de81b119263452262c849098a1d2c38b45a19a523d5c0b381ad1a2903462d080d11a5916861fb8c2d1a5606ec7ab40d181a2346413a85310b4234440ad8d15035606c40d78f131a56348415f820b0d8a41b476f45a184ea06540d68d1501ce1da475740d180ca01d40ca85a101a234440d981ad1a26345404580e71b9f1d5c68f86d71b9d30b61fa83f11a4a349c416c39f0d451da61bf838b072234946168d228b4316840d78d151cce056c3a6c36d187916861b68c3d0b42022c68981ab1a2a056c79f45a1987a348413b81950ed2056c68f8d15043a08640d88d1d1a5a345c69580e90ba200fc1fb8631105a46643a6838b072216846928d230a5613623b4cc3d1a4209dc79f8d15035606c46898d2b07ee3ec401f8d17042e1da40748d1c9f6306c469583f704ee019c0ca90e701d23dde77a8d1c9e7f324c6964e6786da06f469583f7036a344c61e80e701a2399a649cef51e7e34bc06b8d1d0cc730f4690826901ce3b2468b803f1926095c68d81e70d8619fc1288d250a5616043318d269e7f30f40738d211dea34742e8879d0db63b2489991831a2d3bd610e8d1e9b9f087468e8d6b8ba20a523b4c08b032a1da48bf40d181b203140688c3d016609c413b826b1a36348468e87e7037206d468a8d111e26056c10b8d1710d700fc8ad48578d2a348a3e9c06504ea14c48338757000e1f4a421c073005a03747938263050e09f468d8d191a3a076c43591cd01d21b243818d6b0ae63cfc69348338a5e0e2c67e836e9063150c3d0c40923e914e61c580bd0166098c18487a10a56052468b803f0a711e8605986630ed300fc89747199a460c147d8420984120db61108d1e841334b407a8d190ed20db4694869d041234941d1885720e23e9c68d80230072345c6e681db106508261b68d2920ba34ac34e8d230ed23464696802d00da14cc1c1830507e60dac38c90c11d2e346c14282091a2206b497342099a3234b4299836d1a521a746918383060a417469583f306d61c648608e971a361c5c836876904120afc69081af2329082610480131dbd0db63b48d191a5a00b407a806d208e348c1c683ff10623494182836d1a361f9c1428d21097e3f346958d1107e60afc4ba436d9a3234b44188d250a661da48238d23071a00b407a806d0f42035c1458d211dea0afc82186c90e360db2418c3a110851e8668c81db04da08dc1ff92e71f9a06bc0d58d111a42344c7bb82bf10621e842b7852b0c5e1732421cd190ed2215c68d81db1a5a411c07a8fa7010a345c6e68023007220ce419852b1d2e1b0435d8d1f03ee08a46e74769a08e34b468c8d2f1a4646c43b48d29071a3c2c8d447699a5e46c46968d190a62418c68b8dcd2352210c1bf86c90ed213cc2b286170925418e0299062a36334b42e88ff8a353345c6e6932aa3370dfc1c88377061a348a42bc40901ea01b404a87e7050a) (q (ReplayFast.packedGroup 6 0x1a540668d19022e34443c681171a220094015800707d6037407c80fd187a218468a41798d2a029c69780cd1a32045c688819f00d2349405c81010066001c06d828b050a348468d82bf059a1684129817907e60fb424b8d2b1a4e0f4c2de84de814f033468c81171a22067c0348d25017214d41fa80a70a8a347434a843d057e1d2c6904545814e01a469280cd1a3214d408b8d1104f2464c68d40a780d234940668d190a6a045c68880a70d2a045468e84a9857e44d469040a780d234941fa80cd1a3214d408b8d11033e022c03380b90d0a1a1c860871b014e005c1b8443d80d234941fa81171a22067c05c808b019a346429a905e822b01a469281171a220404012802b000e037c06e83fd07f234ac2548d26819b00c406681150d2a34741bec27b042904560668115022e34440cf808b00d2349405c837d1a5e347c1108d2d187a14bc329440987fa13b426b437d819a00c4958411580d2349401883f5256234ba066c169022e01a40668169022a0a1c20481171a22067c0348d2502020094015800707fe4b9c69680dd1a2a1f4c07c866706fa30f2204c069022e0a840664115822a34b2129c1171a22022c0cf8101017243c208ac16900d2045c68880250056001c0668289022a0fac06e80fd01fe03e468a8d1d187a056c3314115822e01a40b480cd05120a8429581171a22067c04580691a4a02e468f82210ca630f2066d2df23c6151c2f8811c80d3045c6888067017210f42a280691a32150c6978d2d019a344c045819f1b9e10f40348d1904260094015800701be4722066c11902360452034c069022e344415f80cd1a42347c0cc82f51a29033601581171a2201a415f8d21017210f429585450e96001c066877f1a3903363698c3d0a8a10f429580b900661a54129840920e60dfc066867c84a71a542a281171a2201a415f8d2104a634ba3a5c27d0506347468d86951d791b4e03481171a221b4c003843d0a8a045c68882091a2a06643a5852b04fa084c1418d1d1a32346c34a884a8da7348415f836d86da34622a2c545187a00cc369454587d601a408b8d11004a00ac01880070a8a3d5c0ad8c2d1a2a34bc69d8d19057e348414580fd01b915164b780b507d600cc2a2496f820202ec08b911d1a211aee6908f271a350b3e08b8d11004a00ac00382ce887b00cc8d942cf9f0a03fc69091ad057e34620fcc0b90cfe346c046919880d30fec0199073022e0dfc034906d0cda0e8461e81f91a3a0b3c7ab839b0d76348a167c695230905161cf83991eae34b48be8d2280d3045c6888033000e05146908069017606640cf8d151a26082408c811b187a47d416780fd087a34ba034c1171a2204040344145822e344408081a500d305140348c3d073e3d5a412c0cd20bd01a610483a300d234520fcc1171a220404019896f04fe09ec13e82791a5e34646908d1b20e60e7c6968531104a43041d08699187a3d5c0fc46978d2e20924b7c02b10af001c3bf47699dea346235dc4991a591686350913703b6081615f82048ad315a46964545a30a0dfc839425384a634b229ec007087b210c69642a1804a00ac00380df2281045e0039102822b14f42a285f6817300c4131843d0d7634bc10a80b91a22045408b85a0817300ac1318025000e0a8435d8d2f006210f410a85b701ba02e4080876901f230f40a3883182b6205607e8d148ed300ac1318025000e0a8435d8d2f006210f410a85b701ba34b43b48d25016641b433687d381fa03e468a8c3d02b60e2c8c24769887a1da435d8d2e8ed300cc41846bb8d7610f23a5c025005603e48e442a1887a0a8469786bb84d63dda150c3ff087a098c012802b0062001c06e82511a36099468e82a122d644ba150c2a10b8d168629d8f7c887b009468c833584ea34bc00383ff21890aee32085eb0b0909b613f91408417039c0b3807a83cf3fe410583fd01f2079c69484ed22ca10d2105c06d07fa03e4003802d03ce34a42768435186e13720f3c0f907fa079c69282091a2a01b40038d2d005a0e1c06e8fd51a3a03ac1058ca105120a146908d191a36066c2998e970d8a44dc35b86db03960aec997420b9a5a3494697852f1a3a01b407c8007005a037410593150436084c68d8d1704ae27aa105cd2d1a4a34bc297854b11a9079e66b8023035f03e404240d1a182209205fc023010901a60ae8d28800f01a468e80071faa30f2034cd2d000e30f41048d1503ce34640ca826701d601a41bf83a1074e34946918533060a4ca48ec820a80d3036406280692692079c68c82671a5a001c61e80d7208e02147d38dcd0a52008401180391a2e075c05f91cd0d821aec0fb82571a3609441f485811a5e3f5c2e88c0a817f14ac29981ae80d3001c61e82091a2a03ac0f38d1904ce34b40348195018a173c7858d17017e075c82380851b9a14a4011881501a21b6c36b91370eae4734105852b035f412469240d19a2a03ac0f38d1904ce0a5205fc5cf000e30f482381e71a32345c0eb8007187a082468a80eb04ce34b40628d23070634940428023209214ac8e691370db60a52003cd2d03ce346413680e71a2a06b40d581af1a22344c69082bf017e1da421e869920da001c860866d1cce14ac62a40bf83ce34643a5826d01ce34540d68d11035e348405f8d2501d2347406c80c501a21684697839f09e60b8e2eb8434817f) (ReplayFast.packedGroup 6 0x30f41c883931a4634a461f8c2d1de234aa120c02d030a30f400391ad04da349410b8d1702360902136c27b005a215a114c2290ed109060c28c3d071600fc1f58f4a8453079c6978185187a001c13a82090e2a346c0988e9721be199c1148d2507ea0832114c185187a466c0c28c3d230a01f402081171a463d5c186839b06ed082613a802d030a30f400380db07d60824106877f1a4908361c585948413061409841e7805a001c03441859ff23c2c0f38d2f005a01b407c8007030a0fec06e8d1706da34b42e882630d2a082468a853103ae473483f913704ae1b6c68d879d050634820f3c02d00da03e4003818507f6037434a828d00220a24142828b1a32346c6908f0b1a2e3dc41228241033f0afc76a418581f200b41048d1500da001c6928185033e34bc1ff80dd05120a141458d191a36348474b91370db6213c885419f9a4a34b42e88f0b208e1c620c2c0f91a5a00b403680070a6614bc68c8d2f051245020bcc31708c9034634a8011000e44cc0689184829734440d28eda826330f408dc0e71a2a1a548188d1c822b42ac68940b987163ba205acd2d005a0e64691839f187a01940398011000e346419a80b51a4e02e469780691a3a126433390df022a348408d8d1518c2346c82182bf223e344208dc6950022001c0cd814f1db50456003802d00e601a468e869507f60a2c97380dd219e40b468a8429020234ac31f8edc8203067480040b9816a349c0398d19066a30f41cc8d23005a0e7c1bf83fb000e0fc405c80dd01be03f42b482af1a2902e66968d190a620fc41838c3d0082001c06388431a4202e468d82791a3a1a542b480cd834a3aa468840b9800e076c74b85730d82437c88b87210cce092c3cb807f059a125c7ab81851a2502d668c8c3d0732348c020839f1a5a0dfc0088007016a34bc29880b9019a347413c8d1b1d2e437c333807f01a3053c7ab40cd9a5a30f434a84990cde1b746b540b98732348c0208d2d005a0dfc1fd8073000e03743bf90cf01be03f468e915100fa34542e8856f0cce19bc38f86dd0ad61e7469040b5862a01cc696802d0732348c61e800700d2347424c866721be02e486791510b0202d205ccc3d1a5a0e646918007005a01cc0348d1d0932199c86f8285016b346c74b852b0f4101a607f826c80c7345461e815b00d2018c68e8d1f033e02d405d8071014f153c68c4069805a001c053827f238d018e0ad80b50176004400380711a3221840318d21230a19b435b917509c201a2053cd15187a34740538d19017230f4033815b0cc634b205ccd15187a029c68c83eb000e019c31f84dd1a2a30f40ad800709da40b437f81310a8634947c788ce814f019c0ad80b5017602f4008800710c2348403484e10dfe45d409886b70a564bd2034c63f07d61372033c289051634644308d208023001c01580250066045c68880691a4a029c6898119023600441f583f507e60fb46978d2b1a4e12ac1e983cb0afa17dc31c904b05823454276840f083234a4144827f0516057468c8d1d1a42079c4308c3c8023029c68981171a2202e408080250056001c0668d2b01a20044697843d0816037407e91d501f2345468e8c3d02b63dca008c0691a4a019c68c8535019a34ac0688115022e344405c8025005600440cc84bf1a2903460338d1900d2349408b8d11017205e406882291a5e14d41068d210506346c74b86c90e36400c7288d27208a348a068c0db00ce34640668d2b00d2349408b8d11020202c434a8d1d059e09fc13c814b1a5e346c34c853501a108a60338d19022e344405c810105160a146908d1b034a0afc8df417980ce34640668d2b014e344c08b8d11017204042558d27011e05e41148d2f051634840d291a4845305e40538d13019a34ac2558d27092e019c68c80691a4a045c68880b90a6a08341e18d210ae60a0c68d417981b6033469581171a22040405886951a3a0b3c13f8279029634bc68d86930e420a82033c1790502346c04680b904f6347434a81171a22019c1438d21034a4444879810104523454784877b2662088461e42a1814e344c0348d25092e12ac3ca8d268453082461e817904f6347434a81171a220a1c69081a50502346c04680c7019a34ac05c81011e122c6c7ab41f9880636020bcc0cd1a56045408b8d11004a00ac00384bf07fa345406e819901f230f40ad80cd1a56029c68980691a4a045c68880b902023c24004808f070a349c69184ab20890456012802b000e037c8e240cd819a346408b8d11034e01a469280b91dea347468f86950442086408a8c3d1a2e00fc03e867103f2466438d852b1e1904561108d2d071630f2066c1791a3a01a469282291a5e14d415081171a22033425481148543045c688810104f209f468d8d21057e1a5c76f422982f2347408b8d11034e02e4080827f054210f48788229057e345417b8d20887b00c4046808f0e9a346a114c1791a3a09fc15081171a22069c05c81011e12056c99882291879094e29a801082f31a54066c1171a22069c0348d25017240ec008c6d100220dc2053c0cd014e34bc012802b000e09fc0bc91b8833f0bcc6904179814e0ffc69740cd822e34440bc80cd1a320afc69082ef1a3d05e668e8179019a34640348d25022e3444012802b000e067c690825307d6166c06e80fd187a1ddc68a42539a3a1a54129419f82f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec23a847b174504c604b8071051245da08dccd9174d045e04b84031f89001e0038d871ade095c6bf41159366049456040fb97a211bc5d540cd819a23fa06fc1b724d9034680c80d11b5a059463e40d182be056462f40cd819a49f447340cd88da2392061c5ff186103068bd84fd0a6d02f6044826504b242d205dcd8b06261612050c0a1194502d615292e2814f0d0423340679efe0afc74f4063847e31d2008c461074a1192007d16f07d100361458fda800f001c7c4825b1e81001e12e82591e7500162cb8b730e0a2de2001c00f1a323bd40078d19022e34440c28c3d001a34540ad8003017a001406f8d1d04d609940038d2f1a363494696867f0a7214ac2a08d2706ce160c7a9400f800600140618334801b03f400240078006099468d826b1a5e099c3618d188007001407e8003030a001c6938d15001e349400680b50d45001e08b8d11030a0fc41f78006801b44bc08b8d11030a30f40ad800d1a3a001406f9183002244f468d40118cde1b740068d1d0006003c692800501be1b0c6978d6b1a59003e08b8d11000a06141fa83f301fa001e69780631a55000e08b8d11000a061461e883100ce001c0018d19001e003468e800501be061461e806521ce00e4020803f0176348a007c01101163fcc6894003822e34440028185187a20c400381171a22001406f8185187a019461180030cce19b405386b71a2a0664491875701161aba001c00501be061461e807900ce000c00740a785ea347a033c005022e34440cc8814801f003468e81171a2206148068c3c801b03fc0024007822e344400280df030a30f469081a5000e347407d8d1502b6029c7bb8007800a037c0c28c3d00ca045c6888d21034a003488890f3000e346415f8066800f045c6888d21034a061461e8065000a037c00687570cce003c6918007007200fc05dcd1703be001406380c30182061461e8011042a14ac01b8f39061a349c69287a91a59001e08b8d111a4206940c28c3d00ca001406f800d0022001c05d90e6801f061461e80410199003669081171a22000c007800d1a2e033433390df040a3b2468c40cd800a037c0c28c3d0022001c03c80bb81fa04c2006c005102a061461e800d022e344400280df02b621aa052c4ef03f1019e08b8d11000a061461e8011000e03f468a90b902fa344a014c37f0d45001601480051a4a01cc08d80a51a32099c0c28c3d0d2a019400383fb00ce34b401680dd050a346c04680bb22223af4899852b0932136469140bb80ce0014692807307f6001c01680dd05160334690406781760014692814b00ce349c69780051a4a0fec0038073017605140688f271a3615cc0528d1903b600a408d826700223a5c36086c9222e1c84381824b0b3a173c21883d50782125c0b88114828b019c693808f000a34941fd802900e6046c0528d1904ce1a54003819f1d7a051435d419f800a349405d814b8a56249a0a2c0290236029468c82670d2a0044003819f20bd034669083fb000e06a40cd8d2b1a2a127c36684f1089e137205dcd2f000a349408d8185187a1a541bf839f01a234b436d8d6a80cf0014692932d014a001c08d8d2f00ce348468c8267030a30f434a801101763e940a7814a817700147ac4067800a34941fd8029030a14f461e4029800a3494039811b014a34641338185187a1a5400383eb022e00a40a58f571a423c9c68d8067017634bc26c8d23008201e43338d2d21be14c474b40bb800e0014692807300ce34bc1f88d2707d6046c0528d1904ce1a540c28c3d022e00a40a58d211e4e346c2958e970d46437c333814480cf019c695811b014a34641338695030a30f408b8029029634840028d2500e618da033c11b014a34641338695030a30f408b8029029634840028d2500e6001c1fb83ef1a5e349c14590f88053045c68883eb000a3494039811b030a30f40038c2d1a5e00a469583ef1a4e0e7c87c8e8500ce16bc8f98d14805330b469781171a2200146928185073e018c7708fc0800b004400380290176053c0024029830a30f408d8695014a3464133903b041a34b2002c11b014a34641338185187a1a540038d11005214ac0f38d2f1a5a0ffc1c5820d07e634ac03184f1000a459c6904005857e315436290df20da199c4108005108d079e08d80a51a32099c34a81e68053046c0528d1904ce1a540148d2f03cf0fd412940299a22046c0528d1904ce061461e8695000e34b41ff8533071621044b887a90f4a349c695806309e200a468d8e9721be199c8c284991eae348c1d283e1085d00a6630864d0b0200a440b841b24b5029610482811a360a24697811b0d2a061461e8d2d0ba23b2468b80a503ce15bc2b986db1a4e44cc75c84991a450826038800721f2349c11482091a4908a6038800707f608a2104c071000e082469583fd045300b406e420980e234b408d8185187a001c01680dd07fe34bc297826b1cbe1ea20f3c2650521046e08d8d1c83af0f84218411b823634b2098d15f1a29046e3b4811b005a001c29885331a5e349413f91968237061461e813100e201cc08d8d191a4a0e2c68f82231a2e075c01f807d0cce1c4486f91cd017a0dba098c1e71a5e00b40c28c3d000e08a41208d190a9609d4104871501ba346c098827d011a3a5c690913721be199c1369185022e34447ab81a5057e30b4412426d830a) (ReplayFast.packedGroup 6 0x6c8164037803600da3e1c01b204112ce096812711390f1e2648d648507132499292ab096508162d283c7040a3b040f585eb050607e23e0c23f00d91efe711865e8f7b006c309829910cd1ee67098fbc84a309444b082830c851ede40e836c8dff006c37f47b3850607ac2f28dae84eb308413a88348577006c2d288391d5a0aec2c28f850bd607e2396ccb90ca3413429b45e58bda0c6c25390e48a1f0cac66d4451815a12ec02b8464875b0f1c32884b285ff006c2648d5b10fe0b46264864084eb143c4fd40738b4a37d2038c4c909e901be9a182b909b501b630982750c820b5c2c682d10bca15da013c5b51009009619d845e8037494c00d8b631dae006e01380710036009409a87c500da11441184027908a006c01281351026200c039806d1312009c3db87b30f7a1efc037846916d60eb4053831f0d8e1f02037c7b9054a1efc00d8025026a408c3e48dc0804f21144c4802705fe006c0128135100e01bc03687e30fee02d40928c0a88a3009c11182fd19c504ee182832e804f01c40368233108a494c0138b731046494c4c48b7308d2187c3c4872d0f8611442f387c50fee4b8c3f14027804e1f0c00d8025027601c4037806d05f60bbc5b5828c804f01cc03683ad00e208bc0138345263d1f263e48dcb0f852dae5b587c49817287438c8c0a983731146b6815f0131305e84284851c09305688693129827125c1e54c11892e05d2605c06f00da2874639815918ad2dfe8c787cd8dd21f32058c0b100f52de60ce81c696e7120c4094b6b88ea208a5b1c48910252d561a290fa946f18144f5c55706d926263038806930f0a7c002498385560a9c520497d83de0a424bad2af08b616fa4b8c50903be148a4b4c9691aa125be0498fe692d332dc0c681871a89257e9258a92929736340c68f0e9247027400148f18c820bb215ad2fb025a0ad2253c4a708060c6a462cf051b0e062476948aba0421192066c0fb019922a603583f5221d229e22682789137113402583328893112422380369113190c26f451b8a0a0dd428d487f8c8a153c27a487588fa23f2435c4932409215e22e813890ab057c8da407d80fa1a5401e800290a31014984484f812a3102425c1b51d31211e25e8b649087375c30d4831833a069c72d482583e612da1adc05506b520860018e0304b2382a40bd2a71c2920560a2887f025a229a400caed116611d458447f19bd2000a3e9d06f2339150e01e80e702c201e229ec5430a791ebe91e88ff16c611e45e847a98bf618b23d2cced079a052c64047a1899220223cdc4050d9d1e5e2aa84f910a91e562418d5f08ce1e3622281348eef325c2f88d928ed33ac464783891d691d660db81808e9b17e43d7474b868643ea397c40507951b360b686cc8e3305746294705915622244c48125151d0dd62dc83748e070a9497e46f3946e252c0968ac88dbb257c0968afa84e71b74139889a8dbb04940938a4e8da7158c92146d18da2261c093812515191b464778881025a22a208ac115123d1b368fe91448ad304942b485e720d11b266f292f91cb51b165c7897d1a7a2dfa139c27312c604a443a4273825a0494462426f84e609bc7a846c3959a0aca33fc67f042a0a2461c46c1903e12ba15acebb056918d609682dd0c691aee30386031615169e0cb85a68a9f03f42a742af832e0aba357c1bd217d0a3e072828e8ca7194c227464d81ae193234cc3ed1cd517f61cf85fc85c703fc171469781c24d2a34ac03b12d11a2e0ac93188d0f061c9874685875639f233ec0891a9119be0818dee8cc717fc80f465390a24a02326c2e924c918de0ac8cac88e714442394179861a05e22fec3fb09dd177e69a82328ba717e42ff8aa68b970e640fa40df8956037a2dfc05d0e5d169e0718cb48b4304d409c805f1d39027e12c809e8b3b017401b8f4703fe0cfc98e41d787f2075a2cdc3831d8d08262f585f30411165e3f885ed214116562c985d28b07181404d41dd89a207722bec1b1231515ae75c8cec8ad317f4978454f87fe00322a2cf951b1e09647dc45438a8630542cc8c188a8716442c98c128a7b305c60e858f18350b8e1ff82e28a7302bc25945378b6a0dd229ac48f084a124228dc58b0b0a0a142e54511a54a233c23a8b5489df13cc87f4099813223c469b413780be117409b44a99dda39940ad8cbe88df3d441668f5a887b0a1c10a43eb890a18aa1e9c2170bb10f0e092923a8783181c1b6c5f922ad0d2616e89e6866b07cc3ac86e11aba146a18cc47b1aa50c4e2ff927885eb375c6a942cf82b63a4a160c1631e550abe0b092c68543052c288908f004204d214cc613099a16fc3204291868614a2146ce211c1636d46348de310c237da145c17d030606dc2574099813223c472e825d1cd10a0618c907284f7260c13d8127025a229213dc8eb024a2a2213cc3f309c60da43d1847e84eb184c322426d84de09cc775425b8a2e01fc6ec833284af0414345425387de3d22125c5770de60b42120cd6907ae3c72114c10d035642aa077c0ef041b015c054420986320de2002c005100208242b0855b181508264008c110a26200494a4205878e30820fcc5a50c85079e14c8cd083b74bac9018d09069246ba0d2c5a90b4d067e2ef8e74830b049483441718bf211a43cd414b8066008c09a4145828a049c0948944828b26140928a8a81f7)) (q (ReplayFast.packedGroup 6 0x30c7cf855b12b222ec23e8e2488d711ac2ad8217018617e401692d724061f0c4268771071a11dc4d08a1b0d8e2e323b8c0c31f3e1dc2426c2170c2e124c64b47718ab6256458c84770a23389445d446b818615842ad8bd4855704b4877424ba2362c82043c0871555085e2888217115a11ac06185f9109a2a645358a6914c226ec51c8a4d047e13f430682ab1bea163420f85770496431c188876d05ba05a43b88a6f264a10ec532484d842e257a360c5eb0d81085e061855b042e11c423e88ea88d7185c235884d018617e44e78a9914d629a44dd8a4d09fa08fc61d8664939f21344afcf9f018647c4570484d8186156c5da82178ab6030c10b884d129b3e7c522484d8ab6030c7cf8af30cc61efc0f7831f0a51085e2ad85611642446c55740c3842e030c426922310be07bc3da831f12be25324dfcd131c6925362fc894c92bf17e431686e9231e298a4a6c9cf129a1b1c56b484d842e22b2425c4c91095085e10b856310ea158c10b8e1c9097212c322406d847e12e403646e3870e33aa32fcfe1071633822f1c02d19b5085e06185e30f6a0c7c28192190bf2085c23e888b11ba1b1c43b421790be1ed432f82168d9b0ee411f809d1af5197e2c6884d10bd178e2f1847d196d178e7cf85611601030e2f180c315b217e4530886910be34ea31ac1251199030e06185e30ac62ea22f1cf870c6a178c53146358c6a030c2b1847106b918d623885e39a760ad633181ef05690d767cf8a46856b0ad490f42f386ba04b451f42b5863e1efa10bc5d9042e0ad2061cd3b10be07bc2fc80c305e61b8c56c918f14c10bce01686531bea163406182f30c3225b45318b3715b618d45b242f3818634ec42f87b51bea16340f7831f1a8a395c53142b59c86152a061c2b51a761ed401686530bf23ae406182f315da25fc5d68b3d0d9a4a8a061cd3b0f6a217c15a8eb903de0bcc0614449951e182c52740c38186395c54142f390be480c3da8061005a112432f40c395de2b2451e89d112a22bd40b680c2856b11c469d885f03de1ed418f8df50b1a3ae415a841f21060c446e185e31a890ad669d87b51d7237d42d7858d10be11c40f7831f0bf20bcc2f682b50bc6197e6fa85af10be1ed4030865f2106370a32fd203005a333c52989be856b197c15a42f3805a34ec32986170f6a0c7c238885f09163ae4721920303de0184281830d0436449c69482f3137e294c26a8d451a16395c4af4a53889205ec25a45e38bc6395c54c45e38bf2294c2f1911b23da2702529d11b23da294a6a2c2b50bf2197a15acad315320ad44ad465f9a8a178c4dc8925056b0a9c15a45e3847e197c2f186649a8b1bcc1ae4d3b915a158c2b08bd911b2144463448d9805a194a360c5f109921b0416847dd8fba23624dfc02d082121360f7884c8b7730e40a885bb079521362fc86631532026c2ee866514a208fc4df430d8a06213418692269a6f0d142418d2a94d729ac2ab924494d729ac2ad8ab89a5700b42928d2b08bd34d60f785249a5f0a446c88d2103de481a696c4831abe1494695c443088a349a552ca7d15320ee45524d29805a217c693d20303fa00da692d21b0799149629285f108bd348e239809a983b30742904bb588e22ed2179c5211e7a148a16bc2d705e63f648144ccf805a333a690c34b1d7e325a667c037183a108e19e85208823108c20880dc9813333c5d247638ec6250243dc87b11be02744474ba7974e11d447c4b919722302268fc90908da23a268ec47b11f1346e26d84031a25346601a824e83d707ac2c44d17885e43fc07f83009a2b380499f84da9a27110465e4d118fc207cc4424d09888217da63cc41508520372409cc79102533be26e8ce3836e12d266dc42b01b931e663c846099b3180c25e925699a301848ef4ccd88fa2d9265bc8cf0ac223da65acd47150532b69168bd2991f11046474ca387f60a02650c1bd01b9324e0868182979f2f3c23d88fc991f47ec8cf4c7d83de198a63dcab50632228a275c1c309d531d60aa8c7a8323168c6fa418f831e00040c84b5f96ba12f45af45b9837e03722dbc5b70b720372638c03f1d0531a635d809a98c33a1c677815b1e292b1e99b88aa84eb169413a81f894cf06d426d48d3847e13ec2fd910107721db48ff900e8f6708fc93742758f6609d2456c8cf115a25b446985fb0c5a1ba46a18a6291a7234c1e18a66915b2b7c2fd894d115a28e4563812521b1315618f811f2451314e3e1846090ff21fc3204c41888238d499284c921b5168663885a08df708fc37d4109818e042261fd047045d30f60168988986f191492086429863124c23340f7846208b407b8084985b12cc4b64c0b853a302a4bac0c7086103c607880aa8037006c4ba48ab803622aa427c01b109d25be00d896e8893006c224487f803621fa2dfc01b0b7d153e00d854e8b3b006c2ce41178036045a0d2c01b0349308e00d90f89843006c87b4069803601a2006c01b0019307600d8d089817006c8e048678036219a1dac01b07692dce00d933c96d7006c98e4b63803633324c4c01b25c1258600d92e4913b006c973465580361952422c01b186d076e00d81da9047006c79c440f8036103a409c01b22291f9e00d87e68e2b006c38a480780363c9a401c01b1d9912fe00d84be8fef006c7bd47e380363e123e4c01b2121037600d80dc8f8b) (ReplayFast.packedGroup 6 0x1d8c92e83db09720ee43d28aa28f2b18cc2ae88f1160118ce319879500c6021c1a08bed160e2a6c2fc862d0dd22f64152918f21a238b2319c79500c62fb42fc87990f02409c395863313922a6453e8ab1128a2b0c363809d0a2e0f6c1308aa50ae636cc3d2463380c617e431686e90f021cac3ca8bed0c66446c91d918f08d2047c71a883d0a2e2f6241ec5f9107a483c51689f1245e285241ecb931256269a319c7810e561e6481389dd164a25745748b31166607cc04e826107b615cc1dc8633162612e43d2479580c6021c39984190f291cce2fc883d0e66272453e8ab1124a2a2a399c5f90c5a1ba43c08733054a463c48881f30a2e24bc71e89fe907b2c942fc89dd1056257441e8ae892571b1c5114929a4ee029a492c83d128924465dc92fd134d23c64c783c311ed104e209842713121ef426792ed0f8923ae55c88e1a2362cb246fc063103522ee2ae87f2913b0ff41ff88f08fe73e7c45d479580c6206c44e4287810e0a1c470841900c6185c2fc8b950f2a1fcc18f88df0aae15745c890fc850f120c016861310fe133c3e285c125da0a1c407854b0be2390c6af48e1883213243d248df80c623565f0855317b1234e9438bca913f227c061809b00c6213244fc89f11a615745808ba5152a1c0c4c748d38c26018c40e809b08d20bfc0318bd917524a4454d8b0719922f9a45dcb1715e2290c69e8956915f2ab42368a8a913f018c40d889d0aba3e7244ec0631c391fce24187f30886357a447c02d0bda14343e1479581060e9c3ca47a599da0fe43d2487d80c631a4426cc090aba20fe54d88fd23d22ea2415caf70aba2bc240dd0250aba145240cc3450a51099e1338da8901f152c7d285491c864a7a404c34700ba119a302c135006e0cdc45542b3a4222f2a150caa908da2a1a10bc6070c0a2c82031c08700c6203c20d8217005a109420a82a122b24c041a2842903b6480c6fa81e70be213dc2f985eb0afe262410a858d108a219c061882b097206dc9a1811d023e34ac234925705662a6452a89c314ee2a847368a4085672b3415986e50ede2bfc5a08809179a2e047368a0490132fd47cc8a128543018c40482a108f634743dfc55311ed0a860438063042e10943df8983005a10a40618df50b1a2114407841b015610544c481e7053e206417d82a1190220ac00884450306206c2a9883f1556286c5c68bf3180a07bc469481b933e28646018bf11036300241fc55313422aac50d81f312d120ae2698cec8543052c15086d5079a344c64981bf0c724abc09a80210106017471748199bea00b42148845082a262414f845306020eac1d381b108be17b4433480f810e109440742df86ae14cc16f8c5b18923a92407c0630186185c066809a9013018c3e5c0c301351efe5a485531695030e30280c2842f021c212806317ca085c656809a897b2ca42a98b2e842f021c25e865d08d2085c235c3451a55085e031865d0f7e12f42fc879f212611ac2a98217133e2aa46a18908842f17e484b878908f631ec10b891088d71efc5ea87cb08f611ac55547cb88d622923dfc80f08f61d9e58c8553162d046e08d85530a29195e8e18a888acf2c642368af2897b185c06684bc8a2b2ecc68f44bd80c64ae2229c29f089308d411981490512176221fc617019904ae40c88ae80c7018c09580870bf24384016865321521ed418f843f1bea163421284490c0e1dc404d443f8bf228ec49a86c7137104ae031885f03de17e40958e6112a504ae043806310be07bc3da831f215243845bf81ef0bf23f244e886c715c5018e0318087147e181c04d84252491018e031898f00c604ac907892a8257254c031c063010e114c09584250f7e30ba095c08700c6109422982a50c0e213429585cf06fe17e4235856701361d9c84b862d20d211a437686e9023e0494090812b05920ac471a8917087e07c4447443f91be244448487cb120612f432b843f207911ae15286070bf218b437482b10a2a11ac81c47bf889e20240de882b08820dce1b984d688a7018c4268b0113a617e431686e903e6114c8a68ad288a707cc2fc862d0dd21e0439582b70cc6047c09284691c6a22bc04e826108a6383437bc3b91169114e2b983da80c7021c229883f0f7e26f454c8a3d0bf22a3c31686f700c6293a41fc453107e25444c0920f125120fe22991d308a617e441f8e610bf218b437482b7024a22c241fc1f310fa2742229c08708a61efe2278809037a22723b8c46d1525114e2298a3f0ee2469c7cf47718ee2213422987bf08ea2a6441f889e8f7f114c928477188a61efc2368771010d1efe73f85170f7d114e229884d0bf222ec730884d08a621f445dc94f12ae256c835892488a71c0c229489d805a0ba463c4891825a1e7c7ff9093239d114e09685f9212e1e7c3c49093212a114c580487d854a3444834484d8836021a3b8c42515251d76933889c8187181c58140878186021c5314217854a17e43ae40c38186085c3b885f90f3e30bc84985f1236e463a3b8c08715b5030e0618553010e085c2fc8b6d15be0a943aec75d08d710e461740c3810e030c5708973054a41a409288d4810f030c2358a6b0ab6250c2fc89c7010e29ec04e8771071a13a23b8c55b1299021e2ad8a450c0e107c043446b8ab6158c0618be1018611ac20f87710ab617e41c6847d10fa238436388908ee3))) (q (q (ReplayFast.packedGroup 6 0xf401d80028397039c0e5481b90b6340240ac3fd09e920067cb8ce48fe70d2c21647d9a20a4d0c32247c591fe2f440e189968f8341d484c47a5868a34b23cacdc506963e0c8de912a8ee311f447b476b806605f2164ce35059238020cfc19f21951d8e5f2836c8e930a24321473383de385a376c0c306d9092e12584668caf00649304633866617da2edc34b1c01175622092b509b5170640a814511d9164673e838519c9160e04e823f1afd159e06190ca813f038404f43338bde0cca067c0cf0ca5108e283842284b7110c942403f807e096a05ec0e5017903062cc80c0833f176c0cf451987ea20ca288c1a30e9113de2fc9220816b181c05a425782ca095a262c0eb21a911b61f984c4809b023c02643b59b7a0ed2235d34922050f6e45c812512ad0ede7fd8cf1070a3fd21aecd13079a036409f8d1a866717d4425932485ff036468a42f38c2e0f0440042e1a5aa08b2164c34109250ad6066848f1fd90aa600c8120850f490c1b68607246a11ec459424b863e17e43cf836d0eb617743038519160107c600c924282431aec1b6408780320db2036cbcf0135018e2418e9d1d66110490d89bf066e0f32024c0630aae324200cc0870092006469b82e1050e0062031c9ad0aa6269a024c5f9009201b403185571556291484b878919aa2292031c063153501b60248019010e01b4234861903e2155c12583451a5e3a742fc85910f02256457389db16560484588424b8aae157403180870c2e17e459089a514421e5491d8781172a047c39591791c6a2e420f8c06d08d20064031808703e20d1474e8d210bf216443c089dd12ba2ba45988b1302431cac09041f180c6012446a406d80920064043806d0aae07c41a285910a2225620f8c55d0aae092a036c04900c6160c475404980c6021c02490a900da2a6c2ae8a9480db018c043804921520064036855d0f2a2c02036c795160d012600c8063010e01240368a9b0aba07c4234846a83e3491c554406d85c2184c00c8087005a01b41a28503243e07f40fd88ab255e1812036c06300320124036855d15320b842fc8aa9138a429c3cc8a57097213da036c5f914fa27244a282b5013a12e43c087a50e562a941ed40498032021c024846908d6021c00c804900da15744c784690bf207c41a2921f03de4a7423341f1960211a42fc878124761cac08f8e35140e2f5c5c18121178101b60318019010e01b41a28591160d01b6031806d17b2483c506406d80c62c1a024c019010e07c4024855d05c217e488d879913b22c8c58b8acf0de21dac03690a68093018c02482a883e30d1463e921e8093018c712911b117d006603180870032106402482c903e2195c2ab88ae859301240438019083a106420682e100c617e401682c925420bcc2ab8aaf1556429c1a18521097217ac43342f380c60d72164c049010e006420e8419081a0b8403185f9005a42a4309886709720ad42ae90a715510ad62fc90a715590aa688d895c8093021c00c84190c2e01240f882a90aae15745db829103de159a154c063010e17544be88de83e3021c20c80632152206a024c08700321064024808703e2155c2ae911b0ace25f459041f180c6021c47085d52236154c0f78291164901260438019081a107420c8063215200b4170861310ce12e42fc87f32236429c92c4019809200641548557152e00b4043841305c10126154855703e2264404382e1003201240f8895308d217e43198869056907c602482a90aae2e9c0248469010e0b8400c86130c660bfc15a81ef0bf21e7c3c08fc921261cac8c781f0856b140c309802d243e0e6443f8547099e17043e241f1960a27445718aef024302743ec40498092446c4a94049855215742ab8f9d22360bcc5764019803201240908771150904862368a82809300640248f9f1269012600c85f91f3e29047c881c31131006615482b5066625fc043855715da0a9430c855d06fe17e484b878124762dfc376872b009204840f782c90e6621044fe8bbd16f607c48bc86c7076e0062399c85f11bd0cce15a833322362542199ce25223622c215ac2b508da2634236812d246d0ad61549153056a0cca27bc6f10ed61f0215ac5571f3e0ad44ac433391760aa6031808706fe13dc2898a9b103a17e43cc87810c5a1bac3958b070dd20a948c7923b059201244ca930b05522df44ff882f013a1b1c0f883db060e006600c870f066519865928553165918ce44f82e089ef018c39942e18c66021c17090a909ee4bfc69044f78c66021c17083430a4213dc14881ef00c6106485485f90cc2155c3cc876b0ace2a6455e8a5918b9159e2fc862d0dd2463c4ac85f915e6159c448466183de17e42ea8a99148e2b0c815860b14b517562ea898513462574236911a8bab17e431686e9231e17e458e8af708da2242170c6330baa0b822c8c5f90b21175604386bb068a482469545918c5a446c15286e908d234d415842e185c22a0c35d8d4701350b863b186bb107a20fc2fc87990f021df4316911b2476409c39586610dd2463c4cc89930b223b442ea82e1210225fc22683df12f120fe152923b25fa0494472483d9616185c40090f485e717e41798891063e07bc90f8b028ec7018c41f4633810e18cc2ae887d0ec62c0454a8795a23611a4494476390fa18cc2ae85f90f321e04813872b0f2a2a645218a79156a) (ReplayFast.packedGroup 6 0xe742ae85150fc20bca1ced0250b820bca150c6dd0497018c08d86ed04960e742ae82a11cfd0e7681286508237018c376839d082600646fa85a31346046c30287e10e461fb4578460597ca04e42a9827b0cba000c3628897013a26ba209c6dd073b018c376824b003237d42d1811b1e86187c3c88755073a2aa445184eb12810e762a9865d1579092e3768cb51e6e49d454a419f842e0db2031c0630dda067c20981850496155c2b188ad09062f5454a8b01005a17e43cf90931a6230bc08f844508ce0d1c4478605073a08443eb822e84971bb45ec4185849615744ca8b07054a061490788928ca31974561441380c61bb40cf884d08261f841798a948827018c0cf86ed109a15742e082f304950cd665c84130ca10bce39187ed1055092e2ae8a9a833f1bb44fa819f00c60bcc3d086ed0e9a047c82a846904950bce40e8a9b20ae1b8419a892e833f1bb43b1819f05e641520cfc7e10e9a2a1c4518475033d1e86927836c8ec7018c3db444383e602746b74297853a0a5c01680dc80c71bb414f8063003220e46fa85a32572048621289251159018e6fa80630b560482031c4250dda22b4031847d037f228444588b311ee452447c40638ec6018c37686171bea16cc14f89a308861e8401681bf052a26e427a47a18b6210ac61e41bf8b660a7c0168295085613b442286450bda1e8423286d5192606fa3d0ccaf13b9110e09c84911459018e14f8063005a006441c85d90856105c2d185a901ba073c26592ff09e9018e49987a112661bb46fa85a31356498422186bb0c361e2437089170f72018c3828a8f1a622bea221c6ed126637d42d1926105fe1bb409c870517ba0d4c6f88e2912ae07cc2218a8092671bb430b87631ab6132449985a5052a0bfc29a84f492671b0426486410c8e0a8c2f682e905d605f425780310066093c41a8d248887144c52140258886009228dc0db0a3500fe1c8803e81831824060489793c224cc4e68a1f260e225a2d0c5a11c6926ae2128a20922f245c4d58ab51a862ca2510d2611471280e0d584da92bf136c09f8d148ed71dac63142a3a2e2190214dc2bb10720a6c1518c2305d647bc269895e93eb4a0c1b642ff8882018c50c82ff1441226644c836c92af225c4f089f5140611d44ab4a43864e22b2414c0f9247d0ab615688289483131c1e48cec9477055c72a4a39999a2402516cfcf1e9e38ec6d1825d1109288e23b8bd2937f26fc71a8e9d061e0d72510ca191c0116d643b847d12d914de46e847d16a10a6614c85b50c2614dc16886ce93af0f044eb4a1b89e63c3a26fc4f5060206f426f4295839e0a5250cc14b06b928560e18ee68dbb0f0493086dd0e99284e294885f26360a7c0f3920313bb085461f46ed940a217c376487590ea2d824e4ca05248524be4e4892f13ba350c4494a05986a00623dcc7b9171127fe61c8d8b049e036c36749f196760ee45a346498c9209521b9c5ab06e520162da8c388ccb241c1dc88e28a8f08fc83d83290cc9016602c8ee28947184c2da80270c8627c489c43738c2620143218547037a0dca128c16d094507a60f4825093fb0ba497644139ab6104a4f8c4030a6d1e5643b847b13191836584860d17c5176e2ed879493b33e8450249cfa1f60062326c64d1ef1271e269817b255916467f185911fb90bfe17f93371b8514961a28524938b17ec7b648bf917e303a4e1c58b0b0a16f47bc49b9899e1bfa3a4c5bb061e054221ec215087a1d224d3c0031886055c699435786ae0e2c6ed49a597d62f6c2a88be293474684078913f015602b411780c71343008410a4889a06e42ec3214649849e3ea406b80db0b7a22243244999a30244aa4c9cd671b0a313c6ba8d3f10c236524c2c7f11bcd260e31c89fb0b0926060d2858692fb11cc86549798b4a3ab40fc86410fc620e24b9d2d1107122662ee889892d32c942ab8b2092bf16944adc2750bd620d42c2883925a200d489648d58aba23524abc6070f7109d62d282750c810f1e6048f9c875b13241e383ad23c9142e30985b50a15253e5bb8b5307722d9a4a6c55711a90a1e143809a925724ac0b3815d18fd24ae652815f1ca515262f684648a17142c2c386bf0a9124a60c68e82850f2f3c469855d050d24962b0877091db084411740998132055c622484b9d1a3a541c28c8c857f0afc4ef46c98d92212c63643b791da0eda488d2d50bb123c62158fa691db23b4674838b1fe123b61c8838319d523ae97782308e73039c39c48e181f23e9a46fc4ed09b50dd628583751ef2162a45fcb4d047e289217fd21d23ee0bfc640437d9fda3c3c0ae8e80846308d41be82309177154448f48b99f363efc12c8d969163411c11a48af8aba2f3a44fc611092522662fd912285270a4c63585a31e6921f626a887c91234934258487d90aa3faa42dcce51e1e056c7404855a41a2fba39cc10710a903a613480e88d931b240b08738903733dc42d900910351a0e1ab8ddb070a1a0c001887d0312371a43ecddd070a377a413cf1d104e33e2434cd0d1d3e3cb46d18ee502b6340a425d2f91915019e8028067257d211e1d78760900320047f645b783a216da420cf6302be3992298c8410a6214cc7f248419ebe14bc7b44285850a093a41fcf2d1a1a056c74f429583a22112074c0e9052a462403c483d818e035c0e9483396be2d744238b68905f)) (q (ReplayFast.packedGroup 6 0x1a563388694895301d40e081611be61b5425448af85723b0a452c18d21ae33ca451c19703323b0c44fc2b91cc9226665f8f5f112f0e2c7b3489587223d9a449cea11d85224607c80ff04651abe0ce819b1eca1abc7ad4499a26612647b345bfa55e16fa443d03712212216107843c910707bc502463580664cdc70083ca832704946a181c3032512ce31a89390966298231acc2d0c6a25aa0d7c04f015a10640d74855895627ea428c0e3038921161fe8ca0896f12dc54a40998132097612e89848ff700843fd4821811a35ca1afc35f1042087c11285311e8a3d9c8458fee9043339c2978ce49027126c28847f5800a386239ac4932602123a26ec7f7037a10ac26e46cf83de1a462fc862d23d60db21e1c3c314c5189609281c3207d0f0e4b68adb0786233a305c23f0fea4072202c1ef0dd90d261a489de876b025c1fc91870a0a43ec61a84050d9e0c3c1da84250856391473784db184605ec69343b59026461c87d83a5108a189461a84290d221414980830f076a215442890fb0852141498083a5019a30d40f790fb063e30e42c685d71106182c49e89531cae265a305cff70c161cd4092882113ed182e51f8a510c162a7a441c0cd0dde231c45082f51201215628292af1e8d2146428884d9f661762422c813230e141487d8c35080a07ec2f683f90d9e025c61084b102f639bc63c4813a30e43ec61a83f90d9e10142828e450882136c2d1884503be204c44f867e908b461c87d830f07f2141461a86cf1c8a110420284db0b4641cc7c5842f01fe03e46bc83b50c2a07ec2ef8623102520be09286aa90572cec56a896713ce2dd452e45a38bee078c08c8c20880b025c2828405076a168c173481d81d222043c3888281d30d5c6a68ddb118a20bc07445a39cde1bfa261c7a114da24e452f89bb0bf2387a202c3f921f61b3c2558c3500c2141425383b501ae06c40dd84cb24ce0e9c1d29301080a17642d180ad02923b5c0f7861503c630849578637019a0a3426186d110e6395c4384405986a14142eb8f790b0d0ed620291ef0b4a100c87d85d90d9e134c1da4405a0160f3492d84050c8d1fc629085070a0a318a3f6c06b011e0fb488842b390aa01b41598bdc8faf05740af8cb08ec707841278fb31c9a4b2a28dc76307060e44654415182a2146c7bc47b983de27123dbc1f314911e9e0f98f6a8f4317fc7e34795912a08fc4644719a1d21c441f98eab0c9d18de6438a1d0e3218dc0b18c728e33287438c8c568f1b24ac630476789c623d23b1cf190716329a1bdd079256502fe1bd8379019202fa2f0c5e106f11d4602b800e85c34b2c170474d8062007c0ff47339ebe0fcc7b245938b821c142c9827a877b04e471d90131efe1c141de827a84a32a9c4a389cb14fe297454c8abf04a11c8e24f932d06f20c5c25740f1a27e03c48d082348ddf225447181390da202ac49188808dbb3de44c046c58a0a4aea354c6d10272208232ec50524311946104929b0a4118ce06a853d1fa1064e3548192862707cc189425d80061fc412e8dfa8bc3052c0bc457d9262049444a425b8296096a2b0c57d1405143e2fd850e896f2b042a88aba87b7110444843c580ba07fa18cc0d701b217320c2c5a503f219040de841082431bbc3c680a68237110426883c480db046c2b0855d0242144c0368185103901b6090811b0ac2144c45684190ac2144c0c2855d00d9061620d88ac823706141ed811a830b1e8465d888510ca221c8f489d08243144c25b81210bc2157403181ef030a17e43cf90930497463c58341858f9a00640c88617056e463c09288c0824317842ae8121037e2a6a090c5e1096e04842a9855d0032092c54d81911556229418c81c308f63b9a090cf430bc20614090809a8c330174302d1cb026912f6657931e896f12f430286190aba154c00c806303de18cc0df84b712c918ce4d7819113691866302873300c5181625e89490c0a15740df89448c0b0f0449a45e180c607bc44c44bd8c06018c0f784bd00324554819878909f6422454c44bda552157403181ef228e17e425e8e6112b206444ae44bd928606444a2444f8cd201fa221c3af046e162a1edd24307b631543a6441388821b0431943db8bf2332c2ee8ea68237493c66540638dda046c03182a191a617e484b809b0ea2178430382a107b641a21cec8ad08ee4462179c21721950a1e4698217013506fe14d801882371bb4031811b050e06fc17988af050e018c9248863073a11ec4ec879508862372179c9fd089e0bac0168ab718f222b20dfc11b0dda06fc00c855d0aa60a6c3308a29241e2ae20dfc2870dda0bcc23d81be85e70bcc031839d9976275a179c28700c64922143c11b00c61bb492180190aba0a6c40e828682371bb408d8bdd0cba018c376811b11a50a864a082a109d6228a150c909133e3894554411b85e600642a9855d0236092c37682a1032228ca150c553097a483c515411b80c60a8417980190aba046c1ce8191179d0e762fc879f2126154c2ae86ed073a36ac596919114510e762fc879f21261e64813861908d2018c3768df50b1a1e9c25c85a1073a11ec6448904873b26343b3890b1a862aaa179d2610542018c65642a1a48600642ae85530cba092c1508b33136a02d449042a180321bb40c884bd123602d44d7424b9586064455e411b80c61bb408d824b0542) (q (ReplayFast.packedGroup 6 0xfe404b800d112204f407080e5197e3d54034871510063da47ad863108da3d7418790451d720f8471a8c3906b504f61f9806b222249ec8868497109241147ae412181120fcc035800d1be6013c448819d01c606348f381c704c61ad461190f303663304732410b801a37cc021808907e601ac270804f020a068c0c5810b1ec613cc77680e30b4e081c8f386b304c643740ba8e39092e08ec8968d191ea1042e0068df3020a0fcc0278511092e41147ae80bb9092430c795407f87463c02006c0bb1ebe042c7ae822907f60034090845f0bda17d484d8281197e0dfc020807e82430484732810b1eba08a47b185c3197e0e3c09e400d81763d7c1fd800d20e602ec7af810b04520c5c22f90b6801b22440068419041a35c433686b702423994270804f219a3bb42d388ae84b7072c7b1412182163d741148f630242072e1c68f668243048476182291ec60034270804f233a1a6c39e847f089604e209ec04f11221a5c8758d70824305dc1f28f65034e08a47b180bb1ebe042c7ae800d09c2013c7768121197e044433686b7039504861d083c28223010410540bb82163d741148f63001a138402783810272112c22f81110176399423f87370e2243a438c9313233a3d944498f60817704e4085822908be04442258f5d060a3d8c1c0804f219a3bb413c80ba8217390c7af82291ec6411c65f8389208e32fc8c68d7100be013c34b86670cda43a439d825b089604f4085810d0241096e1148f63001a1384027847e845322440068229197e096c6b884e1009e13cc2768eed1eca06740e5804f0d6a44cc799425b912243aa114d2ef090604e20fad047197d027e7a8809f1ea9058e34b80e10579051e020878480ff32fc027807e801b003409c412184b63992083d13322fa3d9a012c02512262452012c55311750036448800d004a3d74090810703ea10bc95983ff1eca33b40a38685093a20cc8d18492828f3d7c0b18f62820f00940908f61020e3a74006804f028e055e91c88f2828f051c828804f1ece43ec6638156820f00947ae81211ec20c1c006844b009e1a1422c8487197e3d9c01f8f31020e0aec87d822885773d84027801911c60f5c8d08d7084533d9c7b082bb198e2e5411983d700b235c2083c147020e33b2090c025001a013c44883f9085e10cc0908f63073e121c3f88f670296318c7c58156828f013c26a84a51ec9048600683f9004a11a474e831b08bd02ee8b98f64804b0034027889108ba172c7b180bb06fe0e9c19b8f67004a411475c83f9086603bc06b81211eca136c4b787671dd904860ca8cbf1ec6215476181b103763bb439c8e6481df173c2b7802d1ebe224406e81a504c63da429883f51a9d009605d83a7197e0dfc00688910b963d7c22e8f6308b6112c7b0802501de3d941fe843305761354083cce305cd03be184804f04f2126477680ef1ae1009600688910b963d7c7b0830901763d9c1d38cbf06fe11747b1844b009e0064012843307fe3da405c87a30901009642e80248177003444885cb08ba017c9338d79085e308c1ff80bb004b3d9c315854b0a62005600c8be2801b04840838f5f1c860fec01288911eba117c74e85ed0be217d43148ca3213647d465f90a9101e00b40069077029a051a006c5ed0c52399400680151dd900364488361001a051e7b286450565041e09080251ec60f54225804f04523bb42548f5d1d3a0e04182827906d23d9420684d7032a06dc0dd8ec31cca041c0a386930d361c2c39e832d00da1202254c34b068204847b1815d1159096e8ce8ec28453048411483410696096a24cc389092b352c34b425b9ec6411c65f8389115908a67b1804f1eba3a741b08229219a3d947618e650fa62122090c3d50896013c342845d197e3d74020812104b63d7c24e813b0e1e19c434b91431ae1096e1cf83fb04b641ca090cf5d0d0a32fc0908eec86d31d047af816387020f0a0aec3871ecd055e47c87bf11fd00561bf8f6307aa112c020820b0cce19a4874870b065e00543bd4121912a039c0908041009e01ec334870b02760cbc7af83030e810486020804f06fe0e7c03d8f5f0cd21c2c09d404f82ba3bb40908cbf0952013c6b88121197e057477688911636055c1bf839f074a3d7c39983691eb9055e0908cbf02ba3bb444884f303a620f40278d7124ce0f5417e8f5502ae1dd405182591e623de47a8415782ba3bb444884f303a6048465f81ad1cca055c6f982fd1eaa04e422e8f5d093219da090c15d1dda411c09083ab0d0a13cc0acc159186212520acc4f3091a15243134121a08e04840a2c84108cd04860ae8eed024213c47b28f63208e3d740ac837f074210948298f671ebe0c1442487130e1604e46f981451136157436841599ec6057477688911cfa02146f9801f02b2058a090d047024237cc420c05102cb04e409a811108bd04860ae8eed1ec60564732889120b1013e0ae8eed1122013c65f812103a613cc7b1884102ca22cc6f94121809e32fc0ae8eed035a39940ab91431be5013e0ae8eed1076013c2e283ab08323d8c090813920b637cc0ac8e649167015c5cc4695900608ca254cf63108205948668df287531c3c34a4163a23e39920aec4a9197e058c732815d02aa3d8c3428df282c712a465f86d51be6058c7b188910d96007c66240f78752015407b8225252d0da61828dd306d1) (ReplayFast.packedGroup 6 0x22403a8f5f01ee225c65f40899eca02240068df3009e224404b80a5197e00f4073807b0cd219d41fe84ed085e0f541f3827c814b224407b8097811200247b080751ebe0c241f68f5d014a0dac276809701ce03ac7aa82e306bd025e1fe80091ec201d47af83ed061202247ae84ed012e1acc0068df300d6023c0278891114645b413180ef012203740db91311d8503be44883fd0012022427683e9085d029604480091ec201d47af83090e2613b404bc70b001a37cc025889107fa10bc1ea83310a2622b2044c3a506fe00247b080751ebe0fb4035808f001a37cc02788911eba0ff41d58cbf1ece039c1b3917d005a14c433386af0eae098c06e81b703763b0c7328187028d01d6006807480f333bc26a4075880e13b41cf9073093e05e432d848a8013002441680a51ae2025c776800d1be6063403c8f5d00960024027807507aa022465f849d02c502961f180a48173013c3d840a5812e3bb4004882d00e9025e0068df300f23d740258009112202946b883f907c613cc2fe84ef08663d7c1bf83ab1ece02e406b80971ed203bc2cd409787c60fe404b81a522c60f32077ccbf009e33f205cc00907f202946b883e309de0dfc2fe8f5f00f23d7404b800d1be6013c44881170caa3f347b287331d863994082809e814b01e4004800d01be02941bf86a309390296006800900f237cc0528ec30316037c65f8f5d0096025c027816307aa02e206fc4f307560562052c0791eba00240068df3009e0b1c7328103014a3d9406f8f5f0e66193c34d871b1e9a03861c18f6681bf20b4004409f8c9e1a6c38d8f4c80f300240ba83f9074a05ca014c11322e500260048d7107c6218a004cf63001a37cc02180091dda038c0c680791eca00a476184ab208a3d74226922b1cca31d427080de8053002477680791eca00346f9818d1ec604140cb8229037600a434682c104923d74359904521ba3042014c6b5040d00267b18097001a37cc02780ef197e03840148f5f07121a5c0048ec30316095c04f823b1eb9002607783af0012068c7b24029875e03bc0048f65197e00a476181a389e2037a014c315001a37cc0c58029034503be7b1800d1be6013c1408f5d1ece1134315846711de006403690fb11d101e61d78009001a37cc7b1804f01c606740c684e3038e0a0435a8f5d221a21241064009997e03847b084b91ec600346f98cbf007a013c44883f900f206a4217843306fe01ec333871121d21c7c3458e65060a3ae42e58f5f0e663d9c077836f032a06e429880091eb61604137430587f222442198f63001a37cc0278f5d089a21247af9151209a38d41828eed09c6239a182c56f0b9e025c4488fcd04c616a47b483f70b3e18c434a8f5a835300346f9803d009e0f541f183e11ae23d741c7807b02c6199c0c590e91d861a2c44f40799ec600346f98cbf009e01e420c83e108ce3d741c7844d119901e625c8f63001a37cc65f803d009e01e4333871121d21d1c3458e6503523d744248f5f209a0ae4172d263096106a62708cbf001a411475c8e3503521094722850506a506a682284970972025c0068df3007a013c44881d71ece0e647af87330a3213047b481a9029a3d6a15ec38b049f390c7af423d820a22ba0d1c097001a37cc021804f0d2e058c1ea904d10aa125c04f8ec282eb0e6c351417387c201d42778eec82431e6c4ff409f801a37cc0c581050cce19a48ee8675013e05d205cc00d1be63b0c0c58cbf01c200f403281050116013c4488f5d04ae3d8c1fc882d09e610cc7af849d060a1e0c34b8f670cce19a438891dd0c9619d405c81d5013e3da40ba8173103e125c11e91e11cde093c7a8409f801a37cc0c58891034606847b28f5b08061f9c401809e821706640068df3031a013c67990f30d6a2142044c3e3057a35c433b86790cea0224071868d21e61adc0908ec3211a042a090c0e3001a37cc0c6832d0756013c7448ed88217042c0db84ab0811042e7af806b001a37cc02788911eca1ccc0ce916d1982098c73281b3184501d67af83f91122042c03a8cbf07563a442178f6502420b9203ac10b1ebe00346f9804f00ea039c18d86670cda1c4435b830f031a35c4731918d095612747b28719113d0c3e1fc804f11220c3c7ae832d08663d9c2cd8f690bae1abc15d432d809e138427681c7033a3d92187c3f9009e224418783a510aa10bc7b284e116f10c6e00685431be5042e7af800d1be6013c7618105030e065c0858cbf007a039c18d86b50d6644cc86e807b02ea08ec24e431b9ebe042c65f80e7001a37cc01e8ec3032e061c1fc804f1122071c270842f06fe0e9403d8f5d0cce44cc38890e9040e46747a68e6503761cca085cec307f222441d58e91085e3d9408582e585ca35c2124c00d1be6061c082804f1ec609247958cbf05023d7215ec00d1be60f541f1827d9d1635c2103c89118460fe40068df30d4238e41038f550e2a09f42374207832e013c10342bb840e3d52140c30f00aa0e9c71f4249801a37cc073824904ae3d947ae9311208a3d7c24b8389055d08a60cb800d1be604147328229197e039c33782570d423d740ba823b892e4112114c00d1cca37cc082804f208e3d74795868921d233ca106d08d1ebd081e07581c4827b040c3a7864e82430fe4270889102423bb427981ab12de098c09e81a7058e399209ecf630112))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac052916c80eb01d40048f6100863d741838029001a37cc761849b0d0e1a9c392825307ae0c946b882af107632fa03ac00d1be6010c7ae804b005200247b0804f01023b0c0828187093601d4099408180863d74014819d00123d840068df3009e020427080b71ae2025c027800d1be600247b08029033a010c7ae808109c202dc6b88059012a399437e80b2816f0f5c70440b3809a00346f980431eba012c0048f6100520fbc0ce84b9011e013c65f8065222244cc84f807b095e127422387408103016402680091ec2010c7ae8307001a37cc025802907de06740478891010210b421a83d507f63d7c03580a5222245b43868675065e3a2c24e86fd1ae1029602c80e301ce35c437e8cbe812f039c89f8cbe812b00346f98103009a00247b0802907de0674047804f1e11020602680431eba00247b0802907de0674047804f012a020465f8065020e4442040c0811ae21bf402c409581d60a7c7aa4081809a010c7ae80091ec200a41f7819d011e00346f980e3031a0f5c05c80a480b301340048f6100863d7401483ef033a023c0068df31ec6025c65f80811d86025415c8058812b00247b0808f00863d7401483ef033a013404b8cbf001a37cc2268307009e0dfc1d082791ebd0206082818709360b0403ace310d0d01a62988f66809b02cc0218f5d009a32fc0348895078501a60068df300863d7402580091ec200a41f7804f06fe01ec333866d0e221cec7a68f5f073e3d8c2718f1a809b00247b080431eba0c1c014800d1be6013c026837f07420eac7af88a71ec5013603a8e65001a37cc11e80751cca03847aa82251e6202dc05980431eba00a40ce80091ec200346f9804f112201a47a8826f04e207647ad8f69009a053417186b7012602442708c5b038d01a603a8e6501c23d5413180431eba00a40048f61001a37cc027809500d23da413b8f5b03721dfc7af808101763d8c37e8d7107ae3d9c745867b0b3502060068df3031a0202034c0091ec200a41f7800d1be601a417181b309c23b0c0c3881281c32244134826504d63d6c7a88f69012a053203ac00d1be633cc03a8cbf0216020689f8d7080eb41b4336831a8087010c8238cbf057a3d9a021c0431d86024c03a81b303ea00247b08029001a37cc027889100ca00f4073807b0cce1c44080826301ba0fec9898f5e80eb00a40068df3009e39948238cbf007a039c03d86670e32093a021c02900123d840068df309360abc0fa402980123d847b2802907da3d7c02193111eb9010e7b2807500123d8401483ed1ebe0fc47b480431ec600346f98081197e00f410586690e16199c89d8891089a0c1c19783d507ae0ecc1d88d71055e024476181b7109e01a47a88f551de645a479840819eca01d40048f6100520fb47af83a11b063d7402c81bb0e8200cc0a74059801a37cc7b1844d00123d840278e65020620ec0408d7080873d8c1bf8d8303963d72014c0751ec600a41bf8f6500863d746c180f6808701d47b181cb0053010c7b480291eb6066c03a8f631eca00247b0808f001a37cc44880ed197e00f4073820b01de19b413786b7109e01640db8d711d86061c12b80e081db010c7b480291eb601d47b18f6500123d840068df31122044408980ed04d209bc7aa884f044a06dc7988ec3020a061c8238f671eba145c18382c111361c3c347411380ea3d940358f5f1ec600346f9931107421d047ae8837089a2042088cf65081601d47b1800d1be6013c07180eb1ae23d542eb8f67044a411c0d78f310a5220ec7ae902f0a2e029c22688e881db00a47ad819b00123d8404788910eae1ac402c86591ae101660cd800d1be6013c0c681c4808700a47ad819b00ea3d8c7b280091ec2023c0068df3009e163413b80591eba03b46b8804301c6063408880ef26223d7c035830911521a7c1af86b1057503be03280ee822301647ae80751ec63d9498880f782ba3d7a077d0b3041503b602c80e1a31a3d7202cc0291eb609dc0cd80751ec600247b0808f001a37cc18f844d012e32fc02c806b1ebe038423383a11021038603a825a81030f5c040405980ea3d8c0e58058814b33fc8b6405980123d8404780751ec600a47ad819b04ee025c65f800d1be6113418f80a501c603ac6b88f551ece016438487110b363d7c1d082251e6214a42338b5680b300247b08307001a37cc226804b11360cbc28b83d500b23cc2052c0091ec2023c0cd8277012e32fc183800d1be6113402591110e1a0cbc1ea83d70b8a35c204bc065071e039c8598110805301d47b18f6500123d840068df3112206f41fe88071ea2025c7ae804b089a0c1c0528cbf00ca0e3c07381110cd244cc385832f07ae35c404887f71ed220840cb81991d8600a473240a5801a37cc03a8f63012e3d742268f6500123d840278891014a3da407687f71ae2024c1eb8081020a3b0a052c00d1be6025c7ae804b1eca06f444883fd100e3d4403a81c100123d8413880a50fc6024c0488ec3039a35c43d683d70ae102967aa8f5104e200247b085730b1a00346f98f631eba11347b3838d0ba202947af83a108ce16245ac40a58b3614bc37a40979eca06f444883fd100e3d4403a8f6300123d849888f5f06123d9c01683870fee1f8c7b482d9192a14c47aa8ee90ba21bd2044c79d098a1b5a03ac0891eca01d47af809701c23d7204bcf651122) (ReplayFast.packedGroup 6 0x32ac6828c67189a32140ce8155114902a61c58391200d023e09c84b3000636ec6334089800201de29080658bd6428a015c6f71179000604a841f00564a4c20f8095230e00ac21280010da211cc03b40018196107c04a9187011202cc6558065085600ac21292dd25ae1d040548cfb189a023c1c1800119e9023e4bb8b53013a27b2044c065083e02548c3802b084a02cc044808f25ba1d0478f80cf87160f0a047c1390da23782044c095083e02e4212802b00ca461c47f80b302c2059c1e18391071601dc96e84f50e82401c09b8e2a80ef04e42488e3280cb107c04a9187085600ac0329203053e3eec0558fcb1f56368412c8a0e80cb032c03280b3012a107c015807f019e01dc6368c9b0176314203bccb1023e061c364909f1939019604a841f005601fc06580b90166019408f81610d923cbc84f80cf1d6e04946d24065816601946f2802b084a02e420f8c9b09ea215c3da82411e3a249c5a983851e45019604a841f005601dc21582ef05f2033c032808f0b9e02ac44380e113e62e6c5c58b3b047e22e41dd80891f110386032808f01c22ff451783b1013a22e40448d8681c327c41dc8583142d033e4d8899d077225ea03bc0cb083e02548c3802b084a02e40598ce51e1e3fa403f816100ee386203fc665123901de0a58c9b1b1a13d409b87411fba16441eb8b528057105c05980cb083e1bb404a8019234210ac07080b9019e02440f784250b9e30f432286470bd618044938521063e175c27a885708d2124430d80e30f121e3c37087270e3a00ac84f807f07860e5403b839680ff01fc46b88d1245e232a015c0e10056107c37680950032468405c80cf0122109405984f5005a105c215898910ce191c2f593230a4204dc07180e91afe35dc6a0816b1b2d03a600088530255038e6f28001000500ae05c80cb012a006437680b30d92216c02e8135005604346fa81e705de16c421585b880ff03a4438918f10e501de882806500ee05846b48f2f1df63c5c75b807f07e617a2070c425012a006492180191441037e96685228197109447890470a5102ee99c89968173109405c84cd099e079c2f140b9a51613b4901841f012a0f3c25c80b30a26173c76b829f263637d420b91ab03de45a40fe858d09be032c0ca81b7037a06ec18c80851f76086429587b51c860c345b785ed0172420c08e811f0176037c00c87ab1471037e18f8251132e2d1415b86e50dce1ca4356818f02da285c6ab8b8a8177264c0338001003215947818f151e4a3c8413687651aaa1fb205ccb731e8e11cc31b828d103a12ca05bd00b20c902ce27984f105f6109435c80b31f4e073c17e85d9005a2d8c22940b3853e0bec058c8b10a51025620f8c35012a1f6a052c0a507260e247fd40a58dc633c204fc09f1b3e0e24628409f870e0e4c625409791c64d1c4404095812a17646de842b034a14147378521084a0ed472292c5108a299a04ac09505e20ed204ac5d71b15024e4268c38812307847dd40818f6e2c9a03fc2b902a61b540e48dd10312379203dc127024a28f2027c9fd009d01d618f89ce80d30a6487d405980ae438a027c503100a3de4291404d8be2147c2324035806a008c0ff40439b5612da01fc61124be1ed2014c14905120f4a006c2b926860b92004c04d008600241cc8f5c801301341bf800d1be600a465f803d009e113c0068df300b23d8c226804f005232fc0048f61060e013401e837f1ece00fc79888910e160cbc1ea83d722d235c202cc04d073e010a026c3c3009a3d740148895197d01367218042805300a4776800d009a1a7406f404d8086390c0068df31ec63d74226804307423d9c315838d08ce2d6c00c90fb00da1f3a021c0291dda054c02680431cca00247b08f5f00b24c4c03a86930e421a6424b80691eca126c76180291dda06ac1bf90ab003e41c2034cf5f00123d8418483ed1cca010c02c837100ea1a4c39083bf0ade1a6424b852b009a00a47768891036201a44278f5100f63d6c03f87591d8501fe0148eed001a37cc02782cd1df20b0c6b8407b881618fc96040699ebe00247b0830907da3994021805900d20dc203ac0091ec23d7c732804300b20c241f68371001a37cc081804f1122193c8ce8cdf1eca3b0c7ad80930fee01a202cc00d1be6040c0048f6106120fb402788910e261c5c390906d077e193c8ce8cdf0ade3d947618f5b01261fdc16c817f0df218f40f4404d9cca3d7c0048f61001a37cc0278cbf007a22640269312808700346f98e65020600247b08f5f07da00a4776804f11220f540218f5d07ae35c404885c5093a027c7b283fd09e212fc21991a12425013638b871b20da19c40588cc0808739941ea8f5f00523bb4448918d1ae2010c65f83a700b23d940d3804c80b313c4959404d80523bb40218cbf0d3a3d8c0068df300123d840278cc10d361c6c0ae9312808700247b0804f112e1252014c029033a00247b0800d1be6013c0218f5d0096013402c807506fe0eac1cf8cbf1ebe039c03d91330fd901d602c804d00863d7401480091ec200346f98075012a35c407183d71d1619dc339867521e604040408cf300ca3d7c7328cbf07f606cc03f409580b2010c04a8f5f012e1bf424e4095812a01d204bc04d005206740048f61014a30543f6409580121d0418b80330515020602680091ec200a41f7819d011e)) (q (ReplayFast.packedGroup 6 0x141c290403d8da201b43f0403981ce132401c81cf0a72356c4b0864703a203742de86450bda4c940a08033079a007c0bb827f02623dd400684f30fd210647e18473010a3ed201cc0e7099201c401e91a305a20a8c32385ed05d630f4257817d027e1084213803100723ea461c8635092100f607384c9007a03142108043004e00e41414043808600f421384c9018a14e421583af01f21084063807108d20034852849109b6104c0b4817d027e180431d80311c02085418f80ab0d9202d407483c30ac62ae44d68b97105e28a2074c5570ab62d8205acbe3016a15644bb8a6d13da20bc5a940b594622e744d981150d5502ae05587dd016a2f8c2ac891e816b158c2ad89188157228418f88ff1392186c0f78789108603a439383dd1185010e264803d018a14e4213872308421b0407980f9066601c4456800d008604e4248803f06a63dd42fb82ef095a21b43418876808713244af403d80e2039c2648d5b187a219c7ba85ed095e4c9401e80d70b7a04fc01c8eb908ca4a3a01ec4c901ce356c3de807101ba02d401e80010b8e4d241d290fa807b13240738c3d00e200f4241843123de0bfa01ecd5b01ce037461e84c910ce17b499282b902d21ef47ba80710156010c8f7803c80874d2409c86ef0da20eac364882b20c2010a05ac3ad083e171a055c06d027200fc05a8419015502d62348535007e1f8420c83ab000621ec4c786c912d202d46d54041807601046cd40e7899203641fc853881c73c8c78e8385196103862438a9d090e47e424381ef103249fc5ed40818102277a059c487016623fa06fc0af248503061ea8062816705c4057806d11ed02be1a289ce805711a469088a101820d140598e3508c210e42f685f1015e11a43d7904509760c7c06f86ed13d216d429b81ef1386027400c8da11ac200aa06fc8c9012e241c44088e30faa05b443f83df09721282057c4691a42030405980af08c102ce234880b06a204d4087803108b60d142348c9b01661ebc620874901970a144ff40b3867e11a44df83d104aa02cc37680190a3e17dc300836c818311a469540b982ca17c429340b3923a025c03f87951af502be2f690a2815b11042588e0123f6438a04ac4891dad023e3dd84411c02016499340898ac64982035c3451b96120c02e8164807f183c248403d882e10942648283007206d40d58f75092201c201cc76b015d0006212803d0002107c01f84af0992000420f803f007a00e40198dc28073000420f803f007a12bc26384cb202202cc04a90730f92176427686ff09ba0a244df803900d6007c84192db1036089c180406ba406016c66880368073000420f803f202200f425784cb098e1f2437f85d9051213b421584b5057200e4059806b00fb411c7d3852880d708bc0fe8f6f0c6e3b5c46d403da01600f202dc5290a42141c693403f88820c4201ec41f012a318a01cc03d0f6a00e404a8019083e1bb430b80010a4217c4283831d0d824044693817b084a37d41bc8d7d09da1bfc25c828908e60ef201ec41f0dda147c01c8001084a420c18887311b8500e620f80010882025401c8a1908c900e60008039083e025427689be8073000404a856a80531bcc15b4001884a02e40598001007e00a424284f4805300e42918089084a107c014806b012a487401e805b019602e4059808f07860e2c6338c590a6603b2035c425000200e4291803f0052109400080890196107c04a921d007e00f402d83c3071601ac0ab88f90a66330a035c4250002022405980cb083e01ac01f803d00b60f0c1c5925500fa14cc29780e302aa327a03ec425000200fc13d403d80b600e406f841f012a022490e80010196109405c80b309c200fc0708c1706aa0c0c03e806b007a0f0a035d0830d9500f603586c902ae23e447d87c7202e3ca46838e9b06ca067401e80e702063c2409e80c104061d1203ed083243a38dc365807c807f107c01f405b8002107c212805b007f1a94242803e80b702e405984f50072037c20f84250002249c0708c1700b6022484180ad0c46449c1aa40ad819600e406f841f016613847838cdd0d9600f473c80ad12523622070c089084a02e420f80b3011f04dc27a405b819600042128927083e0254044921d0166305c7158c651bbe420c3658db102b6055a01cc41f01120004212908721061b2c01c80890002421c20f85f3084a17ac1b1805b2106141c97485030412147c2848617019602cc04a807d01c2000c04780eb01da14cc2978c59256231ba076cbdf17860ee45c240eb8a26173c751408f89c231946ef8db11bda056c0478c7103060d5a070c0950166107c0658503084a082401c815701c203ac6548155190503ae0b08a3a81c3144c04a80b3083e109406580010c2e0224843850725d217cc2f5836300b600e403e81570b9e03840b0838b1b76269a070c039012a02cc20f84250196000428485030112421c28392e900fa055c07085330a5e038c0aa8c9f256232ca071cc8d256231da070c001210e140c13d408f91a2235c1dc88ca80fb1b240ab4039800210942f58089210e107c2f9836300b600e4841850725d2140c1048095243a185c06580b90166144c270830b0d9601f471b90171e5236843648e9b1062229203ec30b0b9e038403e808f07163c7c715818d1b3901f6071838b00fa35642b640e39e3e3a0c74740e18616) (ReplayFast.packedGroup 6 0x117418f8017217a07bc8c68615018e012a00bc017027201ac113800100ba04d408687fb003a1f0c85e814b03de047c9118503255e1804111821908a200ac87d831f08ba0bbc17d8fc306ea335c1d792010b02130c04180670ac62a6c43a901a80cf2e1c033808b014a1e3404b8d9481170b34723876922c23b3c76288611931020e43c839307163e8a033c9e714ba259c2ff8e1e805701742818139029600040359223043204d495786130e82152c1ff85c90861005e00b8047002e215c3da4017827201ac113851300ba42f409a814b02ca348428f92af0056184c17d8fc305de0be410c8863102a005c03384b919ae3f5c1e1809f0b1a025c3d581128057017409a813902ca147c957810d217a3484113886305f6005c434802b0c29012e09c810d0296047c2ea83d1009601fe00c800a80972f8c02580830ab2022c03f82fb002d022e80a8da11d36341c0af8096810728c460c8a9b17fe2e744d982b707723922025c04b16c1011e09c87fb003a01743e1804708a21e940008135021a052c11381ef023e11a442b90fb0bc217541e8808300a62f8c0458559146230645ff8b9d13660ee404e80a91899022e08f81ef008e11a442b813921f6017409a810d02961754029801d0f4a17841138001010613cc07184ed217a086411190fb0a420bbc2f583b70c8a0312041cb610096014e4e7924280972f8c5bb894f14da163c27e90410ae9011e09c801d0ff601743e18c9709da04e430c8035869614a487d8423015a2662005c1152485002640687f9011602346194007800e00242128191053e176422988f1085616a404289a104590026003800903220a7c2299047227e43ec01a800b028a1d8c09c803d1c0e37f40018e1504b2223201ac3ab092500260c88627028217b482784531cfa411c2324007805a0a7c2ec80090ca60a7c04180bd0b1a16b42d7904701f21ed406e8007045a4a5c029803508360eac21283a103fe318c28685ed00f2117c25780fb02a5001e0048083208e1ed408780bd053e001c10d83ab0d0a20ec023801901420c040da867d039a251c3f58967136224c44d4804b09f6182a050c1cf0925020e00480bd053e08d41198211042600b43298df50a8214ec041830116c612fc0d680a101a24abc2ce40a1839e123c0d681cf0ac21cd41e282b310b1020e713854f10da02840a5813908b216fa004c453053e028c004822d0756001a004c29f017a043c051841b0b8a0304041821b001210941d083ab074e03cc15a80fb0a663f82051c10f017a0a7c41d80c111c220ec08780bd053e02c41168007008e006408887df117e155459c823f16ed011e7db8d8d1f26011c14786d90cea3d1405f8a250146476c4e589ed07aa04941938e19026e3f72060cbe300323edc6c68f93008e099414789e5144e1b6c36c8243226e19d48e68009043602fe7a280c1014502f614f865b214a114c0a08155107602fc08783c3017a28245a18bdf008e311c11f8383208e3e3205ec3c3181a20ec05f810f01d628444f1813305ba02f47f28e591fa502f63f785cf06ca055c7db8d8d1f263a040a180bc82af15542998a070012086c05840eb9076011c623852f0a66151400492b7051203aa0aac83b017e043c0aa89d315962c140238c47047e14cc3ef821b0011055641d8ad11656276c11f88e10fbd050632d8dd508a5043e19082e081eb228480e88c681cb1b0c54940c7988203ba062c0d50a7a18cc4258f8110c2343a028c62d06da1ba4087918f1b5501162c3872f0b1500861588a92802f20fc3eb81408027140c1b9400b845a08d4003c0510442086c76b802d0d7e0554003821502ae0a246fa800b00aa020c294803d0fe9002e14480c7043e086c042800b0a461bb461a85eb0da2221429e8e1a801744fc022803d0016005c00980031c0e37f470d8deb048e03941218244800f055435f913f00a2087c110821b1dae008401881d512e2011404280c501ea369c0be814f000a001c1be81cd10dd011689f8159000609746f58e071bfa3864022828f0db61af40fb8517074e383a0acc03d208e119a0aac21100a200b40ab86bf043e088410d815482af119c02a8c5282ab217c89f8ed7007a097476b881680a3014409c904701e5054e43e8019056905369468bee8293283c0368a06828f054c9a184f48283322c0b38e5a827f02740c9413d88f213aa03dcdb900f625440948934826728442cc8a0a826344a423241178032045a08ac06d0032045446986ed03de1a44924411580da006408a83c308fa1dc445086cf0dd9045608a806d025700644fa4115822a047603586ec822f1a4454c4115822a01b4604411580321bb43678cb482272f741a28a38822327b42aa8a248217042c4d2410f8cc215744b4410b91aa25345ea4025804a2464487855d17c5041e2fd862d138a1ba46ae4105854a444c69841038696176c3bb805d01e504063cf90930f16463c441861c81ef1e7c376909322b903ce0b2846681c7146c07140ed81b203b2061c0c30c1903be2f5898281db036c44e40eb9b920852049c0931869039e4218b4080fb03e403e40b584c2110c70f40ab8a0a4af480583cb01b6032406c86dc809707cc27d82a7047e45343b982d30dca1b7c025866b0ede1bc45b8825f0aee15ec61380e503160f5c13b83f1034243b2038c7b306524b3a021c3772536))) (q (q (ReplayFast.packedGroup 6 0xf62f58eca806710647c34013805e00ec03691e911ed0026017803b004a00e43078ff70c261804317803d006611c400980a9087600242a98cbb0a1e27ba004c4751602034c15283c124761e6427f85010a5a04bc09186eb001100ce019802e807b00bc01d860f1fee180437681ef02023f244a9403b8c1e00145d54025804e0094019c60f1fee1c1a013c027005f183c2f58033005e2eec59f8825140100ce01380330c1e028a019c60f161100be04f8522804f183c54e40258c1e033200dcb0917d6283c9348bda800b001401380050dda001428289c30a420f84012800500361bb401785051386179415681e30c9216ea017c005004f1bb40f7804e804b00143008617004a00bc019814b1f06076c6914025800a009c00d80250b7601fa012c005004e1bb400d8f792596078414282e90049009e00280270c0217b400d802d0076073c0e882fd05f60604881803d06960cf41a783430272021496f8037007e07ec107822a807f073c207403d8c2e273c20c84f308be25f201dc0050bd614840028027005a0cf41a1803b0696006c693803f027213d40a3875925bd00ee3768004804f009c2f5803d000a006c01d86ec807b00142f58ecb0c2e124c00286170bda325c066873e8077270c326900b0b75009e08a873e804b03bc3234005804a009c036807f000a00ec03181ef066a4a0c045403b804a10640024027884a0012012c06d00fe00940c88286804b01fc00d84a300da085c30b85f90f3e0db484980251b5625a46a18048800b0014035802d0076133426780270b661bfa01dc02d000a01ac01d82950bb20bdc323403b80d600140168617083e13d40318417085612f443386190bda00ea002c03d0c2e0014036819e80d700f4035807d0c2e261a03ec06d007a0e74179406b80da00f410b836d0c2e006441c8004807b01b4285812a804f1f242ec401b8036009c269803d00d6390403e86390b66323c208806280fb00f4013806b1c82020c2ec406b803601f403181ef007a06fc01c8027097201b4941851500d610dc30d407d807a081403f403d80fa047c00d80390c2e021c164803c810f01f400d806d2506018c0f78617007a022c3098c8e80fb009c25c801b007201b494188d30c3e1e243c886e10eaa039407a914b09ce2502013c07f00da006c01c8027050d01ce1258a9a809f021c2fc85dd0c02181c9278117159602444e9401b803600e430b848f0036013c09c801b00e638ec03e8018809f006c0278073807210fa027c1f1009e01cc13d8a370b8102b64e7861a80fb013c3e5401b8dda47ec72084410072185c03e8e351d3a325c19f851f003632f409a8a190b4200744e383c90c7218f46058c39060220f47bc407d88d200e430b80df0925010e14f8ed700860eac03e40439dae02b41cf85d907fe390c3da8042815b37fc16584488153264454b8b03054a41a409288f880cb0b2c003404da0d2179c73d404b80960d2c1a2804d0bd60194052c523000208944144065809a012c2f585230c1e184c2f683450002114c0159106809b01cc025806506960cfc1a28001005a02942ea81dd18c60a2c0bd87c9009a00c42ec923f0a3e16cc07c8df8814b02941758001014200b432980a901f20bbc22940a981da0372052c04b068a00041a5837b0c89019619f85f1088a148c0168d26809b0d2c19f85d51a12077408c92330515012e039804b1c02110465e900b06ba106c74e800124320194249404b80e637d42d88001014202943da802d009a0bac61e8429082203e429485210be2012c23190a30925012e851804b08a5013605280730c8a02dc02685db0ea20fa2026c0a5000230dc32280731bea175c1bd83010a521484850804b009902962f585208143035c06d82e90b660b6a04fc1ef15f22a32004c0090589024e43688fe8077119424840139792024c009803a81230a9c2a3403ba512428c5e3401387862f14050841b00c607bc00986910ff9004e5e28df5178a029420d829b0852045420a8063012245a40f7809f0026028401d8867097218843c486e123ae495c010403b8bae17ac2909323074a0e9c7bf8faf1f9e368c68682590076099a052c8ad0142106c036806303de1a4455140a1883606fa04fc001012f01b45e0409397922a448528093152222b48528b670ba603dc56e40939792024c04f86ed03de07ec04b8690813f174c58a80a1013e2ec4051d26b11fd02860f78b470ba6442204fc0e10a49025e00c89cf0a0a270c1a1812081272f240498bfb1792025c00c85570a162fda04bc3c1161d024e0368b15054a285c0f991911b7e1b9436f8be30ede1bc4309850b17fa01c45a3408d8afe3bdc78f8eff04b2207c1f18d6280432a4c5668020811717e4028408389a2134c3e4406b81ce2a4a033c555078501762d2809280a729fc4a3809d1395012e0fd82552342047c0f7814b005600741e8846900a61e8454c8a7f128e2a9c52e86cd1395007600e805d005604e43fd8b6a808f20f425f402b82720d1428f87fb0696117400b805d026a043485e801d255e10b41a2834b0f5e089c3e184510446086401582fb05de21a44c981bf017500ae01582930c2900ae3e184510f5e0bbc6fa83ff21fe21a44c980190175005e01581390ff6007402e87c308be005c023402b827211747e1805d026a147c09c814b000201ac113834b255e) (ReplayFast.packedGroup 6 0xee400080050ec20f0a031c05b03e6018a002c00517b500be002802e80a700140294091800a024a047c00511fd0236002814c81030014040408b800a0d22044c00517c5021e002857c810b00143544083800a1b4203fc00517d501d60028b0880e700145a2406f800a2f42036c005153901ae0028aea80c700144f9405b800a29fa02cc005170d015e002897a80a300144d9404f800a28d2024c005173d011e0028c06808b001459a4041800a2b5201fc005158900ee00289de806b00144db4029800a283a00ec0051395006e0028946802f00144cb4013800a0a943a18bda801f00145f4400b8882009a002c013002e002c00286bb006a00b43d2848300c607bc40481ff03be181407981e508c217b42fc842507321534028400b8026005c00780af16aa002a009c01300361bb40f787cd0051006e03683c6802700ec009806303de00fc282801b0c0617e41b6809b139e0c7c6a3801c802700fc00d80130e96012454d403f8cae006a01dc06d152900a68c7914d005100d600680168027106c0094021895e009a00eca71127602d44de401b800a2a7a00cc031158d00561398963025224da006c597001a17e400c90a9015e005406184691855006620c800f001900561a0845f0172029a006c00d004e106447f804f17a1003e03682a0801b01ac0078005001a42a41a08e01023e344c1d7803f0089003e00690a900d60d0470084411a260ebc1548bdb02921474022400d801a3acc20d80c308d2003c00d8be2801f41f4380400d801e01ac1a08eb30906005420d8e010166030c08f8469001a3904148803503de006402382e70972008406b8ffd00750056700805921620f6a007c04100ae0d04020806b052207f400783af1c02390402d810d006a134c759839f1d9617ac90580050236120c059800d0882112c1ea837f003210740238297131210f40f486430f8a007472d8e4f002a395200ec06f168a3bbc0398015104e00746b44073811a0afc788406f996232a400a8c9e808300145f1841b00350076020801c8037006c54e406b8682023a02bc3411c02015c2208e41183a04341f184b4809f2a744cb86251689011654c8ab32586366201dc0d50a7a00ec9618e73169d00ee6698efd02b639c2017ca9d024a265a00ec3a9027500661f483ab229d005e00c88e1003201d430b807f0a0a01ac96e81fd005e115c00b801d21f500be30b807500260064017807f00d64b74002815103fa020c2828dbd03de0f0c35d804500761104520806f009e30e404285a30c2a021c03981ab0b6d01ce3648563185201ca043c8a1118e0bd442185631241021646f8e34809f25d47bc403b8a0a00ea022c8ab1c020784022401d87861174027801d0ca1020e00c83c308fa228436783c30026158c43a406ba47a004c00c81ef0786198c3698a9a805f01d432e810308d200861a589cf2446159a00ed0730a7e10046c540198dda01d2009c075000200641e1801303e201d403580752592006603a804b000237d498d858d03de007401792231a42364400c8be508d200d408f861b09721e243c887ab0dc21d5401082b701ea13ac4a4401d80ea37d41ff829f0096000491f801d0ef2345a00ec0750002012c0419267263607bc00e80850cc622844a48a4b142a3352042cdf50b1a0b5c3c38cd9076a12e429c8026803b012c98d81ef237a000430b8a93131a02144868b1f171e287c0928607231e027437480030f26007422e80ac810b0bd45a0408380ea17e41e1847d08ee288c45088b70c06040203ac06d00ea2c0203ec5a50c8101d630383c30ee2026a027c8010cbe0e1c1c98cdc809b15641e1403b808a032c1268f78806710941e14027809e00cc03a803b012e00145e48603004e174c84b879f0efa1e24849872900fa0f0c0418019139e2814282831f06860ce40f78045046e01348c7893f1aae29d2041c0051792009c2e98fde80fb158c857847107822bba03ac03b13822754496870313f100ee04b8005179200cc03e803b078602bc930403b8c06158c041803b00e9020e27b8a9280fb025c08e83c315fa00cc2b1809700762a42019c027006601f45ff806d17f101f60198a91009e00140368bc9161e266c30182a500fa2fc4982890280fb2a44027803300da2c3c4cd807d10ca0494481407d803210940c883c30ab62fda019c033009f009c5e340339522009c2e980051792180c019806303de01f40008083009e358472b8019015e06441e1855b08ee2fca027c00112aa2c344ea8ae5009e11ec45a40838002018c0f780051792180c01680ab003235845778359161901f60808b1280672a440198b130076273c502834b068607bc5d783c308e2395a019c0051792180c548800108360f0c03580190066006403acb0d08ee432a035c41b005f141490c802e809f1b1c03a87e4804f3b5c013848515222bf45d0926b11e5009e02783c315222bf45df898b004e23ca027ced7090e2a445d08469131615a4479404d92aa27541308ae4809302241e140158a66005201fd061168900f6094804c807710146b040339ac207bc98d402f8a0a148c0fd86c51be9009e6a187530279004e2388d388013009c01280090c2618040098001153627ac05440138c2602a401380250012184c300836d1b56156c21288ac801300ec0128613005e00240098001006600f42b380e90151)) (q (ReplayFast.packedGroup 6 0x196c45080010272049c04e8e18801f0004541400d800e00260008ed700061232002c2cb000d000600382cb00124634000865b000d000600380091dae411c000845d090e39dc00587c124e2440c0028fad19ca3c3c740894b059d002e0038323012d00260038ed7090e0b2c19190a30fa217b42f5800900160c0429084650ef218643fd88ea8017001c85185ed1dae121c14e8013000e428c2f585ed06460b2c23285210ff618641184009800e3b5c2438e7700121a0414f92708013001c76b8e77107a428c2f683230596121c09885de800f01b40478017024a0022001c007000601d491d806c801300e48344007812a39dc19182cb000604e4002ce19000a383c94d8e11019e317c07c8e4a800b01c44938e108007000c00280071b6e2282003c00300120b2c852800b000e15e2005c70500f60b742ff832304f618242c990ac8013000c0414005802a231a001ce77005e023a000c001064600c2000c00100060d1c1a88008800700141a58001006246341a281092692140c19f800b005a003407f80fd01f200443e1808f00060bb430980690fb207a422b92270122086404c80288007023c01880ff01fa0d2c000918d0602003c61a81ef005600bc00187a100a500460fd88ec801f032419f83450602217c10c8fd70b92184c186400d800200141a58345269200c48c6833f001600b40eb843107fa0fec1ff888f0a961ffc6c5802104220c8401b807d011e411c02192df023e117402e821d043201cc60d906100390016002800f00960e64018831f000a012c4478011023e003401a80050bf6018c040923b003a1b1c00d400f800201fa005c0010016027c004c0090009002e000809f000a00342fd831f00b2005c36380288013012c03f40018092000400f805500be002406480d9082e053c047849303a618da004c0310002390c026800b0012023402f805500c2007c8c680490d96003c10e8018801f023c100800922420c8404c801d009e00ec043808b0209002e000835120fa00141a6802300920024018926705ce0c7c023800b00420ebc3be80350e520f64031400180a20124018831f1c86223c0198001000a41f499b8caf104631ac007828b007e009a019c0311c86223c028804900120c7c93382e70066001483e9337195e208c6358045004100ce00480491af2499c17680310a06217c933802d1bea02941ff8041011e00cc8818d17005618da028c0311c860f841a5800518d6003c27d833b005a0c7c6fa903700a200dc28685ef0f7207b2028c0311bea0f846359037053e0d2c20f918d00921d3424987af1ada0522026c54b0bae3342024c345001a00c41a38399111e41f40028415066e1094004831f008e019c0c88eb8808f304c6358045801e00fe27d89c50efa018c394922e806b17ec3be81070e52016c00e8d570035006600c805c806301340188085013e042a018c031009a02240428009008e00fc027805700a20d2c0248035008a04fc0474057801200fc027831f001a0d1402480050f4e1d7c3958d57006900c6026808500de0134042807900a20d2c04f8051231a18bc26c831f012600c40289203231a35e404484d9005a016c02b8df5053e284c1ff80410b9a48fc33f80f900d6177c015808f05be04940e181692619024e02892031af202242ff80531bea0a7c61283ff0b9a48fc06785330cfe03e460f40319af218bc3c0872b07b237d450983af07fe00c42e64079809a0c7c1a28089001a001403c800d000a13e42fd84e9138a1ea402986e903e6021c698808080f313e403189c480cf01e4010404d8136021404f8093009a02a40338bd8813f0d143f9409ba08e025e1658452809b024c02680a881270e9476b4085810a0d14049809701362a5404ec5510151026e2128a9a812f109408585ff182e047c2724093810a0d1421280a91602154458340859cee0224028804d000201fa028c08900ce001200cc3eb08ba13cc047904710da05bc1f5802d09e61174823808f10da01f4002804b00a2107c00c86ca80a3411c047886d0572014400c9349029d01f6000834b08d501461f381cd00a10176823808500ba33840678e431fc10176823808500ba01f47218cdc810b411c67280931fda02147218fe28127411c6728a1b07d6117404781611c3102161c483c280fb0e1c1e1407187060f0a02ec3930785012e2af83c28087125c0c04027896a009a020cd790eb900ce00080430e6900c695e8150804b13ac84e845480274bbc2324009a14a00240078013004a17ac4bc4025906a25cc2d28585106a0814756805d0066093401881f923de00942698c7910d500c641a824d006216942c28205008218f42538238808300cc03e80251fe6136a009c009001e16944ad8009001e3ab42d28033083602840f58185208a17b490a8024801301b40148009009600140f9803911b2022416a82b105a6155437283c30cd61dbc20d8013047e1bec5b883d700b100262b78009111200a40388005002607cc8a686e50dbe1dbc378804080e30a7c01980cd0a6a02148de918d0a510106153807080730a9c15280408027004c02040338066429420f8058806700e401390a500020014049858d0b561694044800f07724a643b6875b0f2e00ca049c03907aa429400080050126003c21282750e5a0f0c2f58089108e1612049c039004e429446c84250112) (q (ReplayFast.packedGroup 3 0x1476b8469000600f4004800f002200142ff80a91202000447b85510b29000600380050006003443b812d214617ac00081391d96222c078892311b9000e00088e5000225fc003800100062e8c00285ff1dae11a48924009801600040048ba88017001c0068ed70756002a004c8fd000e01945838007002600140328ed708d20a941558a0d063e0c4c0044013800e01944ca400980122f62008c7d1000d00160038001150600145398011063e0cac03b8a948023001c00688a1012a2a4c0008a831dae11a4012893c800b00140068a9506860022007c323000d002603b8006800b001c004841b1536003c002893d000e) (ReplayFast.packedGroup 0 0x382cb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31903 : (runProg 6 (evenMask 217) (s31903,get4 s31903 0) p31903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s31903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4294 u90 90),(R Z7785 u116 116),(R u1 Z3 1)⟩,⟨Z917,(R Z5275 u86 86),Z917,Z917⟩,⟨(R u71 Z2016 71),Z5838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7112,Z3018,Z3018⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4749 u76 76) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1167 71),(R Z5372 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2266 u43 43),Z6756,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3385,(R (R Z7255 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R (R Z4875 u43 43) u76 76) u107 107),Z387,Z387⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5475 u43 43) u91 91) u107 107),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 Z2522 57),(R Z6867 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3611,Z7438,Z3611,Z3611⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5015 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1820,(R (R Z5718 u43 43) u107 107),Z1820,Z1820⟩,⟨Z2761,Z6983,Z2761,Z2761⟩,⟨Z3839,(R Z7632 u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R Z5298 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2071 104),Z6005,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7141,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z269,(R (R (R (R Z4790 u43 43) u76 76) u90 90) u107 107),Z269,Z269⟩,⟨(R u84 Z1227 84),(R Z5390 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6782,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R Z7290 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z446,(R Z4902 u76 76),Z446,Z446⟩,⟨Z1713,(R Z5494 u91 91),Z1713,Z1713⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6892,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3663,Z7470,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z719 7),(R Z5037 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1851 104),(R (R Z5753 u43 43) u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2850,(R Z7025 u116 116),Z2850,Z2850⟩,⟨Z3877,Z7667,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4603 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5320 u90 90) u91 91),Z1038,Z1038⟩,⟨(R u121 Z2115 121),Z6715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7173,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4811 u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1359,(R Z5415 u90 90),Z1359,Z1359⟩,⟨(R Z2423 u43 43),Z6811,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z7318 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z493,(R (R Z4946 u78 78) u90 90),Z493,Z493⟩,⟨Z1749,(R (R (R Z5552 u43 43) u93 93) u107 107),Z1749,Z1749⟩,⟨Z2657,(R Z6915 u116 116),Z2657,Z2657⟩,⟨Z3735,(R Z7520 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z758,(R (R Z5200 u86 86) u90 90),Z758,Z758⟩,⟨Z1895,(R (R Z5790 u43 43) u107 107),Z1895,Z1895⟩,⟨Z2869,Z7057,Z2869,Z2869⟩,⟨(R Z4006 u76 76),Z7706,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5353 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6739,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3335,Z7209,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R Z4854 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1571,(R Z5449 u91 91),Z1571,Z1571⟩,⟨Z2454,(R Z6844 u28 28),Z2454,Z2454⟩,⟨Z3564,Z7379,Z3564,Z3564⟩⟩,⟨⟨Z557,(R (R Z4967 u78 78) u93 93),Z557,Z557⟩,⟨Z1766,(R (R Z5677 u43 43) u107 107),Z1766,Z1766⟩,⟨Z2680,Z6938,Z2680,Z2680⟩,⟨Z3783,(R Z7591 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5221 u86 86) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1951 104),(R (R Z5808 u43 43) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2941 57),Z7076,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4082 u78 78),(R Z7750 u28 28),(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4336 u43 43) u91 91) u107 107),Z7799,(R u1 Z7 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5280 u43 43) u86 86) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2022 71),Z5853,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),Z7122,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4774 u76 76) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2285,Z6761,Z2285,Z2285⟩,⟨Z3412,Z7265,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z405 1),(R Z4883 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6873,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7447 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z654,(R Z5020 u78 78),Z654,Z654⟩,⟨Z1827,(R (R Z5724 u43 43) u107 107),Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6994 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3859,(R Z7641 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4560,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),(R Z5304 u86 86),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2075 104),Z6245,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7150 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4797 u76 76) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5397 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,Z6786,Z2334,Z2334⟩,⟨Z3454,Z7296,Z3454,Z3454⟩⟩,⟨⟨Z456,(R (R Z4927 u78 78) u86 86),Z456,Z456⟩,⟨Z1726,(R Z5498 u91 91),Z1726,Z1726⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6897,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3675,(R Z7477 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z725 7),(R Z5045 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1859,(R (R Z5758 u43 43) u107 107),Z1859,Z1859⟩,⟨Z2855,Z7040,Z2855,Z2855⟩,⟨Z3881,Z7675,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4620 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R (R Z5325 u90 90) u91 91),Z1047,Z1047⟩,⟨(R u121 Z2128 121),Z6720,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3263 u125 125),Z7182,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4824 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R (R Z5421 u91 91) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2430,Z6822,Z2430,Z2430⟩,⟨Z3506,(R Z7333 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4951 u78 78) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1754,(R Z5566 u93 93),Z1754,Z1754⟩,⟨(R Z2661 u116 116),Z6920,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3752,Z7540,Z3752,Z3752⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5205 u86 86) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1911,(R (R Z5795 u43 43) u107 107),Z1911,Z1911⟩,⟨Z2875,Z7061,Z2875,Z2875⟩,⟨(R Z4026 u76 76),(R Z7716 u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5358 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R Z4862 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1588 96),(R Z5461 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6848,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3570,Z7405,Z3570,Z3570⟩⟩,⟨⟨Z599,(R Z4991 u78 78),Z599,Z599⟩,⟨(R Z1787 u43 43),Z5692,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2690 u20 20),(R Z6944 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3800,(R Z7596 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5249 u43 43) u86 86) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5812 u43 43) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7084,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4108 u78 78),(R (R Z7757 u28 28) u116 116),(R Z4108 u78 78),(R Z4108 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4473,Z7827,(R u1 Z14 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5284 u43 43) u86 86) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2059 104),Z5860,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z3046 121),(R Z7130 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4779 u76 76) u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5382 u43 43) u90 90) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6767,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3422,Z7274,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R Z4890 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R Z5483 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6884,Z2556,Z2556⟩,⟨Z3642,Z7454,Z3642,Z3642⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5024 u43 43) u78 78) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1834,Z5738,Z1834,Z1834⟩,⟨Z2827,Z7001,Z2827,Z2827⟩,⟨Z3863,(R Z7646 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4584,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5310 u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2079 104),Z6469,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3231,(R Z7156 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4803 u76 76) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5405 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6791 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3469,Z7300,Z3469,Z3469⟩⟩,⟨⟨Z461,(R (R Z4935 u78 78) u86 86),Z461,Z461⟩,⟨Z1735,(R Z5503 u91 91),Z1735,Z1735⟩,⟨Z2620,Z6901,Z2620,Z2620⟩,⟨Z3712,(R Z7491 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z740 71),(R Z5052 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1873,Z5766,Z1873,Z1873⟩,⟨Z2859,Z7046,Z2859,Z2859⟩,⟨(R (R Z3973 u76 76) u78 78),(R Z7690 u28 28),(R (R Z3973 u76 76) u78 78),(R (R Z3973 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z5331 u43 43) u90 90) u93 93) u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2159 u46 46),(R Z6729 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3321,(R Z7192 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),(R Z4841 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5426 u91 91) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2441,(R Z6827 u116 116),Z2441,Z2441⟩,⟨Z3522,Z7347,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4956 u78 78) u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1758,(R (R Z5654 u43 43) u107 107),Z1758,Z1758⟩,⟨Z2667,Z6925,Z2667,Z2667⟩,⟨Z3759,(R Z7568 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5212 u86 86) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1922,(R (R Z5800 u43 43) u107 107),Z1922,Z1922⟩,⟨Z2885,(R Z7066 u116 116),Z2885,Z2885⟩,⟨(R Z4036 u76 76),(R Z7732 u116 116),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5363 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,Z6748,Z2256,Z2256⟩,⟨Z3359,Z7237,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R Z4867 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5467 u91 91),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u104 Z2489 104),(R Z6854 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3589,Z7416,Z3589,Z3589⟩⟩,⟨⟨Z615,(R Z4996 u78 78),Z615,Z615⟩,⟨(R Z1791 u43 43),Z5696,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2731,(R Z6961 u28 28),Z2731,Z2731⟩,⟨Z3818,Z7612,Z3818,Z3818⟩⟩,⟨⟨Z869,(R Z5265 u86 86),Z869,Z869⟩,⟨(R u7 Z1993 7),Z5817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7093 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4220 u43 43) u86 86) u107 107),Z7769,(R (R (R Z4220 u43 43) u86 86) u107 107),(R (R (R Z4220 u43 43) u86 86) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4508,(R Z7849 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R Z5292 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2067 104),Z5869,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3079,(R (R Z7135 u28 28) u116 116),Z3079,Z3079⟩⟩,⟨⟨Z247,(R (R (R Z4784 u76 76) u90 90) u91 91),Z247,Z247⟩,⟨(R u84 Z1215 84),(R (R (R Z5386 u43 43) u90 90) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2308,Z6775,Z2308,Z2308⟩,⟨Z3428,Z7280,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z430 65),(R Z4895 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),(R Z5489 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u54 54),Z6888,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3649,Z7461,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5028 u43 43) u78 78) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1845 104),Z5745,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2836,Z7010,Z2836,Z2836⟩,⟨Z3873,Z7654,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4594 u43 43) u107 107),Z35,Z35⟩,⟨Z1024,(R (R Z5315 u90 90) u91 91),Z1024,Z1024⟩,⟨Z2083,(R Z6621 u116 116),Z2083,Z2083⟩,⟨Z3254,Z7162,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4807 u76 76) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1352,(R Z5409 u90 90),Z1352,Z1352⟩,⟨Z2401,Z6799,Z2401,Z2401⟩,⟨Z3473,Z7308,Z3473,Z3473⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4940 u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1741,(R Z5530 u93 93),Z1741,Z1741⟩,⟨Z2651,Z6906,Z2651,Z2651⟩,⟨Z3727,Z7508,Z3727,Z3727⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5193 u86 86) u90 90) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z5776,Z1879,Z1879⟩,⟨Z2864,(R Z7051 u116 116),Z2864,Z2864⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7696 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4660,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5335 u90 90) u93 93),Z1079,Z1079⟩,⟨Z2166,Z6735,Z2166,Z2166⟩,⟨Z3326,Z7198,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z331 71),(R Z4846 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1564,(R Z5444 u91 91),Z1564,Z1564⟩,⟨(R Z2450 u107 107),Z6835,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3546,(R Z7359 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z550,(R (R Z4961 u78 78) u91 91),Z550,Z550⟩,⟨Z1762,Z5668,Z1762,Z1762⟩,⟨Z2672,Z6933,Z2672,Z2672⟩,⟨Z3776,Z7587,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5216 u86 86) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5804 u43 43) u107 107),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7072 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R (R Z4058 u78 78) u90 90),(R Z7741 u28 28),(R (R Z4058 u78 78) u90 90),(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4743 u76 76) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5367 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2260,Z6752,Z2260,Z2260⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5471 u91 91),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u57 Z2509 57),(R Z6861 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z7428,Z3606,Z3606⟩⟩,⟨⟨Z625,(R (R (R Z5003 u43 43) u78 78) u107 107),Z625,Z625⟩,⟨(R Z1815 u107 107),Z5705,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6972 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3829,Z7620,Z3829,Z3829⟩⟩,⟨⟨(R Z888 u20 20),(R Z5269 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5825,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7105 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4279 u43 43) u90 90) u107 107),Z7778,(R (R (R Z4279 u43 43) u90 90) u107 107),(R (R (R Z4279 u43 43) u90 90) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u90 90),Z7786,(R u1 Z4 1)⟩,⟨Z930,(R Z5276 u86 86),Z930,Z930⟩,⟨(R u71 Z2018 71),Z5839,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z7114,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4750 u76 76) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1169 71),(R (R (R Z5373 u43 43) u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2279,Z6757,Z2279,Z2279⟩,⟨Z3386,Z7258,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R Z4877 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6870,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7440,Z3613,Z3613⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5016 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1821,(R (R Z5719 u43 43) u107 107),Z1821,Z1821⟩,⟨Z2764,Z6986,Z2764,Z2764⟩,⟨Z3841,(R Z7633 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4554 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R Z5300 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z2072 104),Z6029,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3107,Z7142,Z3107,Z3107⟩⟩,⟨⟨Z270,(R (R Z4793 u76 76) u90 90),Z270,Z270⟩,⟨(R u96 Z1228 96),(R Z5391 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,Z7293,Z3446,Z3446⟩⟩,⟨⟨Z450,(R (R (R Z4921 u78 78) u86 86) u90 90),Z450,Z450⟩,⟨Z1717,(R Z5495 u91 91),Z1717,Z1717⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6893,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3668,(R Z7472 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z720 7),(R Z5039 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1853,(R (R Z5754 u43 43) u107 107),Z1853,Z1853⟩,⟨Z2852,(R Z7032 u116 116),Z2852,Z2852⟩,⟨Z3878,Z7669,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4608 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,(R (R Z5321 u90 90) u91 91),Z1041,Z1041⟩,⟨(R u121 Z2117 121),Z6716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7178 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4815 u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1360,(R Z5416 u90 90),Z1360,Z1360⟩,⟨Z2425,Z6812,Z2425,Z2425⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z499,(R (R Z4947 u78 78) u90 90),Z499,Z499⟩,⟨Z1750,(R (R (R Z5554 u43 43) u93 93) u107 107),Z1750,Z1750⟩,⟨Z2658,Z6917,Z2658,Z2658⟩,⟨Z3738,(R Z7525 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z771,(R (R Z5201 u86 86) u90 90),Z771,Z771⟩,⟨Z1897,(R (R Z5791 u43 43) u107 107),Z1897,Z1897⟩,⟨Z2872,(R Z7058 u28 28),Z2872,Z2872⟩,⟨(R Z4010 u76 76),(R Z7710 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4688,Z88,Z88⟩,⟨Z1129,(R (R (R Z5354 u43 43) u90 90) u107 107),Z1129,Z1129⟩,⟨(R Z2186 u122 122),Z6740,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3339,Z7211,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z336 7),(R Z4857 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1574 u32 32),(R Z5454 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2461,(R Z6845 u28 28),Z2461,Z2461⟩,⟨Z3566,(R Z7386 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z559,(R (R Z4969 u78 78) u93 93),Z559,Z559⟩,⟨Z1768,(R (R Z5678 u43 43) u107 107),Z1768,Z1768⟩,⟨Z2683,Z6939,Z2683,Z2683⟩,⟨Z3787,(R Z7593 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5226 u43 43) u86 86) u93 93) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1954 104),(R (R Z5809 u43 43) u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2945 57),Z7078,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4086 u43 43) u78 78) u107 107),(R (R Z7752 u28 28) u116 116),(R (R (R Z4086 u43 43) u78 78) u107 107),(R (R (R Z4086 u43 43) u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4340 u91 91),(R Z7801 u116 116),(R u1 Z10 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5281 u43 43) u86 86) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2023 71),Z5854,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z7124,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4775 u43 43) u76 76) u86 86) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5379 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2289 u107 107),(R Z6762 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3413,(R Z7270 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),(R Z4884 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1680,(R (R (R Z5480 u43 43) u91 91) u107 107),Z1680,Z1680⟩,⟨(R u121 Z2544 121),Z6878,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,(R Z7449 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z657,(R (R (R Z5021 u43 43) u78 78) u107 107),Z657,Z657⟩,⟨Z1828,Z5730,Z1828,Z1828⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6995 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3860,(R Z7643 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4570,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R Z5306 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z2076 104),Z6269,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7152,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4798 u76 76) u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z5398 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6787,Z2336,Z2336⟩,⟨Z3455,(R Z7297 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z457,(R (R (R (R Z4928 u43 43) u78 78) u86 86) u107 107),Z457,Z457⟩,⟨Z1729,(R Z5499 u91 91),Z1729,Z1729⟩,⟨Z2613,Z6898,Z2613,Z2613⟩,⟨Z3677,Z7478,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z733 71),(R Z5046 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1862 104),(R (R Z5759 u43 43) u107 107),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2856,Z7042,Z2856,Z2856⟩,⟨Z3883,(R Z7676 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4628,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R (R Z5326 u90 90) u91 91),Z1049,Z1049⟩,⟨Z2136,Z6724,Z2136,Z2136⟩,⟨Z3317,Z7184,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z324 71),(R Z4838 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R (R (R Z5422 u43 43) u91 91) u93 93) u107 107),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2431,Z6823,Z2431,Z2431⟩,⟨Z3517,Z7337,Z3517,Z3517⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4952 u78 78) u91 91) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1755,(R Z5567 u93 93),Z1755,Z1755⟩,⟨(R Z2662 u116 116),(R Z6922 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,Z7546,Z3754,Z3754⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5206 u86 86) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1919,(R (R Z5796 u43 43) u107 107),Z1919,Z1919⟩,⟨Z2876,Z7062,Z2876,Z2876⟩,⟨(R Z4027 u76 76),(R Z7721 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4724,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5360 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,Z6745,Z2253,Z2253⟩,⟨Z3353,(R Z7228 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R Z4863 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1589 96),(R Z5462 u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6849,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3572,Z7411,Z3572,Z3572⟩⟩,⟨⟨Z602,(R Z4992 u78 78),Z602,Z602⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨(R Z2691 u20 20),Z6953,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3801,Z7599,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z856 65),(R Z5253 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R (R Z5814 u43 43) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7085 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4113 u78 78),(R Z7763 u28 28),(R Z4113 u78 78),(R Z4113 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4478 u43 43) u107 107),(R Z7828 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z5285 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2061 104),Z5864,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z3055 121),(R Z7131 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4781 u76 76) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u32 32),(R (R (R Z5383 u43 43) u90 90) u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6769 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3424,(R Z7276 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z424 65),(R Z4891 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),(R Z5485 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6885,Z2560,Z2560⟩,⟨Z3644,Z7455,Z3644,Z3644⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5025 u43 43) u78 78) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1838,Z5740,Z1838,Z1838⟩,⟨Z2830,Z7003,Z2830,Z2830⟩,⟨Z3864,(R (R Z7650 u28 28) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4588,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5311 u86 86),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2080 104),Z6509,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7159,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5406 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6792,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3470,Z7301,Z3470,Z3470⟩⟩,⟨⟨Z462,(R (R Z4936 u78 78) u86 86),Z462,Z462⟩,⟨Z1736,(R Z5507 u91 91),Z1736,Z1736⟩,⟨Z2623,Z6902,Z2623,Z2623⟩,⟨Z3713,Z7495,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z742 71),(R Z5054 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1874,Z5768,Z1874,Z1874⟩,⟨Z2860,Z7047,Z2860,Z2860⟩,⟨(R (R Z3974 u76 76) u78 78),(R Z7691 u28 28),(R (R Z3974 u76 76) u78 78),(R (R Z3974 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4648,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5332 u90 90) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2161 u46 46),Z6731,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3322,Z7193,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R Z4843 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5427 u91 91) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2443,Z6828,Z2443,Z2443⟩,⟨Z3524,(R Z7351 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R (R Z4957 u43 43) u78 78) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1759,Z5661,Z1759,Z1759⟩,⟨Z2668,Z6926,Z2668,Z2668⟩,⟨Z3760,Z7572,Z3760,Z3760⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R (R Z5213 u43 43) u86 86) u91 91) u107 107),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1923,(R (R Z5801 u43 43) u107 107),Z1923,Z1923⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7068,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R Z4042 u76 76),(R Z7734 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4736 u76 76) u78 78) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5364 u43 43) u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2257,Z6749,Z2257,Z2257⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u96 Z1637 96),(R Z5468 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u104 Z2498 104),Z6856,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3594,Z7417,Z3594,Z3594⟩⟩,⟨⟨Z620,(R Z4997 u78 78),Z620,Z620⟩,⟨Z1797,Z5699,Z1797,Z1797⟩,⟨Z2735,Z6965,Z2735,Z2735⟩,⟨Z3823,Z7614,Z3823,Z3823⟩⟩,⟨⟨Z882,(R Z5266 u86 86),Z882,Z882⟩,⟨(R u7 Z1995 7),Z5818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4248 u86 86),Z7770,(R Z4248 u86 86),(R Z4248 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4516,(R Z7851 u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),(R Z5293 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2068 104),Z5871,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z3092 u64 64),(R Z7136 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z261,(R (R (R Z4785 u76 76) u90 90) u93 93),Z261,Z261⟩,⟨(R u96 Z1217 96),(R (R (R Z5387 u43 43) u90 90) u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2310,Z6776,Z2310,Z2310⟩,⟨Z3430,(R Z7281 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z431 65),(R Z4897 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),(R Z5490 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u54 54),Z6889,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3651,Z7462,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z713 7),(R Z5030 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1846,Z5748,Z1846,Z1846⟩,⟨Z2847,(R Z7014 u116 116),Z2847,Z2847⟩,⟨Z3874,(R Z7658 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4596 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z5316 u90 90) u91 91),Z1025,Z1025⟩,⟨(R u57 Z2089 57),(R Z6645 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3255,(R Z7168 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4808 u76 76) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1353,(R Z5410 u90 90),Z1353,Z1353⟩,⟨Z2403,Z6800,Z2403,Z2403⟩,⟨Z3489,Z7309,Z3489,Z3489⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4942 u78 78) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1743,(R Z5540 u93 93),Z1743,Z1743⟩,⟨Z2652,Z6910,Z2652,Z2652⟩,⟨Z3729,(R Z7510 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5196 u86 86) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,Z5777,Z1885,Z1885⟩,⟨Z2865,Z7054,Z2865,Z2865⟩,⟨(R (R Z3988 u76 76) u90 90),Z7697,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5337 u90 90) u93 93),Z1082,Z1082⟩,⟨Z2171,Z6736,Z2171,Z2171⟩,⟨Z3327,(R Z7200 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z332 71),(R Z4847 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1565,(R (R (R Z5445 u43 43) u91 91) u107 107),Z1565,Z1565⟩,⟨Z2451,(R Z6839 u28 28),Z2451,Z2451⟩,⟨Z3547,Z7364,Z3547,Z3547⟩⟩,⟨⟨Z551,(R (R Z4962 u78 78) u91 91),Z551,Z551⟩,⟨Z1763,Z5670,Z1763,Z1763⟩,⟨Z2674,Z6934,Z2674,Z2674⟩,⟨Z3778,(R Z7588 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5217 u86 86) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5805 u43 43) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2933 57),Z7073,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4060 u78 78) u90 90),(R Z7742 u28 28),(R (R Z4060 u78 78) u90 90),(R (R Z4060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4745 u76 76) u78 78),Z163,Z163⟩,⟨(R u71 Z1161 71),(R Z5368 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,Z6753,Z2261,Z2261⟩,⟨Z3378,(R Z7251 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4872 u43 43) u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5472 u91 91),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u57 Z2512 57),Z6863,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,(R Z7432 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z638,(R Z5010 u78 78),Z638,Z638⟩,⟨(R Z1816 u107 107),Z5712,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6976,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,(R Z7621 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u84 Z894 84),(R Z5270 u86 86),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5826,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7107,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4282 u90 90),(R Z7780 u116 116),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4308 u90 90),(R Z7792 u116 116),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5278 u43 43) u86 86) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),Z5843,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z7116 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4768 u76 76) u86 86) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1171 71),(R Z5375 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2280,Z6758,Z2280,Z2280⟩,⟨Z3388,Z7259,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R Z4878 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5477 u43 43) u91 91) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6871,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,(R Z7442 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z651 u93 93),(R Z5018 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1822,(R (R Z5720 u43 43) u107 107),Z1822,Z1822⟩,⟨(R (R Z2766 u118 118) u125 125),Z6988,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3854,Z7637,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4556 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),(R Z5301 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2073 104),Z6073,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7143 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z271,(R (R Z4794 u76 76) u90 90),Z271,Z271⟩,⟨(R u57 Z1239 57),(R Z5394 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6784,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,Z7294,Z3447,Z3447⟩⟩,⟨⟨Z452,(R (R (R Z4922 u78 78) u86 86) u91 91),Z452,Z452⟩,⟨Z1723,(R Z5496 u91 91),Z1723,Z1723⟩,⟨(R (R Z2610 u116 116) u122 122),Z6894,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3670,Z7475,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),(R Z5042 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1855 104),(R (R Z5755 u43 43) u107 107),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2853,Z7037,Z2853,Z2853⟩,⟨Z3879,(R Z7671 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4614 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5322 u90 90) u91 91),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z6717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7179,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4816 u76 76) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5417 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2426 u43 43),Z6818,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3503,Z7325,Z3503,Z3503⟩⟩,⟨⟨Z514,(R (R Z4949 u78 78) u90 90),Z514,Z514⟩,⟨Z1752,(R (R (R Z5557 u43 43) u93 93) u107 107),Z1752,Z1752⟩,⟨Z2659,Z6918,Z2659,Z2659⟩,⟨Z3739,(R (R Z7529 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5202 u86 86) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1899,(R (R Z5793 u43 43) u107 107),Z1899,Z1899⟩,⟨Z2873,Z7059,Z2873,Z2873⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),Z7712,(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4702,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5355 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6741,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3341,(R Z7217 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1577 u32 32),(R Z5456 u91 91),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6846 u28 28) u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3568,(R Z7393 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z561,(R (R Z4976 u78 78) u93 93),Z561,Z561⟩,⟨Z1771,(R (R Z5679 u43 43) u107 107),Z1771,Z1771⟩,⟨(R Z2688 u20 20),Z6940,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3795,(R Z7594 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5230 u86 86) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R (R Z5810 u43 43) u107 107),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z7080 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4088 u43 43) u78 78) u107 107),(R Z7753 u28 28),(R (R (R Z4088 u43 43) u78 78) u107 107),(R (R (R Z4088 u43 43) u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4387 u43 43) u93 93) u107 107),(R Z7813 u116 116),(R u1 Z12 1)⟩,⟨Z943,(R (R (R Z5282 u43 43) u86 86) u107 107),Z943,Z943⟩,⟨(R u104 Z2057 104),Z5855,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3033 57),(R Z7126 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4777 u76 76) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5380 u90 90),Z1182,Z1182⟩,⟨(R (R Z2290 u76 76) u107 107),Z6763,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3415,Z7271,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),(R Z4888 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z5481 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R Z6879 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R Z7450 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z663,(R (R (R Z5022 u43 43) u78 78) u107 107),Z663,Z663⟩,⟨Z1832,Z5733,Z1832,Z1832⟩,⟨Z2825,(R (R Z6999 u28 28) u116 116),Z2825,Z2825⟩,⟨Z3861,(R Z7644 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4576,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5307 u86 86),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2077 104),Z6377,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7154,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4801 u76 76) u91 91),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5400 u90 90),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2339,Z6789,Z2339,Z2339⟩,⟨Z3456,Z7298,Z3456,Z3456⟩⟩,⟨⟨Z459,(R (R Z4929 u78 78) u86 86),Z459,Z459⟩,⟨Z1733,(R Z5500 u91 91),Z1733,Z1733⟩,⟨Z2617,(R Z6899 u116 116),Z2617,Z2617⟩,⟨Z3708,(R Z7484 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z736 71),(R Z5048 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1868 u116 116),(R (R Z5760 u43 43) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2857,(R Z7043 u28 28),Z2857,Z2857⟩,⟨(R Z3898 u78 78),Z7677,(R Z3898 u78 78),(R Z3898 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4636,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,(R (R Z5328 u90 90) u93 93),Z1062,Z1062⟩,⟨Z2151,Z6725,Z2151,Z2151⟩,⟨Z3318,(R Z7186 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),(R Z4839 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,(R (R Z5424 u91 91) u93 93),Z1461,Z1461⟩,⟨Z2435,Z6825,Z2435,Z2435⟩,⟨Z3519,(R Z7343 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4954 u78 78) u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1756,(R Z5575 u93 93),Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6923,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7555 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z5207 u86 86) u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1920,(R (R Z5798 u43 43) u107 107),Z1920,Z1920⟩,⟨Z2877,Z7064,Z2877,Z2877⟩,⟨(R Z4028 u76 76),Z7722,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4732,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5361 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z6746 u116 116),Z2254,Z2254⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R Z4865 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R (R Z5464 u43 43) u91 91) u107 107),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R u104 Z2485 104),Z6850,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3574,(R Z7413 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z609,(R (R (R Z4993 u43 43) u78 78) u107 107),Z609,Z609⟩,⟨(R Z1789 u43 43),Z5694,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2692 u20 20),Z6955,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3805,Z7606,Z3805,Z3805⟩⟩,⟨⟨Z859,(R Z5256 u86 86),Z859,Z859⟩,⟨(R u7 Z1990 7),(R (R Z5815 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7088,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4116 u78 78),(R (R Z7764 u28 28) u116 116),(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4491,(R Z7838 u116 116),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R Z5289 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z2062 104),Z5866,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7133 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4782 u76 76) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z5384 u43 43) u90 90) u107 107),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2294 u76 76),Z6772,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3425,Z7277,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),(R Z4892 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),(R Z5486 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2564,Z6886,Z2564,Z2564⟩,⟨Z3645,Z7457,Z3645,Z3645⟩⟩,⟨⟨Z705,(R (R (R Z5026 u43 43) u78 78) u107 107),Z705,Z705⟩,⟨(R Z1839 u40 40),Z5741,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2831,Z7005,Z2831,Z2831⟩,⟨Z3866,(R Z7651 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4590 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5312 u86 86),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2081 104),(R Z6545 u28 28),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7160,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4805 u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1312 u28 28),(R Z5407 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6794,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3471,Z7303,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4937 u78 78) u90 90) u91 91),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1738,(R Z5508 u91 91),Z1738,Z1738⟩,⟨Z2632,Z6903,Z2632,Z2632⟩,⟨Z3715,(R Z7502 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z745 71),(R Z5055 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1876,Z5769,Z1876,Z1876⟩,⟨Z2862,Z7049,Z2862,Z2862⟩,⟨(R (R Z3976 u76 76) u78 78),(R Z7693 u28 28),(R (R Z3976 u76 76) u78 78),(R (R Z3976 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5333 u90 90) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2162 u46 46),Z6732,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3323,Z7195,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z329 71),(R Z4844 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5429 u91 91) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2448 u107 107),Z6832,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3531,(R Z7355 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z547,(R (R Z4958 u78 78) u91 91),Z547,Z547⟩,⟨Z1760,(R (R Z5663 u43 43) u107 107),Z1760,Z1760⟩,⟨Z2669,Z6928,Z2669,Z2669⟩,⟨Z3762,(R Z7578 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z811,(R (R Z5214 u86 86) u91 91),Z811,Z811⟩,⟨Z1924,(R (R Z5802 u43 43) u107 107),Z1924,Z1924⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7069,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R Z4044 u76 76),(R Z7735 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4737 u76 76) u78 78) u93 93),Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5365 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2258,Z6750,Z2258,Z2258⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1638 96),(R Z5469 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6857,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3595,(R Z7421 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z621,(R Z4998 u78 78),Z621,Z621⟩,⟨(R Z1813 u107 107),Z5700,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6967,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3824,(R Z7616 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R Z885 u20 20),(R Z5267 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1996 7),Z5819,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7101,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4274 u90 90),(R Z7774 u116 116),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R Z5296 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z2069 104),Z5872,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7138,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z267,(R (R Z4787 u76 76) u90 90),Z267,Z267⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R (R Z5388 u43 43) u90 90) u107 107),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2313,(R Z6777 u116 116),Z2313,Z2313⟩,⟨Z3441,Z7282,Z3441,Z3441⟩⟩,⟨⟨Z436,(R Z4899 u76 76),Z436,Z436⟩,⟨(R u65 Z1704 65),(R Z5491 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),Z6890,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3656,(R Z7466 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z714 7),(R Z5034 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1848,Z5750,Z1848,Z1848⟩,⟨Z2848,Z7016,Z2848,Z2848⟩,⟨Z3875,Z7659,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4600 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R (R Z5317 u90 90) u91 91),Z1028,Z1028⟩,⟨(R u57 Z2091 57),Z6713,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3256,(R Z7170 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4809 u76 76) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1355,(R Z5411 u90 90),Z1355,Z1355⟩,⟨Z2404,Z6802,Z2404,Z2404⟩,⟨Z3491,(R Z7310 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R (R Z4943 u43 43) u78 78) u90 90) u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1744,(R (R (R Z5542 u43 43) u93 93) u107 107),Z1744,Z1744⟩,⟨Z2655,Z6911,Z2655,Z2655⟩,⟨Z3732,Z7516,Z3732,Z3732⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5198 u86 86) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z5779,Z1893,Z1893⟩,⟨Z2866,Z7055,Z2866,Z2866⟩,⟨(R (R Z3990 u76 76) u91 91),Z7699,(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5338 u90 90) u93 93),Z1088,Z1088⟩,⟨Z2177,Z6737,Z2177,Z2177⟩,⟨Z3331,Z7203,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4850 u43 43) u76 76) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1566,(R Z5446 u91 91),Z1566,Z1566⟩,⟨(R Z2452 u107 107),(R Z6841 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3550,Z7371,Z3550,Z3550⟩⟩,⟨⟨Z553,(R (R Z4963 u78 78) u91 91),Z553,Z553⟩,⟨Z1764,(R (R Z5672 u43 43) u107 107),Z1764,Z1764⟩,⟨Z2677,(R Z6936 u28 28),Z2677,Z2677⟩,⟨Z3780,(R Z7589 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5219 u86 86) u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5806 u43 43) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7074,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4062 u78 78) u91 91),(R (R Z7746 u28 28) u116 116),(R (R Z4062 u78 78) u91 91),(R (R Z4062 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4746 u76 76) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5370 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,(R Z6754 u28 28),Z2262,Z2262⟩,⟨Z3382,(R Z7253 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 Z2518 57),Z6865,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7433,Z3609,Z3609⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5011 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1817 u107 107),Z5714,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2757,Z6978,Z2757,Z2757⟩,⟨Z3833,Z7622,Z3833,Z3833⟩⟩,⟨⟨(R u84 Z906 84),(R Z5272 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5833,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7108 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4284 u90 90),Z7783,(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4334 u43 43) u91 91) u107 107),Z7797,(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5279 u43 43) u86 86) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2021 71),Z5852,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z7118 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z194,(R (R (R Z4769 u76 76) u86 86) u91 91),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5376 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2282,Z6760,Z2282,Z2282⟩,⟨Z3390,Z7261,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R Z4881 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6872 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3627,(R Z7446 u28 28),Z3627,Z3627⟩⟩,⟨⟨Z653,(R Z5019 u78 78),Z653,Z653⟩,⟨Z1826,(R (R Z5723 u43 43) u107 107),Z1826,Z1826⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6990 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3858,Z7639,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4558,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R Z5303 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2074 104),Z6077,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7145,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4796 u76 76) u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u57 Z1242 57),(R Z5395 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z6785,Z2332,Z2332⟩,⟨Z3449,Z7295,Z3449,Z3449⟩⟩,⟨⟨Z453,(R (R Z4925 u78 78) u86 86),Z453,Z453⟩,⟨Z1724,(R Z5497 u91 91),Z1724,Z1724⟩,⟨(R (R Z2611 u118 118) u122 122),Z6895,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3672,Z7476,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z723 7),(R Z5044 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1857 104),(R (R Z5756 u43 43) u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2854,Z7038,Z2854,Z2854⟩,⟨Z3880,Z7674,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4618 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R Z5324 u90 90) u91 91),Z1046,Z1046⟩,⟨(R u121 Z2126 121),Z6719,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7181,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4817 u43 43) u76 76) u93 93) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R Z5419 u91 91) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,(R Z6819 u28 28),Z2429,Z2429⟩,⟨Z3505,Z7326,Z3505,Z3505⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4950 u78 78) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1753,(R Z5564 u93 93),Z1753,Z1753⟩,⟨(R Z2660 u116 116),Z6919,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3750,Z7533,Z3750,Z3750⟩⟩,⟨⟨Z780,(R (R Z5203 u86 86) u90 90),Z780,Z780⟩,⟨Z1905,(R (R Z5794 u43 43) u107 107),Z1905,Z1905⟩,⟨Z2874,Z7060,Z2874,Z2874⟩,⟨(R (R (R Z4015 u43 43) u76 76) u107 107),Z7714,(R (R (R Z4015 u43 43) u76 76) u107 107),(R (R (R Z4015 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5357 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6742,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R Z4861 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1579,(R Z5459 u91 91),Z1579,Z1579⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6847 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3569,Z7404,Z3569,Z3569⟩⟩,⟨⟨Z564,(R (R Z4977 u78 78) u93 93),Z564,Z564⟩,⟨Z1777,Z5685,Z1777,Z1777⟩,⟨(R Z2689 u20 20),Z6942,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3799,(R (R Z7595 u28 28) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5233 u86 86) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1963 104),(R (R Z5811 u43 43) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2947 57),Z7083,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4100 u78 78),(R Z7755 u28 28),(R Z4100 u78 78),(R Z4100 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4388 u43 43) u93 93) u107 107),(R Z7821 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z944 84),(R (R (R Z5283 u43 43) u86 86) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z2058 104),Z5858,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z3045 121),(R Z7129 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4778 u76 76) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5381 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6764,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3420,Z7272,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z421 65),(R Z4889 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R Z5482 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z6883 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3641,(R (R Z7451 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5023 u43 43) u78 78) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1833,Z5737,Z1833,Z1833⟩,⟨Z2826,(R Z7000 u28 28),Z2826,Z2826⟩,⟨Z3862,(R Z7645 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5308 u86 86),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2078 104),Z6425,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3211,Z7155,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4802 u76 76) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1296,(R Z5403 u90 90),Z1296,Z1296⟩,⟨(R (R Z2342 u110 110) u125 125),Z6790,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3458,Z7299,Z3458,Z3458⟩⟩,⟨⟨Z460,(R (R Z4934 u78 78) u86 86),Z460,Z460⟩,⟨Z1734,(R Z5502 u91 91),Z1734,Z1734⟩,⟨Z2619,Z6900,Z2619,Z2619⟩,⟨Z3710,(R Z7486 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z739 71),(R Z5050 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,Z5765,Z1871,Z1871⟩,⟨Z2858,Z7044,Z2858,Z2858⟩,⟨Z3947,(R Z7683 u116 116),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4640,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5330 u90 90) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2157 u46 46),Z6727,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3319,Z7189,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4840 u43 43) u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1464,(R (R Z5425 u91 91) u93 93),Z1464,Z1464⟩,⟨Z2437,Z6826,Z2437,Z2437⟩,⟨Z3521,Z7346,Z3521,Z3521⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4955 u78 78) u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1757,(R Z5586 u93 93),Z1757,Z1757⟩,⟨(R Z2664 u116 116),Z6924,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3757,(R Z7562 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z5210 u86 86) u91 91),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1921,(R (R Z5799 u43 43) u107 107),Z1921,Z1921⟩,⟨Z2878,Z7065,Z2878,Z2878⟩,⟨(R Z4030 u76 76),(R Z7728 u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5362 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2255,Z6747,Z2255,Z2255⟩,⟨Z3357,Z7234,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R Z4866 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5465 u91 91),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2487,Z6852,Z2487,Z2487⟩,⟨Z3579,Z7414,Z3579,Z3579⟩⟩,⟨⟨Z611,(R Z4994 u78 78),Z611,Z611⟩,⟨(R Z1790 u43 43),Z5695,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2719,(R Z6957 u116 116),Z2719,Z2719⟩,⟨Z3806,(R Z7610 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z864,(R (R (R Z5259 u43 43) u86 86) u107 107),Z864,Z864⟩,⟨(R u7 Z1992 7),(R (R Z5816 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7089,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4217 u43 43) u86 86) u107 107),(R (R Z7768 u28 28) u116 116),(R (R (R Z4217 u43 43) u86 86) u107 107),(R (R (R Z4217 u43 43) u86 86) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4494,(R Z7840 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R Z5290 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z2064 104),Z5868,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3071,(R Z7134 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4783 u76 76) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R (R Z5385 u43 43) u90 90) u107 107),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2295,Z6773,Z2295,Z2295⟩,⟨Z3427,Z7279,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),(R Z4893 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z5488 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6887,Z2576,Z2576⟩,⟨Z3647,(R Z7459 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5027 u43 43) u78 78) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1844 u40 40),Z5744,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2833,(R Z7007 u116 116),Z2833,Z2833⟩,⟨Z3868,Z7652,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4592 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z5313 u90 90) u91 91) u93 93),Z1023,Z1023⟩,⟨(R u104 Z2082 104),Z6577,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7161 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4806 u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5408 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z6795,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,(R Z7305 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4938 u78 78) u90 90) u93 93),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1740,(R (R (R Z5523 u43 43) u93 93) u107 107),Z1740,Z1740⟩,⟨Z2635,Z6905,Z2635,Z2635⟩,⟨Z3725,Z7506,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z746 71),(R Z5056 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1877,Z5774,Z1877,Z1877⟩,⟨Z2863,Z7050,Z2863,Z2863⟩,⟨(R (R Z3982 u76 76) u86 86),(R (R Z7695 u28 28) u116 116),(R (R Z3982 u76 76) u86 86),(R (R Z3982 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5334 u90 90) u93 93),Z1077,Z1077⟩,⟨Z2164,Z6733,Z2164,Z2164⟩,⟨Z3325,Z7196,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z330 71),(R Z4845 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,(R Z5443 u91 91),Z1553,Z1553⟩,⟨(R Z2449 u107 107),Z6833,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,(R Z7356 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z548,(R (R Z4960 u78 78) u91 91),Z548,Z548⟩,⟨Z1761,Z5666,Z1761,Z1761⟩,⟨Z2671,Z6932,Z2671,Z2671⟩,⟨Z3763,Z7582,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5215 u86 86) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R (R Z5803 u43 43) u107 107),Z1931,Z1931⟩,⟨(R u104 Z2914 104),Z7070,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4046 u76 76),(R Z7737 u28 28),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z4742 u43 43) u76 76) u78 78) u107 107),Z159,Z159⟩,⟨(R u7 Z1149 7),(R Z5366 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z6751,Z2259,Z2259⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1640 96),(R Z5470 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,Z6859,Z2507,Z2507⟩,⟨Z3596,Z7427,Z3596,Z3596⟩⟩,⟨⟨Z623,(R Z5000 u78 78),Z623,Z623⟩,⟨Z1814,Z5703,Z1814,Z1814⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6969 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3825,Z7619,Z3825,Z3825⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5268 u43 43) u86 86) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1997 7),Z5823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7103,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R (R (R Z4278 u43 43) u90 90) u107 107),Z7776,(R (R (R Z4278 u43 43) u90 90) u107 107),(R (R (R Z4278 u43 43) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),(R Z5297 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2070 104),Z5977,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7139,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4788 u76 76) u90 90),Z268,Z268⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R (R Z5389 u43 43) u90 90) u107 107),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6780,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,(R Z7288 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z440,(R Z4901 u76 76),Z440,Z440⟩,⟨Z1712,(R Z5493 u91 91),Z1712,Z1712⟩,⟨Z2596,(R Z6891 u28 28),Z2596,Z2596⟩,⟨Z3661,Z7468,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R Z5036 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1849 104),Z5752,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2849,(R Z7020 u116 116),Z2849,Z2849⟩,⟨Z3876,Z7661,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4602 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R (R (R Z5318 u43 43) u90 90) u91 91) u107 107),Z1032,Z1032⟩,⟨(R u57 Z2100 57),Z6714,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3257,(R Z7172 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4810 u76 76) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z5413 u90 90),Z1358,Z1358⟩,⟨Z2415,(R Z6808 u28 28),Z2415,Z2415⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4944 u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1746,(R Z5549 u93 93),Z1746,Z1746⟩,⟨Z2656,Z6913,Z2656,Z2656⟩,⟨Z3733,Z7518,Z3733,Z3733⟩⟩,⟨⟨Z754,(R (R (R (R Z5199 u43 43) u86 86) u90 90) u107 107),Z754,Z754⟩,⟨Z1894,(R (R Z5789 u43 43) u107 107),Z1894,Z1894⟩,⟨Z2868,Z7056,Z2868,Z2868⟩,⟨(R Z4002 u76 76),(R Z7703 u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5352 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6738 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3333,Z7204,Z3333,Z3333⟩⟩,⟨⟨Z334,(R Z4853 u76 76),Z334,Z334⟩,⟨Z1568,(R Z5448 u91 91),Z1568,Z1568⟩,⟨(R Z2453 u107 107),(R Z6842 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3563,Z7377,Z3563,Z3563⟩⟩,⟨⟨Z555,(R (R Z4965 u78 78) u91 91),Z555,Z555⟩,⟨Z1765,(R (R Z5673 u43 43) u107 107),Z1765,Z1765⟩,⟨Z2678,Z6937,Z2678,Z2678⟩,⟨Z3782,(R Z7590 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5220 u86 86) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5807 u43 43) u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7075,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4064 u78 78) u91 91),(R Z7748 u28 28),(R (R Z4064 u78 78) u91 91),(R (R Z4064 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4748 u76 76) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1165 71),(R Z5371 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u43 43),Z6755,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3384,(R Z7254 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u96 Z1649 96),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2521 57),Z6866,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7437,Z3610,Z3610⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5012 u43 43) u78 78) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1818,Z5716,Z1818,Z1818⟩,⟨Z2758,(R Z6980 u116 116),Z2758,Z2758⟩,⟨Z3837,(R Z7628 u116 116),Z3837,Z3837⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5274 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5835,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7111,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4288 u90 90),Z7784,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31903 ok31903)
