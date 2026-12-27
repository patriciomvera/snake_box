import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s17673 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130514569895690302) (lf 155653) (lf 155653)) (lf 12819226791) (lf 15369789635) (lf 9150359765465805717532)) (node (node (lf 11879456905) (lf 7674512144379207122956) (lf 11879456905) (lf 11879456905)) (lf 1581121) (lf 892973) (lf 126457259802696)) (node (node (lf 10537361549) (lf 909828290939273254) (lf 10537361549) (lf 10537361549)) (lf 1044953874766045320) (lf 2056413) (lf 1130517864806744072)) (node (node (lf 1026915284114751620) (lf 8781695136252470034526) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14564368595) (lf 3359035) (lf 134702523777060))) (node (node (node (lf 1409392645) (lf 1130531063778312272) (lf 1409392645) (lf 1409392645)) (lf 1466515) (lf 15906676901) (lf 125354795368476)) (node (node (lf 14161240211) (lf 7674521155976508391444) (lf 14161240211) (lf 14161240211)) (lf 5033746499) (lf 974931) (lf 9150593979034708475980)) (node (node (lf 6375858207) (lf 1044928579018211370) (lf 6375858207) (lf 6375858207)) (lf 15906513101) (lf 210014640521278) (lf 134702523580428)) (node (lf 7046832137) (lf 15101272265) (lf 3342673) (lf 1130500274633703462))) (node (node (node (lf 42334217805837) (lf 828753600028393480) (lf 42334217805837) (lf 42334217805837)) (lf 855785096216887446) (lf 1108016365720846502) (lf 9150539918246993887276)) (node (node (lf 1237139) (lf 936849887629803542) (lf 1237139) (lf 1237139)) (lf 15369609349) (lf 2056371) (lf 1867876)) (node (node (lf 1286289) (lf 114361557975110) (lf 1286289) (lf 1286289)) (lf 14027448523) (lf 3260681) (lf 1130517865612050452)) (node (lf 24741897609229) (lf 6510321693) (lf 3424613) (lf 1130507971483648042))) (node (node (node (lf 1433759) (lf 7969930263337716285448) (lf 1433759) (lf 1433759)) (lf 9224227824150620029082) (lf 136904835899593) (lf 123157785346106)) (node (node (lf 972878684649324680) (lf 828755800930730020) (lf 972878684649324680) (lf 972878684649324680)) (lf 44535120453641) (lf 206716307161176) (lf 1103466580228128776)) (node (node (lf 12013854883) (lf 1044939574134489150) (lf 12013854883) (lf 12013854883)) (lf 1008921229322191048) (lf 3277079) (lf 1130494776270176282)) (node (lf 3288719399) (lf 123160269275294) (lf 3219847) (lf 1130525564072607792)))) (node (node (node (node (lf 548899) (lf 138002265882694) (lf 548899) (lf 548899)) (lf 4362477613) (lf 1035953273856082082) (lf 7822284264148849655836)) (node (node (lf 14027202705) (lf 8781316788803793485836) (lf 14027202705) (lf 14027202705)) (lf 106115691421873) (lf 15906676941) (lf 8486529204579442917448)) (node (node (lf 103914386186389) (lf 1044936279760633894) (lf 103914386186389) (lf 103914386186389)) (lf 614467) (lf 2105565) (lf 1103509461182251016)) (node (lf 15503515811) (lf 9003002018649834406036) (lf 3408193) (lf 137999715713060))) (node (node (node (lf 1122437) (lf 1130534363252768862) (lf 1122437) (lf 1122437)) (lf 20669939732) (lf 61029942616103) (lf 105564659515436)) (node (node (lf 10182981046450943836164) (lf 101165002440724) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1859779) (lf 679987) (lf 136353133035596)) (node (node (lf 1826975) (lf 972878686393663536) (lf 1826975) (lf 1826975)) (lf 8707854109071898132620) (lf 17248821441) (lf 1130514566540247052)) (node (lf 10994520702001000833058) (lf 6375956507) (lf 3178841) (lf 134701315047462))) (node (node (node (lf 95118293082253) (lf 8560081958509419560968) (lf 95118293082253) (lf 95118293082253)) (lf 1107989974287171734) (lf 7047274597) (lf 136350985551916)) (node (node (lf 1515671) (lf 8560226081394077073430) (lf 1515671) (lf 1515671)) (lf 1026932878649868420) (lf 9224480056518695862450) (lf 125359358771296)) (node (node (lf 15100780689) (lf 130854232637510) (lf 15100780689) (lf 15100780689)) (lf 16040714443) (lf 3244301) (lf 1130496975025029142)) (node (lf 97318390292645) (lf 15101305045) (lf 3457387) (lf 1130525563669954602))) (node (node (node (lf 1187857) (lf 8560289124092278980616) (lf 1187857) (lf 1187857)) (lf 12953559227) (lf 136355080093896) (lf 109964048269376)) (node (node (lf 3959676955) (lf 8560081973902582349860) (lf 3959676955) (lf 3959676955)) (lf 57730333810761) (lf 141303956185305) (lf 1103473177297993736)) (node (node (lf 8338730055520019054755) (lf 972891874627551302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1008921229322158224) (lf 3227943) (lf 138001058578458)) (node (lf 4228243499) (lf 1585320401323098192) (lf 3441021) (lf 1130534360165761072)))) (node (node (node (node (lf 1597573) (lf 134705744511046) (lf 1597573) (lf 1597573)) (lf 864788446912544912) (lf 1603338648727339044) (lf 8265060165114212745244)) (node (node (lf 1812127763) (lf 7969732107153134878732) (lf 1812127763) (lf 1812127763)) (lf 141300197744817) (lf 909415) (lf 136352864600136)) (node (node (lf 14832345229) (lf 8560226090190170095654) (lf 14832345229) (lf 14832345229)) (lf 13691871426) (lf 2007229) (lf 1103463281961631756)) (node (lf 2617548809) (lf 66526426865737) (lf 3211591) (lf 1103500666968145956))) (node (node (node (lf 11074183301) (lf 828744803935240200) (lf 11074183301) (lf 11074183301)) (lf 12819308711) (lf 131407277777063) (lf 7822338316140471222316)) (node (node (lf 14295408773) (lf 8781587009179482718228) (lf 14295408773) (lf 14295408773)) (lf 15369609411) (lf 2007251) (lf 136353669906516)) (node (node (lf 12819095703) (lf 7969849220534656024624) (lf 12819095703) (lf 12819095703)) (lf 6376005711) (lf 3252619) (lf 1103473178103300116)) (node (lf 837765199746654370) (lf 1558296054108602394) (lf 3359067) (lf 1103496269055787046))) (node (node (node (lf 918828891648401540) (lf 972878683709308936) (lf 918828891648401540) (lf 918828891648401540)) (lf 2039993) (lf 66527500738633) (lf 126455380754476)) (node (node (lf 1220745) (lf 828759098794573850) (lf 1220745) (lf 1220745)) (lf 1468216364308684866) (lf 991351) (lf 136354743648356)) (node (node (lf 1008911880251736208) (lf 1071967774337515594) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 101553310987325458780586000) (lf 3244303) (lf 1130507970141470742)) (node (lf 130304007577741) (lf 14832803997) (lf 3252619) (lf 1103486374122078256))) (node (node (node (lf 3288473609) (lf 6051198665889813790732) (lf 3288473609) (lf 3288473609)) (lf 12684992669) (lf 7449698347) (lf 1572928)) (node (node (lf 837756402579759250) (lf 1044936279626416164) (lf 837756402579759250) (lf 837756402579759250)) (lf 14564335817) (lf 9445854497302812360888) (lf 1130500272620437512)) (node (node (lf 827429) (lf 1044953867785797702) (lf 827429) (lf 827429)) (lf 14295916739) (lf 3195179) (lf 1130517866014703642)) (node (lf 7449600047) (lf 15101305041) (lf 3359103) (lf 134704134553680)))) (node (node (node (node (lf 106663500726404) (lf 1130525565817438282) (lf 106663500726404) (lf 106663500726404)) (lf 105564995944592) (lf 128108474425509) (lf 116558702215196)) (node (node (lf 14161191059) (lf 828759097855049740) (lf 14161191059) (lf 14161191059)) (lf 141300197695665) (lf 16040706222) (lf 1671244)) (node (node (lf 4228112411) (lf 8781695105466144456742) (lf 4228112411) (lf 4228112411)) (lf 14027432139) (lf 9445858999802391134396) (lf 1130494775330652172)) (node (lf 7046750217) (lf 12691900407449987481672) (lf 3178833) (lf 1103512761596231716))) (node (node (node (lf 1188989885118226436) (lf 828752500516749320) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12819259559) (lf 9076870068535266394278) (lf 112161729380396)) (node (node (lf 152834129715218) (lf 828753600967917590) (lf 152834129715218) (lf 152834129715218)) (lf 15369674953) (lf 2023635) (lf 125359358771296)) (node (node (lf 15100797085) (lf 8560199074089963962416) (lf 15100797085) (lf 15100797085)) (lf 7449731147) (lf 3383707) (lf 134702523645972)) (node (lf 102266259726498) (lf 761933) (lf 3408225) (lf 1130534359494672422))) (node (node (node (lf 1216014783430770704) (lf 936823494653034504) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1414164371814629418) (lf 13282196222757368004680) (lf 8486421110491804434490)) (node (node (lf 1515657) (lf 6494001601647080685604) (lf 1515657) (lf 1515657)) (lf 1468229558850871362) (lf 2023655) (lf 1103463281693196296)) (node (node (lf 11476967587) (lf 1071975470918910040) (lf 11476967587) (lf 11476967587)) (lf 123709085573325) (lf 3195157) (lf 1130525562327777302)) (node (lf 8707709974640019669132) (lf 15034212558) (lf 3449251) (lf 1103492971191943216))) (node (node (node (lf 1187981) (lf 828743704692031500) (lf 1187981) (lf 1187981)) (lf 12953575583) (lf 1630362445313294378) (lf 136352327729216)) (node (node (lf 102265185853586) (lf 828759099599880230) (lf 102265185853586) (lf 102265185853586)) (lf 14564270217) (lf 893021) (lf 134699301781512)) (node (node (lf 94569074278532) (lf 8560226109981379395658) (lf 94569074278532) (lf 94569074278532)) (lf 51132995624981) (lf 3424565) (lf 1130494776941264932)) (node (lf 16040468655) (lf 6913040483) (lf 3506559) (lf 138003608961118))))) (node (node (node (node (node (lf 548869) (lf 1130517868430622782) (lf 548869) (lf 548869)) (lf 16040452263) (lf 15369789603) (lf 7527109337371195686940)) (node (node (lf 14026940553) (lf 7969660049559096819724) (lf 14026940553) (lf 14026940553)) (lf 175926223028272) (lf 7315693645) (lf 1638472)) (node (node (lf 12684861595) (lf 936849888703545382) (lf 12684861595) (lf 12684861595)) (lf 1663051) (lf 2056381) (lf 1103500665089097736)) (node (lf 125355869642884) (lf 14832804051) (lf 3391803) (lf 138001058660388))) (node (node (node (lf 2483134469) (lf 1130534362313244752) (lf 2483134469) (lf 2483134469)) (lf 12550824099) (lf 9003074085041039229092) (lf 126454307012636)) (node (node (lf 7748434236364146507923) (lf 8559964871516177481748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5570617411) (lf 974899) (lf 125358016593996)) (node (node (lf 1302683) (lf 8560199070791429079082) (lf 1302683) (lf 1302683)) (lf 14027432077) (lf 210014103650366) (lf 138001058463756)) (node (lf 1333122667527831560) (lf 16711950553) (lf 3391829) (lf 134702523793446))) (node (node (node (lf 9887652997286160605188) (lf 8560036922513145774088) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1107989974287270054) (lf 1908841) (lf 123156845821996)) (node (node (lf 1302679) (lf 972878684648833046) (lf 1302679) (lf 1302679)) (lf 15369674885) (lf 1859795) (lf 136354743648356)) (node (node (lf 1581213) (lf 118759604551750) (lf 1581213) (lf 1581213)) (lf 14966989007) (lf 3326217) (lf 1130531059751780372)) (node (lf 26941055082509) (lf 6241820749) (lf 3457381) (lf 138000118366250))) (node (node (node (lf 1695903) (lf 8191291192222633558024) (lf 1695903) (lf 1695903)) (lf 9224227824150619963546) (lf 136355080093924) (lf 1523770)) (node (node (lf 1269787) (lf 7969759141945038684196) (lf 1269787) (lf 1269787)) (lf 57730333745223) (lf 206716307046488) (lf 1130488177992351752)) (node (node (lf 15235080355) (lf 8560199081786545356862) (lf 15235080355) (lf 15235080355)) (lf 8265082710607389065360) (lf 3293463) (lf 1130496975293464602)) (node (lf 4228259887) (lf 14966964382) (lf 3375485) (lf 1103509463866605616)))) (node (node (node (node (lf 1161964990027153412) (lf 134704133701702) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 11215908654132681342992) (lf 1876069) (lf 105563585773596)) (node (node (lf 1204243) (lf 828744804203675660) (lf 1204243) (lf 1204243)) (lf 106115691389105) (lf 15906676909) (lf 125357748158536)) (node (node (lf 10537312397) (lf 1071957877524906022) (lf 10537312397) (lf 10537312397)) (lf 113263389532354) (lf 2105533) (lf 1130531058946473992)) (node (lf 15503581351) (lf 1777753) (lf 3522881) (lf 1103492970386636836))) (node (node (node (lf 10000375941) (lf 1103512766159634536) (lf 10000375941) (lf 10000375941)) (lf 169328146415636) (lf 57731273252903) (lf 7822320301741961707564)) (node (node (lf 10537312403) (lf 7674701299961603538964) (lf 10537312403) (lf 10537312403)) (lf 14295834819) (lf 1666396739890462770) (lf 123159530176596)) (node (node (lf 10671579287) (lf 999900284157935664) (lf 10671579287) (lf 10671579287)) (lf 1695823) (lf 141303889002688) (lf 1130517865075179532)) (node (lf 96218878664867) (lf 1558297154291384394) (lf 3227993) (lf 137999849930790))) (node (node (node (lf 112711552966797) (lf 101164197134344) (lf 112711552966797) (lf 112711552966797)) (lf 1107989973884518550) (lf 66527500755017) (lf 123156845821996)) (node (node (lf 1777815) (lf 8560289131788860375062) (lf 1777815) (lf 1777815)) (lf 1026937276696379524) (lf 2040053) (lf 126458870415456)) (node (node (lf 1843345) (lf 936859785516154954) (lf 1843345) (lf 1843345)) (lf 16040845519) (lf 3326221) (lf 1103478675795738646)) (node (lf 97318390292621) (lf 15101305037) (lf 3285391) (lf 1130534359763107882))) (node (node (node (lf 1140957193) (lf 8781695088973470040072) (lf 1140957193) (lf 1140957193)) (lf 12685107373) (lf 136355080077512) (lf 112163071557696)) (node (node (lf 3959644179) (lf 101166076182564) (lf 3959644179) (lf 3959644179)) (lf 48933703852041) (lf 141303956185273) (lf 1130494775062216712)) (node (node (lf 1351717) (lf 999913472794427462) (lf 1351717) (lf 1351717)) (lf 1008921229187940496) (lf 3260711) (lf 1130507970409906202)) (node (lf 7449468971) (lf 123710025179345) (lf 3473789) (lf 16443179078)))) (node (node (node (node (lf 1335443) (lf 138004279394374) (lf 1335443) (lf 1335443)) (lf 105564995961004) (lf 1603340847750594596) (lf 112160655638556)) (node (node (lf 10134659219) (lf 828753600296828940) (lf 10134659219) (lf 10134659219)) (lf 106115557171377) (lf 16040902862) (lf 8265096220299510841420)) (node (node (lf 8117414155484147122316) (lf 8781587019075087368230) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13826089154) (lf 1941725) (lf 1130484879725854732)) (node (lf 7046750245) (lf 66526963769417) (lf 3227975) (lf 1103503965503078436))) (node (node (node (lf 1220741) (lf 828747002958528520) (lf 1220741) (lf 1220741)) (lf 12819308695) (lf 131407143526567) (lf 112161729380396)) (node (node (lf 954848892909928580) (lf 828747003898052630) (lf 954848892909928580) (lf 954848892909928580)) (lf 15369674947) (lf 2007219) (lf 123159530176596)) (node (node (lf 14966579351) (lf 936845484885590064) (lf 14966579351) (lf 14966579351)) (lf 7449747535) (lf 3285391) (lf 1130496974890811412)) (node (lf 95669055742114) (lf 1810525) (lf 3440987) (lf 1130517866820010022))) (node (node (node (lf 253969) (lf 999900281473581064) (lf 253969) (lf 253969)) (lf 16711688377) (lf 8121032805) (lf 136350985551916)) (node (node (lf 1515669) (lf 101165405093914) (lf 1515669) (lf 1515669)) (lf 12027736546106405347394) (lf 974951) (lf 136354877866086)) (node (node (lf 1335331) (lf 972891881070067792) (lf 1335331) (lf 1335331)) (lf 12396576851988690042896) (lf 3260687) (lf 137998776188950)) (node (lf 103915460010125) (lf 14832738461) (lf 3375481) (lf 1130507971886301232))) (node (node (node (lf 5435957257) (lf 6124985642184786214924) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 1630363545496207434) (lf 136352327729216)) (node (node (lf 86871888846994) (lf 1071957877390688292) (lf 86871888846994) (lf 86871888846994)) (lf 15638077641) (lf 9445854497302812229816) (lf 134702523547656)) (node (node (lf 6778363941) (lf 1044957166320730182) (lf 6778363941) (lf 6778363941)) (lf 14295916691) (lf 3457325) (lf 1130525562596212762)) (node (lf 11879702699) (lf 15101272273) (lf 3383707) (lf 138002669437008)))) (node (node (node (node (lf 872488965) (lf 1130534361910591562) (lf 872488965) (lf 872488965)) (lf 483379) (lf 15369789605) (lf 125354795368476)) (node (node (lf 10403111059) (lf 7969786150348663422988) (lf 10403111059) (lf 10403111059)) (lf 17248559281) (lf 131407076245678) (lf 136353133035596)) (node (node (lf 6375596059) (lf 828759099868315690) (lf 6375596059) (lf 6375596059)) (lf 114912724082829) (lf 7449862207) (lf 1130496974353940492)) (node (lf 3288637449) (lf 15101272277) (lf 3211601) (lf 1130534359360454692))) (node (node (node (lf 13490069641) (lf 8560027915313891016712) (lf 13490069641) (lf 13490069641)) (lf 12013854871) (lf 1071984270166999206) (lf 9150503889449974857772)) (node (node (lf 18656452626) (lf 8560054944608236683286) (lf 18656452626) (lf 18656452626)) (lf 15369576581) (lf 2023603) (lf 126458870415456)) (node (node (lf 1581215) (lf 8191291214212866113584) (lf 1581215) (lf 1581215)) (lf 6375989319) (lf 3178761) (lf 138001058529300)) (node (lf 1417261) (lf 761885) (lf 3514795) (lf 1103478677137915946))) (node (node (node (lf 1302673) (lf 972852292208869384) (lf 1302673) (lf 1302673)) (lf 1414164371814629402) (lf 136904835916005) (lf 112162668904506)) (node (node (lf 1777801) (lf 828753601907441700) (lf 1777801) (lf 1777801)) (lf 1646665) (lf 2039929) (lf 1130484879457419272)) (node (node (lf 12013838499) (lf 1044957171689521246) (lf 12013838499) (lf 12013838499)) (lf 123709085573321) (lf 3326229) (lf 1130531059885998102)) (node (lf 8707709976289488437388) (lf 123160269275294) (lf 3473785) (lf 1130514568956166192))) (node (node (node (lf 11879456909) (lf 7010429357724455305228) (lf 11879456909) (lf 11879456909)) (lf 12819325103) (lf 1941613) (lf 112163608428616)) (node (node (lf 1286173) (lf 8560081975002093977638) (lf 1286173) (lf 1286173)) (lf 15638012041) (lf 25502253148) (lf 137997836664840)) (node (node (lf 125355869642914) (lf 8560262142076933308496) (lf 125355869642914) (lf 125355869642914)) (lf 1531274456747122770) (lf 3473717) (lf 1103475378200330276)) (node (lf 11745452199) (lf 827491) (lf 7527046286976412385308) (lf 134705745166440))))) (node (node (node (node (node (lf 286739) (lf 1130525565012131902) (lf 286739) (lf 286739)) (lf 16040583343) (lf 15504007363) (lf 8264979100320919928860)) (node (node (lf 1450129) (lf 8191020978444014092300) (lf 1450129) (lf 1450129)) (lf 21475369022) (lf 7315693613) (lf 136352864600136)) (node (node (lf 14832345243) (lf 972878685722574886) (lf 14832345243) (lf 14832345243)) (lf 5167996995) (lf 2105589) (lf 1130522262853320712)) (node (lf 1324114368627269666) (lf 14295916693) (lf 3350935) (lf 1103486373316771876))) (node (node (node (lf 9463472261) (lf 1103509466550960216) (lf 9463472261) (lf 9463472261)) (lf 12550824083) (lf 1892455) (lf 136349911810076)) (node (node (lf 1220629) (lf 8559982885914686996500) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 811091) (lf 126457528238156)) (node (node (lf 1302679) (lf 101166881488944) (lf 1302679) (lf 1302679)) (lf 130306155323533) (lf 17249018081) (lf 1130507969470382092)) (node (lf 1400875) (lf 16711885001) (lf 3490133) (lf 138001058676774))) (node (node (node (lf 9887797112474236461060) (lf 8781397851398063046664) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1107989974287270038) (lf 66527500755045) (lf 125355869110316)) (node (node (lf 1237141) (lf 1044917583901933590) (lf 1237141) (lf 1237141)) (lf 1026937276964864194) (lf 1859763) (lf 1884262)) (node (node (lf 1843357) (lf 122058139484230) (lf 1843357) (lf 1843357)) (lf 16040730831) (lf 3178765) (lf 1103472078725873686)) (node (lf 59926403915789) (lf 6241820701) (lf 3228009) (lf 1130514568553513002))) (node (node (node (lf 1695919) (lf 8560226073697495678984) (lf 1695919) (lf 1695919)) (lf 9224218816401005428890) (lf 128108541542600) (lf 123157785346106)) (node (node (lf 1946378259) (lf 828759099465662500) (lf 1946378259) (lf 1946378259)) (lf 48933166964745) (lf 141303956299993) (lf 1103472077786349576)) (node (node (lf 12013887651) (lf 1044946171204288582) (lf 12013887651) (lf 12013887651)) (lf 941365585509941392) (lf 3326231) (lf 1130500273828397082)) (node (lf 7449485359) (lf 1843297) (lf 3391869) (lf 1130531061630828592)))) (node (node (node (node (lf 1204357) (lf 138002668585030) (lf 1204357) (lf 1204357)) (lf 106114751783085) (lf 1603340847951945826) (lf 7822338307344378200092)) (node (node (lf 1543675923) (lf 8559964867118130970636) (lf 1543675923) (lf 1543675923)) (lf 12953575609) (lf 15906480301) (lf 9150611991234194735176)) (node (node (lf 14832345237) (lf 936839987327451174) (lf 14832345237) (lf 14832345237)) (lf 113263389532354) (lf 2007277) (lf 1103512759717183496)) (node (lf 126455515504802) (lf 53332287332425) (lf 3547567) (lf 1130514568150859812))) (node (node (node (lf 11074117765) (lf 5460866824533992112136) (lf 11074117765) (lf 11074117765)) (lf 20669825044) (lf 61029808136231) (lf 109962706092076)) (node (node (lf 14295408787) (lf 936830091722801172) (lf 14295408787) (lf 14295408787)) (lf 15369576643) (lf 2023669) (lf 125358553464916)) (node (node (lf 12819095707) (lf 1044936280431722544) (lf 12819095707) (lf 12819095707)) (lf 5436465227) (lf 3187075) (lf 1130525561656688652)) (node (lf 102816082665643) (lf 1558297154291384346) (lf 3277145) (lf 1103492970520854566))) (node (node (node (lf 774704907479523460) (lf 909828288926007304) (lf 774704907479523460) (lf 774704907479523460)) (lf 1581241) (lf 8121032807) (lf 125355869110316)) (node (node (lf 12416376969) (lf 8781695096670051434518) (lf 12416376969) (lf 12416376969)) (lf 1026937276964814980) (lf 2007269) (lf 136354475212896)) (node (node (lf 1843393) (lf 972888582535184458) (lf 1843393) (lf 1843393)) (lf 1712209) (lf 3162383) (lf 1130500273559961622)) (node (lf 95119232770189) (lf 15101304989) (lf 3482023) (lf 134702523875376))) (node (node (node (lf 3288473613) (lf 5534689831825006821388) (lf 3288473613) (lf 3288473613)) (lf 12685107357) (lf 7449976875) (lf 116561118134336)) (node (node (lf 10404224882845128286226) (lf 972878685588357156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 57729796874249) (lf 136904835801273) (lf 1130496974085505032)) (node (node (lf 303139) (lf 1044949469739221062) (lf 303139) (lf 303139)) (lf 1728595) (lf 3309863) (lf 137999044624410)) (node (lf 4228243495) (lf 15101321433) (lf 3506557) (lf 16845832262)))) (node (node (node (node (lf 1597587) (lf 138004682096710) (lf 1597587) (lf 1597587)) (lf 97318457409680) (lf 1603340847951945764) (lf 116558702215196)) (node (node (lf 10403094675) (lf 828755799320117260) (lf 10403094675) (lf 10403094675)) (lf 12953559217) (lf 16040902830) (lf 116561923440716)) (node (node (lf 1302559) (lf 8560289140584953397286) (lf 1302559) (lf 1302559)) (lf 1679437) (lf 1941693) (lf 1130488178260787212)) (node (lf 3288653833) (lf 1549291054346960968) (lf 3260743) (lf 1130525563267301412))) (node (node (node (lf 1351813) (lf 6125057697579801018376) (lf 1351813) (lf 1351813)) (lf 12416508055) (lf 135805726941351) (lf 8265060173910305767468)) (node (node (lf 1237015) (lf 8559982887014198624278) (lf 1237015) (lf 1237015)) (lf 14295867593) (lf 2056439) (lf 126458065109076)) (node (node (lf 14966841503) (lf 1044931877553094704) (lf 14966841503) (lf 14966841503)) (lf 5302214727) (lf 3318163) (lf 1103478675661520916)) (node (lf 102266259734699) (lf 794717) (lf 3473755) (lf 1130525563401519142))) (node (node (node (lf 647185) (lf 1044936277747367944) (lf 647185) (lf 647185)) (lf 34638576050203) (lf 7047258185) (lf 105565599039546)) (node (node (lf 1777813) (lf 936849887898239002) (lf 1777813) (lf 1777813)) (lf 1468229558448218178) (lf 16712130791) (lf 1103458883646619656)) (node (node (lf 2886000675) (lf 999913478834339920) (lf 2886000675) (lf 2886000675)) (lf 12396644407632502259728) (lf 3293455) (lf 1130514567211335702)) (node (lf 8707709976289488486564) (lf 1826911) (lf 3408249) (lf 134701986136112))) (node (node (node (lf 5436219409) (lf 6272559594774731063308) (lf 5436219409) (lf 5436219409)) (lf 4362592315) (lf 1630363545496207402) (lf 125357211287616)) (node (node (lf 102265185861787) (lf 8781695104366632828964) (lf 102265185861787) (lf 102265185861787)) (lf 14027399305) (lf 9187586568371679461560) (lf 138001058430984)) (node (node (lf 125905692565667) (lf 1071978764487606342) (lf 125905692565667) (lf 125905692565667)) (lf 116562394103954) (lf 3309873) (lf 1130534358689366042)) (node (lf 11879702695) (lf 17248821457) (lf 3408255) (lf 134704671424600)))) (node (node (node (node (lf 1409359877) (lf 1130525566220091472) (lf 1409359877) (lf 1409359877)) (lf 1532083) (lf 15906709733) (lf 1277980)) (node (node (lf 14161207443) (lf 972878683977744396) (lf 14161207443) (lf 14161207443)) (lf 9445602264933595545776) (lf 131407076245678) (lf 8412724216084984234060)) (node (node (lf 4228112407) (lf 7969786166841337839658) (lf 4228112407) (lf 4228112407)) (lf 13758980237) (lf 210014640652382) (lf 1103478675124649996)) (node (lf 7046832165) (lf 14564368585) (lf 3244369) (lf 1130496976098770982))) (node (node (node (lf 109960827576452) (lf 8781388844198808289288) (lf 109960827576452) (lf 109960827576452)) (lf 12819161239) (lf 1108013067185963174) (lf 116559775957036)) (node (node (lf 18656509975) (lf 828759098526138390) (lf 18656509975) (lf 18656509975)) (lf 15369674957) (lf 2056419) (lf 1835104)) (node (node (lf 1843359) (lf 972881985465417790) (lf 1843359) (lf 1843359)) (lf 7449731143) (lf 3211529) (lf 1130507970007253012)) (node (lf 26941055131685) (lf 6510321749) (lf 3375461) (lf 1130500274902138922))) (node (node (node (lf 1433745) (lf 999873890375745544) (lf 1433745) (lf 1433745)) (lf 105015911211163) (lf 128108608659657) (lf 116560715481146)) (node (node (lf 1777849) (lf 8560036937906308562980) (lf 1777849) (lf 1777849)) (lf 48933703852103) (lf 1693419988264484952) (lf 1103464381204840456)) (node (node (lf 15235063971) (lf 1071978769453793374) (lf 15235063971) (lf 15235063971)) (lf 123709085556881) (lf 3162391) (lf 1130534358420930582)) (node (lf 1433647) (lf 15034212510) (lf 3539321) (lf 1103496269726875696))) (node (node (node (lf 14026940557) (lf 666609715362562060) (lf 14026940557) (lf 14026940557)) (lf 12819325087) (lf 893029) (lf 116561655005256)) (node (node (lf 15944730714125) (lf 855785095410728998) (lf 15944730714125) (lf 15944730714125)) (lf 128107132035209) (lf 2105595) (lf 1103492968507588616)) (node (node (lf 1026915284114751620) (lf 8560289163674697580624) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12544200349672429731860) (lf 3506485) (lf 1130496975964553252)) (node (lf 12819226795) (lf 843875) (lf 7822194192156302082076) (lf 138004682702958))))) (node (node (node (node (node (lf 548883) (lf 1130534361105285182) (lf 548883) (lf 548883)) (lf 1450033) (lf 15504007331) (lf 102265050841116)) (node (node (lf 1712273) (lf 8559955859918876213260) (lf 1712273) (lf 1712273)) (lf 21475369008) (lf 7315497005) (lf 123158724870216)) (node (node (lf 86322065875085) (lf 999900283486847014) (lf 86322065875085) (lf 86322065875085)) (lf 630859) (lf 2105581) (lf 1130525561388253192)) (node (lf 11745419427) (lf 14564368533) (lf 3375425) (lf 134701180829732))) (node (node (node (lf 11074084997) (lf 1130531064717836382) (lf 11074084997) (lf 11074084997)) (lf 20669939748) (lf 61029942616135) (lf 102266124582956)) (node (node (lf 5704491029) (lf 828753600833699860) (lf 5704491029) (lf 5704491029)) (lf 1728707) (lf 811059) (lf 9150621000632472748108)) (node (node (lf 1564831) (lf 909828291610361904) (lf 1564831) (lf 1564831)) (lf 15906480269) (lf 17249018049) (lf 137998105100300)) (node (lf 3959791659) (lf 1117015867454554312) (lf 3539285) (lf 1130507971215212582))) (node (node (node (lf 9887797121270329483268) (lf 828759097586614280) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1107986675349635222) (lf 57731273498697) (lf 1409068)) (node (node (lf 1237129) (lf 8560199059796312801302) (lf 1237129) (lf 1237129)) (lf 954875284611940484) (lf 1728691) (lf 2031736)) (node (node (lf 12953297041) (lf 127555697705030) (lf 12953297041) (lf 12953297041)) (lf 14966972619) (lf 3195149) (lf 1130494776001740822)) (node (lf 11068532857727317475340) (lf 6241755165) (lf 3359083) (lf 1130517867088445482))) (node (node (node (lf 113261375897744) (lf 8560262102494514708488) (lf 113261375897744) (lf 113261375897744)) (lf 9224227823600260169882) (lf 1117020816129425608) (lf 126456320278586)) (node (node (lf 3959660571) (lf 7969786163542802956324) (lf 3959660571) (lf 3959660571)) (lf 57729259986953) (lf 136905775456473) (lf 1130493675550572552)) (node (node (lf 15235113123) (lf 1071967769371164742) (lf 15235113123) (lf 15235113123)) (lf 1008921229322190992) (lf 3195163) (lf 134702523695130)) (node (lf 3154468903) (lf 53332690018385) (lf 3416479) (lf 1103512762401538096)))) (node (node (node (node (lf 1335429) (lf 138003608223814) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 13134568226422340206628) (lf 112160655638556)) (node (node (lf 1812111379) (lf 828752500785184780) (lf 1812111379) (lf 1812111379)) (lf 12953575601) (lf 1957999) (lf 126457259802696)) (node (node (lf 12684861581) (lf 999890383050162214) (lf 12684861581) (lf 12684861581)) (lf 13826097355) (lf 2007261) (lf 1130534357481406472)) (node (lf 3288653861) (lf 66526963769429) (lf 3162439) (lf 1103496268921569316))) (node (node (node (lf 1155205) (lf 828743704423596040) (lf 1155205) (lf 1155205)) (lf 12416606375) (lf 128108608643239) (lf 109962706092076)) (node (node (lf 14295474325) (lf 8560226080294565445652) (lf 14295474325) (lf 14295474325)) (lf 14295867587) (lf 2007267) (lf 1736788)) (node (node (lf 14966579355) (lf 1071957878195994672) (lf 14966579355) (lf 14966579355)) (lf 5436465223) (lf 3195139) (lf 1130534357749841932)) (node (lf 102815948431523) (lf 1558297154291318810) (lf 3342681) (lf 1130514568285077542))) (node (node (node (lf 918820095555379332) (lf 936849886690279432) (lf 918820095555379332) (lf 918820095555379332)) (lf 16711688377) (lf 7047274569) (lf 9150611975841031946284)) (node (node (lf 14563860617) (lf 828753601236353050) (lf 14563860617) (lf 14563860617)) (lf 1026937276964864132) (lf 2007253) (lf 126459138850916)) (node (node (lf 15101075601) (lf 999910180299456586) (lf 15101075601) (lf 15101075601)) (lf 53331750395977) (lf 3211535) (lf 138001058545686)) (node (lf 97318390243469) (lf 14832804045) (lf 3391859) (lf 138001058758704))) (node (node (node (lf 5435957261) (lf 5682263784414951669772) (lf 5435957261) (lf 5435957261)) (lf 12953559213) (lf 7449894955) (lf 123158187999296)) (node (node (lf 102814874558611) (lf 999900283352629284) (lf 102814874558611) (lf 102814874558611)) (lf 57730333745161) (lf 9445854497302812360920) (lf 1103478674856214536)) (node (node (lf 368677) (lf 1071971067906097222) (lf 368677) (lf 368677)) (lf 696403) (lf 3457321) (lf 1130514567479771162)) (node (lf 7449468967) (lf 15101321425) (lf 3539325) (lf 138002266783818)))) (node (node (node (node (lf 1597603) (lf 1130517869235929162) (lf 1597603) (lf 1597603)) (lf 105564995960976) (lf 15638241507) (lf 8265096193911231774748)) (node (node (lf 12013707411) (lf 7969759128750899150860) (lf 12013707411) (lf 12013707411)) (lf 12953526449) (lf 131407076245678) (lf 123158993305676)) (node (node (lf 2080595991) (lf 8781650069469870669862) (lf 2080595991) (lf 2080595991)) (lf 44535388921869) (lf 1810621) (lf 1130493675819008012)) (node (lf 7046832167) (lf 1549304248956297288) (lf 3342663) (lf 1103509463061299236))) (node (node (node (lf 4899086345) (lf 6493992579054663139336) (lf 4899086345) (lf 4899086345)) (lf 16577405095) (lf 1108016365787996386) (lf 8412634126500250615852)) (node (node (lf 152834129715218) (lf 828752501456273430) (lf 152834129715218) (lf 152834129715218)) (lf 15369609417) (lf 2023651) (lf 136353669906516)) (node (node (lf 1302685) (lf 7674755358550294872112) (lf 1302685) (lf 1302685)) (lf 6375989323) (lf 3350935) (lf 1130500273425743892)) (node (lf 102266125508770) (lf 761941) (lf 3490139) (lf 1103509463195516966))) (node (node (node (lf 385055) (lf 1071957875511640072) (lf 385055) (lf 385055)) (lf 32439015923739) (lf 8121032777) (lf 8265060181606887161914)) (node (node (lf 14563844233) (lf 1044919782925189146) (lf 14563844233) (lf 14563844233)) (lf 1468229558850879559) (lf 2040055) (lf 1130480481410842632)) (node (node (lf 11208532131) (lf 1044949475108126800) (lf 11208532131) (lf 11208532131)) (lf 114912858317001) (lf 3326223) (lf 1130517865746268182)) (node (lf 8707709976289488486540) (lf 794719) (lf 3424633) (lf 138000521019440))) (node (node (node (lf 9731940489) (lf 6493920523659648335884) (lf 9731940489) (lf 9731940489)) (lf 12953575611) (lf 1630363545496010794) (lf 126456722931776)) (node (node (lf 102265051635858) (lf 828755801064947750) (lf 102265051635858) (lf 102265051635858)) (lf 15638143177) (lf 2056379) (lf 1130507969201946632)) (node (node (lf 125905692565637) (lf 1071984262045827142) (lf 125905692565637) (lf 125905692565637)) (lf 1744981) (lf 3391797) (lf 1103473179177041956)) (node (lf 12819243183) (lf 9445746397716005191888) (lf 3441023) (lf 138003206307928)))) (node (node (node (node (lf 2483101701) (lf 1103509466014089296) (lf 2483101701) (lf 2483101701)) (lf 1466531) (lf 15638241445) (lf 123155772080156)) (node (node (lf 12013756563) (lf 828744804740546580) (lf 12013756563) (lf 12013756563)) (lf 1597507) (lf 974947) (lf 123158993305676)) (node (node (lf 6375596055) (lf 999900283755282474) (lf 6375596055) (lf 6375596055)) (lf 14832771277) (lf 210014640652350) (lf 1130500272888872972)) (node (lf 7046733833) (lf 16711885013) (lf 3293521) (lf 1103478676869480486))) (node (node (node (lf 1155085) (lf 6494001586253917896712) (lf 1155085) (lf 1155085)) (lf 16577257623) (lf 1108016365787996326) (lf 116559775957036)) (node (node (lf 152834129715218) (lf 8560081966206000955414) (lf 152834129715218) (lf 152834129715218)) (lf 14295867525) (lf 2056403) (lf 136354475212896)) (node (node (lf 15101075615) (lf 111063023042630) (lf 15101075615) (lf 15101075615)) (lf 7449862223) (lf 3227913) (lf 1130514567077117972)) (node (lf 26941055131661) (lf 6510321741) (lf 3391845) (lf 138001058709546))) (node (node (node (lf 1695889) (lf 1044909887320539144) (lf 1695889) (lf 1695889)) (lf 9224227824150620029098) (lf 136904835915977) (lf 116560715481146)) (node (node (lf 14564139145) (lf 8781397866791225835556) (lf 14564139145) (lf 14564139145)) (lf 57729796874311) (lf 206716307161192) (lf 1130485978969063432)) (node (node (lf 11476983971) (lf 1071984267011932264) (lf 11476983971) (lf 11476983971)) (lf 123709085524113) (lf 3227927) (lf 1130493676758532122)) (node (lf 3288719403) (lf 123160269275294) (lf 3187075) (lf 1130517867491098672))) (node (node (node (lf 1187977) (lf 7453151215494289850380) (lf 1187977) (lf 1187977)) (lf 864796144299262110) (lf 893005) (lf 123158724870216)) (node (node (lf 10537361557) (lf 101166210400294) (lf 10537361557) (lf 10537361557)) (lf 128107668906121) (lf 2056429) (lf 1130514566271811592)) (node (node (lf 125355399856260) (lf 8781695128555888640080) (lf 125355399856260) (lf 125355399856260)) (lf 1531274456747122708) (lf 3522869) (lf 1103478676735262756)) (node (lf 16040452267) (lf 15504023779) (lf 94568469331996) (lf 138001460543550))))))
set_option maxRecDepth 524288 in
private def p17673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45452f87e90a361f840998a4b0e99155603180610932048c03185550eea04a453b88288aab048c5388281148229f43a8855508e2146c094806314e9155608a87630aaa049402c87490aa202442e8855f017d1d46094876b100a04943a88091022a29ec29945578aae205419a881a9503153402c4a7f8636200253eca6703c61f0253dc33b0ffd29e653c81ef03e21e9a53cc7b903da201a53bc3a914c6206a53aca63103129c60928a7094e70ea43aa45cf80c6298a255c5e70b9e12aa538c061098212d4505824a94df018c030849894db1f2c528879a94d712743f44a69863a0c3a533c1e903be1f4a532c1f10f95298e152831294c310940c64a5f80c60184218849c93bf0cfc4ef4a5182b2294252ec06506d1296e2cc835494b30c4c3ed4a5782b2075a2cbc5850b2d295627b81cb0369294e0fc84989407280c02c4a5189ee07240db4a4f80d6010c01c8a4d8a7e1522525c091016d291e0428a46949307dc13f4a4793c6130425a89eb1476092a522c4990fd128fe0308a3e948708241434a4189ee28da2c1c5e70b0528fe02d8216946701ec5194a3d810a085a2a5c5a10b0a152a51dc1f5042d28e64f58764946f057c0fd81b8946b0f941ec4a33839e0852518c4df145f13ec2ea85e70bc915be2e6856e93c301644f08038945b134426f49e7824e27ac4f389f5002600344f781788a6314c43d045d78bb2175a515c76b13c61d423a7c74f1453278c3b445a38bce168a513c21b0451289626084b50495288e10d822693af13dc0db81b5002601844eb49e38256278a39ec4f700360074392873d012a041c07b4a21868a126250fc76308e21dba1eec3dd0dc528761a5849894370d1403343df8f920f7c50cc11f017d285e150800a8ef3066c3bc4a0d82ae05e23bec77d141a1c6a50ac155085a0612509c5d10ad1283e038806d0dad1df60e181bf0ef914fe2e8853e8a6308cc1408a130ffa1d1c2988115022e1d8414689d700ca07f400a879d062611c43d7453185021d1c3fe8a1503ca01642a885310abe283c05b4a15867a1eaa509c07101b21baa507c08b0122283a508c07500b1283e4f38760941b06f438b4a0b898212d4146824694131ebc2168808940f17842a345398a721482502c53913a1280e2a685df0a890c6e1a0831a8aaf0ce419e88088a6f165c02c85370aad280629889fd8aa201624fcc5d10b2527ce11987f88f9f0a8416c4723802606e22bac33d0fad0a062ba89ef030608c414087be8aab0ccc19f87c7134a1f221efc08b0122279c3b142818f9e1ff42ba823113de080427b812704fe08f4391874f13e6045c03681bf050207ac1ef8067065615521efc05f029e0f7c3fc83d70c9527ce3b489b7828627a23e7c2310f9d1e0e1a080668aeb08c409385748a6714cc02c45538ba2157a299c5330aa515d610080790f06055c01687fd09ee09fc0338281047a27d44fc81bb031a28043b487cf097a12d421b81e50656055c4f9857500e215522bac32b0aea0d044db457583ca27f42aac0590aaa082c29ac5350ae928063a781170ed127fe08b811b0eb127ce4f9803c93fb01d4038870093f3055c01681788f07049c3c1455d8bbe15723c1c23113f200943c149e193c214ea4fdc2310f7d27e628184ff040227e40ea84f704fe01e40a1804c8f071e0c3e7819b0de927e627b815f037114ce2998561016d27de08b80b693eb04044f449f388ba05fa4f7c50309fe13dc0eb81db03fa27ba4f8c1db13df05640dc49ed868e0f8a2c7c5df0b1d27ae09384f703ee2796147827e8ffb27943fe49e989ee03d24f2c9e5051b13dc093828d04fd279e09689d693cb07dc3f4820113ca1ee22b5c5610b9615aa4f2c0d9032a1c3a2acc5e10ab1060e27b818286370c6c187456d8a6a15b24f1c4f713c5060e0fe81b482f705ec007818293c7026c07c49e18bbe15324efc33b1029277610089db82ae06324ecc011002e05e24d3c029134d17c6269851f0a7317c429c85e38bc613ea4ebc4f701f12636268898c82c7018c13f416182c2058c26449d189a214822c0c9d10b0127562ea85778bce15da296c52d0b320d4a4e9c06507c115e626b84cb0a4e093c279415d845213ec0ae85788b6317cc2d849d18be6174a4e6c9cd0991273e2ec8578939b004c00a840886d707ec0d9436186c2017c1b54861801a0054163485b84c209940ac885983fa06ca171c2e310c20b7c42d42e385d22194171885884cb13dc132485f84de1462174c2e905ba217a4e5c0b9139316544e3c5cb0ac1271627d85c102bb17642f4415b82b6057426449c38e0e27061a38312937f0d2c03349bd87960ca21edc12907b526ee26a84f49373005405949b7934a0f724dac34306d126ce10b89b180c205424d7c081007926b617d803c935702144d4c297042d0fd60fc849a87e30fd41f8851887bb1bfc1d4870686170a9418543d987ba018c1ec49a781060bd401e49a58252268e1f789a186860f7a185c31906820c2a258c48d097e12c44cfc3d304e214624cec3d30a31266e1dc830708fe0eac4ccc4fb0b6217cc2f1499783fe06d223bc47f060e11da4cac4df081e264e2ea85bf8bce16fa4c8c3b9060e0ec24c7c3b507590d7e1ad835f00cd263626f898b8a3e26262e989878be617c24c2c0a101e5260e35e838f0d5d19be1b88373003119a633483930cdd) (ReplayFast.packedGroup 6 0x1c403587e10e5a0c6c19cc1f314a90a3602080eb10522064146880506720c6a099c1330f6914c609884f703ee1fe413f433989ee29040fe8a16851b01040758829051a290418d428d808203ac414828d063711c43e4428d81d61ed40208829067204640f88059051a0c160ca87e0851b153c2f0852f0a9a177c2a280eb09ee07cc52a81b503721cb40dd8153003608ce52c8043060a0396072800a81d701040758233051a0c6c298806b00e61e6c53f453184660104075828d06360f7c0f589df023601642a685510bbe17442a285990b2615a414087d30ffe1584401853114fd15a602089df023608cc075828d06360f7c0f580590aa217442c9854d0bbe166409881f5100e15a42b08a008ad3200c11887f28ac30b841a9831505a20a7c188431b82360c6c0fa8a7b063607d42b0431b863601ac039851b15090c6e0f4831b0ac3146c4ef81e900b215442e885930a9a177c2cc8545102a1fa42b08a85104614c60df834114ca296218dc51b0262201c4ef80590aa217442c9854d0bbe166440a856110450a360758a8f01d61cbc146807100d601cc53f89eb06350a3611980410e5e0f7c0f580eb13be046c02c85510ba215a44068a91051a0c2c539428d93be046c1ef81eb00b215442e885930a6210b414645318f4e14c43d24a918f5606543eb480d8082277c08d82330e5e0f7c0f580590aa217442b485930a9a177c2cc80eb0262201c406813109ee15843f6c7ff04fe0a2c3f6480d901a29ce0f58a150f6528064f587fe8e5f010407582330236095428d872f00d601cc542472f8f7205540f489df00b215342a785510bbe17842e885990ae2164c0d48a010fd206fc152872f063a0c42500c81513be04c42b08823100f0d0404480668ac30b841eb82d106a20a7c18a8310846701042b0823314821f043cdc9eb050108ce0758a8f046601042b083df01d604c427b8a730f3629e40f281ef04fe1e8414587a48f3713dc0dc801706220c540ac81b50376277c08d80590a9a177c2a28a59063a1e6a1efc7fd100d08ce2b080eb0082277c08d87cb0f3a1f040f783df14e6280411943df951e03aa119c55f07be1d2411987be8ac303ac2b08a8f80ca298a53dc07100e60c6e38f831b0fbd1586075804114e61584520851b0f9529ce098806900e201ac0398a7b00ce0d043ef8a550e551586020827314f203ac4ef811b00b215342ef85450a36158252cc01b008d1e6e38c81910e2d158627b87cb036a06e40dd801702b20c443cd8315063a007c023872e81d70ea40758a73075201042b04a4b898212d42b3c24b0192090a075c0410752206c4ef811b0ace1f140f5851b100203ac02c85510ba2157c5258a5881d701c40754a8d80be085a2b3c3a90acd29ce400820103ee1ca252cc13109ee1ebc28d880114b209fa2b3c4f70acd29660ca87ef05161f6a2b0c51b1035010652c804114e62884020856114e707e410187e1032a1ed24ffc32d054227ce17082d28ac3010440c881d101e2a3c4028a710f9215844f989fe8ac30b84020881905420cb42b08a8c8ff30a2c3fc456190320cb403985930b2a17442e585510ac201640f387b5149708f45258a72951f010440782e105420cb4039811914e21f240f480590aa217442c98a8d85a62a0e212849494e313dc5208a1783721ed40ac81910f291c7e038806b0e3d0106020820303f201941d48a630e531f6c38ac1950f5d0106510849900821c541d4811b06560d244008a8d102e29cc03980910a66077c07547158752126427b83490f8a159e520871481d727ac3ed4041944203ac53881e9151e010424c428d866203b617082d680830ea440b807302360cc402c85510ba2164c2a785e10ae2159c2a685df0b3214ec02f880905c20a340d4804101da000401c428d82a600240aa82d314c21eba020c0fb03760104017804c8083205c198872900820f5c1a840eb81d203ac541828d040a285c402428d942e201414687f89507296454183a91002081414687ee942f13dc12a87c9148207fc54581b90f6a20640a9815903da1e5400f8a171442207250bc073065a01642a785e10a5e285c4074a8f86921262546c80104661fba545c4f7151307fc0dc801706920c4a541c25514e30ea452c84f70f8a29040ff871494df07fc24c4a598692298a38ac1b90f5e05640c8878c826301840318123026201ac0398a6f0e2a1dc418d849914b129be5378129024e04c4039806b14fe2a245388a8295132a1428d8a878e5a0c6c40e4a858e5e0c6c4114a839036146c40c4a7194e22904098806b00e604a453d8a6f075211c44144a7f900a200c39283a914fd29ee3e4871b0f8e0ea418d87c494ef000c01c4a7394e61d6253ac51b101d173e3f28a74826304c45378a711482049c2e74a758f8207ac40345cf8f82201c2e78a6b88e22002098c0610262049413984c1096a26ac1224a65862a0c3a52cca711482048c522ca1f0ee91f960f48a648aab28d41aa413384621fe2098ca710246045403180610aaa1d9409987d3026204d4140874d0fc2127452f8091084a1f943eb82e706761d4605c857593920b5a099c55500c601840998575148904ce2aa87d714e229042aa87bd03d2045402c85510ba2164c03181330fca0b9c3a882d3053e0a8452c475180c60184212842714d504ce2a885d10abe048c2aa876514e2)) (q (ReplayFast.packedGroup 6 0x1dc43ba8807143d0956076828d00ca002409884f7068609541a38771102e03e4238801303721f1a146c0eb01da0194098828d100e208c28d881c851b03ac26084b5051a0c264f1824a851b00243ba87610ad2287a076c32b01d6002409884f700e603b4146833907aa29043f2830887ab0024076828d067203ac53c8724851b0194146834707aa15c2392c073065604c427b83098612278c07c808b0e4714cc3a9430980121db2076c06501d604c427b830913c603e4009809503721f9438c818d084a03b41a387170e370b84039832b04661cfc00e89e081db03ac184871909ee04c407c801300ca06342128009067213dc0328131061203e400981b90fca01cc19580590aa217442c980ec8e33278c5124717823a1d743aa859b88e21d22296c0590a5a1532184c0090eea166c5208a1f068e0c222cdc0090eea1d842cd8a1f068e15522cdc0090ad329440c8875e8aab00243ba83098a361dca075c59b054607e409880eb10061554004876b0e7a0cac1a4880106121ffa2aac08500cd03ae0fc859b054603ac24c42a3801204c403580730e5627d43b840eb80120d2c19c8349065603ac0f4859b03f204c427b80590aa217442af85690aaa1dc44f180f905461d5a2b4c009026213dc3b689e301f20a8c3a94555801204c427b83050ede278c07c87550547022c05f40eb8b3607e409882a30ad229043e380eb0aaa199e04287268aab00243b184f7026203e404a8733003a0d242aa857106130c24170803905a219662c7853a8b370d145294501801204c427b876b0a021f022b4ca53054607e40048349069615a42b88555067207b42cd42a380d601cc151459b865607e402c85510ba2164c54187ce8ae3002409884f70eda14043e14569801204c427b87610a021e722aac009026213dc3b787c50a031c8c07c4339823a04843ac89e30ee50c1654182338a6e27fa08cc0c9049503ae195832f065a298c40440e583e6019a004c00901d603940388073023227ac2b440e5801204c407283e2835300e400182d08233269440140e980f61c9a072c0eb00120d2c07287ff01d21f5c14081950f5503a6098806509ee03ac3f680e581d600241a5834301ca200c07487df050206543d940e98262019427b80eb00120d0c072880304fe0a2c3f940e581d600241a583df068e03940748119050229aa08cc009069603a407583df01ca0d1c238872881d303ac00480e5068e019409884f701d2200413f828b0fdd03a6004834b01d611c41ef40e580120d2c07580e501d2290414087c081d300241a580e501d60f7c1a3832b097a12d422080e7023203a424884f70ccd046611981e503de1e82073c7bd032a1e72072c0eb01ca29044fd87c081cb03ac004834b07be0d1c1a184bd096a1104072811901ce06a419c89eb0f8106a607589eb0e49039e28084ff007e0c5c19480e6823313dc18240e789ee124432c40e581d600241958065026213dc07480e70352046407283390f8209fc14587be81cb03ac004834b07be0d1c195871b01ca1c620d4c0eb00120d2c1ef834706561f143d780e583de039208cc01b062e01142a385e10b3606a2075c00901d601ac039871700e215a42aa811914d215c2393c1f500cd0466004834702311c5e4d2872a8ae3294c4d2881708e2208a2b4c9a50fbd15564d282a38e560ce43e3411981d601cc035807100120d0c12a88170fbe1cac19c84710f8d03ae004813113da002409880eb06560f8a075c0eb02320a8c1eac47110110a8e08c800902620f8c146c34b10290466004813107c603ac0f4811900b20a3423885510ba2164c2a685df0b3200241ea8343102e0b8424882d306a60a8c4cd454580be019410a43059412199a146c009060a0a3440d853186960c6e1018498860b0c141468728860b0024146881b053f0d2c529428d81d607a408c80590a9a177c2cc8009051a0c1c0d4428d82620f8c12ac3430696208a0d4c2e1146a0d42075c00901d604c44f640eb801203ac2ab81a903e2046400480590a9a177c2cc825514821f0c520828d02620f8a146c3430f8e0b842aa4255835207c408c800904aa039454881f1023208ce394813104661e84146806507c50a3627b81b902b21de2119c0590aa217442c98131085a27fc1f1834302a706543ef40e580b213dc0f98a51067206d40dc81bb02a60394404854f0bc214bc2a685df0a8a1e24393801f0465039602c854f0bc214bc2a685df0a8a0a3400f81910f5e1c6415080e4851b153c2f0852f0a9a177c2a2878d0e2e0a8400d80e581ca010a12ac1f1023201642a885d10b261f143ce87c3026210b44ff89a30f8d06a600480eb0f9629043dc81a9032a1fa20d4c7cb14821ee40c88a6c8267078c0f687a081d704c4020c34b07c5002602080eb051a0c6c0048805026614c418240098352046412a8008835301ac0398a86801320a40f58569101e0cf402c854d0aa2177c2e8853b0b261cbc14f87e1092201642a885d10b26153c2f0857105a606840cd8009104e1e540d48157083e00d40dd817c853f15a4414880f067a07ac02c854d0bbe14ec2a885d10b261cbc2cc813103ea201c40e829f092227ca14fc29f06220c541a9472f9052203c19e87b5085a1cb653b82d2863703ac3e48a410f6a0c6c1824569901e0b84185881c863707cc538428d808203ac4148819051a) (ReplayFast.packedGroup 6 0x52409c80668e1f02bc1c4470b945e1372383c15903651c1651784e08e0301e403346ff801a05e237dc02f009d1bde018817e8deb281c2c846f193960cda376c4cd02fd1bae012804e81e304ac04d80f08dcf020401489ac87e308540328364864b0f4428c429b85520b1a14ac111064a0a6c14a8518864b043c1f8821704320194025836683a30744192421183ee021414782108dc7022410b42938526146236fca4d00891b6e2d083548daf09fc13685ec8ce70ed4297466983d627f22f9c3cf0a3117b610e8264826b04d42f645ef85520b2a2f6c205137d179e10d82588bcb005c0bf45e1802e0b222efc20509350c96192805086c7157433342a985520a9c2644249810e0d8a120c241097609222ecc033137108ce19a8232866f0cdc3e742e388860b8a2e8c4f710b5173604289b28b9719a433945c9865e27ca174c2eb05d117062ec85c08b8b179c2f245bb8ba217122d5c5d10b5516362ef8a808b1716342c5457f8b1a15fa2dbc5bb0b6d16962dd85a48b8f17342e445c38b9a170a2d7c5f30b8d16162c285ae8b4316142d045ad8b9616b2005c5e1001513ee2f784fa8bd717b427d45e58bca13ea2f4c5eb09f514be2f484fa801714bc0054667812227da2e7c4cb1375108e266842284c313dc13044ef899613ba1c4c4cf071113c626584f089eb132c27a44f3899613ca133c4f704cd098e27b826284bf13dc12f459b860603aa2ccc027135d164e004870e8ae70024383457180121c122b4c0090e01158600486fe8abf002437d455780121bc22aac0090dd9154600486ea8a9f0024373454d80121b7a2a3c0090dad14c600486e28a030024385449d891214621efc5cd0ae50f7624681d482630fb41ed40eb93d601660988059098212d44f18244808701b40e18023008501661ee81310012036437f86f7024627a407f80fb13ea278c00486f10dbe283c36b86db03c6047401083df0086151c2f0854f01d601643808337134a1c1a1efc009037606fc4eb86ec87bb04c44f184c1096a091414b8a4687ab076403d821686730054166431b80121bd2184c171132904c626084b50612292c520831b00121bfc098870e863700241018a1d07b90c26063830581b20912151c1f504290a3609280668503005c16641b582ae05fa0a9c0c10145051e0ff849c8267009c01e4131801211c437640ed8a0613fc27b89f1036903ae1968a1081cf280c02340bf83f2085a004c0bf13d600240738133017d002605f80e7026229040a9828d13ea27bc004864713ce1df2004c0e7017e0a34140813102a608044f484f704fe051c033834b047a00243a6811f0fc1039e05f813109ee039c07689e301f2005418980651415002605f800901d60a34099c309050103ae004813109ee03b407c8015062601940994009817e002407589eb0545002605f80e7026213dc100827f14820c144db80bf00121d8c0ef8a38860b02fc073813109ee080413f815313d203e4045814700ce0cac02c85510ba2157c05b80bf046200243a7428d93d602fa0a9c0bf01ce08c4004876881d701c405f80091471039e07580bf01da04cc0fe8205051a1ff407384710e2904ce4f18a0b017d03b60a980eb817e002409884c1096a13dc0fb827f051628a412340bf801204c427b80eb01da1dac51589e301f20a8c0098015011604cc400831306221ffc032832b06920d041a383150372173c402811f017d04ce00480ed14561dac27b813101f2022c07582a302661e9c52087c1060a11c41ef831b0a66047c298880486370cd43ff4255862e0112099c0eb01da06543e940ed81d6002409880ed02662904182830904aa002409884f7063620543b680f9002a0c4c1a38a74863704c427b8339063603e4151801501160c4c188832b06820c5405fc0590a9a15442ef85d10b32157c1ea80bf0ead0f5617083528637002418d43398012278c18dc7650eea01c419e80590a9a15442ef85d10b32164c53180090eea0cf43b28071068215843b8430986920c6a12ac9ed067103b607680eb0266290412a89e305461c5c3f2825509ee04c407c808b13c6155c18480590aa217442af80bf0b361d72184c5330ea90a363ed87bd08e21fa2099c0eb0e32054a076c0ed063604cc3d58133032a03ac3eb413381da0c6c076828d061203ac151849903fe04cc3944309801204c41f18338854704c44fa871e82670a8419a813309ee04c407c808b13c601642a785510bc21744297855f01ce0a8c05c8746854713dc09880f9012a022c0aa800b003a065439b428d81da0c6c075815380121d9400481950ec103b60758009026213dc032832b068a0d2c151833901da278c07c8013011606e4182872301d613dc032813101da03e400981b9060a0254004834b06720d140a9818d084a10c4146430594ce29f43de428d8e3620840d087de82a703ac1a28153051a1ca20a9c1530f650a3619580eb026600241a58339068a0a8c032830481db00241a58339068a0a8c19580650eca1dbc3b8876d03c60c12075c009026213dc07580ed0ed628ac1ef80f90e7a005414681eb08e2200418987ff06560d041a382a310062014170811f13c10a36076850103e61f02076c13101da199c076813107c612d407584c10612155212ac009148903b6076825500ca03ac520828d13c6130425a824500ca26aa146c0090262))) (q (q (ReplayFast.packedGroup 6 0x1423a4c00f002e0b1a349c3b507721a4a2e8c6850ba2108a382c4cd07fe1d222bfc4fb0afe089c25187048edf0dbc3b749e188fe120431a4687890218fa342c4c508061702141c209050519f634386850cfa1ac2112c2250d7f004c1ba89e08d0f1aac34386be93d712244f582b705820ac439b815f0b8e13641128469122927ae2958262844b09b4111801901de1702111c223044a00624f4c40302d1279e0f981b293c70c1c11549e1899a13dc1118403099126be15e89af13bf11fc2408638935f1af4136822b060e0af434c478d87fa124439e87628c7711fc240863a8eab06944d7471988b613d22e3c2770ea911e6240864a87bf062421e43ab87721a5a131c4cd09121efa115c3b50bc616c42f485c707ae1c641d580e3094a128423c8539034a098a0e3c52f0bd2273c1ef822b038e00fc3c649d7874a173a143c589050d267639b8277133927561528310932b26542ea84a70fd11f5e25187d6809b00ac02649d187720ed435049cb87ae14724e2c4d9080e132242cc3d70d7d1c7e0af825e8b83099442c826084c709cc13144138b82104a2fbc21d04f6097a1cec39d071116ce1eb85b30bee1c644e880e30e3d270e26584f7043a135c2644755849a205a30bc3b50776185a206c47d0eaa10324ddc9c5081926ce2bf89b28f7f13dc3df49b9806a0b2a2fcc5f90a3b1244269851c936f0dbc39549b38946089a4d7c0e304c525c60b98970935b01e40264773895a12bc21b437f8ee60dfa38dc42305821c6a4d1c4d9048d26760af88168ffb1ff427d4993871e1ae2308c47d0c2126261a480668c6f09a410e827704c11846240847f0c6d18361c780a711290f0e1e186110c1a0efc30b461187820f1c34943c387860ef41e2861092f70e3c44ac77511291d3627b821d0e9917b607985ec92eb09f412f497187f611f44e2840e829313dc0a4496989aa11024a9c01506251cbe137872e929f07cc0dc491f802600540dc80650625179e26585250a31160613a8a2d0b02179a48bca2713aa28b21d8c5b5076124560b381590845210e42185f6921f0e44341468787221a1a095c12b013603ca44ac4e1045317542bb85a3045121a604383688fdf171429785d5139e1fbc26f486588b60ffc432486784fa0912432c4d5086d217e248868e90b71244365484989221ad233ec3930cf90ba61b783aa85c70b8c174430988a60c22008c01102fd1cbe265872e9087175c51648298b8a1754516482783e6085a342c38d071e1a12114c37d095208a2411c4d10e091d6651784e2835301cc0d446f1823e1bc2119c0730465011e0118046888b11143ac4719876a1c62410c1eb14291e8600d8a4e825f04bc079425384a61e82151c0810545074603e81d0903b01ac52c481b8012270a096c4f701ee005407a8063062604b402c47b9804a1ee240cc0650619205e10e8242902b004c006817e8f7b131c1234757804e28320aac1550f7900c601880b28dd711fc23e86a28d1b0f241c442ef89b20ffc21b42e385de0b8a344c081042d15ee13281c90ba10ba6177886505d2219a177c57b05dd125634687570d110dae03b86ea82fb05640be40e780de0ccc073415f82be0daa249c49300ca1252407c1f503192036080804e8b730edc1b7837a87d3168c2dc83e8901314744c484e0900f168c1bd480586ea1322401c31906c920064ae894f08e2247a087c10f0a311ffe18e804e8533271c05e40478386011a149c29905251ff62bf822c8ff30b844a9459b85d625022bdc2e505c20b9c4bd44158af610522b0c59b0ac11fbe251822885df0bbc17582ed12e10bbe4b482ef12d91f2e1ff8422887f1f2c421443b887e12dc21d47ed89a214721c0c381074d1fa62bb82268fcb16fc0b9848508291bd637a80448a4f135c12785268fc30b8416f88688fbf0b844a247db891614623ebc57b044d1f4e3e98915121e109c48b47d38fa625cc21489748fa710ac21689808f9f2514216895c8f97063c42447c9832a064447247c787fe10f23e2c195124906a62a0859505c206a23e1c1b9036608743e0c26b04c11efe136899c8f7b079c0c247b980ee00f22dac5c70b691cde13487368f6b13dc13485188f6714a442f440d87f610323bac4a109461dd23d7c4a508250eae1da83d707551eae138848d0096075a3d3c2ad0576006219cc00d0671149e29384f08f43149c1cf84f28f3b0e8c279479b838622523cac3d3065115ee2e1857a8f1b029408947898baa1df62bb8a228ef30efc297477586fa1dce114857f0b4d1dc62f485c308191dbe1eb83ac8edb006c01c8a4d14b11cae395837a8ed707ec0af818c8ed307d44ed4765805e01422f8c481092217c20b2c16502ce13223b1c4d30a3d1d8609380668ebf02143aec12900cd12ae0f9821484af095c255475988a21a3a3abc44b088a1a2a3aac99309bd17be01a85ee8ea7021c03c888081230234048886e8e9f00d400c474d880a1d2626c84c88e8f017c02e84988e7f0cf421382d28e7b11d413981a504bd086624f851c8427086402e82128e6f09dc399c21d04bd0fe61fc840e8e5f149c28c42cf8696126a162c2c500220b3a395c5a50bd51ca629483f68e4b17a42e384788e47130c2118035054e0b1a38fc27304c11c6e20180188e330f5c1d7471789a213820fec1fd04fd1c5620184010031052613585188273) (ReplayFast.packedGroup 6 0x1da40ec45378a6614dc23ac00705a1064e0c988f11212064442a419388ea06640c9883888eb236c0cf88408827104c23a48358326066441e443f887e20fc46c8835087e20fc46c8836907f10fc0ce819f032620fa41ac197106913c626b84f0932b094412049918102263e014803c92d7003c00b82ca90c7218c173896a89331264177498b83d214ca4bec48d133d23660cc81a1033e236238dc4890e3525ee23f83c70b8925c627c82188c0b0efc1e38604923b0d2418648e783b201ec02741cf899a073a3f4c709103e0b8440844a781960912208c7e9094e104223bc8e708ee132c3634477871e11da48dc07300e21f7248ac727087123ee04680ba8db700e436d85428bcb00d42f282ca839f073c0bd48e7899e1aba471c4cd099611aa32cc6590f3505ce242817291bb0c741664077860201dc465c3230df51bd6037879b062e1bd2252c47d137511de35e8145014e187203bc07d00ee0c021d8c4d904950eb61d6830708ee12941d843ad88fe0c1c1dc83ac8613133c138832482e705cc18445e1801e178241dc48b084510fe465843f1075232e4658195032223a2465c8dd033623ea08bc1170236232a028c02500a111ce25c847291c307fc0dc4897878a171244ac895089a114c36748958da21124369445588aa1b42448c01f007106c60b281b08a6304b4298484385420cd41694809803600e23f6c3ff08b6108a3ebc08114750fd60fc8a8d07e90c263eb849f06111f5e4ca84de8503029c1e28894830300d414081808f9306240bc47c3885a10a44a341118246021c3c1410f8222043a3cec12713c91e6e19a82a105a11e3604d812e877b0ef44bd470f87a21c3a1cec3d1015e0e723c4c841085a212a30bc1ff02ca1f0a0d4c32f035101b61db8616808f01b402346ab89161aaa3b7c4d70a4a09443ce429580fa0a523aac20f041a019a297c3b90a5d1cf60538a268e4b00cc163471f87361a3237fc1db03b208340dc44bb8182091a051c4b90976028a028c07700a110062118401058d1afe1db89b68d6b131425b82448d6710d426446b189b210f2355c40302ea108a353c9150371060e2ab81830a8d096e10d825a8d370ed41dc86568d0b246c3cd88e08aab155448e889b0382239a2aac555037a070c44b4555912206fc471425b84ea096a0c1c1830c8e06fc2aa464980261bfa31ec2a5003118ee4288929032a2412319c2010319184613a82848bd7136425084c88bc7007401c43cd879a20e43e488da8b6f05bc51145b580ba016c13f45b192e61f844be44a1843e16c21e6c4a1079916c611080188b5f080c0c643fd89a20ff229cc4d11011128e1eb86aa8943066c0c7884088eb21544968195121111ce263824284b309d412c43cd91f21f244234099879a179a04bc09701321322223c12704fd104e20988f90332211a20ac7891459104e0cb81a11081103e42187ec87f7105411343af888e1b4a1aec3070d350d660a280a482cf0d741ac8066814b0294360821d02cd0eb623985b5075d0c263eb840e82cf059c130c47d04330fec268830882cf18440b38219076a09b41eb826108fa0e4c13681c70c5a0ad44f1863284c3134423e81730a7214bc2f58273139e16dc130822701c612a41d6421982ce11f41da8822838f0e3c31e4167876a059c1e8847508fa09b429785e30b620f5c25081a5038e038c324898f02e6129420941c78b8a17d4136826104e614840e3864882cf11d405286d108ea1b3423a8649043a11d423e863b077a178c2d785b10b8a17d4136878d13c6128c35382190ede12844b884d9091e038c0af84430872059c2e044a38c7611f41de85e30b62128c071876e894718ec23e83bd04da09940d2826104e60f4c1eb8539038f128c0e3463b88ea1ada308c4750d99148e10e871f102d11d623a86bc89c30edc3594475814a11d4308826d13c61a62250c3d7076a097c132827301c614e4250898e88eb02942fc84e084330f5c2e284750bea086223ac3d7076a17142f185f50b6216bc291876f08ea09cc3aa45f9890211f432644e189c2038c1e983d7076a26641da876f131e1abc1b685f889c30294360847d04da132c10e84d704a213841cf84f508860ed44dd41c782e6071a2fcc0af073e0e22289c25109e5138627b85c104ca004c00b837502c90ff64c584e0871b0d1c1874225871a1a0a052c5f9044a1af41fe80a4844b029426a83ff135e09b44e182250c7603bc28983ff138613544d787230a0e13c612884f0844b0b0415882248ca3094427a45f9814a116c35e83fd935e09b410e83fd01c61a1435843fd87fa13e434384810ede0f5c32885b70bf10ff61fe83bd0bd616dc3b743fd876a18fc2f185af07fa1ad2358c26d043a17044e186a18026005c1ba463b843a135c2e085f1802e1afa2e8c51d0d95144e156837486df017c1f042e9868e0c32115c02f022502964f580a5135e1a4c115836f0a2618ec2f585b70d360c1c17445138d4221644cd422b935e1ac20aec15913cd02964f5822b014a26bc34989df071e26da052c21d135e1a4c4f085eb0b6e0dbc1368697060e26440718265034a1c9424f84a704da1704007852f0bae137c0ae8443014a144c2e843fd8be212441fe873c845727c44f689af0c620c1c136822a93e326bc34a49ed935e1aca349c3b70d2518c623f84810c61144e289811300f2)) (q (ReplayFast.packedGroup 6 0x8040b043e383c210e21d7c21b07f50e0601f81bf0d09004e00980170e921c6c16542d18a521ed202ac5910a7a0b4402a803886cb025409180f2809f01e4015c02b009d00de01b836508a2112c3674365875e1b421a1c343123223d40c8886a868720d4422819f11bd0cde31b873704ee026c3b5824a864b0e9426b84f485a7030c10e88668517080c4c4425d868e1d7211bc5070a2a0a720f9c3d70d7907b61eb86ca83d712e4263824483c709b427b84cf0649078626284b704850496102876081730c744ea4037892a1114348400580f6072c2554001817221dc00081e310f607840924001800221f401b832f0ea500060008005024b26dc4394005806e2364416819502490006000800510e5001e1f6823e800b00143a98036800b00dc00287130e22001c43b8879045e08dc0f489cf10e107a60ab874e8003278c436887b023a00dc03488d9105a065443b808911021634299853b00022782092c08510ed02e60428037824a00dc05c415580320ab40bf403790fa2364416803704062224092887901ba07a201bc12503d6236441680370e261c440f688810f0621fc43e8335054206840cd888702aa21c443c888913b608c411a822f046e0794212842f10f621b4264811d13fa27e4169833705b60b94442888307d613b41c041ed824a236441681ed0342221a0f6c12511b220b401b887d03da1094218888903ca21e4118823510f621b428d811d110a08cc43f834700cd07b609288d9105a276c0cd8870824b21dc0f6888705160d0c0f982f306ca0494190825c83e707b44438343051607cc43f82f3100507ce0f6834302aa222410b81f308e221d21a1c87d11020cbc46e828b006e1c9c439834307c621d410b80bf10f207dc444887b13562794509882087c700dc0724343852e21e2145c06513d9001e46c8007105909763898711052621e20f6c8d9105a001438987110332067c439887110f2055c11b81ec82c305840c641ed845e1d3a003c879046a08c4436800710f507a619e81e503d602e444182e5046221ec11a886d023a14da0aac15510ee0d1401b88d9010e20b40ca88730406019a0aac887068a1c4c388808903f20bcc1b2812510f202243718293091a0852092c36507960da200fc0890ad9001600a887d000a0cac0f64005800a222412e887302aa221446c829f105a065443b4005800a0554442812510ee278c436825d10e607a400f887d085a0a2a092c25d017326bc439400584ba21cc43e89e310da007c05c8343111210b4002887b03ee26bc43b40b984ba21cc43e89e310da022c02981eb10ee07e40f980b9111221d42b1842d02490d0e4f1886d003e022c102887b023a14ca12ec34303ea21dc0f589e310da080443d811d04b90d0e4f1886d02aa22140f4801f011614cc08e89f2847f0d1c1ed41e9806e01a446e8067068622020aac15510e6004c0f481eb10ee07d453083e283d3022c4f1886d023e08fa0aac9af10ee21f40f48889085a05544f1886d023e15aa0aac9e310da022c0f9887502aa2862145c00510f621e41458a3c83d326bc43b89e310da047c00f808b03f207a4299456b803e022c29983e390fa278c436808b006e01a446e806711020d0c1a088850de221fa12ec08b047f007c29941558ad605520f6c335062621fa0f4c03700d2237403383451101079e0dc87c10365007e0f3801f1402222200fc08b03d20d141a58349110221f4442887f133e007c4368a1913921e6a00fc1e70e261c4404d809d047e08f443d8617003d07a60f381dd002607b40dc887503d227ca0f6c1dd03ce005400680130e261c4411181ed031a10cc35941ed802a00dc050831310de21fc1d483e31109079e0ee803710e607bc44481e70e8e019a0f3c87303ce21d40ee8013037207bc444834910fe0d2c44281e710ea07b443d825d075221ba00fc1e910e9001e08e88dd003e279c29d853f0b1e157405b800710fa0cbc2e489e5084a26624f3c8dd13c300e4170887c803f04740018001003e02dc43885650ed2165c21285c910f926ae43d811d019221b22b6c1f9143511d623a8a18824b15b40aa40379356220401b833113f502462d08350806f26ac44088dd006e21cc08a81250246049c048886c91bb01cc46e409190f602440f68532935727dc01b887300c2065443b89ab10f126a60b281b883d701c446e403791b20454030882d006e276c3b5887113ea21d40cd89e1111207ac43b886d14061b8c44089e700e6048c0488532806f00dc092886c806f26a44438431111221f419e80371059280e416887903360a5c43b403790fa22242128115017a15942cb82d705b200dc0038533140307c44f949a9905a016c03081a110f226a443b49fb825222124fbc9a7105927d6438819f14be221a4f9c9b710f527c608e89e493db26a443c49eb84761324154809d0cde0dd20c2c2a105a5001608e89fd0a66284c002818493cf0cbc43e4299853216521f5c2e105ca22041f5888293cb07a44fe49e3819221e24f0c19110f208d4439474f85521d3a4e7c07f033620b24ddc07506a9267e17082dd133e20b24dbc23110f126be0ca88dc933f220c06f887893331dac43a48dd905a236606c8878907f13340da483d806a0b323b6c06b0ed91b6e01784cd099e1b6a41cc03301651b6e15288dc8a9701cc17586da86a7152c1a948378ed6) (ReplayFast.packedGroup 6 0x136426684430e920b1c39183a70cfa1f1c01d85710e0a17644f5822f01c1018e02f806302a110160f5816086df016c1b741838ac2060a201c4cf0cde17aa1fec05904620c6a15fc3cf057e0e2415780ac857f0afc33743e3880e130c20280ad07110f5e0ea87bf03ad0f5622986c086d713640fb81f907c50cae11084ba861b0624358430987ae19fa0adc1d702b61efa0dbc165036d04ae095824a860b01744d84299917a22dc0cd88308517128412341df84e2077a115c3d503a9082e261844083cf123439741df891a012c0ec41dd88d2108a0e6c085104d071e0448726837b063c37441b589160c220c2c271009612340ed417f91d610b4479415587920fda09ac033045503c62e380f0824f135c276412580fe263a091c40302ae108a08bc1c70c85045618b881c81eb1fec066c0cd08a6115c34540cd88aa1a4205ec1bd111d02d616582c709121f2a01dc03b0265028e08f82990d65015e104865280a7015c30c404189fe29040eb403b85f6010417c82db004e055c08a803b101e063431985af064a018403281dd112a0c3415682b705721e9c25080d901a2091405a80a30a36014c08b808b017a230c066811d02aa14cc037889a819b045c0c28930817b048c07a405382ae18cc3b580270e6605e201dc11502ae009c0da82ad056e12840bc803b039a0dac28d818b09b20c1409381430dad00ee06c80cd00a6077c0ab82fb036a1e9c045802702fe0ab415b891d094210cc26c8425022a00ec4d3883f048a04d43f986cb017a10d449b89330de224ea066c05303be009c0ab89a705f600ec0bf81b5055a12840bc8421056e2474219883f040e075c52086cb0316055c0f38231026a02de4a589550752235202bc3b7078e1a52029c1df05f60c940da82b902ae010401d811509b2009c0bf82ad0f4e12840bc808b08420adc48e840b0866123c21282db107e036406880cd048a09cc09a8125024e0cac21a80530d8e187409183fc80a7075c47086370376123c07d815107ca02dc02b80530416234449383a91255082e4dd859d0b3e16ec29a8459041613441428587130e147a05bc28b137616742a980b71166227c07e888a886b15ec306428b917a1d4449241df85f606d40ab89a705f200ec08a84d9004e05fc15684a102f2142c28b827104de03640ef425588fe184a0efc245026a0fdc093815082ff055c177817e830b230c49e8155823a01d4296889d062e2532091c1450f79045e1978333065a259a05ac2fb016a028a08ac157004e05fc06087a6817b269c06380d9118102d616d89a70082045405a88a1115a02f43a08027107e055c0bf841b0d9502f60ab86330b5e22ac458811d084e0cf42ba80bc822b055c013817f0f4e027c20d8757016a269c16d883f00760364066818d00ca0c34460894111f615942cb879b1295033609182b70a36136417786cb048a0a2c07589ee817719d42298678816b055c01380cc8083269c05a804101762322066c09b02a902ee4d380cd12ad0106013815702fe11c40ab85af0866109421a874310060b6c06880b501760cbc013883f056e010452086cb13d6228c46388bf116a061403a8591140e045444681cd00a1045601080fd04a90106156847102ae16bc2198743100602d405d8027107e1e9c020823d013a01642f540418b5e10cc212832f05b61d6c46388bf11761b2c0c2807503be22d44fc89fd022a010408b4471900602d401381570ffa1dac0bf87a70182231c46684711175200e4018808861b0a941864809854a055c01387fd031a01940bf830d856e0c32401c761056e06d23a1c157004e1da40bf87fd055a0adc48e802702ae05fc15687690ffa10cc0fa883f0d120a5c14780c701d607ac2f540bb918a03344a340b581a2269c16d802702ae02d4457896d11f605fc2b282ad056e165c3cd89790ec20bbc40c818c816b0b6c0ab8027016a203c3b5818d0c6616bc032817f055a0adc3d3830d011602ec4bb8935124225841998075023a262a05dc0bb065e15942a985970f36248c49c896300ea27c205ac2db084a02d43a185650b2e200a3a1c7fd08660344013883f02ae199c0bf88fb0e861b2c45240b58ffa10cc013883f02ae01fc06c80b502fd1b2e15687a7014217aa05ac2b7055a204c26c80b5123a1b2c3d385eb12ca0914050813511ae0ea44b94803865e0b5a3fec2ef03691f6e013817e836b009c0da473384d61cca3e1c6e300ca1d8a3dfc02d02fd1ef64c186c687830f1405387fc877f0efc30983c10d3d0da602d806306d117ce26785f28f6b09a412f479d92be1f0c4844783806a06d23b1c08906d11d861a4830e8ebb0adc234413380fe04ca22ec45d0f951d4e23f86948e2711fc32d43af82e20eba388c1eb0402144a32bc6570782180a1dfc3bf078e187a37fc9870ec50fae26283ea8d9708843d340b1814e181a056c0ad0162006219bc221066d1ace19d82d6864b0944192418393de060a30bc06b101118360fb879c809f042c027436581fe0d922c6c07d119515b613786fe8ad7087c4e24563878a183229bc0790df5146e03c880c852307d43af428985120a4428c41ff83fe1c1a289c4b90f79125624a80a489db0e7c2894495891a1efa228c251085d112e0c48168888b12340a44439899a1f6a217c45f13ad0fee24886d287db0d141b4424987e609221f5c245048e)))) (q (q (q (ReplayFast.packedGroup 6 0x76c09583ff05860acc22586fa82a309a426d81dd049a133411b85150a060542144c3bf105108de078814d046e09cc0f78292846f09a426d81dd049a133411b829d09fa054616182b302a20ffc0dbc1b70416100a0a8c469084610d40a841dd8276093427b821d0c6e07744c2870484d3136c078814d0cf90836245820f131e08340ec824b08d21a9a114c20b024503c60a180f0837308a43a9412d907609340f040f1825a03c422c820f0df6263c0dc824b891609bc0ec83ff09b2133416182b3043e12842b68a3713aa15840b28383051106e622c848b04de03c4096820f0df6076410684d90e9221840dc8637049a0b4c07940f1825a136c0788459091609bc107820d08d21bec161883b0d56076425b81b9066e1c52078c12d09b615d4245826f041a09a423481d9106e20ec35384c5096e09dc31b80f1049515d64ef80510ae7014c3ac456589b21d2416382a70e9a28dc4708440825b050c2b283ff099a1164245826f03aa076c37d802f025a0acc225c21f146e13643a38440843f13dc0d78402825b1d24163812d054e1d32105c21f089506de26c815f132e082c0db45658286136c22c812b891609bc0ea812b0ac911660a684d113be014422c4401899a108c25e851884d311a40178400825704ac25b84691075077613482770a4608dc25b81dc8acb11a4355812c82a30544211412b8e6e06bc245826904ee0874086812a85270efc0f98a0485130a2414982428aab05bc20a452f876a14ba2a6c9df0c961de431c452f8a5e18d226ec0a704531dd411484dc890f0e4c34143c191da21440cd892883df0f04243854c81cf07bc07345538b7218c429786948a9b192c1c9862e830f1dac0c3822a825704ac3e0412d8ada04b40dc45398312112c4d18473018607f21c8c3910b7114d630286568a3f147c313452d81a20c0202bc0570cf1147e243865a8a370ae4234451782ce26f2154c2a910090ede48786ae85c70edc17144ed877613b227fc65d071e1982276c3b70bf913861da84e0897701840d9897488e311c432944b180c621a2241c4830da1128e2f4872b0b861eba24cc86305da1f8442e448389061aa2244c8e703a90f561db83d4890b0e7c1c4850909e511ee29284f288e312143684459877e1c2a22ac015059510e621c845488a7114c42043c987921eca22bc457085210ac4a4445791fe109c485445592861fe4428445391fe0b84481444d80660b2a0aec8db1126070447b401b83920572000c01d003600021f8c08907e110e621c884f05ba212a21cc2e50b350d3e1a786a888671f7c4aa4421810e0d9a205c3bb0c1d0ff61dc83bb0bf50f7e1dc83bb0c050f561dd8608878319ec1c98696875b0e4c35d43818f721b9c0ed41df8412191a0c2c185039a077a1bfc1d9129e076a1b5c4810c510d7e0fa836a86570ac438d40418a060102188c2070701004e0078012861b0ee41d642ef8912108a171c3bb0c290aee283850b03a90ab61e38620854711fc34c423b93261ab210ac3c5014e0dfa0c6c4db0cf905e61dd83b90c2504363b5810c80a70edc0294153813a091209ec47f0d49048e159845880db122c3d9405187aa04f402882b900d901461ea813d00a2048c21082148247110c15982c3024602b633780ac827b054c1ea818d091610841ea845700a2110c34183a102f2053409e80d9042610fc0c5835f060106360c686af07aa110c3e58051056e05ac34c847f0782051430e422f8baa168c2dc418d88ae1a0a0bcc4430f96145427f83ff1076136426682bb055a17ac250830d0f4e030419580a10e2207ac0af8265029a111a028c05102a71134362412d80ba1bea086c18d03ea0752051c05d00ca0d9a036c457089a1a3a028c3d500da0ae41ea806d13060aec15682b707fe1364266844301460be421987c7084620ec0c4818b054611ec27f81b300a217ac2aa869306da1cac31f40a387aa028c22184d90f8d028e1ea806d056e0ffc26682bb055a062434983d90032030416d842508860bbc051848f0bd60db40a9406d87aa0ffc26c844302f21aac41d806d05660af421e845900760c441fe406d89b60e9c33e817907aa110c1ff883b02ee122c26c84cd00da0ac409687c704e200ec2b8829b045e04340a1852b087101b626d83a70cfa0f5422183ff02f220ec0bb86ab09b2133421e8019058e128401d840b0ae209342f5852b06da12c403682ef091e054a10ac3ff09b2110c21184ff05860acc1ef840282f308541ea842102f108be117823b01c108561ea8179091211ec22a84db0886114c032805f042a263c3b28471002e0acc0d9867d074e0b8c2aa86bf0c5511c61ea81790912110c229805f0eca263c032821509fe11541ff84d909b610f40c4815f08b219f41d3855505c618b222cc3ff0586100a229c3d508860ffc26c843d03161262091c4d902461f1a0bcc3d508861f2c1ff803509b2114c0bc445587aa110c22a8459088611544344459856e0d9c3a382ee88ab0d1417740ad815a1c7a229c123087909f6061827d048109e612682790186090221ac0c10e2910ce01d87c688170304123803b0ae2025c07041538e2e14e42ea88070945028e2a6855f014615ca0a8c4c5096e0542099c13301c105461238245024618ca096c03507fe13642218151056610f425081890806006433780ad025a054a0a8c03507fe) (ReplayFast.packedGroup 6 0x241a02dc07900d2017c02d805d0ebe23e403f884101d603bc3b64085865a2402034c31500b6021c4818317071a240202dc8ff00be241c08a890114ca016c02e805f0e02224c04288f901de016c02e805f010e240c380889300fe210419880eb00d20d4c40e4115810e240c04288f900b6017402f8701112601fc42080eb023604542a4813393f21e6a08dc05d01dd044e06288b880f301e444940ef8376070c0df88db0e0e23da076c2dd11fd03ae043807f08a5039e0be88f681c31db402381bb037e236c0ff88f681a70cbc03983510b3a27e429f872c816b27643248374815706ec20f80b4813f162c521409b86860fd421f40238582122c01182b1056e026c19187b90ad2140434182df0abd026e281809b007a264402e80ed03ad026e25e84b50a02026c18c83130abe15a41a482df086e217c2c9409b83060162011c41f09ee026c51b80750a060c5424581bb056e0ac41c085310a9e154404f81db0a8e158401183191512206c2b485930236039a04fc4f7146e15440e5818f0aad026e281848b083e07641ee80b901d501d60a1804b07a609c4245813701361e54158809f0226061413380ef00ea247c0328228813f0ac4055832a8137050c19b82b10d5609a415880e1026e050c02583d304e2122c26680ab0226026c07780a1013e0dfc0fe830b00b20adc20d822f0992034c272813281c30ac406989a701c1034e0a283d30286012c138848b01a6044c0c28267083e03bc15b88690f86019435387aa81c30ac419d814507a6012c1388269057a02ac089809b01c20adc1d3433b82860cde20f81848657050c133818481eb11ac07a430982e205bc32742ef85620122154c4d50e31093e27d89b31461083626b824f041a15e208bc49108fa045a05ac4d907fe0ac415e82c1087a1f2405a416985de0122061c451065605a412880c2847b0b840004169865605ec0b4876f073e131c26182510a7208f415f812506c210e20b4c76f073e0cac1b984c709720944093842f0a16049406180e102f605a211ec17b04260f64184892b11de05c410441698a46029411e806302d20aa2104c2090ce90cae1cf84b90986116c21e8373098e12fc26784ef0a0e07a43f6426782ee05d400c4001800200e2111c22304cd03962858507042628fc07281d8805f00d4017837e85a72134161c853075220ca159c55d0b1e0cec23a41df83be19c20b4c40702d229bc4b442ad80ca2a32006c00d08a90aa625d80f30b810a4e26b847a85230cfc19e8944851710cc4294289868a126a13fc2211399063615e818c84fb01444c641fd83fa29240eb420984121932078c1af01e1097e3b5863304bd09a6355801902ee0caa129c2c30cdd054e0a984c8815b0acc056424b893216c211bc2bd0091009e01380cf051508be1e9849c843f0ac416084a0839b18f419441a78426033423588e8831319040538600825b0ad44e840c3824e14241cf84d709ea11941f1850b09fa141c12984cb090a131c1b98371034e030c0e6800f03121784121812d04fe087c2f682298282085c3d541cd86e6131c337874f005e076c0e681d88433135c26584050481083610e8277094d082e31283c70d5108161cf857883731b341a7869083570eb434041a7824a03820c3c27d0186111c120412d840a110203ac95301f1005e03a8071109d004600b801082330ed41dd861e822f0fe437f85bc815f012408b86a3022e01241568051015e20a208bc05100921bac0bc8a31093e1dc2078c407041502fe02486eb04321b02057c0490dd5014e23587fa8093136c078818d00a60ffc245845d009220ec05f83d1015e09c41c081450a5606d425f831b01ba0e2205fc0f1031a014c02484cd07fe0b0c15980bf00a2045c1df8154822f128426c80ad041606240d58a3d0a6e03b42f58539088e046205fc3ff05660b0c27b821f0451012608b818d07fe014c245845d01e20144266804904e20edc09640498e9213641bf802f0aca12240ea8049042e02fc0c58440825b04b42b94117831a014c245845d10c213dc10e84d907fe1334154405380a60ae407884db00a2277c0c38829022e06e42e5869b145a16042eb81a70a5d06e60a28178836f02941df418780a206341ff805313be061c27185d50aee175c26682c3056606e41cd81b70fee03642b8418780a2277c3ac811786b205e2029c18700a601440a280a5022d061e028818680a7277c0288053105106360c682b9041a08bc3498051046d0836117898283731d6434d85b70a5d063626d80f1041a08bc0c6852b03720f44245827108d210020dcc22f00a2083426884df0baa277c0dc85c4831b08bc0288693031a08da0c3c4e30baa175c2d18552821b061c086423785461d62117c1450419083e1dc865a841b0a8c02884d103df07bc2058a3083df134426f85d512f618720eec05109a208bc26f412d89f204b20b1c06502c506e62eb8577014a15342db869a81e3050c078411789fe155408b4151898612f41f540f181e20ae40a68983029a0f0c02884d102a10556151882882a31c2c096c753037204ae053825481e3050c09580f109b60544245826f041e1bec4c7814d0cfa092c106883708d209dc096415181e205440f7805105110546134812b0a5203c41c583f10a8a0554148828f052e090423980c50d1904ae0a1826909b60544245826f03aa)) (q (ReplayFast.packedGroup 6 0x864818007004201cc02740218002240447f879b0b2e150c0038003114e178c0274015800e23fc00089010006229c00a8903018e2104229801d00e600e200ac0070002240447f80c71082032c48281150055001e47f800112020a8419a88b9000e0b6400a84250925005647f800112020a8419a88b9000e0b64248890a800f000c4538595138e23ea000c015000602e444988ff0042240c03780db1082114c000853b019622e41598007120d008600a834105e200ca00ac01511260114012805b0ffe00844838905008a0054449831d0616240c07683e70d060bec484876108ae10ec0a286ba808b008448383030089008600a80211125013e063884080430d1c53440158006229c00a88cf01fa013a00ac0690606011448389a5060601a402289071082241447f82e5068e01ac481802101f61e341ed8015117101a648288ff0616240c16e88ff120a000c4538903004201bc07d80fd119e031c45c8015047e241c1f38068802b0f940348907025e00544e04069865e0acc52d404f86160082022c9051202000c4538841003a0c2c0c189028073196401c402180f20084209802111f201e44208069006a107c22987a1037606fc073402180f2114c03c804f0376210403480350006229c022808d1172022c481806f0042016c0628617062a0c5c29f8901054a18f41748159120e23dc19880eb0422242c47e81210cd101e6022800300f2229a034c003114e01a40228079811a01e2034c069009f210400188a7008a023445c89030f420bac026c0cb120901164818003114e00840268905009e0a9407680451082031430b87a1062a14f40dd855901520ddc034803503020b1c20f830080d306ec01f805b079a12ac0ae404592060134482804f01da000c4538021008a0c5403480a90ab616141c6890707ce0e5203cc0c7117101a6481804d009e0a94022831500520ddc16382fb00d2242448188ff065e013448280ed00de0d542ce85ab00a20e5a034c31503fa2412022c90311fe0cbc026890501da000c45380210089013e02689051206000c453802100b6240418b804f108201a416d898e80d3000c45380211206240437a88fe809f0bac062404d9206000c453802101b621040268901062e114c062404d81b62104481806f0006229c010803f11fe114c11e80c50a760c5447f82a503960acc03c403386320922015c58d1125000e001890311fe013448289a710820b940018903134e210407f858d112600cc30b853b0a8215742d6802b06ee02cc0498095026e22e2015c04d120a013c1f28394800723fc026890501fe016c16e80030b3a14fc03489010056224c30b810880570c74015400391fe000c048804d120a0b74197834d006603fc02783e501a22104039808506a2224c18a86170e4a0b342a083010b5a107c05783968123013448282dd065e0a9448080690b3a042402783e500e602140be835080d3013448282dd0265000e07f805b00060a9415789010df6224c18b806901222102001c37711fe013448282dd01fe013c1f2805b0122210403980d30b3a14fc2d580030c2e22441cc889311b6136c015841f056a11aa069c073009a241416e832f009e0f94042835111260c540ff409186ee23fc026890505ba0cbc02783e50d060e5417d82b50b5224242c7879b05ae24043b0845680d3013448282eb0c2e150c2d0853d140e01ac02783e506a20ccc48580e100d223e2042c0ff0b1a240c02d802b009a241402783e500e60bac042404d80b6013c07f80d710820f943d288ff0216044c4818453065e01cc1c38091062a034c1a884250b3a14fc00186171122224c46d804d064e0f2c20f81d30bce119a048c07301fe013c1f2805b0df61c9444982a50c2e24042a183170121044e1f9804e82170e8402740ff81fe042c4494085862a0c74042835081ff034402780ff119e044c08d83ef120e0ea4185890082370d8c420853b08a6185a062c61700d61b7a027c18f009e0b6c17882f5108223fc06288b902362404077879b112616542c689c7020e04da08dc84111fe24140d4811a831f031445c8903009e23fc0c982fb031e21020c9c0d50a5a013a0bec3171125042606888408007242442089f90a7e185c01c88930006104c0c985c908ae07e4519404f80b600cc47f804f02fa241204bc2dd0d05013e47f8269045e0c644808321063e013c06b8841074e025c01987a30f4a0a34483868305ce24242748519016604241d488ce851b08bc02d89b4845f035c117426981ae0d84117c4530d0506a61918319112604544804097809e003447f80330f461e940d48905074e035c4208269012e105c117426989ce08be484822985ce1a0a0d4c05b02fb1a0c172817c809f013c47f418f8352271c3338365119d013e1c38905009e240c16e8683031e0b6c1c38905009e240c1bb805b056a0e1415582fb108223fc0ff8893073a00aa0ffc6170a8216b408a8395120207f61f381cb85d2241a0c7c387009e14b20c1c33107ce152a08dc05b0305013e08d805b009e060e1a08366809f060c17a8841023623fc1c389051202045402788928307046c1b0417d807a210208dc11b11fd04de33388ce82370e1c48283230632224c48080d11082045617280ef8cb2185a075c1f906920a32043c2ed0d0501160378353008901e606588b880d30ccc198890b053e) (ReplayFast.packedGroup 6 0x37600984cd09960374235809e81bb1334265846b0e1103461798708813f1e5c001819b0fc502560cd87968117000c0cc81970ddd0226266810080f7109444a403787ae05ea018c4cd102a05ec0018511099e143423b82d50db2165437b8031138e027c33381070dc1007e26684cf054a0c641664013806a000c2668511099e14340bd80110dda0b34191809e800701ec00184cd099611ac001803701161c242cc87b90212007c00940378116000c26684cb0112119c01b89910e11022604487728117000c34184cd0996022c04a880b05da11ac40840958116000c34184cd09960b84173846b103d022e00186830996133c471807b10220b9441283f3074d022600188e280f7000c02fc4cd09960332009c50f099a133c2868709058a003400980290399000e0018a3d03ee07d425684b30acd000e14b800300ce017c379406785fe0344073405f82860a3c14b82db0a1e133425985110a0a133c286805f0f02073c0bd8815011600c439081bb01ee02543d080fd0ecd017e0a6828f052e12b4259805f094e1fd202fc4cd0996133c0b8823b0d85000e06e800300be022403d814b14c6019a026c43d1129000e00181090006037426684af095a132c44a843d0ee601341a5814d10b204543c98119806a20fa08ac4cd099605c4361404d80060374026400381ba000a026c24d009a04ec3aa4109849a1fea06ec02d00a203743fd40678a1e1334265850d0652120c26784cb0d6e132c26684cf09c21b443de81710945000e1568a3f099a12bc25684cb00ce000c44a8108809b1334265817b00990426265849307f620aa080c4cb1129034e1cf80d2813313dc04c80a48157031405585d481bb037441240eb80a200b402240bd94461c4a005c68501d602f444c40078da606e41b08469000e002a07fc4db0092035c41d40ef88f20e3c34340df829e04fc1e581670a2e09743944007800e10a4213890c816b047c299402781be009a055c4e10b890286028844f0da500e617286828013136426683ff001213dc10e84c901fe06ec08480b509b2002407f81bb0202042401684f7099a0ffc10e84c900720bbc16080ab03760db410e80c50bba162c2ea85a306ea0284132822304da09cc077837b0d5d02ae00480ff0376042426c85f109ee13341ff821d099200e41778375013a08740af81b304f60ec201cc039015603fa084c2bd001208dc0b580ff037601441ac8109022705e412741098376277a07fc00909ee13341ff84d9043a132407f8109021703c4129410981fe08dc0b58051021604240a289df07fa093a084c10b001203fc11b816b00a206dc084410b857a03fe07f814500b200b4028810b00b218fa085c0450bfd02d605a80488213277c12740ff89b2002402c802d043a03142ea84f7099a0ffc264836d01fd0406126899c81ff13842d1837b0c7d016626c83ff001200b402c8075043a13dc26684c906da03142ea85a300a20b8c1bd80ff0c2903c60ba80f081ff0114357405989b2002410e84cd09ee03fc01c829a808312043134009801200e41db80408067184433640238796008c019404183ba1abc004c2370012010415e80c50baa15dc0b58a2300a2147c0804041846e05d4004816b0246008c06285d50aee288c1ef871300a2093a004c039021208dc0ba80c502d613642ed856f00a2048c0048041040e068a020c27109160ffc08589ef03ae010402c8a8b0881042e3dc841f0a01042615e802d018a17542bb823702d6288c28f820f0afd04061ef824e80730ae401c84e109f200b402882b9056e05142b9403980720ae406285d50aee05ac11384a9056e168c2e2802d06f61d4a07fc17705820122073c0e70fe903be276828307a90266136809881db03b40e081c30f7503b63bd81bf0efd03ae342831103822392073c4770e71038604f87da81af1d7423140d389ae1942062c051145902ee1d18578817310e434140a982b6075204fca5703b5025639c873b0a31024e09489be811f017452e407982e201e2045c26f053a07243da402d811600b4028808f057a0552048c0511051022e045808f805a0144414847d0d81022e1db808b005a0144357861d014e1fbc15b82a281170514042c983005a014425286c105721a0c1c986bc80f305bc322402d80f20514016407992e20b8c1dd861b07720af4205402d805a0ed427082b5075500b608c81f309c20e2c387836d06e20dcc24384d1005a13840288079010a08dc0b58267014a1054332408593361a7203cc2bd0d7101ce0cd88ea803f28fc00f407194461992037c2b1002101b62df8171082101a625b806880d7133c1e44069895e054202dca2302d608da02bc92f11e6066c42b405588ae1e72027c19102fd01361848780808b0f1426e4039856e0122019c4cd00d900b6028840c8057215c0ca892e804b1e2442b402188da007613a827c802b1b04323801502e6014400ac65300ae05ec18481a7003a11c405d8021002a0514312820b078a0ad435b4021813e13ea00ec6d10ca619e43f285891485005609684e0801724444bf842d12d9001e489842b12dd000e02e81f91229000600380c7000e23fc420800105ca0132000c003114e007401080150002240447f82a10f461e94077879b00aa224c2cb81010a86233c2f1808f00e2002c47c816d052a236c01681d08043008400380c708a5))) (q (q (ReplayFast.packedGroup 6 0x1c00a80130159007604f8007002a004c01080b1077a1992009c4db0a5603142e9898704c20164009801d018a174c4c380510066216c0f9840e8067158c4e58622803b11fc03b813d13961a7a00ac007002a0dac01980ef0d0e0a0400e8041014a12042ff401d80a2007423685808067005405089de802b027c0288007105200cc024816b082a00541df4033800e02842704023857a1382003c05109a20514003802313be07ba011c09f056e027c003814500a228b42ea85a30d060af41c880510d0e0b8c4144007828a014451685d50aee027c2458007004601240b5803309ee019c03583b30152024c41440a980a21d4c4144033813e001c011804902d605140288a2d0baa15dc05e804902d6044a003c145000e02a401986630043014451685d50b0615dc39e821b0042182a019c09f00a228b42ee858b0baa15dc019809f015b02cc38940a9813e05140038051145a17742c585d50aee134451880a9015a0f1c019865b01670af432f403380b600ca056c60700b61862054c4d100a228c451685d50b06225c3058607122e096c00e858106f211bc12b4007813e001c0a280eb0c39024e095822c80b3024c02c40a1857a027e13086c08043008412c409b81ae05a2009c6c1000f1abc245826b09ee024c00382b900261cdc106863700d6069407182bd0135004e0bb8093012a02b410e8093012a09ac12f82530026270c20c80d2802707cc1ec84930d06122c13584f708d202842958981036a17cc00987d307f606ac09e8822813707cc04d86a907f60c3204dc1f3043a03142e985d7130e026c28e83070d49026e0f985b30ba1001e04d82b901261cdc3b5848b09ee01ac10682bd031a124c003409b8916024c04a825304d6087412f809b03b6027c05482b90f7102a628d843e813f0ae44e187b9082e10fa04dc48b013e06b4371868901360ae434181270a4a0f640f9828b09d6092a04dc48b0126027c0d68689043a0254135825f057a012415c846907f6026a04fc26b0bee08aa04ac48b04d608740ba81af13d21cdc0864093843a13dc085870481170e1422640898c9a0ebc3134003800602a2042c00302a5020e00185ee80ff000c13f407d8006058203dc003135101de001849480cf000c168405f800607a2029c00303610136001897c8097000c0874047800615aa021c003029100fe0018164806f000c28c403180061322014c35f0dc5007e34385c4802b029434d401380060ecc22283be800700540018013099a132c17d8773112a03643fd40158026269c0144003800603640094003802a007c3fd80030f9a004c26684af095a132c44a843d033a00ec3c0401f85f6004a00ac0150026007c014c0130a1e1334267850d00520b1416582a50f720ca200fc08307d9005600a87f1003e1a0c01882df0fd500c600f84cd0996014a00fc013003e019c3fd401f80260be400187cd002a004c287850507ee01fc0498203032e000200ac01305ea133426580f4802700fc00f8425002a004c00184cd0a22132c286803702f6075c02380430dd21bcc045870908d60b6c38482f70db61be438186fd054200c406486dc808714340018511099a05ec1eb800f03ae004440a84cb123606840ca87b10f6e11ac16d8425099a133c36d883d0f521eb402589ff0166165c0218730808f00fc28680030a22133400a803702f60f5c00781d70022205400f84250026132c26787dd0dde1e7c48d808b0fc611ac16d87d50db620f43ec804b13fe02cc2cb87350087150c2f1403f807e056401a86ec807f005401bc037007e1b940ca8776807f066c0de403780061bbc3bf81910f3d007e00a8003099a132c23188950e121f8c0ca87b6802b000c26684cb002a118c44a876b0e121f8c04a8003099a14442868157006d0056266804302f6005403c86e4802b007c0238043002a00fa023c013099a132c16d846b0fd10056266817b002a10c404a40158d06132c266801502f612bc256843705ee066c3c884cb099e05343de4043803e133426580430e1211ac08c82f70dca1c0c0b8802d0da1010e01f8043033604643c34043807e007c021843102320252021c03f084a004c00185110a1a04640ed86db0086066c3c740438086066c3cc404383ca066c3c58781046608c411a8785023a1d1201fc01f084a004c00187e30fba1bbc21887d50fce00fc38e87cd046208d43e8874b03e204741198046807f000c3f187dd02321dfc1708683099a144426584cf0a1a00fc0ed8015061202fc18a82f70eda0714076882903f6037c270401f8232000c00f80430ddd011e36d87d8803f06840ce81190dc9004e00f809f0342004c04f80030087067c3bf401f8026027c02680470a1e144402186fd0db60c6400f80d1022204d2023c443095e12b410184370111010e023809f00be03340428443008601f403b813906cd010e023805f0df2004c37280030dde0b6c04f84cd09961b5406880fb008615244fc807b1085034637280030dde1b540e1850d0a22076c26684cf0672132c41c80af03121b62023c05f0df20a84066808500261b9400186ef009a0b6c04f831506461b54023854913f21cfc421870d084a080c24b405f80be027a066c09f099a132c17880cc809b027c22184cd095e12b4265804c813f034406e801305e6027a042c70309960d041ab835b0dfa02141ae40d181a2) (ReplayFast.packedGroup 6 0x16400082730a4217d404a8071000e01d4011844300da006a000c09500de0004061806500e2001c03a850b09fa141c002881708e601ec0014001800e0254038800905e60002004c007012a0bec0384001817600140048019000200dc01383e080330254038800700ea008c037850b09fa141c00285df028e11cc0014001800a0254037850709fa142c003802300e201d400480210032144c04e800101760dd415a801f0056011c0f680388033025403f8003007e102400c8015005d00860198006801302ec04a80c107c2001c01180a9008a01c403a8009000a000401687cf004a0f9c0278191002200d4250824304e60082016c09500e2001c03a80230d9e081c0038023012a01c4221808b00da0a1a003c09500de02ec01680068067001420983cd00ea0042016c0bd010202e2002c033000a030406180e8800b00cc002809500de142c2838071017601540164005812a01c405d876b000a02140034033812a02ec03780710012141c28580330ed6021400380c1018602ac0e38040806707640eb803b0182030c0e38769008a021401940818186020202ac075000d011e000802b004a10b43e24039891e0c0c00380231256011c01c8000808f065c0ca895b05f6214a01cc76b1001007e0038023003e00e402a836f01ae011c4a840558926257201cc00700461244362401f8012007c4938055008a0d04210401f800e008c00f80090d8a033401c804500ab0f9c35e40398046028c14480390002015421682fd005500e63b589db012a0aec037401f800e007c02282f3015d008e04280a0803f002435e83e707b22512003c125003e02e4004836100460af40038465128e00e442a402380461aba00fc31b0012024c05f80a100de141c2858033008a0d8400f832303b6025c425807380e6249204bc039019a211a00fc011006a0b2400f817a8013036405f80c7001201144d38096803f007c2f240978c761e0c1e04009812601bc28585070142021405f809712521ee400488ed03b605c406240c781b20284042809300de030c05e8045012e020604085990f72031a04bc0971285036636284930922256206bc037059d025e04b804310a1034e1238241043a02c2068c09500e100ce01980971095008e11286bc803f008c00f400d801a007a024c04902c5033602481de8193012425840c780920392062c0490411030e02482ac8183012451f40bf8552007a05ec0490f8502ee149801e816f086400f40638092018a059c049060902c60248446815f0c9400f40ad932a007a055c0490fad02a602483f4814f01242da40a59386007a050c5cf003d027e02485cc81370e9400f40998746007a04ac4d7003d024e26a801e8123012410b408b809219da043c45b003d021622f801e81070124109407588c2007a038c4f5003d01be279801e80d70124314406789d2007a030c251003d011600f876f008a007c3b781f280bf007c01d800d08b61792004c00902f5012e193804a80b70e7c00f4049803e016c02f8049017613842bc838b00ce15f42d286af00c20df2033c01f00b60834513866280c3007c2bc838b0952085202fc1430c39016e0a180490c3a029c357405989a61b12028c82f008622a2024c205003d008601086c8808f00dc12e404587b2255201bc06113a5008e1e7848d006e13a40118047057d008e1e781e708be116c011402d87ae055c15d4029816e0b4c021894511a60ea449f4023805a030a006c25106361dbc26b852701a600344a3804506c200a43e1892d009223c4028821f0836104c02f89dd004501260cd8854805309440068855128e01143b7836101a6149c024805111e200a40cd892c80a301bc4dc404989ae219402487c6801b09440068045109609440438940801b1dbc1288527001a212c02c80650dc6014202cc76300a30684492400d8ede13c412883691342141c0698229001a1b14213842b10ae00041018288801b0d8418c884d06d2149c18d84d700a213141ff8083001a0b0c07c80f3030a0262028c43d086e01260c58a20808b01241148045109d01260248854808301044a080331095010604b8039109d001e02880070082014415c889480a3110c06940498086255a022c2df0d05010e17086828083113c341403385d61a0a017c00f005d00c60788094805b0a9c045402784f2061a011c221010900862248116800f001c369401f800e1b1a00ec03b004d006e24886ce802b13dc10e80308027041401b40098f7216640704007813e002404f8015046e05ac0038013057a03142ea857700e2175c05e8672802b027c004801d0027005400987370ed609dc04f824d03c20904016801f0036032c063863a803f136c04d80ae803b007c016801c803f03142ea800709c2007c04f85c50ea60b042bb865f144605ac00480130042027a00ec09f000e004c06285d5002a0144022857709c200743038a230b6e05ac2ff82c10012008607f8715049a0304034401d84aa171200ac1430027136c003809f0a560054009801d0042008c0484021891601240b580c50baa1df42e283b3008614d200ec48b09b614ac06285d50aee175c03a804902d602ac0f1867300e1004e00a80c50baa15dc003809f0042004c23f86550cd6016c03a801d0cd9008600a80c50baa15dc003809f0026008403a804902d602f2010c0c50bba162c00e8611013e)) (q (ReplayFast.packedGroup 4 0x10c039400b800a000404d8007001a021c033844300b60c6c04a80cb0282003c05681eb0d6a062c0528091058a1794026804b00a6002c2fc8088801f0014000809b000e0034043805b058a000406580050136001c006808700ce0c6c026807702f6020c00882390799001e06d8000800b0014003800f0002026c0478289017a0d3418d805b09c202541c583cd00ae01f41b6885b10920fa41bd400f8002032c000809b000e003418d805b001e005400c82c5083a21841ed8013061e00a2009c00101360034033831b01ee040c009401980ca012405b40158002026c003800d001e000404d8011043e1192008c095048e091410080b0801f01a4000809b000e0034033800500b6138404a838b043a0294123824506da1dac319827312d61d24007826300621abc041837b0b4e26b42c5800b050a01aa003c00100b602540678069000e08740528247048a1a8431940078002033c04d8095000e091426080b700ba263a003c0010136029c4c740058002026c04a8035000e033c01e803b00d200141208015014d001e00380010136107c0064009812a000406580d2800f000404d8011012a0074232800c800b1c444ed851280070264000c00701a201d4000817b010601e406688e48003001c0118493017607cc05d800107b22572000c0070046) (ReplayFast.packedGroup 1 0x18400180050002026c003800d00b6002c06580c901aa018c059809f02620114004843100be014402b8299011a0a44007884710a6005c0f280b4801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17673 : (runProg 6 (evenMask 217) (s17673,get4 s17673 0) p17673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5793 u43 43) u56 56) u107 107) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120) u127 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17673 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6580,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1172 71),(R u121 Z2541 121),Z4935⟩,⟨⟨(R u71 Z366 71),Z6896,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1606,(R u62 (R u53 Z2781 53) 62),(R (R Z5675 u43 43) u107 107)⟩,⟨⟨(R u80 Z680 80),(R Z7591 u28 28),(R u80 Z680 80),(R u80 Z680 80)⟩,(R Z1869 u99 99),(R u126 Z3198 126),Z6012⟩,⟨⟨(R Z915 u90 90),Z7852,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u98 Z2164 98),Z3589,(R Z6362 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6684,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 (R u91 Z1277 91) 121),(R u98 Z2605 98),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u65 Z431 65),Z7048,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1672 1),(R u57 Z2940 57),Z5736⟩,⟨⟨(R u7 Z725 7),(R Z7671 u99 99),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u98 Z1962 98),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6062 u28 28)⟩,⟨(R u20 Z989 20),(R u76 Z2286 76),Z3696,Z6408⟩⟩,⟨⟨⟨Z267,(R Z6808 u28 28),Z267,Z267⟩,(R u91 Z1388 91),(R Z2665 u99 99),Z5275⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z7252 u28 28),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,(R u98 Z1757 98),(R u121 Z2960 121),(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z7749 u28 28) u99 99),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,(R u71 Z2007 71),Z3355,Z6152⟩,⟨Z1082,(R u62 Z2364 62),Z3778,Z6460⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6874,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1496,Z2706,(R (R Z5552 u43 43) u107 107)⟩,⟨⟨(R u76 Z596 76),(R Z7502 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1825,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5966⟩,⟨⟨(R u65 Z851 65),(R Z7780 u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2077 u120 120),Z3427,Z6244⟩,⟨(R u7 Z1135 7),(R (R Z2452 u107 107) u127 127),Z3868,Z6524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6632 u99 99),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u20 Z1193 20),(R Z2556 u117 117),Z4981⟩,⟨⟨(R u71 Z370 71),Z6900,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1634,(R u126 Z2815 126),Z5693⟩,⟨⟨Z684,(R Z7595 u28 28),Z684,Z684⟩,(R u53 (R u45 Z1888 45) 53),(R u126 Z3202 126),Z6022⟩,⟨(R u91 Z958 91),Z2185,Z3615,(R Z6376 u99 99)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6708,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2620,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R Z462 u12 12),(R (R Z7130 u28 28) u99 99),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u98 (R u65 Z1695 65) 98),(R u57 Z2947 57),(R (R Z5750 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z7693 u28 28),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1974,(R u126 Z3306 126),Z6080⟩,⟨(R Z1044 u5 5),(R u45 Z2310 45),Z3725,(R Z6422 u99 99)⟩⟩,⟨⟨⟨Z287,Z6837,Z287,Z287⟩,(R u91 Z1392 91),(R u20 Z2670 20),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z7285,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,(R u98 Z1761 98),(R u121 Z2964 121),(R (R Z5840 u56 56) u120 120)⟩,⟨⟨(R u80 Z799 80),(R (R Z7753 u28 28) u99 99),(R u80 Z799 80),(R u80 Z799 80)⟩,(R u71 Z2019 71),Z3375,Z6188⟩,⟨Z1103,(R u126 Z2386 126),Z3806,Z6484⟩⟩,⟨⟨⟨Z334,Z6881,Z334,Z334⟩,(R u126 Z1530 126),(R (R Z2717 u84 84) u120 120),(R (R Z5589 u43 43) u107 107)⟩,⟨⟨(R u45 Z615 45),Z7520,(R u45 Z615 45),(R u45 Z615 45)⟩,Z1835,Z3114,Z5978⟩,⟨⟨Z859,(R Z7823 u99 99),Z859,Z859⟩,(R Z2081 u120 120),Z3501,(R Z6256 u28 28)⟩,⟨(R u7 Z1143 7),(R (R Z2480 u16 16) u64 64),Z3876,Z6532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6646 u99 99),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1229 u84 84),(R (R Z2584 u34 34) u58 58),Z5005⟩,⟨⟨(R u1 Z398 1),Z6955,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1641,(R u63 (R u53 Z2836 53) 63),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u80 Z693 80),Z7625,(R u80 Z693 80),(R u80 Z693 80)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u126 Z3206 126),Z6030⟩,⟨(R u20 Z973 20),Z2256,Z3644,Z6386⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6754 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1372 91),Z2646,Z5258⟩,⟨⟨(R u76 Z481 76),Z7166,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u98 Z1744 98),(R u121 Z2952 121),(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R u71 Z748 71),Z7701,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1986 7),Z3322,Z6118⟩,⟨(R Z1070 u69 69),(R (R u45 Z2320 45) u61 61),Z3733,Z6430⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6844 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 (R u76 Z1430 76) 91),Z2680,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z7343 u28 28),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,(R (R Z1787 u3 3) u43 43),(R u63 (R u57 Z3019 57) 63),(R (R Z5860 u56 56) u120 120)⟩,⟨⟨(R u80 Z808 80),(R Z7758 u28 28),(R u80 Z808 80),(R u80 Z808 80)⟩,Z2052,Z3385,Z6200⟩,⟨Z1118,(R u126 Z2393 126),Z3854,Z6498⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6887,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 Z1546 126),(R u53 Z2735 53),(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R Z646 u69 69),(R Z7529 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u98 Z1855 98),Z3119,Z5988⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7828 u99 99),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u121 Z2117 121),Z3519,Z6276⟩,⟨(R u7 Z1149 7),(R u80 Z2495 80),Z3880,(R Z6550 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6664,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1234 u84 84) u120 120),Z2590,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R u65 Z422 65),(R Z6982 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1650,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R (R Z5722 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z719 7),Z7632,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u98 Z1951 98),(R u126 Z3210 126),Z6052⟩,⟨(R u20 Z980 20),(R Z2268 u12 12),Z3689,Z6398⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6796 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u91 Z1378 91),Z2661,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R Z7217 u28 28),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,(R u98 Z1752 98),(R u121 Z2956 121),(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R u80 Z788 80),Z7721,(R u80 Z788 80),(R u80 Z788 80)⟩,(R u7 Z1993 7),Z3341,(R Z6130 u28 28)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u62 (R u45 Z2356 45) 62),Z3759,Z6448⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6864 u99 99),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1469 u30 30) u61 61),(R Z2687 u56 56),Z5537⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z7490,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,(R (R Z1791 u3 3) u43 43),(R u121 (R u91 Z3059 91) 121),Z5958⟩,⟨⟨(R u65 Z843 65),(R Z7765 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2058,Z3413,Z6224⟩,⟨Z1127,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3861,Z6510⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6891 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u91 Z1585 91),(R (R u53 Z2744 53) u61 61),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z7578 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R u98 Z1859 98),(R u62 Z3191 62),(R Z6002 u99 99)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7835,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2143,Z3566,Z6352⟩,⟨(R u71 Z1165 71),(R u57 Z2509 57),Z3885,(R Z6560 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6584,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1174 71),(R u121 Z2542 121),Z4968⟩,⟨⟨(R u71 Z367 71),Z6897,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u62 Z2789 62),(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 Z681 80),(R Z7592 u28 28),(R u80 Z681 80),(R u80 Z681 80)⟩,Z1871,(R u126 Z3199 126),Z6014⟩,⟨(R (R Z916 u84 84) u90 90),(R u98 Z2167 98),Z3591,(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6688,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1279 121),Z2608,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z436,Z7051,Z436,Z436⟩,(R u1 Z1674 1),(R u57 Z2941 57),(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z7676,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u98 Z1963 98),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6064 u28 28)⟩,⟨(R (R u20 Z996 20) u28 28),(R u76 Z2287 76),Z3708,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6816,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u91 Z1389 91),Z2666,(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z7253 u28 28),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,(R u98 Z1758 98),(R u121 Z2961 121),(R (R Z5805 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z7750 u28 28) u99 99),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,(R u71 Z2012 71),Z3359,Z6164⟩,⟨Z1088,(R u62 Z2365 62),Z3780,(R Z6468 u99 99)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6875,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1497,(R (R Z2714 u84 84) u120 120),(R (R (R (R Z5556 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z599,Z7508,Z599,Z599⟩,Z1826,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5968⟩,⟨⟨(R u65 Z853 65),Z7785,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2078,Z3428,Z6248⟩,⟨(R u7 Z1137 7),(R (R (R Z2453 u107 107) u109 109) u127 127),Z3873,Z6526⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6634 u99 99),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1206 u56 56),Z2560,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z387,(R Z6907 u28 28),Z387,Z387⟩,Z1637,(R u126 Z2816 126),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u80 Z689 80),(R Z7596 u28 28),(R u80 Z689 80),(R u80 Z689 80)⟩,(R (R Z1919 u69 69) u109 109),(R u126 Z3203 126),Z6024⟩,⟨(R u91 Z961 91),Z2242,Z3619,Z6378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6710,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2623,Z5248⟩,⟨⟨(R u76 Z467 76),Z7140,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u98 Z1740 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z7694 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1977,(R (R Z3315 u120 120) u127 127),Z6084⟩,⟨Z1050,(R (R u45 Z2316 45) u61 61),Z3727,(R Z6424 u99 99)⟩⟩,⟨⟨⟨Z293,(R (R Z6841 u28 28) u99 99),Z293,Z293⟩,(R u91 Z1393 91),Z2674,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z7290,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,(R u98 Z1762 98),(R u126 (R u121 Z2992 121) 126),(R (R Z5844 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z7754 u28 28),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,(R u71 Z2023 71),Z3380,Z6190⟩,⟨Z1105,(R u126 Z2388 126),Z3823,Z6492⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6883,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u126 Z1535 126),(R (R Z2718 u84 84) u120 120),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨(R u45 Z618 45),(R (R Z7524 u28 28) u99 99),(R u45 Z618 45),(R u45 Z618 45)⟩,Z1836,Z3115,Z5980⟩,⟨⟨Z864,(R Z7824 u99 99),Z864,Z864⟩,(R Z2082 u120 120),Z3503,Z6260⟩,⟨(R u7 Z1145 7),Z2485,Z3877,(R (R Z6542 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6648 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1230 u84 84) u120 120),(R (R Z2585 u34 34) u58 58),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u65 Z415 65),(R Z6961 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1643,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5710⟩,⟨⟨Z703,Z7626,Z703,Z703⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u126 Z3207 126),Z6032⟩,⟨(R u20 Z974 20),Z2259,Z3645,Z6390⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6769 u28 28),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u91 Z1373 91),Z2652,(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R Z491 u90 90),(R Z7178 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u98 Z1746 98),(R u121 Z2953 121),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u71 Z749 71),(R Z7713 u99 99),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1987 7),Z3324,Z6124⟩,⟨(R (R Z1072 u69 69) u117 117),Z2348,Z3737,Z6432⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6845 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u76 Z1439 76),(R u20 Z2681 20),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z7355 u28 28) u99 99),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,(R Z1788 u3 3),(R u63 (R u57 Z3029 57) 63),(R (R Z5866 u56 56) u120 120)⟩,⟨⟨Z811,(R Z7759 u28 28),Z811,Z811⟩,(R Z2053 u56 56),Z3386,(R Z6208 u99 99)⟩,⟨Z1119,(R u126 Z2394 126),Z3858,Z6500⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6888,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,(R (R u53 Z2740 53) u61 61),(R (R Z5623 u43 43) u107 107)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z7530 u28 28),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u98 Z1856 98),Z3120,(R Z5990 u28 28)⟩,⟨⟨(R u26 Z882 26),(R Z7830 u99 99),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u121 Z2119 121),Z3531,Z6284⟩,⟨(R u71 Z1158 71),(R u80 Z2498 80),Z3881,(R Z6552 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6672,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 (R u26 Z1242 26) 57),(R u98 Z2596 98),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u65 Z424 65),Z6988,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u80 Z1652 80),(R (R Z2876 u120 120) u127 127),(R (R Z5723 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z7633 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1954,(R u63 Z3231 63),Z6056⟩,⟨(R u20 Z982 20),(R u76 Z2281 76),Z3690,Z6400⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6804,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u91 Z1381 91),(R Z2662 u99 99),Z5266⟩,⟨⟨(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),Z7236,(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z517 u3 3) u12 12) u27 27) u43 43)⟩,(R u98 Z1754 98),(R u121 Z2957 121),(R (R Z5797 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z7724,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,(R u7 Z1995 7),Z3351,(R Z6132 u28 28)⟩,⟨Z1076,(R u62 (R u45 Z2358 45) 62),Z3763,Z6450⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6865 u99 99),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1470 u30 30) u61 61),Z2694,(R (R Z5539 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z7491 u28 28),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,Z1818,Z3071,Z5960⟩,⟨⟨(R u65 Z845 65),(R Z7766 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2061,Z3420,Z6228⟩,⟨Z1128,(R (R Z2449 u107 107) u109 109),Z3862,Z6512⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6892,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1590 91),Z2772,(R (R Z5654 u43 43) u107 107)⟩,⟨⟨Z652,Z7586,Z652,Z652⟩,(R u98 Z1860 98),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6004 u99 99)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7844,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2157 u34 34) u58 58),Z3568,Z6354⟩,⟨(R u71 Z1167 71),(R u57 (R u53 Z2512 53) 57),Z4926,(R Z6562 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6592,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1175 71),(R u121 Z2547 121),Z4972⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6898,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u62 Z2790 62),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨(R u80 Z682 80),(R Z7593 u28 28),(R u80 Z682 80),(R u80 Z682 80)⟩,(R u45 Z1876 45),(R u126 Z3200 126),Z6016⟩,⟨(R (R Z943 u3 3) u27 27),(R u98 Z2171 98),Z3613,Z6366⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6694,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1280 121),Z2613,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨Z440,Z7066,Z440,Z440⟩,(R u98 (R u65 Z1692 65) 98),(R u57 Z2945 57),(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z7690 u28 28) u99 99),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1966,(R u126 Z3302 126),Z6068⟩,⟨Z1023,(R u76 Z2288 76),Z3713,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6817,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 Z1390 91),Z2668,(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z7276 u99 99),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,(R u98 Z1759 98),(R u121 Z2962 121),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z7751 u28 28) u99 99),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,(R u71 Z2013 71),Z3372,Z6178⟩,⟨Z1095,(R u62 Z2367 62),Z3795,Z6472⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6876,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1498,(R (R Z2715 u84 84) u120 120),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u45 Z606 45),(R Z7512 u28 28),(R u45 Z606 45),(R u45 Z606 45)⟩,Z1827,Z3103,Z5974⟩,⟨⟨(R u65 Z854 65),(R Z7821 u99 99),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2079 u120 120),Z3430,Z6252⟩,⟨(R u7 Z1139 7),Z2454,Z3874,Z6528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6636 u99 99),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1210,(R (R Z2581 u34 34) u58 58),Z5002⟩,⟨⟨(R u1 Z389 1),Z6915,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u80 Z1638 80),(R u126 Z2818 126),Z5696⟩,⟨⟨(R u80 Z691 80),(R Z7613 u99 99),(R u80 Z691 80),(R u80 Z691 80)⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3204 126),Z6026⟩,⟨(R (R Z966 u67 67) u84 84),Z2253,Z3620,Z6380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6713,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2632,(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R u76 Z470 76),(R Z7153 u99 99),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u98 Z1741 98),(R u121 Z2949 121),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z7695 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1981 7),Z3318,Z6092⟩,⟨Z1051,(R (R u45 Z2318 45) u61 61),Z3729,Z6426⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6842 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u91 (R u76 Z1426 76) 91),(R u20 Z2675 20),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u76 Z580 76),Z7292,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u98 Z1763 98),(R u126 (R u121 Z2996 121) 126),(R (R Z5850 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z7755 u28 28),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,Z2030,Z3382,Z6192⟩,⟨Z1108,(R u126 Z2390 126),Z3830,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6884,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u126 Z1536 126),(R u53 Z2723 53),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R Z620 u5 5),(R Z7527 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1837,Z3117,Z5984⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z7825 u99 99),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,Z2083,Z3505,(R Z6268 u99 99)⟩,⟨(R u7 Z1146 7),(R u80 Z2487 80),Z3878,(R (R Z6544 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6652 u99 99),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2586 u34 34) u58 58),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u65 Z418 65),(R Z6972 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u80 Z1646 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5714 u56 56) u120 120)⟩,⟨⟨Z705,Z7630,Z705,Z705⟩,Z1924,(R u126 Z3208 126),Z6040⟩,⟨(R u20 Z976 20),(R (R Z2264 u12 12) u43 43),Z3647,Z6392⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6793,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u91 Z1375 91),Z2657,Z5261⟩,⟨⟨Z493,Z7186,Z493,Z493⟩,(R u98 Z1749 98),(R u121 Z2954 121),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z7716 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1990 7),Z3326,Z6126⟩,⟨(R (R Z1073 u69 69) u117 117),(R u62 (R u45 Z2351 45) 62),Z3738,Z6440⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6846 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1461,(R u20 Z2682 20),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z7357 u28 28),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,(R (R Z1789 u3 3) u43 43),(R u121 Z3046 121),Z5954⟩,⟨⟨(R u1 Z823 1),(R Z7760 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2055 u56 56),Z3388,Z6212⟩,⟨Z1124,Z2401,Z3859,(R Z6506 u99 99)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6889,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u63 Z1557 63),(R (R u53 Z2741 53) u61 61),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z7566,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,(R u98 Z1857 98),Z3121,(R Z5992 u28 28)⟩,⟨⟨Z897,(R Z7831 u99 99),Z897,Z897⟩,(R (R Z2131 u107 107) u109 109),Z3550,Z6292⟩,⟨(R u71 Z1161 71),(R u80 Z2500 80),Z3882,(R Z6554 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6680,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 (R u91 Z1274 91) 121),(R u98 Z2598 98),(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u65 Z428 65),(R Z6997 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1654,(R (R Z2877 u117 117) u127 127),Z5732⟩,⟨⟨(R u7 Z722 7),Z7639,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u98 Z1957 98),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6058⟩,⟨(R u20 Z983 20),(R u76 Z2283 76),Z3691,Z6404⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6805,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u91 Z1384 91),(R Z2663 u99 99),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),(R Z7238 u28 28),(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43),(R (R (R (R Z518 u3 3) u12 12) u27 27) u43 43)⟩,(R u98 Z1755 98),(R u121 Z2958 121),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z7737 u28 28),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,(R u7 Z1996 7),Z3352,Z6136⟩,⟨Z1077,(R u62 Z2360 62),Z3775,Z6452⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6866 u99 99),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1487,Z2695,(R (R Z5542 u43 43) u107 107)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z7499,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,Z1823,(R (R Z3092 u58 58) u64 64),Z5962⟩,⟨⟨(R u65 Z847 65),(R Z7767 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2071,Z3422,Z6232⟩,⟨Z1129,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3864,Z6514⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6894 u99 99),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z1591 91),(R u62 (R u53 Z2777 53) 62),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨Z657,(R Z7588 u28 28),Z657,Z657⟩,Z1863,(R u126 Z3195 126),Z6006⟩,⟨⟨(R Z913 u84 84),Z7846,(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2159 u58 58),Z3569,Z6356⟩,⟨(R u71 Z1169 71),(R u57 (R u53 Z2518 53) 57),Z4927,(R Z6568 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6600,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1182,(R u121 Z2548 121),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6899,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u62 Z2792 62),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨Z683,(R Z7594 u28 28),Z683,Z683⟩,(R u53 (R u45 Z1879 45) 53),(R u126 Z3201 126),Z6020⟩,⟨(R u91 Z954 91),(R u98 Z2177 98),Z3614,(R Z6374 u99 99)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6704,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2619,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u26 Z459 26),(R Z7097 u28 28),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u98 (R u65 Z1694 65) 98),(R u57 Z2946 57),Z5745⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z7691 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u98 Z1969 98),(R u126 Z3303 126),(R Z6076 u99 99)⟩,⟨(R u53 Z1032 53),(R Z2289 u107 107),Z3715,Z6416⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6829 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1391 91),Z2669,(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z7281,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,(R u98 Z1760 98),(R u121 Z2963 121),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u80 Z798 80),(R (R Z7752 u28 28) u99 99),(R u80 Z798 80),(R u80 Z798 80)⟩,(R u71 Z2018 71),Z3373,Z6184⟩,⟨(R Z1101 u30 30),(R u62 Z2368 62),Z3801,Z6476⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6879,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1499,(R Z2716 u84 84),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R u45 Z609 45),Z7518,(R u45 Z609 45),(R u45 Z609 45)⟩,Z1828,Z3105,Z5976⟩,⟨⟨(R u65 Z856 65),(R Z7822 u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2080 u120 120),Z3443,(R Z6254 u28 28)⟩,⟨(R u7 Z1141 7),Z2459,Z3875,Z6530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6644 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,(R Z2582 u58 58),(R (R Z5003 u43 43) u107 107)⟩,⟨⟨(R u1 Z392 1),(R Z6949 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u80 Z1640 80),Z2825,(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u80 Z692 80),(R Z7615 u99 99),(R u80 Z692 80),(R u80 Z692 80)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u126 Z3205 126),Z6028⟩,⟨(R u20 Z971 20),Z2254,Z3642,Z6382⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z6738 u28 28),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u91 Z1369 91),Z2643,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u76 Z479 76),Z7165,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u98 Z1743 98),(R u121 Z2951 121),(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z7696 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1984 7),Z3319,Z6100⟩,⟨Z1054,(R (R u45 Z2319 45) u61 61),Z3732,Z6428⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6843 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z1427 91),(R u20 Z2676 20),Z5301⟩,⟨⟨(R u76 Z581 76),(R Z7322 u28 28),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u98 Z1764 98),(R u126 (R u121 Z2997 121) 126),(R (R Z5854 u56 56) u120 120)⟩,⟨⟨(R u80 Z804 80),(R Z7756 u28 28),(R u80 Z804 80),(R u80 Z804 80)⟩,Z2041,Z3384,(R Z6196 u28 28)⟩,⟨Z1114,(R u126 Z2391 126),Z3835,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6885,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u126 Z1541 126),(R u53 Z2732 53),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨Z631,(R Z7528 u28 28),Z631,Z631⟩,Z1838,Z3118,Z5986⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7826 u99 99),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u57 (R u45 Z2089 45) 57),Z3512,Z6272⟩,⟨(R u7 Z1148 7),(R u80 Z2489 80),Z3879,(R Z6548 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6656,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1233 u84 84) u120 120),(R u98 Z2589 98),Z5014⟩,⟨⟨(R u65 Z421 65),Z6978,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u80 Z1649 80),(R (R Z2874 u117 117) u120 120),(R (R Z5718 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),Z7631,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1928,(R u126 Z3209 126),Z6048⟩,⟨(R u20 Z977 20),(R (R Z2267 u12 12) u43 43),Z3651,Z6394⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6795,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u91 Z1376 91),(R Z2660 u99 99),Z5262⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z7205 u28 28),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,(R u98 Z1750 98),(R u121 Z2955 121),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z7718,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,(R u7 Z1992 7),Z3328,Z6128⟩,⟨(R (R Z1074 u69 69) u117 117),(R u62 (R u45 Z2354 45) 62),Z3739,Z6442⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6847 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1464,(R u20 Z2686 20),Z5535⟩,⟨⟨(R u76 Z587 76),(R Z7381 u99 99),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z1790 u3 3) u43 43),(R u121 (R u91 Z3048 91) 121),Z5956⟩,⟨⟨(R u65 Z840 65),(R Z7761 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2057,Z3390,Z6216⟩,⟨Z1126,(R u63 (R u45 Z2404 45) 63),Z3860,(R Z6508 u99 99)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6890,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 Z1580 91),(R (R u53 Z2743 53) u61 61),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z7568 u28 28),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u98 Z1858 98),(R u126 (R u121 Z3157 121) 126),Z5996⟩,⟨⟨Z909,(R Z7832 u99 99),Z909,Z909⟩,Z2136,Z3564,Z6350⟩,⟨(R u71 Z1163 71),Z2501,Z3883,(R Z6556 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6682,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 (R u91 Z1276 91) 121),(R u98 Z2602 98),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z7043 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1659,(R u57 Z2939 57),(R (R Z5735 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z7649 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u98 Z1961 98),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6060⟩,⟨(R u20 Z986 20),(R u76 Z2284 76),Z3694,Z6406⟩⟩,⟨⟨⟨Z247,Z6807,Z247,Z247⟩,(R u91 Z1387 91),(R Z2664 u99 99),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z7246,(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,(R u98 Z1756 98),(R u121 Z2959 121),(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R u80 Z794 80),(R (R Z7748 u28 28) u99 99),(R u80 Z794 80),(R u80 Z794 80)⟩,(R u7 Z1997 7),Z3353,Z6148⟩,⟨Z1079,(R u62 Z2362 62),Z3776,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6867 u99 99),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1495,Z2700,(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u76 Z592 76),Z7500,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1824,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5964⟩,⟨⟨(R u65 Z849 65),(R Z7768 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2074,Z3425,Z6240⟩,⟨(R u7 Z1132 7),(R (R Z2451 u109 109) u127 127),Z3866,Z6516⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),Z6895,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R Z1603 u127 127),(R u62 (R u53 Z2780 53) 62),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R u80 Z679 80),(R (R Z7590 u28 28) u99 99),(R u80 Z679 80),(R u80 Z679 80)⟩,Z1864,(R u126 Z3197 126),Z6008⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7848,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2162 u34 34) u58 58),Z3570,Z6358⟩,⟨(R u71 Z1171 71),(R u121 Z2535 121),(R (R Z4934 u56 56) u120 120),(R Z6576 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17673 ok17673)
