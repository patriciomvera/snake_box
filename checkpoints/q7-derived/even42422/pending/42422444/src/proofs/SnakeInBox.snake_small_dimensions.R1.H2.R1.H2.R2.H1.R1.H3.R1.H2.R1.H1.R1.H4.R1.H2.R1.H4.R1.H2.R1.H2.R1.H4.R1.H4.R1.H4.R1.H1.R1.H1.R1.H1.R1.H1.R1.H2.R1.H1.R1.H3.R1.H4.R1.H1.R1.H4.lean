import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s25490 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794070) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1116998268757901376) (lf 1351717) (lf 1351717)) (node (lf 14698569923) (lf 828753600833699860) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 614411) (lf 8265006119719660945432) (lf 614411) (lf 614411)) (node (lf 4362477585) (lf 1144034160575987796) (lf 4362477585) (lf 4362477585)) (node (lf 9371954918371161129118) (lf 7453250302382673575962) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342663)) (node (node (lf 12013723795) (lf 1035940071326973992) (lf 12013723795) (lf 12013723795)) (node (lf 17114341567) (lf 6125039683181291503624) (lf 17114341567) (lf 17114341567)) (node (lf 7047028777) (lf 999900283486847014) (lf 7047028777) (lf 7047028777)) (lf 3473789)) (node (node (lf 14832328853) (lf 136347495612468) (lf 14832328853) (lf 14832328853)) (node (lf 57729259970569) (lf 828747003226963980) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775456473) (lf 130855843856494) (lf 136905775456473) (lf 136905775456473)) (lf 102259413696523))) (node (node (node (lf 1335443) (lf 1144034160575987723) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 112155958018120) (lf 26940786663433) (lf 26940786663433)) (node (lf 15034163352) (lf 972886381095862292) (lf 15034163352) (lf 15034163352)) (lf 3244315)) (node (node (lf 90119) (lf 1116976278525345816) (lf 90119) (lf 90119)) (node (lf 1387172460461588500) (lf 9150593986731289870426) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 141302345490593) (lf 972874287273082912) (lf 141302345490593) (lf 141302345490593)) (lf 3473749)) (node (node (lf 47830433718291) (lf 1117015860944044072) (lf 47830433718291) (lf 47830433718291)) (node (lf 141300197744801) (lf 972868788104249352) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040911023) (lf 114361558712362) (lf 16040911023) (lf 16040911023)) (lf 136348502523915)) (node (node (lf 2080595991) (lf 8265006138411358617658) (lf 2080595991) (lf 2080595991)) (node (lf 59928551710789) (lf 8781415867995595816972) (lf 59928551710789) (lf 59928551710789)) (node (lf 2097372) (lf 1044949476047650886) (lf 2097372) (lf 2097372)) (lf 1144016568994218042))) (node (node (node (lf 13221568645) (lf 864774695634141208) (lf 13221568645) (lf 13221568645)) (node (lf 11476967565) (lf 1008926169741606984) (lf 11476967565) (lf 11476967565)) (node (lf 122610245066907) (lf 972865490508840982) (lf 122610245066907) (lf 122610245066907)) (lf 3522857)) (node (node (lf 1433759) (lf 112155286732840) (lf 1433759) (lf 1433759)) (node (lf 1107989974287270038) (lf 118758396878886) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15570862244) (lf 118761215754272) (lf 15570862244) (lf 15570862244)) (lf 3408225)) (node (node (lf 119307280507029) (lf 918839882200645684) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161584323) (lf 1071957875511640072) (lf 14161584323) (lf 14161584323)) (node (lf 974899) (lf 972881984928333872) (lf 974899) (lf 974899)) (lf 1116976278524854283)) (node (node (lf 1318945) (lf 9371864826031473524794) (lf 1318945) (lf 1318945)) (node (lf 990906280989769868) (lf 7453376395475658784780) (lf 990906280989769868) (lf 990906280989769868)) (lf 1148553160883421374) (lf 9060401224))) (node (node (node (lf 1122313) (lf 1008889885857579032) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1035940071327055948) (lf 7449468967) (lf 7449468967)) (node (lf 53332690001999) (lf 936853186164539414) (lf 53332690001999) (lf 53332690001999)) (lf 3244351)) (node (node (lf 11879456905) (lf 1144016568389681192) (lf 11879456905) (lf 11879456905)) (node (lf 105015911211163) (lf 8190984947447971807240) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608413863) (lf 972886382169604132) (lf 128108608413863) (lf 128108608413863)) (lf 3424627)) (node (node (lf 7969822190145161576584) (lf 112155823800372) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 47834058006599) (lf 1071975467697684488) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147495) (lf 891820490707484740) (lf 8121147495) (lf 8121147495)) (lf 5637570571)) (node (node (lf 15101075617) (lf 9150620990736868098106) (lf 15101075617) (lf 15101075617)) (node (lf 16040714443) (lf 936831195797438484) (lf 16040714443) (lf 16040714443)) (lf 3449251) (lf 1035940071326973963)))) (node (node (node (node (lf 286731) (lf 126453166162006) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1035933474257289280) (lf 1368103) (lf 1368103)) (node (lf 1531287650685304852) (lf 8191102047635353419796) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3178773)) (node (node (lf 1663115) (lf 918817891968155672) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 1117019159478976596) (lf 1466419) (lf 1466419)) (node (lf 23623114846) (lf 936859783502839834) (lf 23623114846) (lf 23623114846)) (lf 3195211)) (node (node (lf 1220629) (lf 123151745450024) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 7305631303900850290696) (lf 17114325167) (lf 17114325167)) (node (lf 16040681643) (lf 936856485773213734) (lf 16040681643) (lf 16040681643)) (lf 3383707)) (node (node (lf 14832377997) (lf 1117012562409111604) (lf 14832377997) (lf 14832377997)) (node (lf 1663051) (lf 8191048000041778364428) (lf 1663051) (lf 1663051)) (node (lf 141303956054201) (lf 1044957171689521246) (lf 141303956054201) (lf 141303956054201)) (lf 102263641767994))) (node (node (node (lf 872488965) (lf 1117015862219309152) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 1117004865827602504) (lf 57727649128485) (lf 57727649128485)) (node (lf 136354476007576) (lf 999913476418420756) (lf 136354476007576) (lf 136354476007576)) (lf 3178785)) (node (node (lf 81605370723245044590002182) (lf 1143997876692238360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819308711) (lf 9150621011627589025888) (lf 12819308711) (lf 12819308711)) (node (lf 123709622460577) (lf 118759605141536) (lf 123709622460577) (lf 123709622460577)) (lf 3408215)) (node (node (lf 10256777031044682629126) (lf 1144050653250650152) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197630113) (lf 7305703361494888349704) (lf 141300197630113) (lf 141300197630113)) (node (lf 1144045712428351662) (lf 936857585553293354) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 837753102634795032)) (node (node (lf 6375596055) (lf 102260219117626) (lf 6375596055) (lf 6375596055)) (node (lf 1495254455082893324) (lf 891813890684928012) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 14093884496544902529086) (lf 999917878088810570) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 105562176651328))) (node (node (node (lf 11074183301) (lf 83568655400984) (lf 11074183301) (lf 11074183301)) (node (lf 11812552844) (lf 1035951066443415624) (lf 11812552844) (lf 11812552844)) (node (lf 999920078253867162) (lf 828753600967917590) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391797)) (node (node (lf 1187857) (lf 123151745187880) (lf 1187857) (lf 1187857)) (node (lf 12953526425) (lf 13960151163) (lf 12953526425) (lf 12953526425)) (node (lf 57731273482311) (lf 999917875270238240) (lf 57731273482311) (lf 57731273482311)) (lf 3539297)) (node (node (lf 101715631349909) (lf 1008911876090232884) (lf 101715631349909) (lf 101715631349909)) (node (lf 1613893) (lf 972885280778911752) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 972886382974910512) (lf 811059) (lf 811059)) (lf 9060384808)) (node (node (lf 53330676293649) (lf 1116994970223018042) (lf 53330676293649) (lf 53330676293649)) (node (lf 5302214727) (lf 936859782563315724) (lf 5302214727) (lf 5302214727)) (lf 17249018081) (lf 123154362794056))) (node (node (node (lf 79790579942186610048679940) (lf 837753098406936600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819243183) (lf 8486484170782192386124) (lf 12819243183) (lf 12819243183)) (node (lf 52232909938767) (lf 972886381230080022) (lf 52232909938767) (lf 52232909938767)) (lf 3375425)) (node (node (lf 14027202705) (lf 981890277923356712) (lf 14027202705) (lf 14027202705)) (node (lf 102816283967642) (lf 7305577260705321746440) (lf 102816283967642) (lf 102816283967642)) (node (lf 1071984270166769830) (lf 999917875538673700) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3408249)) (node (node (lf 10404368998033136959498) (lf 1035940071326974004) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630687948871) (lf 7453151215494289850380) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798679) (lf 1044942878038360132) (lf 7986798679) (lf 7986798679)) (lf 119856096297012)) (node (node (lf 2617548835) (lf 981890277923422272) (lf 2617548835) (lf 2617548835)) (node (lf 123709085573325) (lf 6493974571253223391252) (lf 123709085573325) (lf 123709085573325)) (lf 3178761) (lf 9060401236)))) (node (node (node (node (lf 1106053) (lf 139646433148939) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 8486484164185122619456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 47834326425623) (lf 936845489448812564) (lf 47834326425623) (lf 47834326425623)) (lf 3211543)) (node (node (lf 9887797105876965343236) (lf 1035911484024619032) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466531) (lf 1117012562409111638) (lf 1466531) (lf 1466531)) (node (lf 23623114784) (lf 7305658338692754096160) (lf 23623114784) (lf 23623114784)) (lf 3375437)) (node (node (lf 46732801155093) (lf 119852807929896) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356162593) (lf 8191075019440519381000) (lf 35738356162593) (lf 35738356162593)) (node (lf 893005) (lf 8191246172719034187814) (lf 893005) (lf 893005)) (lf 3506559)) (node (node (lf 120957017735308) (lf 1144037459110920244) (lf 120957017735308) (lf 120957017735308)) (node (lf 13893214411) (lf 936836692818788364) (lf 13893214411) (lf 13893214411)) (node (lf 1153058410315055288) (lf 972886384317087812) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 981886979388424199))) (node (node (node (lf 1409392645) (lf 1117019159478976523) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 123151745450056) (lf 1400875) (lf 1400875)) (node (lf 12765696389844703002650) (lf 1044953870738718740) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195173)) (node (node (lf 1433745) (lf 9150593950447406153752) (lf 1433745) (lf 1433745)) (node (lf 16577405079) (lf 118756383612936) (lf 16577405079) (lf 16577405079)) (node (lf 8302034753247350751392) (lf 936853186835628064) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391835)) (node (node (lf 711652314142883974) (lf 102260219002932) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1153027619828400288) (lf 855785093397463048) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 202317522370664) (lf 891813893100847152) (lf 202317522370664) (lf 202317522370664)) (lf 918817891967762443)) (node (node (lf 14966595743) (lf 1035930175722291258) (lf 14966595743) (lf 14966595743)) (node (lf 114912724082829) (lf 1044936278015803404) (lf 114912724082829) (lf 114912724082829)) (node (lf 141304358887647) (lf 1044957173300133982) (lf 141304358887647) (lf 141304358887647)) (lf 981890277923356683))) (node (node (node (lf 73735) (lf 1143997876691861528) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1144040757645852744) (lf 3288719403) (lf 3288719403)) (node (lf 14832853197) (lf 936845489583030294) (lf 14832853197) (lf 14832853197)) (lf 3522869)) (node (node (lf 2214731785) (lf 864793387331960872) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261784) (lf 122060287156318) (lf 136352328261784) (lf 136352328261784)) (node (lf 56631493189671) (lf 936839992964333604) (lf 56631493189671) (lf 56631493189671)) (lf 3408241)) (node (node (lf 119309428007061) (lf 112155286896692) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926090784102505085681668) (lf 8560181037701221892104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023603) (lf 972888581998198832) (lf 2023603) (lf 2023603)) (lf 126450682626059)) (node (node (lf 10805829785) (lf 1116994970223034426) (lf 10805829785) (lf 10805829785)) (node (lf 7449731143) (lf 118761215590412) (lf 7449731143) (lf 7449731143)) (lf 3162371) (lf 139647037456456))) (node (node (node (lf 684626317392527492) (lf 8264979098121896673304) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 9371954907919625748556) (lf 16040452267) (lf 16040452267)) (node (lf 105785658228184424395685918) (lf 999913476552638486) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506497)) (node (node (lf 5570207763) (lf 119852807815208) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956079) (lf 8191020976244990836744) (lf 69823350956079) (lf 69823350956079)) (node (lf 1908841) (lf 936845490656772134) (lf 1908841) (lf 1908841)) (lf 3506553)) (node (node (lf 12550627475) (lf 119852807913524) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 6493929530858903093260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114783975) (lf 999907981276201030) (lf 17114783975) (lf 17114783975)) (lf 136348502523956)) (node (node (lf 6644097059) (lf 918839882737614912) (lf 6644097059) (lf 6644097059)) (node (lf 114912791199888) (lf 936836693355659284) (lf 114912791199888) (lf 114912791199888)) (lf 3293449) (lf 126452897726548)))) (node (node (node (node (lf 1204359) (lf 1035947767908483083) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 9371954901322555981888) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856248672326) (lf 118759605043220) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424537)) (node (node (lf 13758472325) (lf 8486421091800106762264) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 1117019159478976598) (lf 29140480991253) (lf 29140480991253)) (node (lf 141302345490649) (lf 828759099197227040) (lf 141302345490649) (lf 141302345490649)) (lf 3490125)) (node (node (lf 10268876947) (lf 1008926169741606952) (lf 10268876947) (lf 10268876947)) (node (lf 1441187619047604256) (lf 6494001586253917896712) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8523735119) (lf 1044949473900167206) (lf 8523735119) (lf 8523735119)) (lf 105562176487435)) (node (node (lf 2214846491) (lf 864793387868880954) (lf 2214846491) (lf 2214846491)) (node (lf 14698537163) (lf 7010528436916257636364) (lf 14698537163) (lf 14698537163)) (node (lf 1007675) (lf 1044949475913433156) (lf 1007675) (lf 1007675)) (lf 1035930175722176523))) (node (node (node (lf 4630683653) (lf 1144050653854679160) (lf 4630683653) (lf 4630683653)) (node (lf 1532075) (lf 123151745466440) (lf 1532075) (lf 1532075)) (node (lf 122610379350171) (lf 6493974572352735019030) (lf 122610379350171) (lf 122610379350171)) (lf 3227943)) (node (node (lf 1695883) (lf 9372062965723380514840) (lf 1695883) (lf 1695883)) (node (lf 12819161239) (lf 909809595953266710) (lf 12819161239) (lf 12819161239)) (node (lf 9445746396616225063072) (lf 936857584882204704) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3539291)) (node (node (lf 18143619768329) (lf 1035930175722176564) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 114361558433800) (lf 5033746499) (lf 5033746499)) (node (lf 202317388120112) (lf 1044936280431722544) (lf 202317388120112) (lf 202317388120112)) (lf 981868287690473483)) (node (node (lf 12819095703) (lf 918836584336949306) (lf 12819095703) (lf 12819095703)) (node (lf 114912724033677) (lf 936853185493450764) (lf 114912724033677) (lf 114912724033677)) (lf 140203773386943) (lf 1116998268757737483))) (node (node (node (lf 1122439) (lf 918817891967991832) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1035940071327039564) (lf 3154468903) (lf 3154468903)) (node (lf 1810637) (lf 114361558548502) (lf 1810637) (lf 1810637)) (lf 3473723)) (node (node (lf 10805715085) (lf 102260353220648) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 828739306377019400) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135805726957799) (lf 972874287541518372) (lf 135805726957799) (lf 135805726957799)) (lf 3506545)) (node (node (lf 6789122479188201341064) (lf 123151745351732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 112163408068740) (lf 1044949471886901256) (lf 112163408068740) (lf 112163408068740)) (node (lf 958549) (lf 999917876343980080) (lf 958549) (lf 958549)) (lf 105557411659787)) (node (node (lf 12953329817) (lf 9371927876426256826426) (lf 12953329817) (lf 12953329817)) (node (lf 14966989007) (lf 999917873928060940) (lf 14966989007) (lf 14966989007)) (lf 3260675) (lf 112155958018059))) (node (node (node (lf 1138699) (lf 864774696171208728) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 123151745466452) (lf 1450033) (lf 1450033)) (node (lf 140202833862815) (lf 1071975468637208598) (lf 140202833862815) (lf 140202833862815)) (lf 3227973)) (node (node (lf 10403094675) (lf 139646433034280) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 828744803935240200) (lf 12953575611) (lf 12953575611)) (node (lf 66527500754985) (lf 891813892429758502) (lf 66527500754985) (lf 66527500754985)) (lf 3375485)) (node (node (lf 8043618172539877081226) (lf 139646433132596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035941177349128326) (lf 936831195260567564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1693419988264583272) (lf 1044946176573243466) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 139646432870411)) (node (node (lf 12013838499) (lf 9150503900445091135552) (lf 12013838499) (lf 12013838499)) (node (lf 1728595) (lf 6493992585651732906004) (lf 1728595) (lf 1728595)) (lf 3260685) (lf 139647037456468))))) (node (node (node (node (node (lf 155653) (lf 123151745466379) (lf 155653) (lf 155653)) (node (lf 1315073083908046852) (lf 1144019866924777536) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14698569875) (lf 7231871355800711905300) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 1155211) (lf 8486367048604578218008) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 1035951066443415636) (lf 12953460911) (lf 12953460911)) (node (lf 1144037465621381278) (lf 936842191316533274) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3408201)) (node (node (lf 14161207443) (lf 1117004865827602472) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 6493974564656153624584) (lf 12819325103) (lf 12819325103)) (node (lf 66527500509225) (lf 1044936279760633894) (lf 66527500509225) (lf 66527500509225)) (lf 3506557)) (node (node (lf 14832328845) (lf 139646433148980) (lf 14832328845) (lf 14832328845)) (node (lf 1477237857281687620) (lf 7010456379322219577356) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136905775325369) (lf 122060287705182) (lf 136905775325369) (lf 136905775325369)) (lf 918836583665713159))) (node (node (node (lf 1597587) (lf 1035951066443415563) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 981896874993221704) (lf 57727649128487) (lf 57727649128487)) (node (lf 136354476007576) (lf 8191246162823429537812) (lf 136354476007576) (lf 136354476007576)) (lf 3277083)) (node (node (lf 253963) (lf 1143997876692221976) (lf 253963) (lf 253963)) (node (lf 12819308723) (lf 9371954915616207143002) (lf 12819308723) (lf 12819308723)) (node (lf 123709890961617) (lf 882806692772347936) (lf 123709890961617) (lf 123709890961617)) (lf 3490133)) (node (node (lf 10256524826167014998022) (lf 1144037459110920232) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288670369) (lf 936842190108573704) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114718415) (lf 118759605223466) (lf 17114718415) (lf 17114718415)) (lf 83571943735320)) (node (node (lf 4228112411) (lf 9150449853951027707962) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 828759097855049740) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089087) (lf 999917877820375110) (lf 2089087) (lf 2089087)) (lf 1144016568389681163))) (node (node (node (lf 10000375941) (lf 83567715876888) (lf 10000375941) (lf 10000375941)) (node (lf 11879620749) (lf 1035947767908483144) (lf 11879620749) (lf 11879620749)) (node (lf 122610245001371) (lf 8560009908611962896406) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 1695903) (lf 5637570600) (lf 1695903) (lf 1695903)) (node (lf 1107986675349635222) (lf 101166881923120) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1605796) (lf 999913477223727136) (lf 1605796) (lf 1605796)) (lf 3440993)) (node (node (lf 119307817394327) (lf 105558753935412) (lf 119307817394327) (lf 119307817394327)) (node (lf 13624729795) (lf 972881982243979272) (lf 13624729795) (lf 13624729795)) (node (lf 1007699) (lf 936856486444302384) (lf 1007699) (lf 1007699)) (lf 1143997877296545816)) (node (node (lf 53330676293663) (lf 102260353433658) (lf 53330676293663) (lf 53330676293663)) (node (lf 990904631520952460) (lf 936857583540027404) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249067257) (lf 9328836680))) (node (node (node (lf 40134925950981) (lf 1035911484024455192) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449600047) (lf 1117004865827684428) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701911) (lf 936856484699471894) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 14026940553) (lf 105557948629032) (lf 14026940553) (lf 14026940553)) (node (lf 104466155454634) (lf 5903624711100845686792) (lf 104466155454634) (lf 104466155454634)) (node (lf 135805726941351) (lf 118761215787044) (lf 135805726941351) (lf 135805726941351)) (lf 3506547)) (node (node (lf 7969822190145161560200) (lf 112155958018100) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 56630151028807) (lf 5903624713299868942348) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147479) (lf 114362364133444) (lf 8121147479) (lf 8121147479)) (lf 9060401204)) (node (node (lf 123708011454617) (lf 9372062984415078187066) (lf 123708011454617) (lf 123708011454617)) (node (lf 14966972615) (lf 972859992816402452) (lf 14966972615) (lf 14966972615)) (lf 3482023) (lf 1117004865827602443)))) (node (node (node (node (lf 286739) (lf 136348502523990) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1116998268757917760) (lf 56628003282983) (lf 56628003282983)) (node (lf 12544308434414017740820) (lf 7010555462912068419604) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195157)) (node (node (lf 1155085) (lf 83568655663128) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1144050653250650196) (lf 3959857203) (lf 3959857203)) (node (lf 193520556818464) (lf 7305649331493499338784) (lf 193520556818464) (lf 193520556818464)) (lf 3244363)) (node (node (lf 29138736029715) (lf 126450682986536) (lf 29138736029715) (lf 29138736029715)) (node (lf 17114325151) (lf 7453205256490795139080) (lf 17114325151) (lf 17114325151)) (node (lf 1949898) (lf 972885282792177702) (lf 1949898) (lf 1949898)) (lf 3408255)) (node (node (lf 14832279693) (lf 1144034160575987764) (lf 14832279693) (lf 14832279693)) (node (lf 99739700883462732043010058) (lf 8781343810401557757964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835801273) (lf 1071984267011932264) (lf 136904835801273) (lf 136904835801273)) (lf 102260219002891))) (node (node (node (lf 1409359877) (lf 1144037459715145824) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 1144026463994478664) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794139) (lf 1044949472692207636) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 1187979) (lf 8265123213309972791320) (lf 1187979) (lf 1187979)) (node (lf 16577454265) (lf 9371981940512506298464) (lf 16577454265) (lf 16577454265)) (node (lf 141302345441441) (lf 999900283084193824) (lf 141302345441441) (lf 141302345441441)) (lf 3424599)) (node (node (lf 10268893331) (lf 864793387331960884) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119024) (lf 936845488643506184) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449976937) (lf 972888581595545642) (lf 7449976937) (lf 7449976937)) (lf 864774700399067160)) (node (node (lf 10805829787) (lf 102260353335354) (lf 10805829787) (lf 10805829787)) (node (lf 12249124496039062568972) (lf 114361558466572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 14093884496544902398014) (lf 122060287901790) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 105558888153095))) (node (node (node (lf 13221666949) (lf 1008889885857480728) (lf 13221666949) (lf 13221666949)) (node (lf 11409850508) (lf 1117015860944044104) (lf 11409850508) (lf 11409850508)) (node (lf 999920078253801626) (lf 936839992024809494) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424565)) (node (node (lf 1140957193) (lf 126450682724392) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 114362363633732) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616135) (lf 1044953871544025120) (lf 61029942616135) (lf 61029942616135)) (lf 3457383)) (node (node (lf 119307817394325) (lf 1035933474257109044) (lf 119307817394325) (lf 119307817394325)) (node (lf 46734143692867) (lf 936857583271591944) (lf 46734143692867) (lf 46734143692867)) (node (lf 679987) (lf 8191246178216592326704) (lf 679987) (lf 679987)) (lf 9060401192)) (node (node (lf 10625612834976808763408) (lf 1144016568389894202) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6375989323) (lf 972888579582279692) (lf 6375989323) (lf 6375989323)) (lf 17249018049) (lf 126452897726536))) (node (node (node (lf 79791760533807327459983364) (lf 7527109335172172431384) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 9150566957436944203852) (lf 16040468655) (lf 16040468655)) (node (lf 69825364451415) (lf 8191246163922941165590) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 1204243) (lf 112155286896680) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7453151213295266594824) (lf 1564735) (lf 1564735)) (node (lf 1108013067185733798) (lf 1071975469576732708) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424633)) (node (node (lf 10404369013426501148682) (lf 1117004865827602484) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 98530627489893313900199942) (lf 936830095748923404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114800375) (lf 1071964475802632260) (lf 17114800375) (lf 17114800375)) (lf 123154631229492)) (node (node (lf 2885984291) (lf 1008911876090298432) (lf 2885984291) (lf 2885984291)) (node (lf 123709085556881) (lf 828750302298767380) (lf 123709085556881) (lf 123709085556881)) (lf 3211529) (lf 5772050443)))) (node (node (node (node (lf 1204357) (lf 1008926169741606923) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 9150566950839874437184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 65427317907527) (lf 972874286467776532) (lf 65427317907527) (lf 65427317907527)) (lf 3227927)) (node (node (lf 1187981) (lf 1116976278525247512) (lf 1187981) (lf 1187981)) (node (lf 1466515) (lf 1144034160575987798) (lf 1466515) (lf 1466515)) (node (lf 123710025212121) (lf 936839992695898144) (lf 123710025212121) (lf 123710025212121)) (lf 3391821)) (node (node (lf 46732801122309) (lf 126450683002920) (lf 46732801122309) (lf 46732801122309)) (node (lf 175926223028272) (lf 8560009900915381501960) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 936859784308146214) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 120956615032972) (lf 1117019159478976564) (lf 120956615032972) (lf 120956615032972)) (node (lf 120410282221763) (lf 936838891842076684) (lf 120410282221763) (lf 120410282221763)) (node (lf 1121531562716496056) (lf 972888583340376132) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 981886979388424203))) (node (node (node (lf 2483134469) (lf 1117019160754192486) (lf 2483134469) (lf 2483134469)) (node (lf 1342097980609806346) (lf 126450682986568) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12765696389844702937114) (lf 8560289130689348747284) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227941)) (node (node (lf 1695889) (lf 9371954879332323426328) (lf 1695889) (lf 1695889)) (node (lf 12819259559) (lf 114358605537292) (lf 12819259559) (lf 12819259559)) (node (lf 9445746397716005191840) (lf 7305793446681575456800) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440987)) (node (node (lf 1253401) (lf 102260353220660) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 882806691161735176) (lf 1597507) (lf 1597507)) (node (lf 1657385143260479536) (lf 114361558761520) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 83568521052167)) (node (node (lf 10671579287) (lf 1116994970222919738) (lf 10671579287) (lf 10671579287)) (node (lf 121509793849541) (lf 1071957875780075532) (lf 121509793849541) (lf 121509793849541)) (node (lf 141304358756543) (lf 1044957173837004894) (lf 141304358756543) (lf 141304358756543)) (lf 1008911876090232843))) (node (node (node (lf 188423) (lf 837753097467363352) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1144050653250650184) (lf 3288719399) (lf 3288719399)) (node (lf 1810651) (lf 972874286601994262) (lf 1810651) (lf 1810651)) (lf 3359035)) (node (node (lf 3288473609) (lf 102259413696552) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 5903588682303826657288) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 972868789983297572) (lf 61029808136231) (lf 61029808136231)) (lf 3441009)) (node (node (lf 119307817394313) (lf 5637734452) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953832472922519257092) (lf 936859782294880264) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1728691) (lf 118761215885360) (lf 1728691) (lf 1728691)) (lf 136348502523944)) (node (node (lf 12953329823) (lf 8265123232001670463546) (lf 12953329823) (lf 12953329823)) (node (lf 7449862223) (lf 999913475881549836) (lf 7449862223) (lf 7449862223)) (lf 3195139) (lf 139646433034251))) (node (node (node (lf 79174032212100) (lf 8486340027006813945880) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 9150621000632472748108) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862875) (lf 1044949472826425366) (lf 140202833862875) (lf 140202833862875)) (lf 3522881)) (node (node (lf 1812127763) (lf 123151745351720) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956063) (lf 8559955857719852957704) (lf 69823350956063) (lf 69823350956063)) (node (lf 8121032807) (lf 972874287675736102) (lf 8121032807) (lf 8121032807)) (lf 3539321)) (node (node (lf 14698111123) (lf 123151745450036) (lf 14698111123) (lf 14698111123)) (node (lf 113263053914246) (lf 828744804203675660) (lf 113263053914246) (lf 113263053914246)) (node (lf 2089207) (lf 1044943977549987910) (lf 2089207) (lf 2089207)) (lf 136347495333899)) (node (node (lf 3422904355) (lf 918839882871832640) (lf 3422904355) (lf 3422904355)) (node (lf 1008921229322190992) (lf 972865490374623252) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178765) (lf 126450682986507)))) (node (node (node (node (lf 1597575) (lf 1117012562409111563) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 9150620994035402981440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856248672278) (lf 936856484565254164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3473689)) (node (node (lf 1679501) (lf 9150503878454858579992) (lf 1679501) (lf 1679501)) (node (lf 1387172460461703204) (lf 1144040757645852758) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025179297) (lf 7010555469509138186272) (lf 123710025179297) (lf 123710025179297)) (lf 3375445)) (node (node (lf 10268876933) (lf 1117012562409111592) (lf 10268876933) (lf 10268876933)) (node (lf 175926222913568) (lf 828753600028393480) (lf 175926222913568) (lf 175926222913568)) (node (lf 8523735087) (lf 999917875672891430) (lf 8523735087) (lf 8523735087)) (lf 112159246352395)) (node (node (lf 2214846487) (lf 864793388674187322) (lf 2214846487) (lf 2214846487)) (node (lf 14698504387) (lf 7305676342096147333132) (lf 14698504387) (lf 14698504387)) (node (lf 1007725) (lf 999917877686157380) (lf 1007725) (lf 1007725)) (lf 1116994971229945914))) (node (node (node (lf 9463472261) (lf 1144050653250650123) (lf 9463472261) (lf 9463472261)) (node (lf 12550758563) (lf 126450683002952) (lf 12550758563) (lf 12550758563)) (node (lf 121510733439179) (lf 828750302432985110) (lf 121510733439179) (lf 121510733439179)) (lf 3260711)) (node (node (lf 1302663) (lf 102258474123304) (lf 1302663) (lf 1302663)) (node (lf 16577454231) (lf 909811794976522266) (lf 16577454231) (lf 16577454231)) (node (lf 15637979301) (lf 972886381901168672) (lf 15637979301) (lf 15637979301)) (lf 3318163)) (node (node (lf 18143619751945) (lf 1116994970222805044) (lf 18143619751945) (lf 18143619751945)) (node (lf 6644359235) (lf 118759604944904) (lf 6644359235) (lf 6644359235)) (node (lf 1007735) (lf 1071957878195994672) (lf 1007735) (lf 1007735)) (lf 1035911486239457304)) (node (node (lf 14966579351) (lf 8043699252721969889338) (lf 14966579351) (lf 14966579351)) (node (lf 121510062301325) (lf 8191210129628363997196) (lf 121510062301325) (lf 121510062301325)) (lf 1153061708850118878) (lf 1144019867529101376))) (node (node (node (lf 1237127) (lf 83568521281560) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1117004865827668044) (lf 4228243499) (lf 4228243499)) (node (lf 1826911) (lf 118759605059606) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 11879456909) (lf 981886979388424232) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 7453115184498247565320) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 131407277777095) (lf 114361558663204) (lf 131407277777095) (lf 131407277777095)) (lf 3539313)) (node (node (lf 7969714099905612644488) (lf 126450682888244) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 1071971069651173384) (lf 1630279) (lf 1630279)) (node (lf 958517) (lf 1044953872617766960) (lf 958517) (lf 958517)) (lf 9060286516)) (node (node (lf 15100813465) (lf 8486511182484352008250) (lf 15100813465) (lf 15100813465)) (node (lf 16040730831) (lf 6493929535256949604372) (lf 16040730831) (lf 16040730831)) (lf 3285391) (lf 981896874993221643))) (node (node (node (lf 106507) (lf 7527136356769936703512) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 126450683002964) (lf 35737416622121) (lf 35737416622121)) (node (lf 1144037465621479630) (lf 8560289131788860375062) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162439)) (node (node (lf 12013707411) (lf 112155823800360) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117051) (lf 7305586267904576503816) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731273269289) (lf 909828290939273254) (lf 57731273269289) (lf 57731273269289)) (lf 3391869)) (node (node (lf 10805797013) (lf 119852807929908) (lf 10805797013) (lf 10805797013)) (node (lf 57729259987013) (lf 972859992279531532) (lf 57729259987013) (lf 57729259987013)) (node (lf 1693419988264583272) (lf 14497218744) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 864793392096739386)) (node (node (lf 11476983971) (lf 9371864829330008408128) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 936838892378947604) (lf 5839167571) (lf 5839167571)) (lf 3326221) (lf 139646433132555))))) (node (node (node (node (node (lf 286725) (lf 126452897726550) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 981890277923536960) (lf 1351843) (lf 1351843)) (node (lf 119860928987282) (lf 936839991890591764) (lf 119860928987282) (lf 119860928987282)) (lf 3293455)) (node (node (lf 1269899) (lf 9150449835259330035736) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 1117015860944044116) (lf 12953460881) (lf 12953460881)) (node (lf 1144036915530023070) (lf 936845489851465754) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457353)) (node (node (lf 12013756563) (lf 1144026463994478632) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 828750301493461000) (lf 12819325087) (lf 12819325087)) (node (lf 16712016103) (lf 1071957877524906022) (lf 16712016103) (lf 16712016103)) (lf 3539325)) (node (node (lf 10805747853) (lf 1008926169741606964) (lf 10805747853) (lf 10805747853)) (node (lf 1477237857281687560) (lf 7453178237092054122508) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 141303956185305) (lf 127557845844072) (lf 141303956185305) (lf 141303956185305)) (lf 918836583665713163))) (node (node (node (lf 1597603) (lf 1117015861950873696) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 1008918473160097864) (lf 57727112241161) (lf 57727112241161)) (node (lf 16644776088) (lf 936859783100186644) (lf 16644776088) (lf 16644776088)) (lf 3293467)) (node (node (lf 385035) (lf 981868287690981400) (lf 385035) (lf 385035)) (node (lf 12416606375) (lf 9371981937213971415130) (lf 12416606375) (lf 12416606375)) (node (lf 123709890896033) (lf 891813892027105312) (lf 123709890896033) (lf 123709890896033)) (lf 3539285)) (node (node (lf 84023517438318590189256710) (lf 1117019159478976552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197695665) (lf 972870987127537672) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114718383) (lf 1044936280029069354) (lf 17114718383) (lf 17114718383)) (lf 83571943833624)) (node (node (lf 6375596059) (lf 9371810782835944980538) (lf 6375596059) (lf 6375596059)) (node (lf 1495254455082893380) (lf 7010555458514021908492) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 69826438225983) (lf 1044953874094161990) (lf 69826438225983) (lf 69826438225983)) (lf 105562176553024))) (node (node (node (lf 11074117765) (lf 918817891967893528) (lf 11074117765) (lf 11074117765)) (node (lf 11812552868) (lf 1117012562409111624) (lf 11812552868) (lf 11812552868)) (node (lf 120410684874907) (lf 936838892513165334) (lf 120410684874907) (lf 120410684874907)) (lf 3244331)) (node (node (lf 1695919) (lf 5771788328) (lf 1695919) (lf 1695919)) (node (lf 1107989974287171734) (lf 118759067967536) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15570862244) (lf 1044949473497514016) (lf 15570862244) (lf 15570862244)) (lf 3490145)) (node (node (lf 119307280507017) (lf 105558888153140) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161600707) (lf 8560145008904202862600) (lf 14161600707) (lf 14161600707)) (node (lf 1007667) (lf 972885283463266352) (lf 1007667) (lf 1007667)) (lf 9060122664)) (node (node (lf 35736342700049) (lf 1008908577555513402) (lf 35736342700049) (lf 35736342700049)) (node (lf 990906280989720716) (lf 972886380558991372) (lf 990906280989720716) (lf 990906280989720716)) (lf 17249067233) (lf 119855827861576))) (node (node (node (lf 40134926016521) (lf 1116976278525083672) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702699) (lf 1144026463994560588) (lf 11879702699) (lf 11879702699)) (node (lf 69825498701903) (lf 972885281718435862) (lf 69825498701903) (lf 69825498701903)) (lf 3309887)) (node (node (lf 11879587985) (lf 105558753935400) (lf 11879587985) (lf 11879587985)) (node (lf 104466155454618) (lf 6124985639985762959368) (lf 104466155454618) (lf 104466155454618)) (node (lf 1108016365787996358) (lf 999913477492162596) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3252619)) (node (node (lf 1269787) (lf 981896874993221684) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 6124985642184786214924) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800679) (lf 118760410644548) (lf 8523800679) (lf 8523800679)) (lf 5771788299)) (node (node (lf 123708011454609) (lf 918839882200711232) (lf 123708011454609) (lf 123708011454609)) (node (lf 16040714439) (lf 6051252713483388846100) (lf 16040714439) (lf 16040714439)) (lf 3514795) (lf 1117004867103031372)))) (node (node (node (node (lf 548883) (lf 136347495612427) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 1144019866924793920) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1531287650685190164) (lf 7231916391796985692180) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3227925)) (node (node (lf 1206973497100812292) (lf 981868287690866712) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3557187619) (lf 1008926169741606998) (lf 3557187619) (lf 3557187619)) (node (lf 193520556818464) (lf 936838893184253984) (lf 193520556818464) (lf 193520556818464)) (lf 3260747)) (node (node (lf 46732801122323) (lf 136347495596072) (lf 46732801122323) (lf 46732801122323)) (node (lf 9371810785588751483038) (lf 936836692550352904) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1949866) (lf 936857585284857894) (lf 1949866) (lf 1949866)) (lf 3441023)) (node (node (lf 87971266199692) (lf 1035951066443415604) (lf 87971266199692) (lf 87971266199692)) (node (lf 12175202411205714526218) (lf 828750301761896460) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1153058410315186392) (lf 1071975471321563198) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 102263641784378))) (node (node (node (lf 2483101701) (lf 1144037459110920203) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929636) (lf 5772050504) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 52232909840411) (lf 1071971070456479764) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 1187975) (lf 9150566928849641881624) (lf 1187975) (lf 1187975)) (node (lf 12416508055) (lf 9372063005305799114848) (lf 12416508055) (lf 12416508055)) (node (lf 141302345375905) (lf 1044936279357980704) (lf 141302345375905) (lf 141302345375905)) (lf 3490135)) (node (node (lf 10671562903) (lf 102259413696564) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620231119008) (lf 972874285662470152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449976881) (lf 999913477894815786) (lf 7449976881) (lf 7449976881)) (lf 83571943997464)) (node (node (lf 10805829783) (lf 981886979388538938) (lf 10805829783) (lf 10805829783)) (node (lf 114912724082885) (lf 118759604977676) (lf 114912724082885) (lf 114912724082885)) (node (lf 14093884496544365527102) (lf 127557846040680) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 105562176667712))) (node (node (node (lf 13221798021) (lf 1035911484024356888) (lf 13221798021) (lf 13221798021)) (node (lf 11812503692) (lf 1144037459110920264) (lf 11812503692) (lf 11812503692)) (node (lf 990912328639266970) (lf 8191102048734865047574) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473717)) (node (node (lf 2214731789) (lf 136347495333928) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 114362766286922) (lf 16711622809) (lf 16711622809)) (node (lf 61029942616103) (lf 8560289137286418513952) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 101715094446217) (lf 1116998268757737524) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412161093) (lf 972886380290555912) (lf 46734412161093) (lf 46734412161093)) (node (lf 111830139851395718072385586) (lf 8560181059691454447664) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154362794024)) (node (node (lf 10625756950164884619280) (lf 1008908577555529786) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449731147) (lf 8191264172823892541452) (lf 7449731147) (lf 7449731147)) (lf 17248821441) (lf 126450682888203))) (node (node (node (lf 79791760605864921497911300) (lf 837753099212242968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 8486511192379956658252) (lf 11745452199) (lf 11745452199)) (node (lf 69825364451407) (lf 936859783234404374) (lf 69825364451407) (lf 69825364451407)) (lf 3440961)) (node (node (lf 1543675923) (lf 5637734440) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 936830095480487944) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076870068535266164902) (lf 828755801064947750) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251)) (node (node (lf 10671579283) (lf 1144026463994478644) (lf 10671579283) (lf 10671579283)) (node (lf 98531217785703672605851654) (lf 5903633720499123699724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130791) (lf 114362498351174) (lf 16712130791) (lf 16712130791)) (lf 126452897726516)) (node (node (lf 2886000675) (lf 1035933474257174592) (lf 2886000675) (lf 2886000675)) (node (lf 123159329751244) (lf 7231844334202947633172) (lf 123159329751244) (lf 123159329751244)) (lf 3227913) (lf 119852807913483)))) (node (node (node (node (lf 1335429) (lf 1008926172627337306) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 9371927879724791709760) (lf 11745419427) (lf 11745419427)) (node (lf 52232641372183) (lf 8560081965106489327636) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 13758505101) (lf 1143997876692123672) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 1035951066443415638) (lf 12550824099) (lf 12550824099)) (node (lf 123710025212113) (lf 8191102054232423186464) (lf 123710025212113) (lf 123710025212113)) (lf 3440973)) (node (node (lf 10182836929063844724740) (lf 136347495612456) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 175926223028256) (lf 828752500516749320) (lf 175926223028256) (lf 175926223028256)) (node (lf 8523735143) (lf 118761215803430) (lf 8523735143) (lf 8523735143)) (lf 83571943604235)) (node (node (lf 120957017686156) (lf 1144040757645852724) (lf 120957017686156) (lf 120957017686156)) (node (lf 13758980291) (lf 828753600296828940) (lf 13758980291) (lf 13758980291)) (node (lf 1040507) (lf 118761216049220) (lf 1040507) (lf 1040507)) (lf 1008908580172857402))) (node (node (node (lf 4630618117) (lf 1144040758250029158) (lf 4630618117) (lf 4630618117)) (node (lf 1433771) (lf 139646433132616) (lf 1433771) (lf 1433771)) (node (lf 12765696388194831515674) (lf 6051252714582900473878) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162407)) (node (node (lf 1302667) (lf 9150620972045170425880) (lf 1302667) (lf 1302667)) (node (lf 12819259543) (lf 909808496441638932) (lf 12819259543) (lf 12819259543)) (node (lf 9445746397716005126304) (lf 936856485370560544) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473755)) (node (node (lf 18143619768341) (lf 981886979388424244) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 891813890416492552) (lf 4765294659) (lf 4765294659)) (node (lf 202317522370608) (lf 118759605272624) (lf 202317522370608) (lf 202317522370608)) (lf 83571944095768)) (node (node (lf 12819095707) (lf 1144016568389795898) (lf 12819095707) (lf 12819095707)) (node (lf 112713566560397) (lf 7305766414088694906892) (lf 112713566560397) (lf 112713566560397)) (lf 140204310388959) (lf 1035933474257109003))) (node (node (node (lf 319495) (lf 864774695634239512) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 981896874993287244) (lf 4228259887) (lf 4228259887)) (node (lf 15101305037) (lf 8781442895090918227990) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 3288604689) (lf 918836583665713192) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 6124949611188743929864) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798918) (lf 828759099465662500) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457393)) (node (node (lf 119309428072601) (lf 5771952180) (lf 119309428072601) (lf 119309428072601)) (node (lf 13758931139) (lf 118761215557640) (lf 13758931139) (lf 13758931139)) (node (lf 16510501042) (lf 999913478297468976) (lf 16510501042) (lf 16510501042)) (lf 139647037456424)) (node (node (lf 15100813471) (lf 8486484160886587736122) (lf 15100813471) (lf 15100813471)) (node (lf 14027448523) (lf 1044949472155336716) (lf 14027448523) (lf 14027448523)) (lf 3219847) (lf 139647305891912))) (node (node (node (lf 83572078723204) (lf 9150422813661565763608) (lf 83572078723204) (lf 83572078723204)) (node (lf 16040452263) (lf 9372062994310682837068) (lf 16040452263) (lf 16040452263)) (node (lf 123710025195679) (lf 999917874599149590) (lf 123710025195679) (lf 123710025195679)) (lf 3547567)) (node (node (lf 5570224147) (lf 126450682888232) (lf 5570224147) (lf 5570224147)) (node (lf 11732417495893935505438) (lf 5903633718300100444168) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7047274569) (lf 855785095410728998) (lf 7047274569) (lf 7047274569)) (lf 3187075)) (node (node (lf 14698373275) (lf 126450682986548) (lf 14698373275) (lf 14698373275)) (node (lf 126457193447558) (lf 7010438364923710062604) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023655) (lf 1071965575314260038) (lf 2023655) (lf 2023655)) (lf 139646432870407)) (node (node (lf 11208532131) (lf 8043699256020504772672) (lf 11208532131) (lf 11208532131)) (node (lf 123159329751184) (lf 8560009907512451268628) (lf 123159329751184) (lf 123159329751184)) (lf 3195149) (lf 136348502523988)))) (node (node (node (node (lf 1335435) (lf 1144034160575987719) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 9372062987713613070400) (lf 26940786663461) (lf 26940786663461)) (node (lf 136904298930329) (lf 972885281584218132) (lf 136904298930329) (lf 136904298930329)) (lf 3162395)) (node (node (lf 139275) (lf 9371864807339775852568) (lf 139275) (lf 139275)) (node (lf 1387172460461703188) (lf 1144050653250650198) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 141302345490641) (lf 7305703374689027883040) (lf 141302345490641) (lf 141302345490641)) (lf 3391829)) (node (node (lf 83572884127876) (lf 1144034160575987752) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691389105) (lf 7453232278088559411208) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114718439) (lf 1044953871946678310) (lf 17114718439) (lf 17114718439)) (lf 9060401163)) (node (node (lf 4228128799) (lf 864793388808405050) (lf 4228128799) (lf 4228128799)) (node (lf 8043708269824413548682) (lf 7453250294686092181516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 208915397509228) (lf 972888583474593862) (lf 208915397509228) (lf 208915397509228)) (lf 1116994970222805003))) (node (node (node (lf 10000343173) (lf 83566373699608) (lf 10000343173) (lf 10000343173)) (node (lf 11879669925) (lf 136347495612488) (lf 11879669925) (lf 11879669925)) (node (lf 121510733439131) (lf 7305631311597431685142) (lf 121510733439131) (lf 121510733439131)) (lf 3309863)) (node (node (lf 1433735) (lf 105557411659816) (lf 1433735) (lf 1433735)) (node (lf 855785096216887446) (lf 114359545012250) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1900740) (lf 8191246169420499304480) (lf 1900740) (lf 1900740)) (lf 3342687)) (node (node (lf 1261025489527685140) (lf 1144016568389681204) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13356277955) (lf 999900281473581064) (lf 13356277955) (lf 13356277955)) (node (lf 974947) (lf 7231979457584931782704) (lf 974947) (lf 974947)) (lf 1035911484024225803)) (node (node (lf 14966841503) (lf 8265060181606887161914) (lf 14966841503) (lf 14966841503)) (node (lf 121509793800333) (lf 936856484028383244) (lf 121509793800333) (lf 121509793800333)) (lf 1153061708850118846) (lf 1144019866924613643))) (node (node (node (lf 1368199) (lf 83568655499288) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 981896874993303628) (lf 7449468971) (lf 7449468971)) (node (lf 53332690034775) (lf 1044936278686892054) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 14026940557) (lf 1008908577555300392) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 936825697433911304) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 131407277777063) (lf 118759605174308) (lf 131407277777063) (lf 131407277777063)) (lf 3359091)) (node (node (lf 7969822190145161576596) (lf 136347495497780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 47833655337027) (lf 999917873659625480) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023543) (lf 8560289146082511536176) (lf 2023543) (lf 2023543)) (lf 4832264203)) (node (node (lf 12953329809) (lf 9150593969139103825978) (lf 12953329809) (lf 12953329809)) (node (lf 13893198023) (lf 828744804740546580) (lf 13893198023) (lf 13893198023)) (lf 3318163) (lf 981896878281670732))) (node (node (node (lf 221195) (lf 864774697110732824) (lf 221195) (lf 221195)) (node (lf 4362477609) (lf 136347495612500) (lf 4362477609) (lf 4362477609)) (node (lf 1008928926708908190) (lf 936836693758312474) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211591)) (node (node (lf 14161191059) (lf 112155958018088) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 936831194992132104) (lf 12953575599) (lf 12953575599)) (node (lf 8121032777) (lf 114361558679590) (lf 8121032777) (lf 8121032777)) (lf 3416479)) (node (node (lf 10805797005) (lf 123151745466420) (lf 10805797005) (lf 10805797005)) (node (lf 40136939708425) (lf 8781325796003048243212) (lf 40136939708425) (lf 40136939708425)) (node (lf 206716307161204) (lf 122059750834270) (lf 206716307161204) (lf 206716307161204)) (lf 864793387331960843)) (node (node (lf 12013854883) (lf 1008911876090396736) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 972867689397911572) (lf 6107603027) (lf 6107603027)) (lf 3162383) (lf 119855827861590))))) (node (node (node (node (node (lf 548871) (lf 126450683002891) (lf 548871) (lf 548871)) (node (lf 1351813) (lf 1008911876090413120) (lf 1351813) (lf 1351813)) (node (lf 1531287650685304900) (lf 972868788909555732) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3326223)) (node (node (lf 1400971) (lf 9371810764144247308312) (lf 1400971) (lf 1400971)) (node (lf 105564995960976) (lf 1144037459110920276) (lf 105564995960976) (lf 105564995960976)) (node (lf 1843297) (lf 114361558581274) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 14161240211) (lf 119852807913512) (lf 14161240211) (lf 14161240211)) (node (lf 17114325179) (lf 7231844327605877866504) (lf 17114325179) (lf 17114325179)) (node (lf 16644907238) (lf 8191210143922015158310) (lf 16644907238) (lf 16644907238)) (lf 3359103)) (node (node (lf 14832378005) (lf 1035947767908483124) (lf 14832378005) (lf 14832378005)) (node (lf 1477237857281671176) (lf 936833394283855884) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 141303956185273) (lf 130856380727406) (lf 141303956185273) (lf 141303956185273)) (lf 918836587893719098))) (node (node (node (lf 7158066364012550996100) (lf 1117015860944044043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1035940071326974024) (lf 26940786647049) (lf 26940786647049)) (node (lf 136354476007576) (lf 118761215655956) (lf 136354476007576) (lf 136354476007576)) (lf 3326235)) (node (node (lf 385055) (lf 1008889885857857560) (lf 385055) (lf 385055)) (node (lf 12416606359) (lf 9372063002007264231514) (lf 12416606359) (lf 12416606359)) (node (lf 141302345441489) (lf 114361558630432) (lf 141302345441489) (lf 141302345441489)) (lf 3359063)) (node (node (lf 10256777031044749778950) (lf 1144040757645852712) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 141300197695649) (lf 828759097586614280) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203773452495) (lf 936856486041649194) (lf 140203773452495) (lf 140203773452495)) (lf 83572212269080)) (node (node (lf 4228112407) (lf 918836583665827898) (lf 4228112407) (lf 4228112407)) (node (lf 1495237412451287052) (lf 972874285930905612) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 14093884496544902529118) (lf 118761216098378) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 918839882200645643))) (node (node (node (lf 13221601413) (lf 83568521183256) (lf 13221601413) (lf 13221601413)) (node (lf 96768433094796) (lf 1144034160575987784) (lf 96768433094796) (lf 96768433094796)) (node (lf 999920078253867210) (lf 972867689532129302) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375413)) (node (node (lf 7600842271574581133446) (lf 119852807651368) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989973884518550) (lf 13960151157) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1892455) (lf 1071971071261786144) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 119309428007063) (lf 981890277923356724) (lf 119309428007063) (lf 119309428007063)) (node (lf 14161633475) (lf 936856483759947784) (lf 14161633475) (lf 14161633475)) (node (lf 811091) (lf 936857585955946544) (lf 811091) (lf 811091)) (lf 9060286504)) (node (node (lf 53330676293657) (lf 1035930175722389562) (lf 53330676293657) (lf 53330676293657)) (node (lf 1695823) (lf 8781541968785162420236) (lf 1695823) (lf 1695823)) (lf 17249067201) (lf 119852807815179))) (node (node (node (lf 40134926082057) (lf 1143997876691959832) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 8265123241897275113548) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701855) (lf 936857584211116054) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 14027071633) (lf 105558888153128) (lf 14027071633) (lf 14027071633)) (node (lf 104466155389082) (lf 828743704423596040) (lf 104466155389082) (lf 104466155389082)) (node (lf 1108016365787996326) (lf 1044949473765949476) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3375481)) (node (node (lf 10404224882845061103626) (lf 1008918473160097844) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 56630687883331) (lf 6493920523659648335884) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523800663) (lf 999906881764573252) (lf 8523800663) (lf 8523800663)) (lf 119852807651339)) (node (node (lf 8265006124671624741008) (lf 105558888218688) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 16040845519) (lf 6125039689778361270292) (lf 16040845519) (lf 16040845519)) (lf 3383707) (lf 1144026463994478603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8265123235300205346880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232641470535) (lf 7453277320681902964756) (lf 52232641470535) (lf 52232641470535)) (lf 3162391)) (node (node (lf 9887797105876965343236) (lf 1008889885857742872) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1532083) (lf 1035947767908483158) (lf 1532083) (lf 1532083)) (node (lf 193520556818464) (lf 828753601639006240) (lf 193520556818464) (lf 193520556818464)) (lf 3342667)) (node (node (lf 29138736029701) (lf 139646433132584) (lf 29138736029701) (lf 29138736029701)) (node (lf 1581121) (lf 972865489569316872) (lf 1581121) (lf 1581121)) (node (lf 1654954) (lf 972886382303821862) (lf 1654954) (lf 1654954)) (lf 3473791)) (node (node (lf 120957017735316) (lf 1117015860944044084) (lf 120957017735316) (lf 120957017735316)) (node (lf 12175256455500754599946) (lf 7305631306099873546252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153058410315186360) (lf 936857587298123844) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 102260353220619))) (node (node (node (lf 4630585349) (lf 1117019160485757030) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 119852807913544) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12765696389844703002698) (lf 999917874464931860) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277089)) (node (node (lf 1302673) (lf 9371927857734559154200) (lf 1302673) (lf 1302673)) (node (lf 16577405095) (lf 9372063008604333998182) (lf 16577405095) (lf 16577405095)) (node (lf 9445746397716005191888) (lf 7305766425083811184672) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359067)) (node (node (lf 10671546515) (lf 918836583665713204) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231053472) (lf 8560081958509419560968) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449944113) (lf 882806693846089776) (lf 7449944113) (lf 7449944113)) (lf 83572212432920)) (node (node (lf 12819112095) (lf 1008908577555415098) (lf 12819112095) (lf 12819112095)) (node (lf 121510062301387) (lf 999900281742016524) (lf 121510062301387) (lf 121510062301387)) (node (lf 141304358953199) (lf 130856380924014) (lf 141304358953199) (lf 141304358953199)) (lf 105558888153099))) (node (node (node (lf 1105927) (lf 1116976278524985368) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1117019159478976584) (lf 1433647) (lf 1433647)) (node (lf 15101305051) (lf 828759098526138390) (lf 15101305051) (lf 15101305051)) (lf 3506485)) (node (node (lf 3288473613) (lf 139646432870440) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184537) (lf 14497218683) (lf 136902151184537) (lf 136902151184537)) (node (lf 57731273252903) (lf 828753601907441700) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 119307280490633) (lf 1144019866924613684) (lf 119307280490633) (lf 119307280490633)) (node (lf 42336097181701) (lf 8191246156226359771144) (lf 42336097181701) (lf 42336097181701)) (node (lf 2023635) (lf 936859784979234864) (lf 2023635) (lf 2023635)) (lf 126452897726504)) (node (node (lf 87046201075363972919787536) (lf 1035930175722405946) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6375989319) (lf 8781559983183671934988) (lf 6375989319) (lf 6375989319)) (lf 1157564758855778496) (lf 136348502523976))) (node (node (node (lf 684626317392527492) (lf 837753099346460696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226795) (lf 9150593979034708475980) (lf 12819226795) (lf 12819226795)) (node (lf 69825364418639) (lf 118761215672342) (lf 69825364418639) (lf 69825364418639)) (lf 3473729)) (node (node (lf 1812111379) (lf 5771952168) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 972858892499451912) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720617126) (lf 828759099599880230) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473785)) (node (node (lf 14698143899) (lf 5772050484) (lf 14698143899) (lf 14698143899)) (node (lf 98531217821735768226848774) (lf 6272568601973985820684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040055) (lf 118760544862278) (lf 2040055) (lf 2040055)) (lf 126450682724363)) (node (node (lf 3422871587) (lf 1116998268757803072) (lf 3422871587) (lf 3422871587)) (node (lf 1008921229322190992) (lf 7305631310497920057364) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260681) (lf 123154631229524)))) (node (node (node (node (lf 1597573) (lf 1035947770123173978) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 9150593972437638709312) (lf 15503515811) (lf 15503515811)) (node (lf 65426780905495) (lf 114361558532116) (lf 65426780905495) (lf 65426780905495)) (lf 3293463)) (node (node (lf 1155205) (lf 8043699234030272217112) (lf 1155205) (lf 1155205)) (node (lf 12550824083) (lf 1117015860944044118) (lf 12550824083) (lf 12550824083)) (node (lf 123710025179345) (lf 7305676353091263610912) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 10182981044251920580612) (lf 139646433148968) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187619047604256) (lf 972867688592605192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449927727) (lf 999913477626380326) (lf 7449927727) (lf 7449927727)) (lf 9060024331)) (node (node (lf 1302559) (lf 1144050653250650164) (lf 1302559) (lf 1302559)) (node (lf 14698520779) (lf 936839991353720844) (lf 14698520779) (lf 14698520779)) (node (lf 1007707) (lf 999913479639646276) (lf 1007707) (lf 1007707)) (lf 1008908580441292858))) (node (node (node (lf 2483200005) (lf 1144040757645852683) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 119852807929928) (lf 1400995) (lf 1400995)) (node (lf 122610379350219) (lf 6125039690877872898070) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 1433739) (lf 9371981900930087698456) (lf 1433739) (lf 1433739)) (node (lf 12013854871) (lf 720658412006014998) (lf 12013854871) (lf 12013854871)) (node (lf 9445746397715736690848) (lf 7453376406470775062560) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3490139)) (node (node (lf 13745439023113) (lf 1008908577555300404) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 909828288926007304) (lf 5033730115) (lf 5033730115)) (node (lf 202317522337840) (lf 999900284157935664) (lf 202317522337840) (lf 202317522337840)) (lf 83571944112152)) (node (node (lf 14966579355) (lf 918836584202731578) (lf 14966579355) (lf 14966579355)) (node (lf 121510062301381) (lf 7453340366678639755276) (lf 121510062301381) (lf 121510062301381)) (lf 140204310388927) (lf 1116998269764829248))) (node (node (node (lf 581639) (lf 83567715975192) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1008918473160163404) (lf 7449485359) (lf 7449485359)) (node (lf 1843421) (lf 882806692101259286) (lf 1843421) (lf 1843421)) (lf 3440955)) (node (node (lf 9731940489) (lf 102260219002920) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 6493884492663606050824) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798886) (lf 936845490522554404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 119309428007049) (lf 119852807815220) (lf 119309428007049) (lf 119309428007049)) (node (lf 13758931077) (lf 999913475613114376) (lf 13758931077) (lf 13758931077)) (node (lf 991349) (lf 1044949474571255856) (lf 991349) (lf 991349)) (lf 102258474123275)) (node (node (lf 10805780625) (lf 9150566947541339553850) (lf 10805780625) (lf 10805780625)) (node (lf 14027448519) (lf 1071971069919608844) (lf 14027448519) (lf 14027448519)) (lf 3227907) (lf 112159246434380))) (node (node (node (lf 83572548509830) (lf 9371783742546483036184) (lf 83572548509830) (lf 83572548509830)) (node (lf 16040583343) (lf 119852807929940) (lf 16040583343) (lf 16040583343)) (node (lf 140202833862863) (lf 1044953870872936470) (lf 140202833862863) (lf 140202833862863)) (lf 3195205)) (node (node (lf 10134659219) (lf 136347495497768) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719070832476190) (lf 6124994647185017716744) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7047274537) (lf 882806693175001126) (lf 7047274537) (lf 7047274537)) (lf 3219847)) (node (node (lf 120409073868947) (lf 136347495596084) (lf 120409073868947) (lf 120409073868947)) (node (lf 126457663250566) (lf 7453160222693544607756) (lf 126457663250566) (lf 126457663250566)) (node (lf 2039929) (lf 114362766786634) (lf 2039929) (lf 2039929)) (lf 139647037456436)) (node (node (lf 11476967587) (lf 8265060184905422045248) (lf 11476967587) (lf 11476967587)) (node (lf 123159329734800) (lf 6125057704176870785044) (lf 123159329734800) (lf 123159329734800)) (lf 3244301) (lf 136347495596043)))) (node (node (node (node (lf 1597579) (lf 1144034161180262490) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 112155823800392) (lf 22542605918217) (lf 22542605918217)) (node (lf 16644833497) (lf 936857584076898324) (lf 16644833497) (lf 16644833497)) (lf 3195163)) (node (node (lf 385041) (lf 83568655761432) (lf 385041) (lf 385041)) (node (lf 11363716796102272647188) (lf 8486511200076538052698) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025113761) (lf 936845490254118944) (lf 123710025113761) (lf 123710025113761)) (lf 3424597)) (node (node (lf 1237015) (lf 1035951066443415592) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 936839991085285384) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911055) (lf 1071975469710950438) (lf 16040911055) (lf 16040911055)) (lf 126452897726475)) (node (node (lf 6375612447) (lf 8043645209526441345082) (lf 6375612447) (lf 6375612447)) (node (lf 1679437) (lf 8191120057635816423436) (lf 1679437) (lf 1679437)) (node (lf 2105565) (lf 118761216065606) (lf 2105565) (lf 2105565)) (lf 1144016568389681159))) (node (node (node (lf 11074084997) (lf 837753097467265048) (lf 11074084997) (lf 11074084997)) (node (lf 11879669901) (lf 139646433149000) (lf 11879669901) (lf 11879669901)) (node (lf 122610245066955) (lf 936836693489877014) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 1695879) (lf 4832264232) (lf 1695879) (lf 1695879)) (node (lf 1107989974287270054) (lf 909815093511405600) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1900708) (lf 936859783905493024) (lf 1900708) (lf 1900708)) (lf 3375457)) (node (node (lf 1261025489527685128) (lf 105557948629044) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13624713411) (lf 1044936277747367944) (lf 13624713411) (lf 13624713411)) (node (lf 974931) (lf 936853187909369904) (lf 974931) (lf 974931)) (lf 1116976279532273688)) (node (node (lf 8191210140627843104918) (lf 9150503897146556252218) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 990906280989769924) (lf 972885281047347212) (lf 990906280989769924) (lf 990906280989769924)) (lf 1153061708849987774) (lf 9060384840))) (node (node (node (lf 1630343) (lf 981868287690702872) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 1008918473160179788) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701915) (lf 1071957876451164182) (lf 69825498701915) (lf 69825498701915)) (lf 3211583)) (node (node (lf 10805715081) (lf 1116994970222805032) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276699) (lf 972854494452875272) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288199) (lf 1044936279626416164) (lf 135805324288199) (lf 135805324288199)) (lf 3391859)) (node (node (lf 7969822186296669536392) (lf 139646433034292) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 56629748359235) (lf 1044953869933412360) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523817079) (lf 891817192172601406) (lf 8523817079) (lf 8523817079)) (lf 112155286732811)) (node (node (lf 15100813457) (lf 9371954898024021098554) (lf 15100813457) (lf 15100813457)) (node (lf 14966972619) (lf 7231799298206673846292) (lf 14966972619) (lf 14966972619)) (lf 3326211) (lf 1008918473160097803))) (node (node (node (lf 352267) (lf 8043645190834743672856) (lf 352267) (lf 352267)) (node (lf 3288670225) (lf 1008926169741606996) (lf 3288670225) (lf 3288670225)) (node (lf 1144037465621479582) (lf 828753601236353050) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227975)) (node (node (lf 10403111059) (lf 981896874993221672) (lf 10403111059) (lf 10403111059)) (node (lf 12953575583) (lf 972859992011096072) (lf 12953575583) (lf 12953575583)) (node (lf 8121032745) (lf 118759605190694) (lf 8121032745) (lf 8121032745)) (lf 3441021)) (node (node (lf 10403094669) (lf 126450683002932) (lf 10403094669) (lf 10403094669)) (node (lf 57729259986953) (lf 6272586616372495335436) (lf 57729259986953) (lf 57729259986953)) (node (lf 206716307144808) (lf 127557308973160) (lf 206716307144808) (lf 206716307144808)) (lf 102263641669690)) (node (node (lf 801734203301724323) (lf 1035933474257272896) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 6107619411) (lf 6494001592850987663380) (lf 6107619411) (lf 6107619411)) (lf 3211535) (lf 119852807929867))))))
set_option maxRecDepth 524288 in
private def p25490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194633a86508c8319d432046c58d8e1b1235bc6c70d6d1a8e36386a28d331b1c34c46bd8dae1b2a34bc6d70d2d1a1636b86848bbf1c242ef46678cce1af2317c6cd0c5d174e37b85d28cef1bdc33b46318dee18c22cec7050b391bfe381859c8df71bec2ce46e38e02167236ec6ff0b391536371854c8bbf1b742a6400f8bbe003a2ecc5d9001d175e2eb800e8ba7174c00745d18ba2003a74ac0d100a23a52725c0551c95059e0cc81669d77035c01d806e9c6f156c71b4e8f8b2e3a3a2d5c5950b55374602f8dd09d73038c6eb4de381ce378a1cec0890739086e02e821a80ef016403b413180b604c21bac05f06e90dde02f83769be70d0c6f94073807e01ca75bc0e31cad3ad62e285a09ccb09dc3214635844203541298055027618d47324e959d2a01a20b3c07d01de059a759c3b907e1198e0698e6488d311ac234866286f3017c1bc4eb18b16109a330c1b1090518e631c86e50cc11a3e333868e8c3b1bd430e4eaf87b60f02019c07b019e00cc046412381da04d40914dd381b60a1a242c0af01661212301c0411ba502a630180a89d5b03a41ec80c69d5709ac1434ea98bb617a2725c2591c951a2637b86889d4f021c13280c69ca302a472881248c6b17a437a86351c95024601480909d4b02cc14346078c0e02a2751c14b08413a8602881390249198e05486030d9a198c17b4e8582723a122fec5fd0151396616a82f68dbf1bf436f854c9c9f0bac16346bb89520fd231ec33d06b1185e028821f005a01a22f8c13901a20884129800580a217c435d863d041a002c0028e4e8be301442f886171cb13a7e36686629d3b03dc74c4e9b818a0fd274cc05b037604c217ac1a300fa0bd233cc6e50cf11a060fb82488ccb199c340462581ee047217ac2f502ce199435d86249cbb397405445ff8bfe02a274bce7d06353a5673681ca9d270144065808d00d63a462f685f69d1f0ffc22e84309d1b06d4745c26906193a0e0608e829cf3155c73c4e8985de0c4a743c70b0cab1bf432a4e8580a203440cd81cb0246184c3164e83815e0a1a740c0e5050d0dce02f83d7067a0dca73fc049023939f6375866c8af715ec73dc59d0dd21bf437d463f8dae18fa73cc55f0af539de38586b18dfa1ac2329c6530e1219a473ac27d062538a671486528dd71bb437546ad8d5a1b1c388469d8dfa1a72739c55b05160a72716ce2d0ca516ae2b384630b5538de145829a8e0f1c243838e368c870f6c06345d5846602a42ea86429ce300fc03a4e6f8dca18e2736c62d0bdb1b942f64e6580aa08847324e6b80a6048a094c053015239440944e698e12194a733c0e70952079a732c02b00d117d637b85f49cc7179c2d54e618c6e1bdc3214e5f8152023c72ec5fd0dea17ca300c601015119fe372867e9cb70ce420a83709cb301a400181229caf00fc6ef4e558112394e1ea80c69c93392405446138dca184a728c6130dca1802724c6031bf2048a307c6f50c1d1a3603480a91c9217a2311c6cd0c4517762ee80a88cf71bd431a406f80b201ba30fc6f70c3d176e37a867a8bab1bdc2ff400782d2187c31185d50bb617fc34680a9000e0e2a31dc6290399181606a863a8bbb1774302463b839602a472486288c2b1854366863a9c9f048c034860f0dea17a2726c62b0c171bdc30545dd841a177431e4179810a05e2725c1ed041905e607f81789c931bd42fe4e4780ba09cc0fa821a8dab14cc2f1c5e30da939162af85a91c8737042bc4e4180be0cf41ba4dd58082375271fc5a90bcf1c1c2f386f98df2167271ec08502f138ee061830c9c0f13f47034e1d9c3a194a0fec1fd0aa938e604a83c49c6f157c7104e119c22194a324c6fd0c91178637585e10cda0c4a71ac55907f61022719c56906ca1062711c0c5090512362ce848d1c461bea718c56f0b960b2c2c845e58d8a1794338831483f307e40134e2f838e122a716c5e70cd138ae0e383149c53179c33483149c4f09f46e74e2589121a74711c6fd0d8138862ca85aa8c97192c18a85e10cd9387e3838e1d8e12191a70dc29d1beb16746fa864a8afb155c2be46e18dc2153234fc6ed0d3d38662b585bc9c2f1adc363865a9c2b1a6c357c7090d5d384e3578e118e121b9a707c4190d361a9e38486a69c1b1bb43254e0b88a20e5c1df4e098b2a169c29887070e121b3a703c57907ef122437586ed0d850fb61f680b307ed38162e1858e9c0715641fd84069c03004c01183589bff0bec172407580b201d26ecc3431bb137f62e385a09bf7017c1b94df98d9a185226fc4df0aa937de05c80bf004d37d637686fe83f307e42aa4df380be0f741b94df18ad611ea038c05901ce01c26f7c3e7018d37b607e84049bd706c423e407182a601c26f4c14b0851379e22a83c49bcb15ac2c84de3893e37861ec83f480e7016407080729bbf01640394ddd81ca0c8c1434ddb84d614a26ecc08907ba0e72252c4ad094a168223fc49d092a168223dc47f018611ea6ebc3d707e9375602c80e300e5374e02c80e300e137461eb83729b9f167418986fb0dfa19aa6e6c4590b41372e217859d0d5e1c2437c4dc988aa16826e3c0fd1b8b041c0c74dc38aae157c2ca84eb09de13c4289857b0b5237063738dbf8e121c1a6dec5570ac615f26ddc5570afa150414d4db98b2e11741ff842e9b6f14441d245798aae15e26dac3650705) (q (ReplayFast.packedGroup 6 0xf5406e83f287570b3c2c843a78f9a0e9c08483ab1e36167c3f98f3b10322efc360869d081a0d343f084c3072e0f0c120850e977f382c4188f1b0b92208c04a88371e6212221bcc34306f10eae3f983ab074e042479d8bcb072e20621d5c7e10692020403d87f31e6614441d543a7874e3d5c03d8bbf1eb62f441d683ec977f0e9c7ab808117960fb46d343a78f9a1fcc1d38e0b1062020403f8bbf069a1f846c98d2b0786168411f85cb1aa21ed43a8c27d0ea1364e3e687f3074e3d5c5df834d0fc2026c1e283d507ea039c0ca4bbf9eae020403d8d93177e36547afc3b107d93d7637185e30a712f2e040807b17960ee46d34f5b808e0ed47acc33f06b13d5e3e687f3074e382c4188f518b921682794c6a30dfd0e9e1d3845710450e9e794808100f61ad434b8f51103211443f0834d074d3d4635886c1012a20dc22f84889e5f117c2454f1f87f61a742034e0b812a20dc79786e90dce1a743588dbf1ea21f8478f88190fe63d341cb83f90a1e142c138852907b6101c1a48e0a9eab1e647a9c2ef05b53d4679786eb012a20dc2ab85950a221b727a7c5111e2d3d36228855f072e111c285851308b6169a7a5c4bf097a01341a083589e93195c7068e729e8f08e41744f4583c20cb2796c4511e593cfe2298f3e9e871a742318f418d82122279fc17508913cf622f84329e7701f40408f0b07fa1acc79cc69f08113cde2a582dc9e63118c4034f258abe15f238fc26f061919660e38490812b020403d80950cb21a5c38f87e11e2714441d4471f9e36167c38f807900fa020403d809b1e2620641cb850f07862e1411b835506ae05cc0134f13812a196c35b8f1e812b3c6c2e288230b8620c404a88070ac6116c70387cc812b025440c8f130ae6155403e807f05120a3c7924f139e36171441185970b8620c42ab859f00fa02041fc84350d661adc358869f0dfe1b0428887e101361fcc2048109032a1a560e08490812b3c6c2e188310b8a167c38f8079010201ec79883f9100e1fcc2b186950fc20e5c225850f0a1609c4291816f018e025420f8bca8d2b3c6c2e18831010201ec2888f130d2a0ea2798cf1b0b8620c42ab859f010201ec2238449072e1f8428883a90d2e1b8c2cc8f309e6b113c2d04f338d2a1a7c70188069cfb158c2be8e7d062907560ef81d5018d3cc60ba87989e5f3cbc2bc8563100d3cbe27f87509e5b0e5c2234f1f80fa020478f4f2980fa02042298f2c9e37168478d84591e513cb678f88189e570bac18a4f298a221f82793c2390a193c9616e87989e373c6c2d04f238b3a14ec2be4f218df20a2c73482dc9e3f3c2c3f94f1d84720b8a78dc07d0102114c22c87f310321f847858f170d2e1ad278cc28b05b93c5e040807b07513c5673d857c9e1b3a3c78686b29e271bac34f8579080e13c4788c34909793c3e0e0832c9e1b1bac2be4f0b87fa10d2004c6010012083a784c081079a17f2783c08301b2031a782c451089918ae0e5862b01192e9612b826317493c0e0188053019a3c0604681230c1e17ca77fc0cf074600d40474efd819e0e8c01a86ec9df7115c0ca436d805e0df41b68ea900d512de1be8d44896312dc2cf84b09df3023431581cc9def038477ac0411bbd3bce0d38e6a895712ac2d04ef1885611f2777c3d909053bb61a285549dd712a41f64ee984d20c747714ee79bca0d62194c3290b413b961fe842e9d7b07a475e86169dc703a41434ee180b606e40634edf9d22023a756cead06193b761cf808e9db703a41f84ed9818a0fba756c28f05d137be13481bd1d5918ce0de8dee83d707ac119863304053b5e19a836a9dab01341ac4e658372016c7324ed38262008c6fd4ed1839a023c315c5f50c553b261f38ec885770aec15a85549bdf09dc6f74ecf87c60dda766c60d0bed39b673681cc9d970f8c6fd4ec98b723b02763c28b05ad185630a82128bb337e42ec4ec587ae0fba37ac0d90de93b0e19e8dfa8c7717f431d4ec184ee14a275fc49707e93af62f4867b04193a8601f806e9d270c3c7424e63839a121c20f4e5f8c8e1abc2174e5b8bee184c7354e458b3a19cc18a4de586821552322c5c31bc918ce31986448bcf179c2d34709807a01ba382c6ff0e071b14244470181ce0fba37ec6990dfd1bee07b81308def162c28346f5894a0fd2162c0430c490af615e85510589001e04080068ddb01ec72f46e58b2a398a370c3cb1cb51b5e03d8e928247066c09146cd83363a822f8c19b0be1024603d80908d971654722406d80a201b2034c05100d101ae028806a8867165c219442f8b2e10ba106c055041908ce03f823282d301f40b4436d80ae0db2046c07b01190e36040838c86d7015c1b5437180ae0dc21b7c05706dd05ae03e816a84230154108421380aa084a107c055041d04960298124824f014c093438b81020e2a047c07b011d0a7e2ad829e853b156c14e42a18ab60a82206c5590819102e2ac840a88131564204429b8ab60a6a1c7c081071d169e2ca85a685af166416b44358b2e10d2218c59708610b762cc82dc85b7166416d42d98b320b622bfc5570afd101e2ac84068b5316542d445ad8b2a16b2363c6ed0dc11aae37686aa8c331bb430c46938dfa1bea343c6fd0d25175e37285d68c671b94319460d8dca18322fec6f50bf9174637a85d08ceb1bd434346738cea19ca32ec6750cb9) (ReplayFast.packedGroup 6 0x4dc5f750358abe169a819c3970a1540c604d83c4a05f13b420f502d82aa079a815c151084d40a619c838a82cf0ff4203869b0d5e39a4218816703960bb416b50278dd2192414d5025817602b409981e717d53b360478ecd022d408e1b28b509c0b15ac70250218382056280fc3fb1c6540760cd85fc97d7016c02c8bea9f3b15bc1658f9ca03704cc2104bfd980e087c5fe50198cd6334613e831a86db0cd41b6474f80ba016458f8cd1044e33c2276c74f059a13b2808c21d043e2cb2276d01109da406402c90150e4602f4056901b04423f641438d52a03701747ec8d14a03302ec80880ad03ce13b480b90191fb2330280cc05b02723f64637501780b240567ec8b54a0273b8c6ac501185961d3a807c05916b91d3e2768d83017e02ec3a785c309051d3e05f80bb0b2215ac24144ed817e02ec3a7848309d92fae5ee8beb15ce016c02c8ff5826a2be25f5c05b17ba01645824bdd97d604e409d8bdc97d72fac09b8c3a9fb70064008811c98f704dc62c44ed89da04cc05d80ad1fb631ec666c2cb03cd31ee2768fdb0b16016463d8fd916ad31ee02e805b199a31ec6264ccd80be04e47fa8ccd197a0dfc3a34c7b80be016c63d8c6b06fe08943a3500b8fd204443b144ed89da162c3a780bf0176120c7ed44ed89da0b343a7900aa01b017c6b844ed8e9e13b4805c0bd0176017402d82bd0ade0b0c7ce828f061940268028e20a00f14542d344ed8e9e1d0c2c184eca00b1c0c388500386264006339871289db13b4165872a89db1c8c02e805b09da0bac17782c7051e1ca2276c05f00ba09f418986691b7e38842d685650a2613b439d4fff88a605d40c74ffd8c920a727fdc13902762f827fccd210e753fde05e80ad050d3fd602e8059192a2c441128ccc9fe7114c2d04bf580ba01645fa8be7044a2b8a7f8c1111fae3fbe3528e729fdb017402d83071fd70a3c1634fe98e761cb41b287368e9f1d3c2104fe780ba016458d8cef044e333a7f2c221043e33527f1c2210e453f7e02d805918b22ce409c8ca68e9f0b343a78fda9a43017c02e84ea8e9f02fc05d847d0b8615ac056805f1c0a3f7c1fa8d6d1a421d3c3a583650e8d348602c8b3900be35b402d8c59009e006c0088221043e34cc66d823d048634845d585a104b200a40658451086e10e41ac8d77190e358c1e483a303421bb27f0cb35044234c27efc0bf015a01741fa8cfc9fbb122435386be8e9f14143a74fdb9afa3f6605f80ad07e93f5e0888e349fab041407d818e9fa70a3c1724fd188a606527e7c1e904c2083a7e6c04100e93f2e27085d09f930ed47e3c33f07393f162b985bc9f87095c06786009f83110471e4fbf815a02ac19f804b004d035e06b8dde9f7b064477d8fbb81f238f27dcc05b00b2078c0ad401d80ba086c00e80c69f6f15c42dd4fb58ac215e27d9c5cd0b413ec601e80749efb14fc2a08f7c896b115c25a4f778ae60c047bb4faf872e0f0a7d6c4bf097a01347ac4fab846a14327d4c59f07220f027d3c45f085d1bf637e8db69f4b026c1244fa3865609e42994f8d8ab63e327d0cb1b19ee0df467c4f9f8ada3e762e5858e9f371b74706829a9f3317640914f979b7e16a27cac45907813e4e3248e729f230a747c7c6510de615f27c2c083010a3e127c6cdf51c6d3e2e3748f898c9238da7c3c5571cf613fc2bc4f8588ae07840c84f8389e212fa7c0c111053a1a947bfc3fd08113df62048f7b853a1a9632886a49ef300a40344f778b8e16fa7bac6e30bc614c27b9c6d50dc53dc612480b701560a1a7b7c089010e143a7b6c5990d253dae28886fe9ed30ce45df4f6787ea0f027b2c28b1c353d8e22f84309ec300a40358e9101213d5e0ec832c9e733ce436e4f559e52101a2a3c26d03f6086a29ec53d0a8e1062799c6b10d82122a2e8c1f50435015602a81e90ba10dbe269836e9e6302041e585fc9e3708ac6814f17819e03545694f0f8aca16a276ec0e51d4306c40634e7787ca0dda728c0df1d4136ee18a866b0cda19243758dba8e0f1c1c3734e0b8a6637be2f186ee9b4f39dc2184d93885a0e2a6a8c6230bf2023a695c6c50dfd32060658029093e3b741f7426f810e09bc0634bcb820a38f25dfc5d30bd52af60298e509577013401348378b8a16ea418c5750aa90f7606280b3043600546ef437987ba0de2411c4890d821b0c34e86eb081a10241bd853f0af12066706866c900f0be414782e28fe7116404d81948f6b1ed419847cd85d63c3a3dacdef09710e9e1fd83a68f33118c2d5876f89161d463628710874f16ac204869f0e190c5e2e585a085b7118c2444095874e0b6c40c83171046025441b845f010201f479e873d8d623d0218bce0b10620b6c40c841d0e7a1fcc79d81110edd0b6e22985a105b60c5c3cc42db9c1620c42e587b50b92208c04a883700fa01fc17782db0cba1c4c2d58806862f05d4705883108a616842e48823062e01f403d807f157608e45bf431788a6382c4188095106e01f403f85a10b961f343da8193032a05d40e0879905de0b6c32a866b0ea20c5a3f0c5590dc51f362298e0b1062025441b807d00fe17242e588230f6a026c3f085111e2e1a4473487cd02ea3d5255dc45302fe1f3604a807d010201fc3e6839708963204285827107ce14a23e6c095106e121c2ca807d010201ec3f0851107521a6437f8abd1576))) (q (q (ReplayFast.packedGroup 6 0x32c014807b082a06a41e7805d009e141c25d84c717d22fdc033813917ce0d8c5f24bf780ba013c0018bf7044e1d2a5f4c05d009e2ffc5f48c0f17f204e43708ea90c2d2f865fd8c108bbb115402d8d6717c104a65bd849300b604a420a8fd917c104a62498b7b079e049c02e805b188e0dfc65d8fd917c230140d48ccb16d60ef41da8c251b223044005c08104a6088406985dd001604a2665cfd9073e2fec60884591b210c9619285a097f7032c014805d180a013c110836317f532ee05f80ad208d311e02c80bf015a40f25bdc05f16f6311c60f4c778b1605542124c69863a3fda623c12719ca00125bdc00516bf365c7ec44b78ca20a82093c127050200140a5cd671fb1049e02c80050926017402d84b7182e2ce462c8cfd06fe06a420a8d7f0976052c66d8fdf194e00b410f80d100d217a43078126896f017c6b6414b82963f6a140c01b002211641ac4005800a115c0028281017e02b422c83ee8503124c02f8d9f1b4a017402d8e6f06fa365468a8c6f09761054671821f0e9500162498059202600145aa904300ba016c1e7849506fa365468a8c6f1aa612ec0d4841501a60884671871d03d21772002d013092602fc056805b009e0a047ec800506fa0dfc63484b718a6319463b80d3044212ec2528c4707e23104016839f0772067c1b18b7a896f124c80982811fb200141be837f18d212dc6ad904d094a04e466544b789260014809828106fa0dfc6348415017e02b41f8904916be12da634c0bf015a01746858cbb1a39001602f805d1a1e017c02d8c692026017c0028d48997741241f8400585023f6402f80050272129465d400584a60a0411080d3092606a4002504d879e013c0d484150e3a000e069822104a617f455e85e9000601a25afc2210e950a0602c8b3b1fb2404c249805f00b601645968b4d15fe0f3c0d4841516be0164278871d00ba2c8402d8aff00be2d3402785a11f6612942c385c50f5a2c3c405880f05020c4482586ca96bf124c02f8059169a016c57f841500ba2c848098b2d16be088c3a5504989760ee4126503f882a1d2a809c49300b2364459d8d7b017e02b402f83f51ade35ec02d805918b610542528161207e1cda6d2c4951cdd36462d083251fed2ff66c883811b491d2620a8800895b017c02c8b4c892b0dfc6d6449397fa124c3a4901306fa12b43768d9b092a3652256c74917fa124c25650138926404c821c05f1b3d404e3a4849317fa404c24a84ad895a168280ac21f1d79404e02f8da2895b12b424ec5cd017a3afc24e8ff71aa53afe8098daa895b02fc056805d00b6013c0698ebf06fa0dfc80a8221202e366c6d58c751b6612ec25683f119d233241cf83b9005a066c1b18bd8a02f016c250849d198217c463750159a36127468a4ebf95e23fb402f85f11d7d3fb602f805b18d13afe6d184a119751d2624987491cdf01645aa46ed8036004422a835886c7094c0f486ed011e0d8c2fb8e6f041d30ce2b5858c8e932ff4249847f201d18c628e85bc89272ff4318805909261d2424b8ce516791d2624980590c62339459c44998ae63fb2249cbfd0c62124c1be834900be126424b8ebe8933017c00c80111b6240e2249cbfd0c621d246198493093216827c7cf8f1ce530ce6198fdb02a2052c6554ebf99ca35c2619c05f003200446198d711b63054408e4c3398620dfc6198d978946359e25385a099cb05447ed4c3381a2017402d8d9718e2345c6d8819b0976339473686169863006400881330239308e6b184971acd2ff68178bfc9843087c66d4bfd80b240543a48c21017e02b41bf8c23208602fc056805d09760fd468a8bfd19c5308e1be80bf015a0fd46ca4c21817e02b402f902f20992bc602f805d1a1d18c6318805f15e2307a60ec01b00220d62578c05f0c62308c7ec8497184118c605f80ad15e20dfc3188c3118563afc619463195e21d243188fd906fa306c60e8bfb89762fea60ec05d180a2ff610f874c8c632bc41be805d00b6405c5fe8c051836309c24d8bf101a23fec25d8bfb005a080e0f4821f0c2e17ac318820297fb016c02c8497093e30745f18bf302b604e402e84bb17fa1c8a80bcc2f1852129c6e680bf015a0fc2578c05915e2412480b84ed084e2bba80bc059202e2bba0f8c1f103de177a825c4d304c2180433f8371001a04a2824c05915ce4124571815515dd412602c8af100b607040ad902f202f125c5764749817e02b402c84870e92405c81ec3f515d9405e2439016a0570dec5a35017a02e13b43a480bf015a01641fa842716a9405e3a480bf015a016480b83f51671405e0a88749202d1776129804f0bb91d263a4904909da40ac81e5049a09213c482583f70afd412e825837d209213b405f80ad00ba0fd468a8d950976338c10f8752a09702fc056805f209941263a4903d017e02b402f9049209641361fa8d9ea09713b4815504986fe1d2481e84ed017e02b4815904387ea36b23a4c0bf015a1d24821837f208f0fd461550458c920a82821c0bf015a017c8214749817e02b402f874920870fd460f502d817602b4816474986fa3f6460d805d180a13b425d8bfb043e1d22820cd6f06fe361281fcc5b027232a281ec0bf015a40bc1fa8d7aa07740ec1c0837d1ae540ee6b0837f1ad140e66b68fe786fa358a411cfe51fcd1d263a988230e9140de02f805b187a) (ReplayFast.packedGroup 6 0x12ec4114b07817e02f40568ee307e20fd41db8fb2895b00141bf80bf015a12b46bc8af1875a0fc2256c00506fe1184001805d1a06198c69c861719be016c62e80ed00be4104015804f067212b430886e1024632b2256c05d1a06013c253823d1a491186002837f017e02b402f85e90cea118481d90411afe12b425483ef073e0eb46bc8ae387920ce41c644618bd611845718af1000617d4015801b00220d641cf83b5011e2eaa578c003000a016c62c80ed00ba33f42f4802b1aee020419c805515d312ec66d4ae388c212b405f80ad00b62b8c35d8c5a95c702fc05686bb00b20014001810900b6057c7ec849f16c6360a256c5e90c1e000c02d804f15c612b4654812318b52b8e001805b0bd2183c0278ca702463162256c0590006042402d81590bd617d401580bf015a365c1f7839f07722b8c256845b084f13b42134ae3987611c45b944ad800617a4307800501da12b4655871b8352105409244ad800617a4307804f024511862f4860f000a0df4001805b1aca358c62b80ed08c212a46118ca3082a1b32230c00506fa3f646b14005895a017c00284610dc235b2333c2eb057912b602f8d6f000b118402f860b0e36352438d866708c2000c002805f01a63fb409b8ae3095a2bc4110825309763af467044ad80be02fc05684ad1b3e12941f74ae39fda017c6cf8bc515ca04dc06980bf015a017c02e804f1a1e367412986630bd217ac2fa8c8115c6368a572c01b00220eb41ac4ae383523cc237ac0bf0de91c6e001800508c2017c02d86e10e3604dc633471b800a118402f86e102aa182c02e8d0d1fc6351a333c461000a017c3338bfd0dc21992333c05f08c2199c63b8d9e8ccf12947ec46659b1e0e046d0460b86463fda256cd9f07722ff2230c0050006017c2308ca5095a32743058665015a017c05f8d9108ae0fbc65c466580be36441dd8cb88c17017c0158b8f0196182c2fb808c8c17017c02d8c3d01da042481b86131de632bc7748cb8895b000c230800500be016c61e80ed021240dc02e8c910cc617a42f5860b0bea034c015804f022e32e42568cb3069a0d2c04784a7171e325c1208c8b00aa020438d83b1196d12b602f801b00220d641cf83b9011e2e3a230c4ad0cca0014001813b00be017402d8d0d18ce351c331822104a6367c38b84608ccb12b4002800300be016c63380ed1d263fda230c19b01da04ec068804f0bd217bc30785fd0c5e1b340e6848708c240ba303ce910cc512b60018109017e02b43f983f0894f01fc0f685d2892700c4238c0cd011d0d8e3068620800b016402f80051695033e2e48dc8800b001402c805f00b62bec00180cf161204d41b184ad08e2107402f805916a213f402f805916a214043a9447180b2017c5a88b3508e21cfc2c184f51ff111c602f805909fa2d421b1c05900be00140678b09169a13c4001805900be016c57d8135166a02f42c583850d0a1bbc2bf873f05921d4c77187b704fa2ca2067c05900be12a45a6400580b2017c7ec8b4a800702fc05680cf07ea0d8c02c8b3900060d8c0028126838b0164586412780be01645a5902b16b100160e2800502a23ac4067c36300060014249805f00b22b9409384a708ae033c2558b08819f115c02c80cf09562c1a067c059019e12a46728ae2819f0cd41e78487017e02f402c804f038a1f5c58681a9082a061456e8ddd1656033c332866706e211c426384d30b4614a45ad40cf80f6094c0678606894f049c1b1800500b22c142548b38824f0d8c0028059024e365c59c412786c6001402f8059024e3394574412788ae124c00283630b42129c3eb8415024d1f5e02d805915f9049e001800515ca168425385c50b9a1624407880b0f5a157c2be86ef0bc640c409341c580b22bb2093c4fd0e3a124c1e7819f06c6001402781270fae054428887370a6207148254ae586c6001402e8059163633945724363800a0d8c6cb8fd906c70d8c002805f1ada339460f4aeb827239b403446e189523f621b1c36300ce0df4249800300b61b8481f8c628dc31b841b1837d0006001402d84a915d62f7c09c8bec95d730c41b146e186c604cc1be80031fb62baa1b1c36306fe0df42498003000a02fc056805f0dc22d9481c83f500ba33dc20a81a9079e013c254873719461074068871d209a202c825857f1bde14da5b2c493000a000c1be83630dc201745b2815118062bac22a8d91209a30325b2c493000a000c1be83630dc22d8e20a873695d73f6460d46e1817e02b402d8c6307ea11546b3436386fa000c24980bf015a016c1b186e10e6e105457546e180060df405f80ad00b61b84575c3f118c51b86033903f092517762548ca286c70014001837d06c6054400180bf015a017c1f8903886c702fc05683f11835000e00d801100060d62093c0bf015a01641f88aec8007049c0028019002236c400141298ce60c4a001c49316f6001409484550bba000c1b1837f1ace30aa1b1c39f079e017402c804f15da2b9457983ad099e2bac37083390cfa002e344838c8007124c5bd8005024e04a42ee8415069213c42c58003070e1a14377857f1015000e002812709262dec09485dd082a06a422a83cf00ba36441b1800307720ed46028c1100163092001c05d009e2dac5b28b67075a12a45b48b63010204e40014363873e11542ee81a90b1636445f083ad0952)) (q (ReplayFast.packedGroup 6 0xce40cd805515ae03541298203029610543448ae10716125c778420f82aa01645868add077a083c6c88b2a841f066c02c8b530792020402e8b1f026603b402780d5041d0d76093801b00220d6409384610766364409383b515ca002402c835d00f62b721aec12705022b94004846102aa01645868127076a0e7c572800900b22b740cd80090266000c076800500ba016402780cd092617d40a58b1f04a62caa107c2531c91080e0cd80d51579049e1408b5f024d07166cb83f48297184410785fe824f0014004805904062cac14084610006049c0a5825302aa071406a8155038a04cc164819b01da013c38c835d0395049e02c800904060014595828108c2000c0aa81c50296094c06a81270b16066c09980ed009e0d7c1ae8e6286bf09f438b435d8c5a18a430985fd041f0d84092420380120a0423081550266000c02c8055038a066c7fb84c3061e090c56e8031019a18aa0a5c05d00b22c7a02ac0bf017a02b4411400980120a0405f80ad00aa128c1fa40558012052c1404009800a0dfc1be800300560a04230815502660174101849d06be034410780091a32342402a80691b2212ec3a7405586fa017468480ed017e02ec2f4860f0cea1c6c3668c1d1a2e0d741b0839f076a11f4689842b07150026068837d009e0024253849f00aa36446a1449f8c2e127a02ac04f001200ac07685e90c1e1b3460e835d076a36446a78cd701020152253c04f00120dfc25382431aad00260cd80d101da198c11082530bd217b4307867b0d9a0d941b08008894f066c068837d01da013c25d8d911a86198c11082530bd217b438b86010c1e0d84366420f86fa0dfc10784a7177a12ec5ea44a781a200ac0278f0088ff17d4046420f81a20dfc01580ed00ba013c253847f1a32083c67344a781a202fc05d805d172e2e4c10f86170bd2183c33d871b0d9a3bcc5e983651772120c7e785b917ad127e6c88cd6841f01ec107435f86fa0dfc01580ed00ba013c65a8c93198a0d7c5c8807b019612ec646820f83d2083c30b835d177d0d7e1af84bb19190d7e02e8c930056013c0f48c1d076a364465f8c9f01020ce45df8662841f07a410f807b0196185c2f4860f0cf60154092835f014e083a24ec003000a1184140820306fe0df40158155026603b402e804f0036004424e8cb5192633141de84bb06b22e4464683b300f6032c30b81e91ed232fa24ec00506fe0a0400180ed093a0ef424f871b205d127e00d801106b20e7c068802b00ba18446fc85f50bde11c40348b9717aa087c25d8b92893b0a04230800506fa0dfc6cc847f8b16107a101c37d06fe0554099847f05923fdc015805d193e355c6a18cf101a212ec1018cd688ff0dfc1be847f04f201741108d190e9e12ec684447f86fe055402e847f1a3217c4662447f81a604cc01580690bd20df40aa805d009e11fc25d87170e96342465a836104a6407223fc0d30056121c02e847f1926066c575447f81a6094c2f88ebd1919105e20285548503000c002810900ba127c1be81370502105c6d28d151b2a11fc7dc8ff71aa6034c110825309763af4671447f8502001424f837d082e3654376805d1a2a000c09b846116c636ac23f84b9093a182c6a9449d80ba345409b8fe288ff405c24e4417800a0a0400180ed093e04dc02c810900b6129c0ad8b6308fe00141be8d9b15ca12b43768fb3082d129e2528280882f00141bf8003005602f402e8db31a362f646d48ebf00f60ce433185e900aa12ec67442818006127c09b800508c2105c1408415094e1cda140c005082e1c8c24f837d000604dc07684610212017402d805909da1cfc0ad81c1091e1b243398fd91a2a36543a487b7050236446a986630bd2183c77983148e93017468a83231aa608843a94723904a1d242764417817e02b41fa8005093e0df46ca805d1a2a36941bf8723082a105c2bc86f10d8a12ec671821f09121d32391c003093e04dc002837f0212016c02c88010e6e15fc0ad86f103821c563628490894f0b34405449f80060014084805b00b21c8c24f815b094e0d8439b44a78e460164001810900b6127c0ad8b0f08c2001438a819b00b2017459080ed009e048c3088b431c92033406a8b5515be2cb42568b49066a00e4253823f16492d0e02e80591642094c12f8b2d18d22d0a24fc05916aa1c8c00280bf015a127c1fa4b2986361244583c6c50ce1127e02c849f16ba10540ed87368e4701640028003017602b40998135161e2d5439181e7093e2d7420a900a8e4707847ec45dd8a9e154c16344618006016423085dd0e4604dc59d47238bba016c62d45dd800604242308beb00b2016c2ee8af90dc231ea2eec05908c2000c09b810917d61b8459c446180b2118459c80bf015a17741fa46f5806203b40cd8e5b08e117762ee846100b212a459d45dd80b2016c2308af9000a000c08481590e6e2cec20a8497167912b605f80ad1d65118623080d101a6032c2568d3317461bd464c44ad88c20344065800506fa02fc05684ad07e20fd439183b90bba3592391cb8d09522eb2256c46101a2329c03284ac877b006c00883bd06b112b605e80ad0e4607641434461800a0dfc02f805d08c212b481c8cfd1afe185c57444ad80061184002837d017e02f4056805d095a359467b86631a5e208e77183f509463eca256c0030056118403484ad160e) (ReplayFast.packedGroup 6 0x342e042808705cd34261f38dea852b0a5414b802699e30214041819299cf079c0c84ce58ab6386a671c2fb065903660c7819301b2079a670c6f31e45335e06e83f49997144c5a94cc5818a11f265fc1171c9a073265dc5c705f616fa65bc55f1f2132d622e873d1b7120964128430996714142c94caf88c6401481a4cad88c62812632c2f9051e31922c1c5830a6132ae2359034994b382c73c4ca38a2a13cc2984c9f89d6139c64ec3e51bf52f961ff8be4993305d464bc28f060e0b92649c28f060e0b8a646c45f0e7a2d32625c5971895322e349866b06353206289853298f71aac3594c058b86301263bc3ff085d31ce235845f152d31c62ab8f1497fb157c5fe4c6d8ac2158c54d457b8aae15ea181c28f06060b8a634c28f18cf15bc2aa4c658bae0b1c16481308bc317842bc4c6387ee39e2606c279181929f61ff8a7c98c3116471c4c5d8ab21a4a62bc183049531460888408988f19446234c4b87fa308a623c5410535311608888f4987f118c2d34b7987f62de216dc6c505b530ce10084be984b11142aa4c238ab23d5260ecf7b1fad303e13c8dce981b070418d4c058ad616ea5f5c55f0b2a2faa601c3470aa912de25b859c97ff0a3c17c82e491eb3df447a4bfd8ac628325fdc20105352fe6201817708912fde32786510d4616742a1840a97db0c1c2b985be97d7156c78a4be9851e20c25f3d0271cf12d465a8857c97cb11ac2174be18b862b4a3e7c0030f9d2f7e00187a497ab155c2ad877097a706d41864bc5960e0c6a5dec1651e312ee6011801702392eb674b857c974707440634b979c3a3b1a5c9c5990ab63d925c8c2ef1cf238447634b8f8ae213ba5c6c4f31f692dee70f85a891eb15f437486490d3a23d25bcc6a508112dce1a484c296d736e470a8e3496d3039c1fa4b67a04e15fa5a9c50516a52d96150840896c7141425e4b5f9e52102a5adc565200d0c1618282c096a715b42724a7788be118c53b4b51a08a1ba25a6c3fd1f4d2d264a38943129225344a78b2387fa3e9c2af8b2296870ff47858e15080d2cae40c831a964b1abc35f4b239c2615e258fc28504992c7678c8e1d1c6d1c1e383857c96330d9426a4b118ac6260a586cdbf15f92c2e1ab820709852c0e2ab855912ed2c0616e893c95fb14547874aeb86ae0f12572c4cf06c12b8e279851506c12b8616482bc95bf165434986e91cf12b76001875a95b709f47ae4ad784ca0a1a56ac40d05431a9415047bf80061efa569c56b0b7d23d620488258a960a72411c5991e41200673d857e8fe3158c78a47d788ae3ef23a9c0cd1df1045606681148e9f01ec7e1474d84b639623a5c37f20551d262288fae86df0f441b747238062023236bc0290dad1b8622986e08e33054c0b3471788b240c2091c0530245024606580908963171c25843bd836e0ef206bc5c3186500ee01d80d68deb170c70c46ed9a52349c1be8b228dc305d422546cd8892154c174466380fa01fc78c462b87ce09c406346178ab61664371460d84f20cba305c109054112d60f084b48c0f14142c782a909cd175e14782be8b67070413c83308b071a6436c44b186023f12256c553058512ae2e285be894f15a42b18567155d128e07480e50961127e2ba84e4892b125424ec4f309fe23d224ac8f709ee293a230c46116a911c6070828688c312546cf43bd820e3f021ddc1451d750d862af8e430b4d0d7608384451c79059e06f807681ab0e54285405583b2171c196400981c201da002c07700ea02cc00b8dfa8007016c004805518de3f6402a8009000a000c02d80d506fa319463784ad02123bec02d84a518dd035602d805915fd01560048461000a059c06a80bf015a006c0088361017e02b41fa845900b630fc02a85a081ab059c02d800908c20014001805d06ba00ac09d849d073e03541dd8fd918962de46c884710c0e31421ddc59f1b99035624e849f077a0eec06a449f817e02b41fa839f0276034402d80bf0176017402780d518960ed46c885a118da314404083c90672094c33185e90cea17f41c5819d033e10ac6308c710b66120224ec0bf015a006c008836187de0d6406a435f88b206521aec0590012016c0b38fd915f90a062f986750719059e6cb80090fae001400480d500b6000c084805d00360044015837f18e6312c0b38c3f1ff603441ac84bb073e311430b85e90bd619d42fa847116f23d6c5718c6c82cf1bb425540d580b61f5c1be8c6280130a0423080d5001105561fe8406801300241408461000a000c0b38155026e0d74690858308490d7602e805906ba0d7c2678b1f0dc22c021afc7f102221db21aec05916b21b84589420f8d8212420b3c003026a0556004828108c200140aa85831a423fa20aac009084a0a02093c5a71b8215f208ac0311da103562c5800908490156193902c80130a040018461000a0024093835d02aa04cc02c801b0022035402a8b0d0dea0e7c1ac405581aa0d240aa8133183a0e7c02a8114829734ac2484115806201ec076805d00b2013c0a58b0116322c740cd80cd08e20f2419c8ecd0bee17cc2fc860d0c26175c30e86750bfa18bc08a871b051a0e2c12881668297022c02c86f516062c2c78b82530792052c0d48b11092e40ba0a5c04f00f603b472440d582aa04cc07680bf0176017402c804f041e12b460e8adb15a62b541cf80810792)))) (q (q (ReplayFast.packedGroup 6 0x6240c580c7037e0a9c20f8ca88117144c045845b0c69022e5a483ed0b06245404582eb0fae1b2c550458387da09e420f8f4316222a82045c3ed0492022c2c143f38a1e0f841f985288c6b18d4337836112ba25dc4b58e4d131119be4af898b12da39344bc4635931e0d844c843f3840e08140ef850f07c2022428980bd01620304135827504ee0fcc229839b004e05cc2018481890611221f9cfa507e6143c0b8839d0902008c1a38e3d0c69160e48a8a130fae29942c1845f118209f46aa46358a1e3e946ec8249011612ec103820109e20e240b8866f0ade15546ef82890c6a1bb44fb858313ea0a6c32686470bc636fc35789fb169a23fc13e853693f726dc5918a5893eb27c464689f493ef165414489fb13ee26f45368e3705de2c36586864693f7156c2888f9a8ddb13c42c189fb120a2704515827d0dda34fc16a8c848b0714442c18f1296470bbc57e473d84fa382231ac73d0312062c48a8a130fae299422f8b571a2e330c6148d2d0c6a3552532c937119225cc4b3895905de09f41a68d3c8faf25944ab88c70fae25c2509c949127e251c4a089431237117c726491592be25b4467894f12f21f5e13e834d1a851cf62d085850b0e0af47a1811f0e7a1f5c6898d7c8faf25cc4be83fd08d629f239ec99112be25b44bc8d191c9919be100866f0ab61f5c79589151c6e0a6c4ee89d70a96117c39e49158b2a191c32886af0b3a14445378a6b169a296a3ebc55b0fae15142a0828b0af21ba448a869306c214444dc846b1375245647085b913811f5e14d86510de631b2337c66f1e5624ec760894d05de34fa337cd2f0cde3d9c374827d0d62232446388cf169a230a337c949129e251c591894283bf143c0b881df1f5a143c1f08eab02e2077c10382050402144c2788f650cde14a23d2c05b01760c3415e466f88ae3d44044866f0f4a1f3c3eb839b17cd1f5e1ce834710620a2448a87d70536193432485e30cd614cc1898511137e0bbc53a47d78fae282a48ac55b122a1f5c13e829b1236240c32885970fe314442ce47d7943a159c50947a581121fc4532839b17ce000c3e887a50fae1dfa5f3c45703aa009c5f3817301260642532c39d068e20c4144829b0c9a19442f186f30a6615e473c85110ac629923f8c08904f2092404987f107362f9c00187a504fa1d1a5f3c4571ed2031a3f8c39d068e20c414487f104fa0a6c32886f30af239e42b189168fe32f9c2ad89fb134a283428885990fe119be22b8f51194a24ec760894d132e0bbc189866f0a6d329656e8457011215fc65282790492024c0638ead07363da60b78475004e3d8e2018448994b3d9c4a789410a223292588cf631ece15e473c8b109ecf1bbc37985e30ce614cc288831312da0bbc4974ead9ec609f446288c71d5a233a7b1c94f1ec60d827b2c4571ea214842834f63928e11ac4a24e098a223d72509c9f91c12284a795caa70b2e3caa704c46b1c1131b62bc8e7918d93d562b08a9a9a5f15e473c8d2e9d5b11ac1b047d785de1b2a0efc09b1f4a0e5c1358287015e077c3eb4eab849609140498eaa8d9b0f84044854f0806009c05e8d210a51088e111822b163516e62888f8682e308e4286880702e205d422986cd05ce09dc2dc81bd1d5932a669a8b3b195233fc691863518313d0e4b2895712e20d346ca4aa1930232d44c741718472143428783e102e20e741a38aa09e572a2c53a8a1d125215642888f2984fa3dca48aca0b04fa2452760c94d04fa23320b8c8070472143c044850d013611645858fa5072a092c1358205050e02b4072802702e20642550c239051e324c4188ec105c5201e11c880695232a845488a6b154e118c2b38e098a223822791c4571f653c862b187c09e2f05d42264f158aea139a53ec5670d5a169a1d5c5c9083a0eaa1f5c3fd14f90fa61f583e9018d398e7318dbc9e1b155c3f846ad8d5a106a731c6e90dce1bc434e86a70d8a398a383c55f0e0d36a622d8da89e0319d42f94efb88b63be628985c08d4b1a942054ee986b6139263dc3ff18f610c2367cf970d9d3b461758da78ace0ffc2358da71c412b4e2e18ad31d6211f2766c165031d1dbe3b78e209d7f0b342c74ebd8a7e10c225bc111096d229622f8463114932b622f8cac99031a4c17586d119021bd238ac1c70e293ace40c829c9d63170c37a83e715a531ee63d841a9d2f0f7c23e4e93838e3caa73dc45d09152b560888ad49b8315f46e085a88cdf178c3374e6f8ac63c32736c0c307dd398e71a841b1cb704d4245473d8e7a10ba72ccf431c0539361a68e439c4a055271cc58d059e108270fc46316b5387636286d89c370bac5f04e19869a308a2c9c2cd0b25385615482e29c270d240aa4d1d9a3a1132708c565147537be1a48c229bbb00840128404983b044460e4db38166120a6d8c34d1c0536a628985ba9b4b04447bf4d9d88b616fa6cdc1c7063535e61fb857c802b005401283589acf14fc6114ce199c2194414d85450a823c526abc3fd1ec5353e2a2829a9a8f141c25e4aeb88b202645754d2f8ac22652695c083011202ac05c8f668e5b000c39644e99bf613a2630c0e718c134a6747845d0e79349e1ef83e1180934962448b25086534761ef84829a33344c4c5845d1305344e231845f12f5343e4b2845d12c5343627e84ff117d20062ab8800852b0b9417380870529) (q (ReplayFast.packedGroup 6 0x1b1420d848b026a2ffc73987a08243132436381bf0e8a1f247ec8121024e15d428a8804824314f42ba8707024e098c187855d0242145440b41219b7a1bc436286e70d4e1ba432483ff1cde122c20d8121026a39cc17a453d8aea2b8c39d44c98d8e15cc0df87451fb2398c2ae857505922b8417582f91abe1c1c2bb8557101e1fe441a87a107f631ac145869b0d46153435386f10a7a13242bc4e6380b601641648fb89a23000c3e047898caa0b62363cd1102ca02fc05d8573090606fc3a287c91fb2157402d80590d8e15d473182c915c20bac17c8e210e16076432a815905b204243c683a70f11398e2bb805f00ba016c02c8019002204742118d1b18ea2d746d18c2f026e2b9439d46c78aba203c3fc86c707f62b8473187428d8f0fec2ab855d05d615d417c88350f42166414582d90cae1bac35586c70af2132420c4d11817e02ec2b984830a9e114c2244ae180ba016c570476d8aae3db20dfc573037d03d607a80ed08110b6614582d8837f1d143e48fd90aba3ed44078d11037e0a2c7eb8fc30eda3e427ebc28b0aba016c02c8f9102123f527dac7c908c63f643a28dbd0dd2192434e8d110f4238dc10087f91a972dcc7014d118ffa116c2a78f3e997b3f5c3fc4c6b80b6016421187f91c6a2d3e08481d902b11db608887e88e8b15cc3e48763017e02ec02f805d00b60164241877708c61db46358b4f1a223ed4392900d027232f43a283230442352a7dac05f059235c23b6c7c90ec61ddc23180bf0176120c7ec85770eda3f8c02e805b189a1d8c1648fb49fc71f243b1877708c6017405f80bb0906108c68d476d95ca15d43b64ae589a62b927ecc7c91fb21dc43b184ed0ad63f7e23187769fb315cc7ec42db80be017468d8da31fbe0b6c3884fdb8f923ef405f80bb09061fd400c80110e7e04742118111185d3f663e4856f10723ef405f80bb09061fd4405805f00ba3f6c68d8da31fbe1c2c7ec869d1fae1cfa7efc55d0b4e134c2ba882e9fb715bc20f4fd583b23f527ecc05b00b21c2c388869d0d8a38d4245810903823f56164815890570df46cc47fd8f9220ac231845f0ff93f3e0018fc09f871d0c23187369f831f0423187d09f7b20e4231880a9f7307640b04fb580be01747d7ccf91f3710546804f979636134c59a4bbf977e01b27c3c05f00ba3b023e4c0030f911d360d1874c9ee704d47c34ce38b8e338a240c09b09013c5e2298f16896b173425a4723819a1c8a69fc4531a7d357e2ca8d5e9c9315bc2e482cd1ee5014e0298e488c0f15b43034f8783362c3a595cb2b1ce50a0e1428283018d3df61758e749ef700ec1234f73883a16427b4c04b06b13d9e07386429ecb0cac76ec26b1db93ace7598ca89833306459d813718b52c7e0498b1e99cf02140418ce69ec70f2c21690289eab04ac1614f4385de24b2795c61f0bd5138e27185549d8315d42754ead8e3e06bc0da81909d57081425f4e87835638f2736c195032203e473f4e4f9c9e1782253c4a71ea93936231870496f70bbc5bd8e3685630ac42aa4bdd97ba2c147fa8ae69b83166449e4d5f8b2e16644ec4d5584623b1a673c0ab016a339a5f1c08917c5350e17782d89a7f05cc7b14d3d8906112a132c26504d61432697c0af1cd931060d9813097e706d471e4be3867e009a56fc55715bd2bfe57f8bf315de04e45f14b0f81da049257fcb0f15fe04ec6204b0f826a04dc5874037806e045a696c3470739192e325829a9a432cec69a822119fd2c0e2ad8b029a2f0afc0a3c147058d344e139821a83d709740f54ca985de0c52652c39b0a1532360b78448990b000c3eb87469853153c64f4be78aea29fc2aa4ba393ba118c4e847d78fae2c547f28cce972f0b0c5abc1030aa92d36487815512392d2605880af06192c461778d5e94ff0a4458847a580ba02f43d247d794fe1f5a00dc01b0a192c46149802695430f641f74a9184ea086a53bc55f1b81049e2af8126914f29dc4534a7f844e087458d4a6d82de07440c7482b9056207c22e880e94cb2cfc69c82211a0529660ca819303a238f2509c12d02b527ee0a7818c9397272c71b897893ef026c7ca49f58a22208e2ad882291570bbc16b48a794f211ac53f48a5914a22ac23588a6922b22bc22e88a88faf33bc7f28b268f2b012c08e46ed85de0b5c74385ac8d9b115c7a8466f8a2226da07dc0fb01fa155231ac0b30186079a2c1c293057d13660eb8ba28447088c6778225164d120622c83c287e7114c22342a7859a0afa14fce3705de2e5a0efc2ef037f1e54231878c81173e2c73c401b803612fc10284bd009a143c19f81df07c2022404584530d9a16842e781bf08a615b42908d210aaa009c07d8fd5020a064c22481b11e0d06fe0ef850f003612f425f804d040a022c229833f0d9a0f840448529017a030401381730901022e19f83e101120e747e484591f4a09ac14380ad01ca009c3f980f90321006e75584f103be143c1f083890a2605c425d83f316c6148426e84d90b9e16842298459011611ec0b885cf0b4211642878453073a0d1c2aa820700360c3415180af035e0a1c6ef841f0492062c654401b82e2173c2d084590a1e114c1ce8023068e155400d808907120a2422c8453040206fc1218287015e039471e818d02120a7c32386510d5e1bcc2bf8f2b15220fac639842e837f0924049803b0306) (ReplayFast.packedGroup 6 0x3640d6818e87ef03fc620436f81be079a1b4cafd04fa400a19dc26b1d4a376a19ac3d309110c7e1cb8f0485eb146423285a685e70bac3688fa285db11bc05442ab8736111a14cc693091a19ac22d8e1b062909b62168c7e844b134c2668d72842306ac04280e71ca508360c485a083e300ac07780d102d23cac03541df810e09b406341bf87920ce41b5415181de06640b441478642168209ec0e3092e2a82087c7890cd502fe34e8682809f013c68840bb96f239ca036c2eb1b39013e09380bb015a013c22d84ed017e079c211810b093201b2085c05b00b200640088150817f013c05d80bf08fa049c07ac5c71fe501b6392873f028e1ca2027c1271eee049c39687c915ba013c0e3806c809f049c3968add009e01b624c877b1fe21ea2027c0f5015a02ec0f3872d00be016400c8011055603d405680bb03ce077c093872d037e016c02c8c3b15ea013c11282d10b16310a027c0f5015a02ec0f3805f00b630f4207841300b22bd455b87c9024e1cb40df8add03be156c001804f05da38ac33686690c3207c409e810f02160a6403685e90cf6083410880a506ce2efa14cc55b00b62adc0f8805915ea017c61e804f013e027406980cb041a30e45b686370486174c61a833b0532177a176c12705d62f8421142ab882a2c2409b811d17dd077e02f805d00b630dc20a8c90837f3ddc05d80ad00b6016400c801103ce054608e8afe828f36f437486490d3a38dc39a82011a9503d609387c9017602b427680f50e7e1c946de8f7709321ba437981e70e561ca43248673037e38dc211805d00b6403c68d8c75199217c480a82ed062503d609380f5017602b402d84271b06403c63a81391992079c193831f0b7d049e0a381270f920bcc6de846307ed049e0a380f50ec6049c0848151101e157c05d805d00323e3c632878c82a3203c3e4805d00b61eb40ef8737196e3c9414486f3058e19cc749412781ea049c0a3876302a20aac0efc80f0f5a3c94379867300061c743e480bf0176120c02f805d00b6016402781330fd223d4086811305ea0cd4233846503be0c5453b83130392095c55e86010cfe17b40358af706de2bea0efc7ad00ba016c1758feb03bd0cd602e805b0e0e0bac17782c70aa614f217ac80f0f923c9437886c50ffa12220a8c12702a2051a155c577084505462bb842300b601647ea4147828e0cd440541478f92051c3b8877708c613b20a3c151028e04cc09380f51fb604cc05f80bb09061f2405684ed0ffa118c15581e70f7640940e3858b0eaa2fd408887f885571f2427684630596114c1b486570d3e32f20a8cc31028f049c3e4805d00b60bd40a3810902a210442768839057a0bac15544119f9e1f221b4c05d00b60af416182eb0aa60a3c22487a102ca0b620a3c2f5024e03d43e483690006051c7e084ec828f20e47de82c90ace40243db805d05d60bbc0a3828f0f350da617a87c900b601640ac81c1066a3ef441c805d00b6122c35f8dbf0cce16aa19ac7c91f9e13b217ac3690f91049e05f80bb09061f2409382f506690da639f8fc309d90cd602d805902be30647e18d8285eb049c05f80bb09061f2402f805d00b60bcc2ca82f50aae157c79286e71b7e344423185ab201e368c68d8c75185e097c2088ae501da069c09b8e6b03e2185217ac2f3024e02fc05d848300b6016417a880b059a1cdc57f80bb015a333217ac7c900be017402d8059009e118c276900f1b46346c63a8c2f15a21c84015813701da1cfc0ad81c10fea10442b384630b2a122c36086bf0d3a36fc0f88e030b560cd42ec8ef285e7000c3e842db8a221bf2093c127101e04243e4805b00b2006400887f9023a38d4351869d0de21b0416d81610382123c24542db901e36f41668838829305d42a982e4824f042405f80bb09061f2402e805b0032004408e8133024e118c80784ed1a3631d46c181490006332406882db04be17c480a8d5919d2090c36b8bd885b7118c38382ab874e1fd2093c019002204743e48109017e02ec24180f50ec61fa4155812711ea3ef4166845300ba016c02c816102f612b422442ab8ffa049e27688f5101504868008ca881eb15cc2a68127099213b43e4855d01ea1fd41fd8fdd083103d62a684c909da049c09082f5017e02ec24180f50aea20bc1b4805d00b6313416d88390ee21c843e480590fea3f6c09982ab05d60bc417982bd205a054464a8c090392043402942ab8f320e9c68381c102120aac0ac40f58a9a1324276812710721dc45ea87c90fea0fec2ca87210aba013c2ba882f06ce134c26885a714fa1c2c388869d0dbe1b1471a80f5051a122c0898f9885b702fc05d848309da20e416d87c88a9b049c26484ed101513262b781270f9215cc7de448f80be016c6b7841518b50bd63e487b709da15ac3dd84630f59049e090812705ea1f243d684630ae61eea093c2f5024e15cc3fe412788a6132417a845b0242153c22481650f92116c2ae857d0dd21954324812708c6153c2b98f3f091e1e92093c54f024e0b6429e41278a9e049c177853d9e7e1e32264c2f50f9215cc7ef876285eb0bd43e4448f8a9e3cfc22987a1089238dc0b282011e3208c46c8824485eb15746bc41bf8de21b140e4848e824f15cc40741218aba1f247ec8745037e15cc36384c90242203c40f874307fe36f473786e90dce1bc40b286490d4e))) (q (q (ReplayFast.packedGroup 6 0x3502018c03f1bbe02c42e88e71093e04cc03980df0076314c61c8b71029e2f6c2828031083e121c3a9474d80e61d3462a82ad1a751d3673882550e9a05140ab8c5e8e9b31e415c8d8c834f066c0d38cb0868f01ec0408b84807b02242aa8347007919de2aa83df887e0f7c69643538c2219dc1a9465f974e32847818c128c3f068c3a682d50cbe187c0b54f2595221c8278dc5551de7100c7794f1983b6115c0c74ef38802009a635c27d18d532ee65d81ca9dbb03f44184ecd9dc603147494ebf88b61222705ce0b18693af61a48b6284b324541f08f26846716542cc89e283db07b412c82329d6f054479580689d6b08dc286462b810e18aa759c0af01860fd2758c99108d625f2754c45f08ba28fa356cf8b0af100f602c803d0d59362e08c818c844b362c1128d029d2b3a540c64ea1831a06542298bf280d300ac068813b00d13a567e881789d2703a41fa4b9b80fe01ec5cd4e919c0602fc1c14e6f8d7e1222735c5110df1399e0b2810e83ff08dc0ff4e638a0e12fa729c5970b3224d270bce171e7938ae0888da29c4315047fe44119baa104206fc0df1cad386e2b084f90af101b6360866b038e01b4715431599ba34d410e8cfe80db01b4245410f821e0c52708cb73080d09de13b830c9c1f3e4c3354e0b8a42142a139cae504e612b26d4c0cb1ef1368e7f78f7e9b3b0bbc2ca86f90dca39a42a08d42925324a413e8a1c9b27145464a4d918ab2156c4a14d5f8ab2156c4614d5985de0da212dc25f04b633b2674c19919d107c60cc81f0987f159c61f4d5184423c6a6a5c3c9205112ce2e684b28e13053c38447e9835a1fa2417c1ad105d1196065846483bf01740ef44a78aee129a293c5c50a4d109e03d842682f306cc0bc4b9785262e5a670c55b19c12fde2ac8bf69853100461444a78abe129a536c45314d934f651b8a4708c6290268dcdf306e60f02683c5570ab6262257ac44315e907e602481f899d303340e640f3834203ca137c1b504dd12b62a784ac99c71e6c6cf4ccd96763adc6bd43a187fa1bfc62586b7074210ba65fc46320112ca613e8b28997b1a4c3608f751b52122265dc62d0c26048a65bc5151ee9199e2e386668d9f14543674c958a2214c2648c2cb0dbd32361658ad098d7159c1778e89200238823dac5cd08ae1ed45684c6588aa3ad262dce0b0af131360848ecc9887026c736824c8967115c2594c419b620d3435086851b6930f62828f9c872711441c98355078530ee1ed83f4986f14742854c358a1e142c138c2710a511b3e36785308bab01fc2ea4c3181ca079a617cc8f189204e458d4c258ab23ce2333c6670b7d302617d8667197512de2ad84b68b570bbc2d546cb80061f3c36587d097eb04e40cd8e9483e304ec0f847499166130c12087488a4f15c423b85270b75199e2e3832d0656199c2de4bef9dda37ea5ecc2c91ead2f561e7841506e10e861d08704978b0f2c6c940438322010c0c7425380a20884129868c977f3bb41ba478988be3ccc21844758a1e092c1f08fc882d311d43c44035806a03346a881688eef053c3bb4b7985c20ef25b6c23904952d5e2888ade860b156c6e7412d825a0a3c1824b098a223dd257ec5111c312bee04483df1d412bde62c8c17026e2ce257ac1b71d2d2bc61478bca95cb153c2a982c095c32a442864ad18b9a3d1255dc56f07ee0b023d6c05d0f592ade289850c825309f40944a6582321fca48ac2390a1d22ce1cb850e914b167c0ca480f901e14a241cc3910a151eb60fa87ac906b0f54578482f828604c240fc4971bc1205e1bc850e901f0f84287480b83fa086a270c4e107ba0dda402c3f108aa0fd21f7c4a907dd1ff60cf8f308c8703a432147f987b2125c23e47f58b6a15522dbc5b70aa90ac614981030561190e13586428fd3050c733406f802e01ba016c0d300591eee15b85551bca040c202410182022d5a1a1c3431ba11ede0a18e988f5b379455d47a9828a180a3d0c09303291e6e6ca837d16a91e3648782ef11ad1e262298c8c877f11641df436b81963d82006c00d06d5088e1118a648ef703ec3ca477781c61c223b8c5950b3226d23b1c5671c211d562b78ebe8e8b071c5e2848a8e870b3415e473f81c2055c03b448f883a11ea1d9c3b3086e123a312c04b0c491b1e17786c68e77115c75a47378abe38fa05cc0b9016a02240428d3c8e6b0a2c759466589e20dfc332472b817202d4241467b8ae219ea394c287048d1c960ab8fcc852f008c11c82971e4e143c17483e102ee0e72390c5470a190246748809083df050c16041e983d207bc14d471d9d5206fa259c1e109651c1e072824c8dfb229448a88b28dc315d416346df85f63ac45f086f50b8e3d9467146d78a3a1432363c5991b9d1ab607d80268d47155415984ee8cf71474272466d8a3a12c2303c5c30c0e1bd2334c5130961199e1f38edc8c6f0e5c370461987ce0f7c28546158ae2147427345f188be40d22efc5670d5a38822ecc0ed033632fa2e9ce0307f6383a2aecc2505d115362ac855b10b514f61eb837689a3117c6df86af1d7a169a237cdd1002e377a016c02d08dd0abe10d82af03f90496014808c81e703cc09244c98856123e1ef8fc688df089c0344465805201aa213c07f00fa2dfa211c0e300ed104e430885d08c6219a208c0e307ea00ec1f683d50785103e28284be81b3) (ReplayFast.packedGroup 6 0x293451a843d08b60c842cb8a470a861224360869d080e0d245b18ec909aa10fc285443d88a2049c2ca859705ce291c31b83ed064210ee2ca82e7146a28ac0938543159e12ac21d8349080e1a8434b8db70712245221dc0030b2a0b9c2cb8a470faa049c2618acb09aa10f421d865f159a01141d18ab289ab31a409344ab8b2a0b9c2cb8a4708ee3eb47a5844688ef16142d0445186420b9c2ca8597148e113c7a843218b2a0b9c51a859505ce257c2288a530b2e291c09388f502123fcc7ff83210b9d1146173859514a6257c51a85950b2e0b9c523812711ea0424088889503b63ffa173c4510b863fcc173445185ce049c22885710a3a142c276843f08e70a3c2aa445188e60b9c23b84ab0b621142255c2e70a1640cc27c4477824e11dc2cf8bec88ef0b9c255903308ed12ae00182e7024e351c7b784d70b5e11dc79688b306ae154c11d8f1a88ef0b9c0938bf91a8e3dbc00a82ab009a398a239c2e708e6171422784d508ee12ac2a78f2d088e13e62838fac89db15c428e84770b810aae0018ef30556009a26bcbed024d10e628e8f2685f711cc41b42e785ce3c9c09342e78b2e049c17d8a45060e0b9a17dc5970a3a290c28984f305f50b9e26b8127087206dc11c82e7024d10e621c8ad289af165c28e851309da2f8417d8a448873165c21c8a450b2e15147248a37145e223460e895688ef0c1c09344398b2e10e427884f31486147401f867a8873049c3e282fb8a76165c17d89e90b36316c13e88f085f7000c093853b0b36165c2e382fb1a16135c21c847308f211dc27c8a450ae616f4289851d0a4a290c06384f318b60794306443989ae049c21c85510b6a37fc2f2caf50a1510e62cb843909f2291426b812705f6171c29d859b0b7a144c28e83e7148613cc62d82791bd60cba21cc4d7024e171c2d08439192d13e6001812705f6342c648445188a21682276cbe10b2e29142798a4289af049c2e38bec89ab14747db445188a20fb424cc41f159d01561808054824f1664093892c8837170c2d041278b321dc409389b30b86165c7f989ac824f16644d485430a76166c670857d02030804374869d1c2101762f2849080b73a1c0ca40598b2e372a027c0e515ad006610b8f1480230404098400380ba013c165801100ba013c02d8059003213b422d812700062f8417d8add0f7e1f043bf8b4f017502f66b78cff09a6361a027c7cf009e02f2085c1111f1d013e099805d084a042c0f0804e821704cc08540bd8e5a106c02e81e300061f046de86e90c92126405e810915ba2b4473982f90efd1266164805c8837017402d80590e5a344420f8dbd0f7e1ba41fd869d081204240ec815a815b0fec20d4019883a1d6a008c05d0032004408e804f03c202f202ec49900ba02b436682d089330174027405f8a22338202ec0ad059a000c5ef805f00ba016c24c8c3309e213542ba84ef0a26135c17586e1051e1dfc17787530fa1135e3a986ca89ab02b416684990a0e30ca24cc0ad15ba0b343e780030e8e1eec7c387cb09f2386c2b086e90dde192435e829b1c6e1524144877f0f8a135424c84d68f8b144c7934499800612643e584d30d960bac78e47bb89e22f7c0568add059a1f3c00187470a0e09f42ba87bb053619443798f210af11eee02e805b0512150472747a58136093218ccb0706311d6e02d805903b60582056c75b017a042405687cf15ba23d43df475b80b6017415e82eb03822f7c05687cf000639f43e0464b884a306205ec05b00b205645ee872c815b02b402d805d095a31a43d280030b861cb472487c909da1f0422e8ff30f8902b6001875b17be15bc02d805d05860a240018747057a0bac05e80ad00b20a1c3dd827d04022c9c62781390c951eee02e805919091d4e02f805d0e9b14745c746a3844e2c8232fc5531de608ec1744607851e3d1a270c2fb1a163022242cb5910563682159c51d0c0d0ab65fb829d0a8a152c5af41a783ea12fa0d0cf03194d037e68c8eb1130900fe6f9850a806300fc6ef80b30062138476184bc814f0dec6cf40538b3214447c6403180a600fc6ef80b10ba200c426e84bd1ce215d406f814d054a1fcc773405383ea00ec01f8ddf01c602c42e8803109ba12f402c80ab0aea00f406f8053194e31647818baa80a700fc6ef80e31ce2305c0a78d7a807b0adc78d87ba806300c401e803f1bbe39c407180df00762f0c6cf8cb9029e3c0c60f4031807a00fc01d8e711bbe038c06f82b30062055c6608bd11e06309a018c03f1bbe00ec0718bab007e377c05885d100b239c405581f501be03240718575006200f4159813300f6029c5f88cc701da0f4402981a10352069c63e82ad1985029e03d8e7101be04cc01f8ddf01c6032401d848507a2029a242c19b00a603b460b42b380c205340a78ccc855b0acc3518b791e360ef46498484807b00fc6ef8e71055a055c01e80e318b10ab601e803f1bbe038c637403d9ce201841568145199900c601f8ddf1ce2038c06f803b006200f4053cdaf198e2f5c0a78f03185900f612b8031007e377c05885d11ce207d42ba807301be00ec05382b30e9a197c01e850a8e9b00fc6ef80ab03ea016405885d1093e15d435182b31e36038c059803b0976141420f8de71a5a142a053c25704c62e9464d8d411e06053c60540319ce2029c039874d04c6095c01882b9028a)) (q (ReplayFast.packedGroup 6 0x2a02053cdad014e36525aecaaf1552118c54c4b4f8b921642590c5970b32275a367c5650d9d112668e8448962f0e542874495892a361257dcd9516aa0e046d64ae58dfa36aa56ecdf31cee142a266cadd099a133c6ba4add99f2132c6824a4d9be6249e26d850a8d471a8c8088b1704423362351ccf30d46334a2efc91f1216177c49346df9d86192a332c6df1a7a3aa452644858cca1212325c64b1afd2b5e6b68fe716712b467678e7718092b2e5658d64959b14147cf4acb96760df46b74abb869a3a42559c9b908ba26f2555c08701063dc2302c511192a12442448539066a095c0cf860494ff021c041824a94b300ec58d4a398aee141a51ac03b1dee09324c2c7a5009e05da47ac9851321223e04980c689cf0d946b9426784ce139a092c0cb024911e62e28478868f01f41a3447588ea143241bc2cb15751a36028868c84a7034c129480f8b323e323e4c1d5031d1d4e2128d848e9706ec0dc85be8ccb19943a58b4a8c972ce41bf8d6c85cf0b9c2a1c543080d15f60608cc485070d5425e41618a1a143c291839c8007000c0b041e585060794197452b82060b02022c04500920652253c4d70329000e00184f1094e3eb461b44a79ede000c7c18a59009a13c42b9849f042e0d5427684ab004e3b7408384590136064a24fc4eb067a327a15bc60d088d08ee407850c83c705547018910800713fc00184a71f06080424f87c909e212f41a4857d0dd2192434e829b0a96101a001c00303c615dc11d82d10b9a223c27882b71e962fa479a852a856f078c2bb823b05a2000c22a8fb2847713c425e81e3111e3e0c7388575000615dc278823b06820cfc19e8bb91bca2fa427582b70a562f7460c844f0936111a295cd0d09fa23b44788e2b11a508ee7b7804d095615d427884ed01fa08ec3d681030c9508ee2ba8c9e83c73e0c2ba8f6f09e212f402681e3047638041ac833d09d60a943d6423b89e2000c7c18eab097a01347b783550956009c76e823a83c73e0c27884bd1a1a3aac0f18d0d106e144427e88ea83c73dbc0268355095615d4013812b05820bac3a980310402000c76e81590382078c6dd852a81fb03f43ca488f89fa210a41bc4fd17d623e2295c4fd1471000e27f80030a551f2627988ca8a5713cc493891f12261654295449f89e6242a24ec0b11db1058627e849c81d73764285400389e212f451a85750aee107c001882b01d62ee419e8de5093e13ac23082a5056e144c60c888b112a32bc44740eb8aee107c2788003105612fc10384bd1d5615d47b7802706b212ac27680eb01f618cc08188f505a20c3c0b083271b99058623d87c9199231d47428b5c800715dc20f84f1097e081c25e8eab0aea3dbc41b8355067a13ac0188ee700060a940af8161030e07642e785a0906f15dc20f84f1097a12fc1038eab0aea3dbc0138359095620dc16485cf1b99296627884bc947313fc471415f854a0adc0af4a3589e212fc10384bd1d5628d42ba8f6f07da0fd41db835501ce009c27680fb1b8928d61eb83db093d261649b82ef129123d623d8c190dfa360a41bc12b058600c407d815e84ef06d413b482b9ce23f34262476f88ba2aaa2efce59122511e62b9830b08f216fa1d3c3fb08c6177c1d3876f0212047c810481995ca202a3eac1d306591f460578db28f9f011c0ca47cb9e3e1c2a3e4cded15fe1bf23e0c33d19391efe15482b902bd1eee24181b7089904e662c813916711ed600980971d411dfe0de80c68ee33ddc1f384b080ab0b2402a475b85f20cb2273c57504d6139a3a9c2931ea91d1e71b88191d111cb61fb82c68d970c04365452b88c6155c7a0852b0d251c162ca8e3e8dc304ac013452b8a5632ba108c4590421176609a85d88d4b0ff43528e728dbf34f422f846b147116be04d8459032112ce0f08f850b5e12ca290c51f0a42031a21dc43b0a151b2e2b982c90b3519ee2b8851d0b81199e5d58d770746358a02dc05b0325197e2df8d090b79190e349806c8c6f1fcc60687a481b3026c52c403d87ee0362001c003007918ae001862a8c67000c78d460d80063bca270c00309c107e600181f88b6b000c36f426f800609ba2d7c0030f69166e00186668aa3000c57d44f980063952277c0030c8513b60018be68507000c14144d980063d9a26bc00309b113560018be287d3000c1f444ab800629fa250c0031d4d12660018f0683ab000c0ea4451800618ca063c003018d009e0018026888314440a5443d8472324a21dcdf309dd0c8628887048423000c04d87f30e2e12041088192863f0c4c11882791f490b9e611853f18e10a5622c83168477076c3f941778136092a0a4c5111895049e2918c04820339a47354043800616541738597148e1f540938043072e143c11d874906ae0d54779802702ee0c7a021c0430642052414a859505ce165c5238127020210fc26a429588b616541738a4d0a7635e4529414980860fb421d84988203052478b40438b2a0b9c2cb8a4702020c8409380430aa6110417240438b2a0b9c2cb8a470202049c1908003089e05d478b8ff30736128402182948203000c2ca82e70b2e291c3ea812702020e5c796850f0a9e154c3a4823b06ae3c6a080c59505ce165c523844f1ea216541738a350a8a150c529843d1e9613c44af857f02022d9a21ec2e70b2a049c2cb8f3f148d0c862ca82e708a2) (ReplayFast.packedGroup 6 0x1ab441e42a584ea0abc15284e28917015c04083c90c010c962ca832486cf09f43a3435387f62bf2091c3fb0aca118c61f85f114fa1c2c38687110d3a1aac3628e350832122c01c812306ce0d4a61cc46307f630fc53e870b0e221a743628e5b1c6930ce28085389863080440741e38dd21b9c3588dbf03c5306626d8e768c1f03ec73f42df85be2f2a006c60f0bb610541e7800d0e3506be0d781b117c1303611a824a981703147524b5f832a2d7c0c94c03986203047404bff98060e725fbc63516d12fb613486f480df0ddc1ba80b300dd2d3e2b78b4e97d33b3c73b85ba97cf0f6c2944be38ae60c041938f768893114c2244bdb99f20f3c680458f8e3e3a2c12443938a0a163a027c24b009e093206cc02301360e4c06c4a65850629945d34bc38a2232f25d8cd1315221bd2171c5471a260b8a5d3ceab004e2e5e10384be971f08142614b6d88be38947bf4b5f835630c2295c52b0aa92d361a68db4964b170c6e64b1f857605621dfc3790a7a39041df4b0189ea364a578c59708ba0c82572c45f0ea1284e231875092a715642ad8952906f390425e475189121d445ad48199e4a2e5a3eac4f50a3d1f3671885cb0f9a0cb23e7c21b1bba202a3e6c1430e851f2e1aa835709551f261cd832302a91efe7478b251cf51e261fe87888ee316545fb475b8ade206415e473780420a445d3403d8df600f217cc28f05f220dc5ff447d8ee211f47bb472d87ee1122394c2ff0fa9179e2b3846b0bcd0e561ca848083df0a3c17c81ef0eb51b862ca8e4c8be31f2c61f4543851e3c7228fc595196d129e2b48515094d0f0e6f98d1b0785129e23185e6890b08dc0aa42178aea12ac68b82c1042e1b821e2c03b1cae038c1e244798c92195416c43a7846e05da1b0c52110710c8e5c7850a863b026c22c898502ee1e943f98191046a08dc77180f9050e3e547df83c485f72cfc0488bb082ab114c69f815485cf171c6e642d99ce6313416c42ab8de21b1437785e30dd21a1c7a78604841b059411882dc83c717c45ee8fa6825f0a4c09741698ace0e9a0afccf1094d036622c80d882ab022415540eb818a382a072c567197d00d60cc803481b71f3479740b7890a055c6bf4089810a022422540ab85d638a47634041947208342bb80ab0986005470082fb186e0cfc26a8f69008214742ba841f087602dc168831c816f15d40af87bf016d02ae106857714721cb42618e01069212fc2ba80030afe1ba434e80db05a23f343ca80ab01d6006c072845700b610947ad823f0a162cec26e8b4d03c61ca46e140e58aee0fb419140ab9472130c70080db0f2a005410680ab0aee114c00d8ff3046a173c07280c302de1f22072c45317c60654740824c81b7083451c80030afe1ba432484c3069205a41b0828905ce099414380af01ca036c5788155053a04240c642e78aee000c1068a390e5a15fc0b4836105121ba432484c3069202ac00d8a35049a08c411a8f5b0126142c28f852109ae11e40b28155053a04245098f19083d05562bf86e90d3a055417344798afe1ba434e86550dd6155c16e847916bd0d865e184c282d3083451c80030afe1ba432a86490e5a130c00a8e01015605a413282870166039406d87370512114c00d8543094e064411882ab174a04240b2845b0a260d8414e8b008e6f15d477384530a8505a6106857702d2173c7f941699472130c00a8e01041a02ac39b855302d22f8c12647379472130c2ba8ee7008e0932396ca39098615d41478b6d1dcd11d61a68474856f135415b4583851e1cb4172454382361f3a29dcc9517ba0e9223ac55708ea1ba42bc853b1acd11d634e854287bf142c1ef85c08853031471d43278b063a6415e43258aae1cda191c4291af508361068f230aee107c18ec3ed1af5058e20f8162841b130c7008f2306923dbc25f80030aee0b242148fcd0f2a141c2ba8b1f041a16841928327049a15fc0c780971eb63b9c28582a50a421a8c0b78be8841b05c42ba83ed0592130c700859f08a611d4106831d064608fc5f38e951c7a2bfc0db8f7715c90836261824d012e083460544798a222fb20f2c5cd060212c43b8847903ca2f6a605c32f05463b9a2cdc3010ae6166a5e1ce010aea2f0a604c0eb0e992fa6374869d0a4e2fa25f3c18d047e0cba293c6ef0bc61ba43438be682ab14440aa42e785ce2b7c4bc42fb8a4e14742b88c3705f63f1a0aac96102aa25925fcc5110a712cee66e8b3b044e34d25fbc59911c12fc61f3850a8feb0e5c81988b3046e009c3068f051e5a04143fa4091812236a25b6c04716d92fb64db8e03137128e651c84be97d323ec0aa88fe8a87150c3494be79b6e32545eec38917b903ae26d80ea97c7024c04b8bdf8a422e925eec5130a15076e2d0819503b6173a562c5471c2908562a38f25042a08ea394c78d11c919de2e68f34825f15cc09740b7986e19dc33d40ab810e020c05580b70e512b067b78bda825f0c2c09782c683db392c73081ec95632b14558822115812f6e2928523018d2f5e27b8aa897a30b7478582310712143a29bce1d0a6d2f0e20b84c2974f15cc1608e990b7d05860b0833f0a1d2ace55989ba882f379420b4ba58a1a021c65280269003000c4004b8f87ce30d25c2c3ed159101760e3805c96bf1b741738b5e96f30d540134b71816202cc29445e78b2a179a5afc5950b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3542019c07b163601442ff85f519de00cc667419981ce323c0cf81991a0231fc24b85e4854f15cc5f082c7054e3a620eac50503a90fa60c9823117790e9e73986471cd20a2c0bb87a5046209e416e8b2b02ca07042d743958b163522153c56f054d0e4600a8b8e86c306bc0f34211849a091404b848483bf183427641dd8e9222cc11b8f4d06ae18320eac56f16c60d5c3e585550c66069c614411d8ada163208cc3911d5e142a06ccac10a51016e02d87f30b5e03e408e405b80b604740ea81d3023203645fb871681b3016c08e80fb03a604640ea863503ba084472880d908b216841d684bb1bf615bc2718de90b9e11842b88494823b03645858f6f0d5a0e9c01340d986aa0e5202dc1d502e2016c06c811c80b7116404d819303563dbc0ea8b0b0b4205c40e981df0b9e1fd402d8bcb020e15cc2aa41d59ede11642d081d301361cec252801b1f5208d40ea41df88b2026c0c98f6f03be041c0828c668423074c4c2411d83a6008c00b835518c2079c060811d042107764fb80e703b9077e0e986ad130907761fa89f683a711646fe809b0b423dbc1b084bf07d2077c736832903ba074c7d28235018e0e447d48be70a150d865858f6f06c21fcc2d780f9090205dc261823716f112067b784bb072a1ab21b0c459065207740e987a51f4a12ec11a848109f21c5a0efcf6f0136116414184bf07d239b419481dd03a63e94290836103be13a21f4c1d914c90cfe0ba8606816f02dc0b889e085b3156c2cc85111cd639142ce8e6903820b6218fc2eb0b7e16f422d8513091a0c4429a43098b3e024c38387a0816f02dc25a82eb1326156c2cc880f0b3a080432e8d5507d10a7e14f81091ce6191c3248e690cd60c7c763429f88b2026c3f981930382399a05bc29f155e12d418482eb132602dc50d833f0462135449244b5853e2abc25a8fc50b8a2aa42b985c108b602dc50d89930516156c2cc8525101e167467282010ce6042431b832114e5149614f8aaf096a3f142e2859f0ae6170475a88330a2229cc585850b01aa0e4481984ab004e15546f58dc6896b0a7c55785731066148c29284b50a220cfc5398509046e2c2c22c8c6513ee12041aa87cb004e2da46e38554896b144c05b8a1b13260a2c2ad8599101e16747b68ce5040219cc36881090c6e29cc7c18c9487d3264c2ad80b7143616646078244867f0a7c5578573016e20cc2888a73162e05dc7d28b0b08b212ac35685551d02371a14fc993016e286c2cc84b504f20cfc71b829f0ca208c41f48fa514e50cfe05b8a1b05de0cfc76384b51cd2080413c855b0b321e947358a72867f080419f84b5816e286c17785a3062619ac32a8ec7096708c400d43e99326156c3f842ad8ab20ab216cc65105b102de05b85cd0e26264c0ec8055100e27845ae8a991552156c2cc8a8901760c8408487f314e502de38982c9016e249452785070a0235fc17ecdcd07d902de3898bd905fa0b240ec83310e52201c4f08599106612cc5448a4f15320d4c53983e9096a3b3c49285070a0202dc77b864a8e27264c40389e105162a2445a8c1d15311c2e32486b1104918ee068863a8a433dbc29044af8b92115c25746eb9a2a354c1108b548da7118c8028c3e8ca717e4391464d866e0e8c5e28f01011d16ae1ec877e85732be415c8b1a8b530c8c22344f388ae39b2270c56d19650be62ce8c470af507be2b782f90b960b2c0f78e30872715b41c942b1822201b414ec6490d3a0a72090c2cb0b35042e09085aa807f255427982b113ce0c042b9803f021626ac2d484e0821700fc51d82b113ce193416582c9147a222c2b0810b1459193615889e709e61f0c2cd45a985920ed2279c4f30d9a0ac44f384f30b963fcc01f8a3b147e156c3328b5b0e160a5451085111eda05c44d544f3947e0ac44f3803f147628f4571845b0a0e3aac25e84bf1e4601340aa8664853b0a742a58c5085630ac451f803f147616a451e856109e615e437486490a0e12fc1008e37087a26aa2d4c8ef007e28ec27b82b1147e16a42ad8043164a2c2451045a98a263c9c4d5850d04620ac451f803f147623bc26a82eb0dea28f42838e1b097e1ba41008f8889ab194c76342b1807e28ec15882eb06d223ba158c2b10a8626aa1dac28f158a160a158c03f0ec60a2c17782b116f616a4100870b0e26195433988ab1d120cfe118827904890ac601f8515147504a609486da807f15d401f87c312aa0cfc27884dd0a0a306451e83b50a222884585851d147e39e46e186e905d619242a189ab1c6e080426187cb06aa0b1c15f81ff0562009a1dac03f067e13c42828a3d076a1b4c3758e790a3a28fa21dc55b1ed90ed601f8513067e13c4298433f807e14744aa85750f8628fc25f8eab097a23bc100820706920cfc51082830f962e9c5168633146e0ed44d584ed020e3d1a1dace370d4a192408481110cd6222c3f981c103b232a44f3433f873e0ed451e8c3d13ce0cfc1b389aa867f15d419f43b58aea000c04589ab067f0a3c773403f807e28f447784ff1e4e26ac28682350a163ad44aa85750876082419f82011c6e022c3268a3f0c7e19b4116827d13cd0cfe4aa803f147a1f0c261804106ae135419f83b5107213b45168107188a222c26b8d8a807f00fc5a9471194a627bc17789b28e1b3d0c49f46ad840e081401344e38ade0b42157c84f107e) (q (ReplayFast.packedGroup 6 0x1c0158c4900e23dcc3098df90c5a17bc042824f013e072c1878dd5163604f4034408581ee00ac624807101a63004076803519f60f2c0cf8081000e2af410180d119de3bdc58d4071882a01c2015c02b006a33ec07b83cb033e02040038dd51636014406881a518fe06cc0e68d0319fe0dcc11f8cf908560ce40bc80850c76122c243845d0cfe0dc426385070b0a0bf2042c085005a093c06383db1a0a098c12e819919e908fe1b98cf91baa069463f81c1047e00d467d8dd51636034402880f70796067c04080070c7617fc24386891a960e7c1f6423f83660214069802d049e031c1ed8d0504ae098c12e8cef19ea33b4170823f1d2907361bf8070834b2c6c06880d31802014401a8cfb01ee0f2c0cf8081000e10b475b81510c4618740548629049e072c0aec30f027b09ec7718cee805733fc0d28c7f010a04f40d9802b0f522c6a015c03519f603dc1e5819f01a63004003802d00a200ac068806b0bd217bc2ed86750ffa18bc12781cd018e0f5c67c8339037e11741c7413d81ee034c6008007189204f458d802b01a201ac2f4800d00e104f60d281c1006a33ec0ae8b95077204f401f41a599fe03dc01a8cfb01a6300400380ef085a07c40a88b1b0c42180c309814518921c6c03840f781ee33fa0cdc03b172903de07b8d0082d703340688a59172903de0168cfd07b20fd424b8cfc81971eec23d40359be603dc5ca819b191e034c6008cfd034a33dc01c8cff000e05ac1cf803516363e8406540f781ee0ec467e40f782d633f2019c03301ed066e67f802d03362e5467e83d507620fba0cdc1a519fe33f415f819b1be63e820cdc0d319fe06946008cfd057e2c6c67b8039000e032c1cf819a857f054c21141a5834a33f207fc0ff105d0a060698c01035a06cc2428c8e83731c7403541858952061464741a5875a05aa0cdc02d19fa33fc1ea83ee82bb034c60080071892066c0a3815d073e124c08a85f3090e19d46948d4b1d7233e20aecc49028e066c0698c010382001c09e8cf7074604542438188827b3124069860306e6057467c813d1f3506260168ec515423eba0a3c0d318023dcc6fc8652806b0e7c1c483ad0762051c67b8b950bee17e42fa807b019a184c317803518fe0d0c0c4403581a6300400380ef19d200d465a80f3189205142114189831206dc22187f883473dcc624418999f2015c0698c01000e00b46808bdb033e04dc2ff8b0f049e31240d984f8830b001c2438497039a067c680416b87aa00b41f8414781a630041cf83b109262e5209bc415037200ce20a803319fd03760a28ed281a733f40698d9719fd032e23280cb1dbd034e67f80d31d46323a069ccfd19fe00b43bb8b1b01a2051c63f813701a617a433a8de107da0fd47af8d0107ae33ec67c839f1ec5034e0698cf719fe1ddc58d802f000e0374035413781a633dc67f8777163600bc0038136828f034c67b8cff0eee2c6c017800702fe04de5ca8137011e17dc2f680dd08c904de016839f074634bc24e84f919f50376069802d1f42375c67e40d399fe034c67c82c519fa0edc21081411892123458d841f01ba340420a803f06fe11dc68140dd99fa00b46f040d380960cf402d83588133001c23d86fd1a01001e67f80dd191e33f42548007172a05ac58d8029019600b41fa83ed078e0f5c1ea839f19f233ec0478339050101c61b98cf8800f33f406e8c8f058e02640038b1b00e233fa003ccfd058e0ec467d839f057e0374647817d18fe061460080ef031204cc09b8c4919fe1fa40d181a5028e0ca46808cf519de0f2c216825501a6001a163c2bf058b0fb467e42bf81ba323c67e84a919fd06960d687b702062f8c15f41a381ba323c099802d035a079c0d281a31a0233d43db830102060afe396847a84b7145c68241b987ee312206ec0dd163605ae09980f7805a01da06ec0dd00c2070467f8c2f026603dc0dc82bf0ade109207bc06103820f4206ec06103820ccc680813b180230bc07b80d102660b145ca8029056a1e5467b82ed05aa33e45ed80dd005234040cf80d10c9a33ec67a80291a020144163846919da096c0b5446980f61424682808d04c63972176c0f70f2a33dc01480611f420b566f983f719f6193463f42c7858e00a476b847f0cf90b1603081c1027630046178133058905ae16a807d08d20b5403e816b0c3e188c176448d829e3ec2242c1f118fd0cce647848516350b1e3ca8cf6824b10ac7e340dd87ee31fa016c02d19f900ce0a28c48805b032407480dd01c633bc5ca8b1b00520ccc092802d00d636a46678033058e3e82019c0331a0a03a467780e3163603745ca8333024a36a460c8d508903050437d433381c62c6c0738c8f015e0f42019c0e3163603745ca802901ce323c0648033090234041998fa1024a01ac242c133185e04ec74e8c00866733fc2408d01006633dc0748cef01ba2e5405980af1bf61fe46f98333085633ec1e683a307161a3c2fd8efe8903039c647819f01ba2e540718b1b07a603a46778257006633dc028874f0bda02bc2408fa11be63bf467d44819636323c23283d1826630bc09d8480824b17ac2fa80e3163603740928b9483330b84676403399fe0dcc67c83d101d233bc12b851301c62c6c02880dd172a00a403d80e7191e032405781990e9e17b401982c70d1a01a40998c2f09031bec60042c78976) (ReplayFast.packedGroup 6 0x276c1b281d9002e35c42358ff313a5005e1bb83750166005c1a28ddf163d03fe2e58bd881ef0a84205408580b601c607f8865010a045442c80f700e2069c5d840f781fe03dc432407190c602147ce883d10aa13dc13e811710a6166408e82eb00e1047604285110dea144c08e853280e320f42888855025201c208ec5e30fc2216a08bcc69060e0a3c2ee8103054d045607f88650a0a218c42b885909e2216c620885c81ff216442d80030a2211d442b40ed84fa1b1a042c11501da03fc04288590a22153428f8866822b215c280883c81db2194076886710ca157c04288590a2216542bd408590ce21742b3811710ca03b42bc86e90d3a216c7018349084a215c08a8455107a130c1e28fb305a202145658a4d0a0d045e43380cf022b21742b385a30826218442b8e070ea2219407fc86301ef215c07b885901fe0acc43340ff8a22216c42e83fb0b2a386207bc50510ba12f442d834901ee218421080d71cb2219a07bc85d0e4e0754159885f10ce11ac282885710ba216c39380f701fe21641418b9709d903fe2b38db1069a1a6c2e98dbf06b6332c2d340f790ba14147a58455062e05c441e885518d6214a079c505023901c6038853881df2f8c39b8a9081db13f442b40dd925a24c44978db1126503661a6803e81a7133411240d182821892066c5590dc1031e359865717a1027e22d815481330ff40f1408788d60ffc6558bdd085d0216281875280e309f441e406b88c6318a034c0030afd00e622c809b07d205da006cf971681002e4b989090ab600e44fe800b138a1664006827d1b9e144414f8a56801b00340348a82801b00342b7800b138a00e44fe82ef150e170c175863080d300342b7800b138a00e44fe82ef150e170c17585bd0a26242413e84f71b9a295c28880618daa185a005c00b150600e44fe89090a860bac1838369150d002e1478039001a1fbc4188b63081e0d04100800b0d5a08f408382e88073156c00687ef05963e7461e859b09e22a0c543805b14ae144428f40358eaa1082019cfcd1ce2130a016c60f15e5002e4fe802d00160acc006400b9212002c0168973150e242413e800d0ada1fbc1b389c5051e141410282070c6611ec4538d5c805b00b4541800d0b862a1c48485cb13fa0da417582ef0a862712016ca831212003401689fd006600d42a385d103ea0c0c5d889c51ab22a1a01ac973001a15bc4fe8a83006a2a1c01c89c5101e14446e68a5680730c1c2c14035921209f4006856f0e8e0da44e282eb0b0500ce006802d0ade27f45418909059a164453c8a3106ca00cc01a89c512e629e45418a3106ca003401c87471a622b44543403984fa242201ac007051e0b0c5df81451fc100ce53c8a8314620d9400685470ba2391c0fa80c506062ec41bb89c516222a1a016ca83001a1fbc0f782cb0b3627141958a8705d625cc5868e3680570bbc53b400d950a00ac00689c4805710f42a18a87003f0bac3e28a76801b0034288805b14ad00362cc80030af6158c53c400b8a0228c2003ccfd000e0034647802d0d7633fa003c00707ae33f2003c00d191e001c0d68cff105e050c07f8103001612a467e400b801a323c01681e717c6112404c400781a6300400f8c4901da00d467d8cf906720f240038cfd0056340438d800b0c2100ae0068de3191d007e67e839f001a323c7758cfe801b33f467f800d005633dc07b819f006a33ec0698c01000e01a4019801f172a03341d1849300e217dc2f985f508ba184c3fe80851ee6014467c8c4916360f5c0d980dc803f01a467f800d005603dc0cf803519f6034c600803919f205ac245801f0c2601847d04039810e33fa00fc00d01a630040158cf7007203dc0cf803519f6001c0b5848b0cfe17b400f4033806633fc006803519f600ac67b833701a6300401c80f70796067c003808719f205ac24580850cfe17b4344838b069a007e03581bf003e2c6a043c02d07ae0712042c00d006a33ec07b83cb033e020402b816b0bfd01a60198cff006a33ec0158cf7066e03dc0698c01000e31fc21681510c42189c309868f178a0e7c1d1834d172a07c458d83bb1d76312478c818901e500ce0698c01005633dc01c80f7006a33ec003806918fe03bc2168033022d01a667f8d9700d101c61d1811480d333fc006803519f600ac67b833701a6300401c80f70796067c040802d07da0fd41cf83d719f2015c0b586010bfe184c33c85f506a2124c7d08b9500c30eec09b81a280670d8c0a8400d805a01a40068b1b003e11bc67c401f806603da006c061005633dc01a800d07023e8468183d7124e0dda006c02b00c233fc04f824f01a6300467b803901ee0704003802d00d617bc317800d19f20f5c6e8801f018e01c40ac81850841003600380d3180200e404f806b0bd2093c01a8cfb079600b41b6800d098e3124038825b07b60362038c03519f606cc136828080d3027c0698c01005633dc01c803519f6001c0348c4900e22c6c0428cf91f4206e2042c24f005a0f5c6e88377007e007c1c08ee11a0633d426d82631a0901c60348c4900e233bc67f8145001101c6016825504a2095c67a8ced1a0a021c732406981a630047b980691636051c0cd40699bf217bc309862d013e093c0698c01005633dc01c80f7033e001c016806100d601a47d083d707ea121c0ae81ce805703dc0cf80d31802))) (q (q (ReplayFast.packedGroup 6 0x1e4a04ac079059e02543b387ff0f8e1fb406d85b50f26198c32b869f1b620b9c3ed40db8fda1f1c3ff85cb104206cc6e687da812b0b3c2e5807d0102097404a87eb1686373412c409580f20b3c2e5825b0d72197433182630b6a1ac4360807d012a1fec06d8da6812b11741ff8079059e172c12d86b90cba198c13185b50d661aac03e808116860d245b180951c661f4c76880fe84bb096c35986ab0eca1d7412e876084c7096c35986ab0f161e3c3c0825d88ba407c1c9809484b701f40408f0b1b721faa128c24f104e204c40183ff00fa020421a811d0d72197433181ef002d093e128824e84b303643ec42518b963fca127c77300fa01fc02d81710fc627d43ce421189ba2a42022c453042201140aa42458a623bec244423f8b663d72112c6810499029e0588e9a80df08947e6806f014d08962308e4115f5087e675821f16c1080e6cf8daf09a634520fac5950e0a1a4c17941f389b63b2c60241f184d62fb20f5cc21167106be0d7836e83c738dc00b41cf8a2215643f08dcf0bc60c7a0e6c1cd002e016c4358511010a156c0e788770dc221ba0e6c1cd08aa3d440df41cd90d615340e788770b2a07340df85110dc6147c34b85e310e63af429d41cf839e21cc0df85c3039a21bc0a383651b9a21ac55d886c839f0acc0df41cd805614040a341cb84fa2fe20dfc875010a016c435805f8082080402f4147839606fc0a38892837f06fc165872f0b3622540f78869039602144078f9d09e214140158891042a1454003821d00c1072e288805b111106fe43c80850ab6010c0df82b30056224413e84f700b6382444441bf837e00aa0e2c55b060a203c2ce8279040219746aa8244837f021443c8895037e08041b3817110d106fe20781711122356443441b988ae1682015c1b50e7600ac79181b4805721440dc8841109e00ac00f8542805702140dc884f02d213f44248563107e0abc7c78b910056211c08981ea83731b340dac42100b606e44258847109215640da81bf0a0a035c3708850837f212c42481b5109a284c4288ad102d20fb41b28d9e8373144402d8844836b213c02d884500820804288884f19c20212065c3e70195013e02788a48217071c08541b3869a39620d3c1b505bd068e2a783de8113022415b419b981218520bbc505098105a645f803f02e2234c0b4819b108505a60bb88f311da00fc0b888d3005a068c47c816911c60bbc07241698b960b3c0ec832d06620bac0b480e11dee069672b84c2834705dc479803f117e156c0d1845908a623ac57888f08347106c0164177917e05dc421817111a600fc0cdcff111d905de724802d80b623dc01688bf11ee016c475804302ee0616288855705f105de00188f6828f010c400413f8a22016c5144123824600fa08ec11d027e263461e8176827f131c0a3870f0c3604743b58185131e172c46482cb0242264410a89590a2a3c3c175832d057a1f340e0811f010a019c09f4185828e1bbc5c64147828e05de4c7811d100e06144c6866d02ed0616001811d0ac206120a3c11d052a259c46489590a02256428885e30d2e14ec1a6800a823b016c4b385110336005c08e898f0aae3db43748146823b068c08e82b31319068e0cd88f5002e166402d89670a22252400585591c4e23220cdc05b023a26344b3851108723c9c48a823904b22644289819b064a263c2b6828f18d21574696416b82e2005a08ec11d09ee232208ec11d132225240b5819b85d6150c47a41898512155208ec189087a005c4a488c904fa14442cc811d0a7106662b484fb1631051e00181470af105de0bb85110313016c4b341778006264473c81770dd1061600b85790dd21db428881d312cd05de3b6801682d70da446441478ac625f208ec6d118ba002a08bc5970b3a19746ce8d431ea611b40f985d4822b302c76d402d8402010200bc11d002e277449b8ce10a22016c4de401791ba051c00589af002e15b4282840f126e0454438882b00ce04440164115802e2d8c207850511ba051c4d7811513420b3413e8d391d9a302c03986de802f04740058117134224dc0b58017139a04241fd8b6482d7045c4d089370b96276c46e8147023a002c4d7879710e2019c088856f059638c42cd89df02d609e41988719162a183c573416b90e226bc033811d045e190436d805b1b2626f208bc8dd028e04744d7827d022e21c4033822f0c821b6c02d89bd02a31444619411791ba09f4187811d059a045c66a8ecd19b5045e46e827d059a045c25d815102bb016c1f64151935e34cc039823d102e2b5a08bc8dd04fa0c3c0a3811d135e05441668cdf022e34e41a48ecd00e620dc56b415191ba09f41878147135e21c44158067165e3b345ac4147828e26ba08ec9af023a051e28088dc823b080408e89db081e016c02089dc823b2374100800b0ab2016c4de80410a22277408e89a1028e147c4ef41478f2e048208ec9bd0a22002c2ac827d023a147c7f985c313bd04f660b858b184d04de1a484c482532c9c2c58b2e823b274c2cb8e091379045e4ed89af1ad2273472084e6822b27341678f9d135e002c2788acd022a276c3508685052a2d344de411580160fec2048109002f27344d782cf00162b344ed83650ad203fc18082ff002e116c3e88ecf1dde174c1a4834d15ae26f45758dde802f03fc18089df0b9627344d782cf159a) (ReplayFast.packedGroup 6 0x16642ad85110dba38345fd807b8a22130c25f834909e20b6c5ee8f7480f301e4403888480f301f403c805b113622b4450807b0402130c1a4814880f7016c44d8053010901e603c88b900f632640df407b80b601ea03fc2eb09220c84188845b1df214d203dc89b00f222e439d8599116202142ad807b0a223dac175880f08761b142b982010da212fc278824480f301e403ec171037d01e603c884e80f70214229829f05b2226a03cc2ef010a01e414f889a80f31444042855b01d9007e2ac859c8003000400f80498dd201a200fc01f0caa016c3af86630091007e1cf80790402007a03cc0410001007e04086b10caa007c03c807d00fe01ec103820502e218343ab8f530ef20b742b98188810300040018649053615140c2401f8002007c034407b80fa020404a401f803e024c37486b100fa020403d87790b8e3ddc22d84331fe61d9a03dc6e90dce36fc3588687000201e403e808100f6026c08e8f131e7a1d7c0ee87668137000400185cd1b922d5c3af40938dd2201c32a86630d0e016c7a78784803f024c000843d0a86007c3de409381361ba432a80928137000400185790ac61eba04ac7671e161d82024c1710f0900060b88001009202543dc808100f61e740d9865b0d6e027440d873b10760bbc05087e301360e5c8198bb704ee0d1a050c001036639a42cc87f70ab239aa04ec00100fa020406d40498002209c3b980491036027435c865d02e2198c3ce409d80fa3a3c40640498002012419f879c8093025400087b90ee6156c03e807f0b32198c07f8b1d0caa39a408482010cd618dc73587e2800302543668000807b15bc16683b4804704440054001800200f40b8815f00460d1c0248be1180a2fcc0d381070b6d0126024800100460d1c03d808100fe2e740b8809d176e2d24137409d8102008c03d8001013a2f3c01e817102be05f45e6409d800201ec040802302e20d1c13b8bb7009200f40bc8b7702be2f34052841517823b0c5b1807b010201fc1388b9c809300f40b880010046057c093807b010203141a3817916ee2f345e98bb700920f9407c8bc08093020403d8bcd02fa2f3a011c171007a008c06280c31a4e0f84186809d17960d74633402382be05c401e80010092109c05080230ad62c945f081a717fd008e21380d500f601fc13b8b99022e3e947418022822f01fc03d842702f22dbc5cf8dd9173603e620a80a4804738f401180f91d021fcc1ce40d584d60922050c001084e057c0b88c0501423a3412440a180f6000403f8ba102be30145cf8171007a05f45cc40498ade057c0b8803d0a123014024871f013a2f2c1ae8554813b057c6028171007a000403e807b17122e2c0be8b828093057c0b88509180a000403e807b013a1164756804917122e2c0c98b830b4a042408b404981aa3ad40008079035605b41af802700920c7204ec15f180a05c401e80011bb20e745ff802302fe05e45f981b7037a027405087b2813b027473741bd814a01ec0be8bc7082a2df20dbc07b17762ed45ba84151006204422f87fe82ff057c6028171007a000403e807b17122e2c0be8b8305462e020bec5a5014a20b422e882082bf00f4000807d00f601fc0af81b7037a0d1c5bf85090dea11ea0afc03d02e2000474b8df1068e2f2c1de8554807b0cfc01e41178f4603fc3bc403d80b600f4051c5c31fe500f62298001007a06441a3807d00f60e643808b86814320b41778016807b028c3e880b30162114c0b9800100f200f41f9839b0142045c11b802702be012402584c282bf0e6c03c84530b421ab418441178496092473f8b5e81430fcc1cd845302be046c0aa8225046e3ad46ed80a1049500f6000816f0b1e114c03c808100f601fc2a78553088a2e745db8bcd046e18340528117007a046c0af4117810201ec5bb841517de2f02052c7af10220bbc3c740a3800205bc040807b00fe028c2228b9d0a1608d42908be71791028e03c800108a602940b780a30236045c286850b046a0e640af41178a4216a41cc85091bb60922052c17302de02940138225046e3ad41328521047502960b9816f004a2f7c3e440a382e605bc229800103ce065473f824d181a0a1a050c56d03f10006000809b00fa0204050824109860fb47ad8c88814301f403f850f1ebe320a049c77d0cc61d62000c251000205bc04980970a16143c11b862b02a90006128824f0b8605f40bf809b00fa020403d807f04b605e4000809d0d223c4c3d387e70f0a1f6c70b8f52813b01f403f8e69013a1ec44108f530f25027673486af00fa020403f8f3d086a3cdc3d14001813a000405080a3014a01f404087b30fbe20b440980170a22045c2ac8abf1572176455a425b922a094612785c304a2090400d4251812e026c7ac84c2849f060c2d040959e46025206dcf0b0fed025603c824f04a2025406d87410d96093c128809510762034128824f012a096c040807d10361fdc78586b10d82036c187809d0146159c5b58e7b197631ea12dc24f04a2025440d845d101906ce331877281b70944127809510361dcc3fb81111e75025604a80db03661d8412d86b90cba198c0f7878a84b3108471841b38366096414a875e84b3020403e8b43069a1d720d9c08100fa3c2c35a86970d661a7c2e5807b1b4a3734789873081b7036c3ff40ff9e92198a06dc0950e721d9c3f68ff103de)) (q (ReplayFast.packedGroup 6 0x27bc2ad80430dc61bfc2f186c502e226cc0e287110e7615cc03f8a4a82c3156c2888c3100f504be0978807136504be4ae8161025e38da0b0c55b0086080402d807b145104be09f895d0ab6010c6fa41159ede0482089c11d1d8e005a022c43d00b61cec2b98041008a3dbc03486e90c92080407786f10d8a081c1028113022a3fcc31981550b620a4c5d241159a1e1222089c0690de21b1437486491c6e0a6c144863315661222022c0690dd2192439d8041040203bc2b9851100d21bc436286ef0bc6000c2448491192a2fe4122845b0382144c13c830b0a1a16ec0fb82410b3e011408940f58a22258205ac0b51ede079205ac66d016a01042e383010ae603d42bb865f065e08f40b08d46816b3ddc18085730b8e03d42bb800f08fa197c2be80b5065e1f3c731823d025e2c5c356411383223eec0ca410d8b7e0f9c2de4101901e2672077c1e30239017e6718d7b1c020a8c20b40498092016c2ab89690a2205c47b68938807b016c01e80b7008208044bf80690dd2192471b8171139d00f602f8a0912fe016c53080ef04020814489803f0a2209f461986d10db619243398e371cea273c175803c81df12fc077805f141225fc2ad805b14c213c4489827d1c122b0c08a8ac881df12fc02f8a0912fe156c02d8a6109e2161c4898ff304fa2a3c2cb8e08814b08fc220405f80be1b34052405f814a172c2d0845314f603bc53080a500be2a6c54a8a8f123600fa077c295014b25fc05b80690dd2192402d8041040238dc40389ce80bf38c402f8a95083a029202fc4870ad638c44bf855b0b8e202402f84f10b1616d44e7859917860b9c530403d851e15bc01e82e30bad020604a8a010102003c4ff4095822605c44a1808113fe266c4078201081d020604085151406250c263843d133603bc50080690dd2192404a8e3681df020428a8a03128610f44cd828b0b32144c28682311b221bd41758b2505ae04044f8408191ca05c44cd80ef140616544a18081021903be07781138a22043602d89f081df364447284f7087a266c2cc8f7481bb156c321406b99ca152c612405f8ad638e4702400f82e2016c035857500d21b9c6df86e90d621a743248041040238dc02f89a7136e26e471a8e03021a044c1a4834b0082080471b89b90f0e1e0c4d3857705360a24146800f097a29340bc82050d1e155430689bb01ba27040cd851d0e76068c018841f02d9017e02f806a81bb11ac6558519071a31da06ccebf1eed01ae02d806a810f122408e406b80d6021c08e804100d21bbc2f186e90d62000c7b786d70cda147461b80d903ee0e246dc80dd02fe1664077896502f232940ef417f925e22ec0e5892a81bb14741478307034620c2035c087023a01a4374869d000605fc03580d992de258c06c8526810f000c03486e90d3a1cec02d8f6f0dce36fc358817101ba05fc0438ade82ff260c4bc896d1b62257a043c51112c62594043896c81bb010410281790e7615d403486e90d3a1954319860d051212ac06e844f1f660e6c00d820d089905f603486f30ce6231c13e8e890a8624d20bcc207161601020b6c2a915950006000860482bf0004129400f8002003a0a4c0010bfd04a600085fc824f2ba46b1411996e22f9c1ed88351c150206288855b0101045e1708e9481ff038c6ea81a481f30d9450240d5872a3532052c2cb06020292054c00d0152016c06a80a11a0e010c4f4802d144609f427f8e0881ef144463840ef8a223c3206ac807135a028401680d504020b9c02040d592ae38dc32884b10de6147470d8a42815300340508a44807300e471686368143028451780430b8615ac0b4827d0152392452081cf164a288a054c2b3014205a44ab8a2f111a0444054803f014a3fc401e89ac8153255c17583071cea383c4d640a58b8615ac2df873717620c9a050c5c30ad627a405083ab187a0c0425882cb01dd02864f48e3100aa1082006ca47001a2a9c05280a11471029648e800d154e140c2bf86e90c92262c1008e3713b202845528807142a09f4000891d001a2a9c281857f0dde18fc116820b045e019437486491c6e158437386a70d7a20745b38bad0bc215242a5819d05ee3a7c54980a903320f4c71940a1898e003455380a501420352052ca151316247413e800d154e140c2bf86f30ce61bbc31f86e90c92334473a819d014a080406ac05b008102961168e3703d2097c17b863904250286100891d001a2a9c281857f0dd219244c58e37100e2762006c00d131602844578a8102222a4c1fd840f04022d8c1a480f68143003405082cf15990286050841d123a14040068a1504fa14141668d391d9a35fa050c00d0142172407940a1923a38c450a800d0a0209f405085051ab50286006891d0a0238c476685051b5900360508033014203540528e310b1624744578067154a08540068e77166a0d94549400d801a0de428540d58142035206dc129165903564578a15123a09f406a86cd154503566cd87150ce1029648e80a1115e019c415891d154a13ec5498837204502860508e49154502860508487154a2a4c1b28add02ba367c2c58d6c81432a4c243891d154a13ec1b288371b4212f41f683ad07720edc08c8c34813b071c107809b82220a7204ac2011471024e2b785928103203c21d8f750da208a429a407980f2016c44d4079810a01e40e6807d8516) (ReplayFast.packedGroup 6 0x256671802c811b35f4643842d1aed000602d80950d061b043688001040225144f9851102e20402000c4c3097e0d2427888e7005a000443e8067070d0006099808d13e612fc27887ab0d9a00045034095928a27cc288843b02e22672046c05b13e6282c0228a0d17fa165407b408984ce3b8a043c11100ff38845a8405f87860f5c66b4053949a2b72026c39917e100d656b802c801b014c01a85cb1b9a1b34026805f0fba299c090800d1426297202fc05f0ab6014c02680351f3a13c403f88150a22048428f800c80ff014c01a82cb0b9637345c2804d005a021c03f86d91601021e02f855b00a600d47ce84f10b9615bc5e1800c80ff1b142488511006a014c16585cb03820cb4175804d1f3a13c4367405f80a600d42e58dcd009a3e7427882cb005a1da44b281210a2200343678b0105d61b64646832d0d8a1a5408e404d80a600d47ce84f10596172c0f78dcd0a0a29a44c389d50a22156c2cc80a50d9a2a7a01ac035009a28444a3802d00a623a427d805f10fe019c04a809b0d0603e41c2405f806a014c7248a0f009a28444a3855b140a284c02f800c809b00d401680530a0a23a4280807f1c9201341668093141e00342478cad1b1101fe0298035012a00b447485010a0a251c2b7887f00ce04440198af301f639fc3ca8176806b00d403f828f1ca6021c25e84f1118e09f44b885591c12016c4b24087806a01fc1478e53005a1da43e589650a22231c13e8c330bc61f844b8407f806a014c03f8e49059a04740438349011238144bd89711cb20032044c05b006a014c463827d00fe0b342788e4912ca0fb45648ac71c11021e01a802d00a601fc72482cd16c6261c56e897b06ca016c1f68d6c80ff00d4016808500fe130c25e820109e2231c13e8067045e190436d805b02a2259203fc0530ade155407e807f09e23f341878035010a00b4463806704fa014c06d8e8304ca374c740805b02e206347008e3c80ff014c2b7855500b63d2a037c4f5005900d601a86cd00a5018617781c4806b00d4016805b00c2299c00685950ab601bc48c406180b600342ca855b00c2071c32c84410d82026c52a4061801a00b402d83ed0b2a156c0298061059a225c0da806f8a220222030c05b001a165402980610a0a05c40378a6902c22752037c00d0ab60c3c28a87d51b02144419d88ff04fa34ca030c5951afe140448388ff06a6244201ac053014200d402d855b00be2a7c0058a6712322a3427b8c4080bf014c05080350ade170c5f4805b07da01842108acf00de367c01984f10f36017c5e18e010f2a2f84569865f112e06ec57f406180a615bc05085c317d20fb416687551ada2e142788bc314d20d9452e405380c201a4374864900b605c4020820100fe014c4a38e37133d01fe03080690dd2192402d80410402021c13e807e810f231c71b88da80ff018403486f30ce60c4c175805b0dde178c043896502fa144403f408780c2010410080690dd2192414d8e370a8a15042dc89ba80a7018402d8041040202d4006855f02e23c8c0298e790dd21bbc37386f10d0e178c6df86c50146021c04587911376005c2888c9517f2149c17a85130a3609fc2858389005a0ea4244834f011a119c2fa8148810f1bc436280df010d028e03080b5001a231c04588da80a705c4030805b0082080427f88ff118e014c46d406182e20182044c50115b501fe61980a880c326244eb8b2100b60584535403980720e9a026c5c3059a0e4a021c0e3103d00fe0718c3a805b00fc22b802d1ea200fe030803f12b601fc030804300b605845134039821200e201fc02d007e15bc61e8b63081e141401a8169009a04cc1668093091e127c33282190062362459e822b1a6e374c11e8baf06d6143c1cf8fac809b00b4026842109c101360168505011100d628285c3006a035a01fc03f014600b201fc04d005a00fc7f98587011300b45b1805b172e18f47a58b53054a3b02026c02d007e0b340a3816905960184524895b146627b40e3809b203100fe016803f16c6103c2828393009a167c05c81d5002a18f47008f4b1f5a2d4c0658088807f01845288a491466016c0308a270a22033401f407f82e226c2030c061015a05c44da804312be016c0b08a2a80c30184288816900fe05c402d89e51ab2269a03fc02d0b960184288851503720a545128123143d0186016806100fe172c08f8ff315ca255a03fc07f023f156c03084a7007d01fe03f816880c300b4366816909ee047c28a89eb04fa0da408e806105d6150c00b411f805a05a427b85cb0a2a15944a982cb03e904562a38275047502b608a80ad005a10f408f8b2513c9047e08a80ad133224fc0218160815b02b4592802c815b00b40b4827d09ee010c4a9843d025e14444d380ad023e2542056c1690cd63df4056411f8c921a7471b820109860d2450f8e03007d02b60168be108b6010c2e1816909ee09f44a984c7025e144433586a90722287c5d8813f028e1d0c08f803f0ad202b209fc27d1b3606e4512412f9902373a08ac115005901fe49f836905d6150c386402d805a01fc03486e90d3a19240078a390a0e080425e829b1c6e0d242a58171080e26a2016c07f008a257c007807f00d205c4016893f0dce36fc4ad803f0a2a387c655811d0cee255a016c30f00fe01a437986730e1a39d4016407f92ba016c514813f025e)))) (q (q (ReplayFast.packedGroup 6 0xdd46f983e5003203241e08047095637dc10b84bf0aaa041c214824105d1032676a840e80af1d542cf8e49059a3e74099805700be2cd406480c507b635d4771852f1a6103261f681e31ac20ee45d4839f1d2634c4115809080bf017c1f640579c920fb41cf82cd1c0a3acc7778f6f012607940f48b33167a0ee41d68ad9166e015c092803d019210546a58af90d1e12040a185fb15ce124c58241258996133c5a0800704ea2f9a064c03d08d61dba02bc3ed075a2cdc59e856f098e0ce41e7805706b60fb41cf8eb309d61394104821907b613bc26c83f5164e2c14064838d033e1a2c34481490cfe09545ea82b9166104366bf81e91671022625e8f9d1556024c1668e051c923acc1f6808905060ee41d68249122a1c7c10b40ad95da30ac0f48c1e813f047c0d18184810715cc255855480b306bc22c8171013e011402c81a3033202a4041850d0a1e148c1c481250986080471b81891cbd02a6288813e8107016402284590b3e15cc22b81a3046205c40cc80ad05d6043411a8f6f035e14440a8812f056201e426b80830402090458e8165031a04246d140838ae6167c08684d70b7a14740b881af097e130c1a486a50212020c1268e951dee056437b815a810715cc2cf810d09ae115c041874b083e02a20ccc511011502b60d7859708b23b1c32b8e0d0d3e38dc10080ad02db05840a840ad9c26130a054ca3502b50166022851108b2011404f81710116068c14580ef027e0bbc00d82311d8e1bb432a80ac808b018422b81af0b2e2c0c04f8045015201641d0815480b306bc22b85971606027c0308045015205c402c816d0742005a0b6c59705de058403f40598b2e016405c81c500fd02a6581809f02e206bc043808101320bbc02c404588ae06bc2cb8b030b3a19cc37185e30b3e15cc05480810016011418f8e748153115c0d7859700c22c0c37c86af013e3b941c48c370152055407b819915b502a62cb83a080c3115c0d7859716061b8c2f1817108b20534045813f025e01840778573015101662cb86f91b7e1b9429f8058813f027c22b81af08b205b4097845d028d05b6288816c845302d4625416d8b3e116c2b985bf05d6115c0d7859702e205b422e8155002e071408e416d835e165c0b8816d02f20714000409f88ae027c0d7405980b22f742d6422583ba14e2041c083111d084e09f827d0099083e3568e62841b02d4206420b87f608162888185816a308a09ac41d1c61029662c8135194d027e0c2809f08ba02920fcc73b1d7e04720fbc523037e142a016c383005907d61be802c80c7018c016406580ca00b20f4c37f0059019e033802c83cf13ec01641e586f600b20f1c3810059077e1b2802c83bb140401641db885610120eac42b1c790036225800c839f0e5c00641bf873200320b7c16f001906f621f800c83730e6c00641b7886e00320bac175001906d6200800c8367100c00641af88a600320d5c73b035d069e39d8360834b0a4c29540ed9b6200b2024c17101da048403f81a3160606942278fb30091069603f8b0303460474370816c81db2c0c006807f0b2a068c37f86b7034a144c285838917ca05b2024c12301da01220d2c00d03462c0c2f3816c8347144402d814c833b2b44210809482e705cc00640ad8cd614b47444003800602b20cdc003174501e60018078816f000c05b419980062f5a0c9c0030465064600189288313000c1f54185800631ca0bfc0030fc905f6001882882f3000c4e8417780062a5a0b6c003130105a600189a282ab000c50b41518006296a0a6c00312d5051e0018a62827f000c4fc412f800629ba091c00312990486001893a823f000c4bb40f78006248207ac003143903be0018a748173000c4f140a580062a7204fc003155902660018a8a8117000c4df40878006272203fc003132d01a600188de809b000c481404980062332022c003121901060888b92801f34fc006400380060114024897900d21bbc2f1800f12ea016c07a8ca280070134022800f000631b437785e3009205c402d80410402022c4db8d93138d01c60dc800a809b012402d8041040201140b8800f01ee13fc63686e90c92272a024c05b00820804022817101ee000c03486e90dde19242f1807101de012471b804d010e27043cf811e809301a4374864902e2016c020820100e203bc37886c50dde178c31f869d0d0e000c1028179008a03dc024807f0eea25b464a8bf9091212442898335014a09fc22d819f0a1605540948389001a17cc78987231efd01fe03486e90c9205c402d8041040201c4077820502f20264571809f001901c603486e71b7e1ba4001805b008a05c40078f23017201a4374864900b60104100817100fe021c038407f80d21ba4324805b0082080479180450036090422b85770c16076a026c0690dd219240b8805b00820804077807f0212021c038820502f2011404c800d14da055402684828093003c024411f83960aaa080cf890cdd02e60808511017104064b4896d125e2c8c4a040718aee06fc71b807081ef05c402d80410402000c02280f70afe1ba43248e3711aa23842888bea81ef01143b888cf0abe016c07b88c081f305c43b840df9fe60032066c3890197111c00640b98aae1a4c56f8dc0816b0d3401640ad93922e4c4bb40a98b3e0c7c0e240a584ae098411640a38ab63ca2050c14d1f61) (q (ReplayFast.packedGroup 6 0x4c4052406b8266059a034cb4f000501960018b4f00b21082031c4bb00690186487891700c2016c482406181f2082a02fc0030b9203cc28580eb06462f9c25740598d9a000a02bc01b143204742ad805b14e2015c02a892280af16640b5405583ba1cf2028c01b01021964005404f8006019c02a8ae70b162bba014c01b05d602042a1878c8037000c1658003003607840ec82588037000c2e5833103a6006c121804f07da000c00d85cb0662090c014804f800604d427940298006172c198801b048601cc718830f009e2ce46538bab00522fd462c805900ad013e00185cb0662006c0398b3900c6019402882431756329c196826900be00d46b18df3009e199c6bb8fcb1832023c19b80071b0217cc13083cd0cea04a43fe838b032e35f41f18ef080bf000c00d84bb1f3901660a081ef1d29015e12c80028037000c7188f230842000c02b81d31e460fb42e58331050a29fc196826900c2025c2d080590306062c0ac80690256000c15a8f9d006a006c02f406986b20d0415d40618006015c0e98f2307da172c198828514fe0cb40308069062e01640c0806b1eb2142c228808c80d7000c02b81d31e460fb401a80531f3901a60ca818d02b2045c62b40578006172c1988285065a38c401987090076377c02b81950f6a0b8462b405f806a017c1bc808c80c3000c00985cb065a046c0f78ea080bf3b3c2d5803480b3000c2e580de80af00ec4fd405580ce0152011c023023901560ee8af2809f3e74001404d83c607945a540499b4207d45ac4045821a35b2020c17505c9007e001856d0a0a127c5b1401b800615b477681db09bd003e0608e228007000c024804f003d000e00f804f003e000c791817103260104007880f00b605b4088807903b20804084801a8083000c084801f1e4605c400b80b9010e05e40cd811100f207643f9808b09121b0434e80ec800705c40078003032601aa00fc05b008a01040078099032205c405c807f1726042407a80590326007c339831b038201540c74041808205c4007804d010e16543f085e300d209f4112404d80b6011402c8049009a010417782d8809b01040b8805b008a01640a8814d01160bbc2d085cf00ae070423c866b1cea013202bc2ef021e1cd40b2810902223c6403c404182e2016c022800f010205a4091804100f2048c5c9810900b216842e78f1900ab05942598822808f076c0e7401b89860b2451a8162801f006c288805b00aa0544077800f08be011c1a48e42808f144402a80ef08be130c10081a3008e05c404540479c6e1c0c327400f8a22016c0a380470a22016c02a80ef02a2006c1fd8463001e0d247128406801f006c288815100ae06e47b784c3001e1ab202bc51100aa03bc7b7850b0a2617c41a481af001e130c06581b50d59011e288805b00aa03bc0a8801b028e011c28585130da5011e288814700aa03bc24381b7037e2bd43308047156e1b4a023c2390332063c08480bb034500b670180bf0059006e0b8851100b6015402380ef03323c8c09f801b05de08c402b8ec70345015e09f86550cd6084c744404f85ce011602a8b0300ae166434986c1009e0364022402d83be01bc016404580ae01542cc8b030dfe1b1402f814d023e027c0228229016a0fe40fc80cd05b5017e02b828b0b322c0c02a86dd1c1a017c0bf815119ca38dc084820100c2013c02a8057160616640a581c109860d24625809280bf01f402b404f8e760474041805500ae2e4c084804f02fa01640fb809300be01e4020800a809f020c39d80570b32055408e855b025e39ac7348055172604244078201009e02dc0e282eb0ae603dc02b859900aa13dc05185130986142c26485c0809f015c08e828b05a601542b8851d0a1a08c411a811305ba0bac0b2867b0b7a01140c781b10c32126402740839e46020c2e38f6f00ae05dc36580791fe201c2041cf230239015e21e808700aa015c114808a80af015402b808b024201a42ad8083037230dc28580b71cc6144c27b8201192a1b443248d4f1ee9020e7b78089186e020c107408980ae3dbc0448083802606cc04140898712022c0348f6f00aa1ab426184bf069213c41d286990db2072c64a866902d1015e7b7808880ab3dbc02a80570332022648a8439052e06e410740578a22015a02fc1d703a2135c5608faa80af015439d804703463dbc0a8805f00b202a4109808900f2015c084809303ae0744560850b1f5606fc26b4093831e1e840ca817302de2b0404b850b1d6a06e4013405782a2015c0d140898222071c595405f80aa06bc6fe40558a22054402a80a9034605c40cc828b1f0215cc03c805f0382075c0e88ac10a1614347d582310aa202ac2e0405f80aa01640d1817103320a2c288805f1c1a031c0b2818f0212015a02fc055034605c40cc828b07fa01647398e37021208040c784c302ca0d24063869f080d01560d1817103320a2c28881511f02015403c40578176051a023c511025d00661668e490ade04cc7ce8e050eaa167c00c8b3f008e35cc0fa810d1ad20fb41cf8d2b0772015c7668d3900be337c3e581190112034c11185de81131eb472381a480bf017c59f4057859a00640238d7300ae043202fc22705f5015e5cb8088808f1d542cf82cd1c92017c6bf4019859a015c0868b391ede1d542cf82cd012638147ce856f03c6358c6b68ec3067a) (ReplayFast.packedGroup 6 0x76003801f0096004c04c802d0ef62ee400e809501ee0dd200ec73b0039008600382a90026007c04c8093042207f405281fb004a00840ed81bd0a1d007e003873b005a108200cc0070e7600b407580f901be063200ac0f9017d003e6f780a8801b001c04a806f0091001e0078007011a032400c80cd002a151c00683ad0a1d0066007873b007a003c003809f1ede0234064801909761f2c1ab835503fe009a003c00f011a001c06480c2800f001c007873b006a007606b83ec800f003c003873b007e003200cc02100262062007c059001e007c00e80730031007e00e80b70062007a00ec00f00860074006853d07da029c5f3803b00ca35d45a0839f0266014c0fa83b91ad50196030851509860d242ef405381222eca01dc0a701961f5c2a3823a803b010c003800f0026051401d8053051e04b405582c304e60f742a3801d01c2091a029c00f000e0514009805301760b042a3829115c1014e02180af1dea130a021c007001e004c1038053028a377c0188043057a11cc0574053801e00640298007001e006425d806b05fa00d2021c2730ba212b2020c2e5008205943df403f808600fc056403d87da0032007c421000f01a406880071b0635ec05a87d1001e1cac77785ab0376031a003c00701960032003c0b5000e00f403280a1016634840718d7a8143151c05080311ef5028659d85d1016203141fa800c80cb0184231891e800f019405080bd000e02d40f68d2304e20f6c00640bd816a02845b880b90167348472b8314814302d408a406580ca1c8405e406586ee0f5c6bd404d820e04142aa404b814202d2023cd4501b607d406a400580b2011c2108004809301240594005800a016402580f2800b011c002804d01de00340508065012903be002800d008e03bc3bd404d80b2011c2104049809a0122059cb471b3207a46c7406597720dd2031c06716a9012e006808f00ca167c00280a1008e2ee40598b551b5a07a40f18d9f1b2a012c07e8f69095620c41df40178e76235c03182b1002d000e0ce80028033006400140f983e2000a06dc0db0005035606a800281ef07cc00140f381e6000a00dc01b0356000a07ac2990005033e067800281e3000c00d81a681df006c27140ed80362fda075c01b1805037e00d8dd281b3006c60540d7964a000a069c01b1d0503462708002819b2ec400140cb80363b32064c3930005031e3ad800281872b4400140c180363a2a05fc01b08e102ee3a180028173006c19d40b7881e000a05ac645000502ce00d8ce6815f006c5a440ad980a000a055cc69000502a65b18002814b2f8400140a380363a0204fce050005026606b8002812f006c77140938dea000a047c587000502362e1800281171724001408980362692040c01b0101021e00d82868107006c43d407f8036220203ec01b110d01ee00d894a80f3006c45e40778036253a03ac01b110501ce282800280df162c001406b8b0a000a032c5890005018e00d88d0805b0b340014005800600b40068063000a30440328c1b03c62bb439f8c2680cb018c0028c110036302c761406389e2003460f80ad03ca309c3928c1a800b00340318c1b03c62bb461381570009018e3e0852f185900de01b803980b2002a01bc01b000600dc175800d059a0204072805d113d00de00d8003001a0b340408001007200ac39980630386072401b80e5113d00de17782f1039a0a3c172816502ea117c69284890d821afc32486b10e1613442188f090a9603c430480370535018e00d8b29010100e600d80810b46071c02e86590d9219cc66880288003003401780630002006c00182cd010a02040e386590d9219cc654854312610006001800d059a0214031802f00d6039401c81c109221b0436486b10ce6006c0008ca900c901ae001802f001a0b340318487084201aa032c065126501ae001800d059a021403582ef038e196466086c102ce1ac45aa806500ce22ea035c01b010a22f4033803316a9019614782e502ca355c0ba406385d600bc02380e50036021402e8000808f000c166800c808b006c00040398036039465881c7000100be02c811c805b04f461540138ade000a006c00d00c635b2006c01b0006004c0228007005a003401c80b3078e0f8c72b8d7d1672006425d8d63005e011c0af8c0b1a65011e6bd80130352067c0234063805a00e40598e571672080408681f5024d00e6022802d003e0ddc6b68039006a12ec086404798b2050c6534045805a004c02280030062141400c4045800600c400c85d1018a0ddc0314039807601145d5402d800635ec25f8581007234cc001802d081e336c13c821d044e001c59c85471ef500e6001802d081e130c1328ef703d6001c2a3821b1016143c0108025008e0052016c01b158e2b240168001118a05c403d88d9007223f2016c003081e004c6bd841d00ca002c48f8b7300590196564806512160fec02d82051201019600181df142635b45688060808b35ec0098145029e054c62c81a1182d004e6bd806508410036099801300de2bdc6bd800d1be600d43ca80450006160407d400d80d6329c037801315ee35ec0c38073093605ec046800c80e7406c6bd406f80d6329c0d681330262040c001856f05261552035c013167204cc09d81391af6305c06880350902030c5dc8dfa802704cc0358fb100ea01dc60b8013015e))) (q (q (ReplayFast.packedGroup 5 0x2c04284bf04020d9c008c1710399002e001800902e201f404281cd0016016c041400b8b2a0582004c0110012002c088808b090e01c2008c009001604440408023038e00442ca855b002609f402d844111f5004e004800b0222020401181c7002216542ad8c8b0a22004c02d88fa8027004400580090222020425f820106ce05c402d89b68023002c00481110102000c487827d00b2008c6cd866b0c9212fc10081711395002e001801d00b2047417580110026020400581c7003d004e001801d00b204740088013004201dc2318c390ace144c28a807b09ca0d6c78885d280431564001801d00b2047400882eb038e007c0108059023a0fec00e801308c630e42b382ef1c5e144c28a86c312721aac77484188043000c49e85990882016c4b6401f851e0102008c2eb130601144b782ef038e24cc0088fd2803b000c02c811d003e01dc030827d0039007e02c811d01ca011400e827d118900260b88008801725e4498810b12dd002600580030012020403b8059026604740028b6d07da032c07681af188500260998021003e019c0ee8009004e01647d880eb1625007e005800300c222ec0108ca90cd61a74177800b003e230c10688c1019e017408e40218016071c017401f8266000c03381dd0012009c7d880d301822d12005c00b010212f425f834904022b52005c05b00b2008400f800b0b2a00a40168ff102d500b62888a5e805312dc1568201026d009e099827d00123ec40124009826609f40ee804f00123052012c06703ba036a010c039003f002c001809d038e1cd40e3801f08c61e643a2827d0051007e0b889c28017000c00f8021121e09f402c800b00a22c1c6cd4021803e000c02c809b0d82196402b401f800602040228ff102e2022200ec1c706321962003c047000d006e01680068033023c003401780de001a008c1650f1205d2001c02100061d34003801f0006026400980f709b63bb41518092800700440128002802310f400e808d0026034c00c85a1035e01340ea4003800e00b4008873b003e026406b84bb07da000a008c007005a00440158021003e1a8a008c007002200b407880e70e7603ac00d81c10042007c00b86eb0e76047421e808d1abe22ec2cc84411b9a230200bc007002200b407880e70382035c0138005087a023400980170b32156c39d80230222020447d851101e9009e0038011005a006c39d80eb01ae10f4010801f011a004c0138023022202043518ab100da080408080dc804f001c008802d00361cec075801d0042007c5778c130442301a008c007005a00cc0084025800e00b40194011803a007c57f8007011a004c3a5802d0021) (ReplayFast.packedGroup 4 0x22740d78511045100361b482ef0021001e00c80088003002c009800f000e0024039827d002e00046a98995002a0032009c15d001e0024039827d0e7603fc00d8085004a036406980b901d21284286400d8012005c0318012800f001c08e873b098e0854007827d001a006c0428033004900360068009002e001c08e873b098e02e468f850d01a603640048017094208f4070821e801b002400b800f04fa001c08e873b0116131c289805f0a1a0de42a3801d04ca02fc04380970146003425183b30971007667984d31a91001e263800f090e079c0048017003a144c13e850d0a16151c1bc820307da032c1d783ad0822001a00ec1e70036003c042827d0a6e1962007c00300ee01e4004807300f6145400b800f003602140198067004a02e45b0401380360212007c079001201cc03d8003098e006c042800f0a2a09e40048019002e16840338033042a1a8c5b084bb16e239dc00683db1009003e13e80768017002c2ca800e8017002c00180611abe002403988cb0a2a004c2788f748027144402d88c08017002c007c00300c1002e02c805b07da00dc0028111003600aa004c01b00060024009800b0a22016c44e400b80060024005801311461534015801d0dc6178c02d889d039613dc45488b707f6003a00ec0090b320042009c0090056)) (q (ReplayFast.packedGroup 2 0x40038003010201d4088815d0009000e00d8003001201cc000800b0ab6001c00688b70b2a016c02a8898801b002c00d800e800f001c0058009002e016c006801b000600cc02c85a107da06bc031807d15ca01fa006c01b00b2002c006800f8012005c02d803307da018a006c00700060034451805b0b42) (ReplayFast.packedGroup 0 0x16400d800900e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25490 : (runProg 6 (evenMask 217) (s25490,get4 s25490 0) p25490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h56 h64 h78 h84 h86 h90 h91 h100 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u86 (R u78 Z1546 78) 86) 126)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25490 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4594 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5615 u106 106),Z864,Z864⟩,⟨(R u121 Z2126 121),(R Z7097 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4831,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1202 56),(R Z5767 u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2451,Z7337,Z2451,Z2451⟩,Z3651⟩,⟨⟨(R u65 Z427 65),(R Z5143 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1586 91),Z6780,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2685 56),(R Z7594 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3877⟩,⟨⟨(R u78 Z685 78),(R (R Z5388 u90 90) u107 107),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1834,(R Z6922 u28 28),Z1834,Z1834⟩,⟨Z3105,(R (R Z7762 u28 28) u40 40),Z3105,Z3105⟩,(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R Z5654 u100 100) u107 107),Z976,Z976⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z7154 u44 44),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,Z3445⟩,⟨⟨(R u7 Z307 7),(R Z4866 u106 106),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5821,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2490,(R Z7440 u44 44),Z2490,Z2490⟩,Z3712⟩,⟨⟨Z497,(R Z5176 u84 84),Z497,Z497⟩,⟨Z1642,(R Z6814 u44 44),Z1642,Z1642⟩,⟨(R u117 Z2864 117),(R (R Z7647 u28 28) u40 40),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3967⟩,⟨⟨(R u7 Z716 7),Z5514,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1930,Z6981,Z1930,Z1930⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z7825 u40 40),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4755 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1108 86),(R Z5680 u100 100),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2334,(R Z7198 u44 44),Z2334,Z2334⟩,Z3515⟩,⟨⟨(R u71 Z330 71),(R (R Z5077 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1390 91),(R Z6435 u44 44),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7479 u40 40) u44 44),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3759⟩,⟨⟨Z576,(R Z5341 u90 90),Z576,Z576⟩,⟨(R u65 Z1694 65),(R Z6847 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2941 57),(R Z7701 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4043⟩,⟨⟨Z758,Z5541,Z758,Z758⟩,⟨(R Z1974 u118 118),Z7016,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z3263 u125 125),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4792 u90 90),Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5720 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2406,(R Z7260 u40 40),Z2406,Z2406⟩,Z3609⟩,⟨⟨(R u71 Z366 71),(R Z5114 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1487,Z6728,Z1487,Z1487⟩,⟨Z2649,(R Z7548 u44 44),Z2649,Z2649⟩,Z3837⟩,⟨⟨Z597,(R (R Z5363 u90 90) u106 106),Z597,Z597⟩,⟨Z1770,(R Z6880 u44 44),Z1770,Z1770⟩,⟨(R u57 Z3020 57),(R Z7741 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u78 Z800 78),Z5579,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u71 Z2019 71),(R Z7048 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3333,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4604 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5620 u107 107),Z917,Z917⟩,⟨(R (R Z2159 u44 44) u46 46),Z7104,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3412⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4838 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5781 u106 106),Z1235,Z1235⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z7383 u40 40),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z440,(R (R Z5150 u84 84) u106 106),Z440,Z440⟩,⟨(R u91 Z1597 91),Z6786,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2761 117),(R Z7607 u40 40),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3881⟩,⟨⟨(R u78 Z693 78),(R Z5395 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1871,Z6929,Z1871,Z1871⟩,⟨Z3116,(R Z7766 u28 28),Z3116,Z3116⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R Z5661 u100 100),Z983,Z983⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z7164 u40 40),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3469⟩,⟨⟨(R u7 Z317 7),(R Z4875 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1372 91),Z5845,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2498,(R (R Z7449 u28 28) u44 44),Z2498,Z2498⟩,Z3718⟩,⟨⟨(R Z519 u27 27),(R Z5192 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1652,Z6832,Z1652,Z1652⟩,⟨(R Z2876 u120 120),(R Z7668 u40 40),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z3994⟩,⟨⟨(R u7 Z723 7),(R (R Z5522 u100 100) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6994 u28 28),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z3233 u64 64),(R Z7837 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4759 u84 84) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R Z5688 u100 100),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨(R Z2344 u125 125),(R Z7217 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3564⟩,⟨⟨Z334,(R (R Z5081 u84 84) u90 90),Z334,Z334⟩,⟨(R u91 Z1426 91),(R (R Z6551 u28 28) u40 40),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2616,(R Z7483 u44 44),Z2616,Z2616⟩,Z3764⟩,⟨⟨Z584,(R Z5345 u90 90),Z584,Z584⟩,⟨Z1712,(R Z6859 u44 44),Z1712,Z1712⟩,⟨(R u57 Z2946 57),(R Z7714 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z778,(R Z5549 u106 106),Z778,Z778⟩,⟨(R u7 Z1990 7),(R Z7022 u40 40),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3302 126),(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z162,(R Z4814 u100 100),Z162,Z162⟩,⟨(R u71 Z1163 71),Z5727,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2412,(R Z7274 u44 44),Z2412,Z2412⟩,Z3614⟩,⟨⟨(R u71 Z370 71),(R Z5119 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6741,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2662 u113 113),(R Z7561 u44 44),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3859⟩,⟨⟨(R Z621 u14 14),(R Z5368 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1782,Z6895,Z1782,Z1782⟩,⟨(R u57 Z3032 57),(R Z7746 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5590 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2058,Z7071,Z2058,Z2058⟩,Z3351,(R (R Z4554 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4619 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u27 27),Z5627,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2204,(R Z7123 u40 40),Z2204,Z2204⟩,Z3424⟩,⟨⟨(R Z270 u22 22),(R Z4844 u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5794 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7416,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3671⟩,⟨⟨Z456,(R (R Z5157 u84 84) u107 107),Z456,Z456⟩,⟨Z1614,Z6790,Z1614,Z1614⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7615,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3885⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5402 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u117 Z1900 117),(R Z6941 u40 40),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z3120 u122 122),(R Z7799 u44 44),(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4389⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5665 u100 100) u106 106),Z1023,Z1023⟩,⟨(R Z2318 u46 46),(R Z7168 u44 44),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3489⟩,⟨⟨(R u71 Z321 71),Z4887,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1377 91),(R Z6015 u44 44),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2502,(R Z7456 u40 40),Z2502,Z2502⟩,Z3735⟩,⟨⟨(R Z541 u107 107),(R (R Z5330 u90 90) u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1658 u94 94),(R Z6839 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z7690 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,Z4007⟩,⟨⟨(R u71 Z740 71),(R Z5527 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1954,(R Z6999 u28 28),Z1954,Z1954⟩,⟨Z3245,(R Z7846 u40 40),Z3245,Z3245⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4767 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5701 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2382 126),(R Z7243 u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3570⟩,⟨⟨(R u7 Z339 7),(R Z5102 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6689 u44 44),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2629,(R Z7496 u40 40),Z2629,Z2629⟩,Z3827⟩,⟨⟨Z588,(R (R Z5352 u90 90) u100 100),Z588,Z588⟩,⟨Z1734,Z6867,Z1734,Z1734⟩,⟨(R u121 Z2957 121),(R Z7719 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u78 Z785 78),(R Z5557 u107 107),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u7 Z1996 7),(R (R Z7027 u40 40) u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317,(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4819,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1171 71),Z5737,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2426,(R Z7284 u40 40),Z2426,Z2426⟩,Z3618⟩,⟨⟨(R u1 Z396 1),(R (R Z5130 u84 84) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1562,Z6745,Z1562,Z1562⟩,⟨Z2666,(R Z7583 u40 40),Z2666,Z2666⟩,Z3863⟩,⟨⟨(R u78 Z631 78),(R (R Z5374 u90 90) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1791,Z6906,Z1791,Z1791⟩,⟨(R u121 Z3055 121),(R Z7751 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5598 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7077 u40 40),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3357,(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4631,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z961 91),Z5637,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2210 u44 44),(R (R Z7133 u28 28) u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3434⟩,⟨⟨(R u78 Z291 78),Z4854,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1296,(R Z5809 u107 107),Z1296,Z1296⟩,⟨Z2486,(R Z7434 u28 28),Z2486,Z2486⟩,Z3677⟩,⟨⟨(R u78 Z467 78),(R Z5165 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6807,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u56 Z2833 56),(R Z7625 u40 40),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3923⟩,⟨⟨(R u7 Z707 7),(R Z5509 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u117 Z1911 117),Z6973,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7810 u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4730,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5673 u100 100) u107 107),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2325,Z7191,Z2325,Z2325⟩,Z3501⟩,⟨⟨(R u71 Z326 71),Z4903,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1384 91),Z6209,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2506,(R Z7469 u40 40),Z2506,Z2506⟩,Z3741⟩,⟨⟨Z551,(R Z5335 u90 90),Z551,Z551⟩,⟨(R u1 Z1672 1),(R (R Z6843 u28 28) u40 40),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7695 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,Z4019⟩,⟨⟨(R u71 Z748 71),(R Z5533 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1963,(R Z7004 u40 40),Z1963,Z1963⟩,Z3257,Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4788 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5712 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7252 u28 28) u40 40),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3594⟩,⟨⟨(R u71 Z362 71),(R (R Z5106 u84 84) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1470 u30 30),(R Z6721 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2644,(R Z7518 u44 44),Z2644,Z2644⟩,Z3831⟩,⟨⟨Z593,(R (R Z5356 u90 90) u100 100),Z593,Z593⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6876 u40 40),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7727 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u78 Z796 78),Z5565,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u71 Z2012 71),(R Z7031 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3323,(R Z4519 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4826 u100 100),Z194,Z194⟩,⟨Z1182,(R (R Z5754 u106 106) u107 107),Z1182,Z1182⟩,⟨Z2437,(R Z7289 u44 44),Z2437,Z2437⟩,Z3635⟩,⟨⟨(R u65 Z418 65),(R (R Z5137 u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1580 91),(R Z6754 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2675,(R Z7590 u28 28),Z2675,Z2675⟩,Z3873⟩,⟨⟨Z651,(R (R Z5381 u90 90) u106 106),Z651,Z651⟩,⟨(R Z1817 u107 107),(R Z6912 u40 40),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7757 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5606,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2083,Z7084,Z2083,Z2083⟩,Z3376,(R Z4586 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4595 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5616 u106 106),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u121 Z2128 121),Z7099,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u86 Z1210 86),(R Z5769 u106 106),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R Z2452 u107 107),(R Z7338 u40 40),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3653⟩,⟨⟨(R u65 Z428 65),(R Z5146 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1590 91),Z6782,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2686,(R Z7595 u28 28),Z2686,Z2686⟩,Z3878⟩,⟨⟨(R u78 Z687 78),(R (R Z5389 u90 90) u107 107),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6923,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z3107,(R (R Z7763 u28 28) u44 44),Z3107,Z3107⟩,Z4377⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4655,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z5655 u100 100),Z977,Z977⟩,⟨(R (R Z2291 u106 106) u107 107),Z7155,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3446⟩,⟨⟨(R u7 Z308 7),(R Z4867 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 Z1368 91),Z5822,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2491,(R Z7445 u28 28),Z2491,Z2491⟩,Z3713⟩,⟨⟨(R Z514 u27 27),(R Z5177 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1649,(R Z6824 u40 40),Z1649,Z1649⟩,⟨(R u117 Z2865 117),(R (R Z7648 u28 28) u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z3978 u84 84)⟩,⟨⟨(R u7 Z719 7),Z5519,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R Z6982 u28 28),Z1931,Z1931⟩,⟨Z3211,(R Z7827 u44 44),Z3211,Z3211⟩,Z4419⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4756 u84 84) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1114 86),(R Z5682 u100 100),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2336,Z7200,Z2336,Z2336⟩,Z3519⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1391 91),(R Z6495 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7480 u40 40),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3760⟩,⟨⟨Z579,(R (R Z5342 u90 90) u106 106),Z579,Z579⟩,⟨(R u65 Z1698 65),(R Z6852 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2943 57),(R Z7707 u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4046⟩,⟨⟨Z768,(R (R Z5542 u106 106) u107 107),Z768,Z768⟩,⟨(R Z1975 u118 118),(R Z7017 u40 40),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3291 126),(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨Z157,(R Z4794 u90 90),Z157,Z157⟩,⟨(R u7 Z1149 7),(R Z5723 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2407,(R Z7267 u40 40),Z2407,Z2407⟩,Z3610⟩,⟨⟨(R u71 Z367 71),(R (R Z5115 u84 84) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6733,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2657,(R (R Z7557 u40 40) u44 44),Z2657,Z2657⟩,Z3840⟩,⟨⟨Z598,(R (R Z5364 u90 90) u107 107),Z598,Z598⟩,⟨Z1771,Z6886,Z1771,Z1771⟩,⟨(R u57 Z3021 57),(R (R Z7743 u28 28) u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z803,Z5586,Z803,Z803⟩,⟨(R u71 Z2021 71),(R Z7049 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3335,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4614 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z5623 u107 107),Z924,Z924⟩,⟨(R Z2161 u46 46),Z7119,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3413⟩,⟨⟨Z247,(R (R Z4840 u100 100) u107 107),Z247,Z247⟩,⟨(R u57 Z1242 57),(R Z5788 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7404,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3665⟩,⟨⟨Z443,(R (R Z5152 u84 84) u106 106),Z443,Z443⟩,⟨(R u91 Z1598 91),Z6787,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7608 u44 44),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3882⟩,⟨⟨(R u78 Z696 78),(R Z5396 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1893,Z6931,Z1893,Z1893⟩,⟨Z3117,(R Z7768 u28 28),Z3117,Z3117⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R Z5662 u100 100),Z989,Z989⟩,⟨Z2295,(R Z7165 u40 40),Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u71 Z318 71),Z4876,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1374 91),Z5846,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2499,(R Z7450 u28 28),Z2499,Z2499⟩,Z3719⟩,⟨⟨(R u91 Z522 91),(R Z5327 u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1654 u94 94),(R Z6834 u40 40),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 Z2879 56),(R Z7674 u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3998⟩,⟨⟨(R u71 Z733 71),(R (R Z5523 u100 100) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1949 u46 46),(R (R Z6996 u28 28) u40 40),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3234 u64 64),(R (R Z7843 u40 40) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4433 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4761 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z5691 u100 100),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R Z2345 u125 125),(R Z7222 u40 40),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3566⟩,⟨⟨(R u7 Z335 7),(R (R Z5083 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1427 91),(R Z6611 u40 40),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2619,(R Z7484 u44 44),Z2619,Z2619⟩,Z3789⟩,⟨⟨Z585,(R Z5347 u90 90),Z585,Z585⟩,⟨Z1714,(R Z6864 u40 40),Z1714,Z1714⟩,⟨(R u57 Z2947 57),Z7715,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z779 u14 14),(R Z5550 u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u7 Z1992 7),(R Z7023 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3303 126),(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z163,Z4815,Z163,Z163⟩,⟨(R u71 Z1165 71),Z5730,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2413,Z7275,Z2413,Z2413⟩,Z3615⟩,⟨⟨Z387,(R (R Z5127 u84 84) u100 100),Z387,Z387⟩,⟨Z1553,Z6742,Z1553,Z1553⟩,⟨(R Z2663 u113 113),(R Z7563 u44 44),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3860⟩,⟨⟨(R Z623 u14 14),(R Z5371 u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1787,(R Z6896 u40 40),Z1787,Z1787⟩,⟨(R u121 Z3045 121),(R Z7747 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5591 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2071,(R Z7072 u28 28),Z2071,Z2071⟩,Z3352,(R (R Z4555 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4623,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),Z5630,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2206,(R Z7124 u44 44),Z2206,Z2206⟩,Z3425⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R Z4847 u100 100),(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5795 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2481,(R Z7418 u40 40),Z2481,Z2481⟩,Z3672⟩,⟨⟨Z460,(R (R Z5160 u84 84) u107 107),Z460,Z460⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6791,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z7618 u40 40),Z2825,Z2825⟩,Z3886⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5410 u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1902,(R Z6954 u40 40),Z1902,Z1902⟩,⟨(R Z3121 u122 122),(R Z7804 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4391⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5667 u100 100) u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2319 u46 46),Z7170,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3491⟩,⟨⟨(R u71 Z322 71),Z4888,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1378 91),(R Z6083 u40 40),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2503,Z7461,Z2503,Z2503⟩,Z3737⟩,⟨⟨Z546,(R (R Z5331 u90 90) u107 107),Z546,Z546⟩,⟨Z1659,(R Z6840 u28 28),Z1659,Z1659⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z7692 u28 28) u40 40),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4009 u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z5530 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1955,(R Z7000 u28 28),Z1955,Z1955⟩,⟨Z3247,(R Z7849 u44 44),Z3247,Z3247⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4785 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5707 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7244 u44 44),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3589⟩,⟨⟨(R u7 Z340 7),(R (R Z5103 u84 84) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,Z6716,Z1447,Z1447⟩,⟨Z2632,(R Z7497 u44 44),Z2632,Z2632⟩,Z3828⟩,⟨⟨Z590,(R (R (R Z5353 u90 90) u100 100) u106 106),Z590,Z590⟩,⟨(R Z1735 u50 50),(R Z6869 u40 40),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2963 121),(R (R Z7723 u40 40) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u78 Z787 78),Z5559,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u7 Z1997 7),(R Z7028 u40 40),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319,(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4821,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1172 71),Z5745,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2430,(R Z7285 u40 40),Z2430,Z2430⟩,Z3619⟩,⟨⟨(R u1 Z398 1),(R (R Z5131 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1563,Z6746,Z1563,Z1563⟩,⟨(R u56 Z2671 56),(R Z7584 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3864⟩,⟨⟨(R u78 Z632 78),(R (R Z5375 u90 90) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6907 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7752 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u1 Z828 1),(R Z5599 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2080 u120 120),(R Z7078 u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3372,(R Z4571 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4643,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5645,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2212 u44 44),(R Z7147 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3436⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z4857,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5810 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2487,Z7435,Z2487,Z2487⟩,Z3707⟩,⟨⟨(R u78 Z477 78),(R Z5170 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6808 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2834 56),(R Z7627 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3931⟩,⟨⟨(R u7 Z710 7),(R Z5511 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u117 Z1914 117),Z6975,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z3181 62),(R Z7812 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4731,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),(R (R Z5675 u100 100) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2326,(R Z7192 u28 28),Z2326,Z2326⟩,Z3503⟩,⟨⟨(R u71 Z327 71),(R (R Z5074 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1386 91),Z6269,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u114 Z2602 114),(R Z7470 u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3756⟩,⟨⟨Z557,(R Z5338 u90 90),Z557,Z557⟩,⟨(R u1 Z1675 1),(R (R Z6844 u28 28) u44 44),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2938 57),(R Z7696 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4030⟩,⟨⟨(R u71 Z749 71),Z5534,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1965,Z7006,Z1965,Z1965⟩,(R Z3258 u125 125),Z4466⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4789 u90 90) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5715 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2401,(R (R Z7253 u28 28) u44 44),Z2401,Z2401⟩,Z3595⟩,⟨⟨(R u71 Z363 71),(R Z5107 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1471 u30 30),Z6725,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2645,(R (R Z7526 u28 28) u40 40),Z2645,Z2645⟩,Z3832⟩,⟨⟨Z594,(R (R Z5358 u90 90) u100 100),Z594,Z594⟩,⟨Z1765,(R Z6877 u40 40),Z1765,Z1765⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7728 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u78 Z797 78),Z5567,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u71 Z2013 71),Z7042,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3324,Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4827,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R (R Z5756 u106 106) u107 107),Z1187,Z1187⟩,⟨(R Z2448 u107 107),Z7290,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3642⟩,⟨⟨(R u65 Z421 65),(R (R Z5138 u84 84) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1583,Z6757,Z1583,Z1583⟩,⟨Z2676,(R Z7591 u28 28),Z2676,Z2676⟩,Z3874⟩,⟨⟨(R u78 Z679 78),(R (R Z5382 u90 90) u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1821,(R Z6913 u44 44),Z1821,Z1821⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z7759 u28 28) u40 40) u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4370⟩,⟨⟨(R u65 Z849 65),Z5607,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z7090 u40 40),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3380,(R Z4587 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4602 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 (R u86 Z897 86) 114),(R Z5617 u107 107),(R u114 (R u86 Z897 86) 114),(R u114 (R u86 Z897 86) 114)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7102 u40 40),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4836,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1222 86),(R Z5772 u106 106),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z2453 u107 107),(R Z7348 u40 40),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3656⟩,⟨⟨(R u65 Z430 65),(R Z5147 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1591 91),(R Z6783 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u114 Z2694 114),(R Z7596 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3879⟩,⟨⟨(R u78 Z689 78),(R Z5390 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6926,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z3114,(R (R Z7764 u28 28) u44 44),Z3114,Z3114⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R Z5656 u100 100),Z980,Z980⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z7158 u40 40),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,Z3447⟩,⟨⟨(R u7 Z309 7),(R Z4868 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1369 91),Z5831,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2495,(R Z7446 u28 28),Z2495,Z2495⟩,Z3715⟩,⟨⟨Z515,(R Z5185 u84 84),Z515,Z515⟩,⟨Z1650,(R Z6825 u44 44),Z1650,Z1650⟩,⟨(R u117 Z2866 117),(R Z7650 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u7 Z720 7),Z5520,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6983,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3231,(R Z7828 u44 44),Z3231,Z3231⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4757 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R Z5685 u100 100),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨Z2339,(R Z7210 u40 40),Z2339,Z2339⟩,Z3521⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1392 91),(R Z6519 u44 44),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7481 u40 40),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3762⟩,⟨⟨Z581,(R (R Z5343 u90 90) u107 107),Z581,Z581⟩,⟨(R u65 Z1700 65),Z6854,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2944 57),(R Z7708 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z775,(R Z5544 u106 106),Z775,Z775⟩,⟨(R Z1976 u118 118),(R Z7018 u44 44),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3293 126),(R Z4482 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z4797 u90 90),Z160,Z160⟩,⟨(R u71 Z1158 71),(R Z5724 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2409,(R Z7268 u44 44),Z2409,Z2409⟩,Z3611⟩,⟨⟨(R u71 Z368 71),(R (R Z5117 u84 84) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6735,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2660 u113 113),(R Z7558 u40 40),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3854⟩,⟨⟨Z599,(R Z5365 u90 90),Z599,Z599⟩,⟨Z1773,Z6888,Z1773,Z1773⟩,⟨(R u57 Z3029 57),(R (R Z7744 u28 28) u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z804,(R Z5587 u100 100),Z804,Z804⟩,⟨(R u71 Z2022 71),Z7068,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3337,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4615 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z5624 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7120,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3415⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4841 u100 100),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u57 Z1244 57),(R Z5789 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7406 u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3666⟩,⟨⟨Z450,(R (R Z5155 u84 84) u106 106),Z450,Z450⟩,⟨Z1603,(R Z6788 u40 40),Z1603,Z1603⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7613 u40 40),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3883⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5398 u90 90),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1894 u53 53),(R Z6936 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z3118 u122 122),(R Z7793 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z992 u28 28),(R (R (R Z5663 u100 100) u106 106) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2310,(R Z7166 u40 40),Z2310,Z2310⟩,Z3471⟩,⟨⟨(R u71 Z319 71),Z4881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1375 91),Z5852,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2500,(R Z7451 u28 28),Z2500,Z2500⟩,Z3722⟩,⟨⟨(R u91 Z525 91),(R (R Z5328 u90 90) u100 100),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1655 u94 94),(R Z6835 u44 44),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u56 Z2882 56),(R Z7679 u40 40),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z736 71),(R Z5524 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1951,(R (R Z6997 u28 28) u44 44),Z1951,Z1951⟩,⟨(R Z3235 u64 64),(R (R Z7844 u40 40) u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4763 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R Z5692 u100 100),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨(R Z2346 u125 125),Z7224,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3568⟩,⟨⟨(R u7 Z336 7),(R (R Z5086 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1430 91),(R Z6655 u40 40),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2620,Z7486,Z2620,Z2620⟩,Z3823⟩,⟨⟨Z586,(R Z5350 u90 90),Z586,Z586⟩,⟨Z1723,(R Z6865 u44 44),Z1723,Z1723⟩,⟨(R u57 Z2948 57),Z7716,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z780 u14 14),(R Z5552 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1993 7),Z7024,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3306 126),(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4816 u106 106),Z164,Z164⟩,⟨(R u71 Z1167 71),Z5733,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2415,(R Z7278 u40 40),Z2415,Z2415⟩,Z3616⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,(R Z6743 u40 40),Z1555,Z1555⟩,⟨Z2664,(R Z7568 u28 28),Z2664,Z2664⟩,Z3861⟩,⟨⟨(R u78 Z626 78),(R Z5372 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1788,Z6902,Z1788,Z1788⟩,⟨(R u121 Z3046 121),(R (R Z7749 u28 28) u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5593 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7074,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3353,(R Z4559 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4624,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),Z5631,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2207,Z7126,Z2207,Z2207⟩,Z3427⟩,⟨⟨(R u78 Z288 78),(R Z4848 u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u121 Z1279 121),(R Z5797 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2482,Z7420,Z2482,Z2482⟩,Z3674⟩,⟨⟨(R Z461 u14 14),(R (R Z5163 u84 84) u107 107),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6796 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2830 56),(R (R Z7623 u40 40) u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3895⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5411 u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u117 Z1903 117),(R Z6961 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7808 u40 40) u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5671 u100 100) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2320 u46 46),Z7188,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3498⟩,⟨⟨(R u71 Z324 71),Z4896,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1379 91),Z6145,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2504,(R Z7463 u40 40),Z2504,Z2504⟩,Z3738⟩,⟨⟨Z547,(R Z5332 u90 90),Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z6841 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R Z7693 u28 28) u44 44),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,(R Z4010 u106 106)⟩,⟨⟨(R u71 Z745 71),(R Z5531 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1957,Z7002,Z1957,Z1957⟩,Z3254,Z4451⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4786 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5709 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2388 126),Z7247,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R u7 Z342 7),(R Z5104 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z6718,Z1461,Z1461⟩,⟨Z2634,(R Z7512 u28 28),Z2634,Z2634⟩,Z3829⟩,⟨⟨Z591,(R (R (R Z5354 u90 90) u100 100) u107 107),Z591,Z591⟩,⟨(R u114 Z1744 114),(R (R Z6874 u40 40) u44 44),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7724 u40 40),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R Z4186 u84 84)⟩,⟨⟨(R u78 Z788 78),Z5561,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u71 Z2007 71),(R Z7029 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3320,(R Z4512 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4824,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1174 71),Z5752,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2431,(R Z7287 u44 44),Z2431,Z2431⟩,Z3620⟩,⟨⟨(R u1 Z402 1),(R (R Z5133 u84 84) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1574 u27 27),Z6749,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u56 Z2672 56),(R Z7588 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3866⟩,⟨⟨(R u78 Z635 78),(R (R Z5377 u90 90) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6908,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7753 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4309 u90 90)⟩,⟨⟨(R u65 Z840 65),Z5600,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7080,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3373,(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z5652,Z971,Z971⟩,⟨Z2287,(R Z7148 u44 44),Z2287,Z2287⟩,Z3441⟩,⟨⟨(R u7 Z302 7),Z4858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5816 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2488,Z7437,Z2488,Z2488⟩,Z3708⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5171 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1637,Z6812,Z1637,Z1637⟩,⟨(R u117 Z2862 117),(R Z7628 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z5512 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1919,Z6976,Z1919,Z1919⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7819 u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4752 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1103 86),(R (R Z5678 u100 100) u107 107),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2328,Z7195,Z2328,Z2328⟩,Z3505⟩,⟨⟨(R u71 Z328 71),(R (R Z5075 u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1388 91),(R Z6273 u40 40),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7471,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3757⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5339 u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R Z6845 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2939 57),Z7697,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4031⟩,⟨⟨(R u71 Z751 71),Z5535,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1968,(R Z7011 u40 40),Z1968,Z1968⟩,(R Z3259 u125 125),Z4467⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4790 u90 90) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5717 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2402,(R Z7255 u28 28),Z2402,Z2402⟩,Z3596⟩,⟨⟨(R u71 Z364 71),(R Z5108 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u30 30),(R Z6726 u40 40),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2646,(R (R Z7527 u28 28) u44 44),Z2646,Z2646⟩,Z3833⟩,⟨⟨Z595,(R (R Z5361 u90 90) u100 100),Z595,Z595⟩,⟨Z1767,(R Z6878 u44 44),Z1767,Z1767⟩,⟨Z3018,Z7730,Z3018,Z3018⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u78 Z798 78),Z5570,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u71 Z2016 71),(R Z7043 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326,Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4829 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1200 56),(R (R Z5759 u106 106) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2449 u107 107),(R Z7302 u40 40),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3644⟩,⟨⟨(R u65 Z422 65),(R (R Z5139 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1584 91),(R Z6759 u40 40),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2683 56),(R (R Z7592 u28 28) u40 40),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3875⟩,⟨⟨(R u78 Z680 78),(R (R Z5383 u90 90) u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1822,Z6916,Z1822,Z1822⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7760 u28 28) u40 40),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4371⟩,⟨⟨(R u65 Z851 65),(R Z5610 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),(R Z7091 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382,(R Z4590 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4603 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 (R u86 Z909 86) 114),(R Z5618 u107 107),(R u114 (R u86 Z909 86) 114),(R u114 (R u86 Z909 86) 114)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7103 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4837,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5773 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2454,(R (R Z7357 u28 28) u40 40),Z2454,Z2454⟩,Z3661⟩,⟨⟨(R u65 Z431 65),(R (R Z5149 u84 84) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1592 91),Z6785,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7602,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3880⟩,⟨⟨(R u78 Z691 78),(R Z5392 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6927 u40 40),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z3115,(R (R Z7765 u28 28) u44 44),Z3115,Z3115⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4667,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R Z5658 u100 100),Z982,Z982⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z7163 u40 40) u44 44),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3449⟩,⟨⟨(R u7 Z314 7),(R Z4869 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1370 91),Z5837,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2497,(R (R Z7448 u28 28) u40 40),Z2497,Z2497⟩,Z3716⟩,⟨⟨(R Z518 u27 27),(R Z5186 u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1651,(R Z6829 u28 28),Z1651,Z1651⟩,⟨Z2868,(R Z7662 u40 40),Z2868,Z2868⟩,(R Z3988 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5521 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6988 u44 44),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R Z3232 u64 64),(R (R Z7833 u40 40) u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4758 u84 84) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5686 u100 100),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R Z2342 u125 125),(R Z7211 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3563⟩,⟨⟨(R u71 Z333 71),(R (R Z5080 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1393 91),(R (R Z6549 u28 28) u40 40),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2613,(R Z7482 u40 40),Z2613,Z2613⟩,Z3763⟩,⟨⟨Z582,(R Z5344 u90 90),Z582,Z582⟩,⟨(R u65 Z1703 65),(R Z6858 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2945 57),(R Z7713 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z777,(R Z5546 u106 106),Z777,Z777⟩,⟨Z1977,Z7021,Z1977,Z1977⟩,(R u126 Z3294 126),(R Z4483 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z4798 u90 90),Z161,Z161⟩,⟨(R u71 Z1161 71),Z5725,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2411,(R Z7273 u40 40),Z2411,Z2411⟩,Z3613⟩,⟨⟨(R u71 Z369 71),(R (R Z5118 u84 84) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6738 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2661 u113 113),(R Z7559 u40 40),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3858⟩,⟨⟨(R Z620 u14 14),(R Z5366 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1779,Z6890,Z1779,Z1779⟩,⟨(R u57 Z3030 57),(R Z7745 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4283 u90 90)⟩,⟨⟨Z809,(R (R Z5589 u100 100) u107 107),Z809,Z809⟩,⟨(R u71 Z2023 71),Z7069,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4618 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z5625,Z940,Z940⟩,⟨Z2200,Z7122,Z2200,Z2200⟩,Z3422⟩,⟨⟨(R Z269 u14 14),(R Z4842 u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5791 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z7413 u28 28),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3670⟩,⟨⟨Z454,(R (R Z5156 u84 84) u106 106),Z454,Z454⟩,⟨Z1606,(R Z6789 u44 44),Z1606,Z1606⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7614 u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3884⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5401 u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1897 u53 53),Z6939,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z3119 u122 122),(R Z7798 u40 40),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4702,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R (R Z5664 u100 100) u106 106),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2316 u46 46),(R Z7167 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3472⟩,⟨⟨(R u71 Z320 71),Z4882,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1376 91),Z5868,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2501,Z7454,Z2501,Z2501⟩,Z3733⟩,⟨⟨(R u91 Z531 91),(R Z5329 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1656 u94 94),Z6837,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u56 Z2885 56),(R Z7689 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4004 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5525 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1952,(R Z6998 u28 28),Z1952,Z1952⟩,⟨Z3242,(R (R Z7845 u40 40) u44 44),Z3242,Z3242⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4766 u84 84),Z88,Z88⟩,⟨Z1129,(R Z5700 u100 100),Z1129,Z1129⟩,⟨(R u126 Z2377 126),(R Z7238 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3569⟩,⟨⟨(R u7 Z337 7),(R (R Z5087 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1439,(R (R Z6675 u40 40) u44 44),Z1439,Z1439⟩,⟨Z2623,(R Z7491 u28 28),Z2623,Z2623⟩,Z3826⟩,⟨⟨Z587,(R Z5351 u90 90),Z587,Z587⟩,⟨Z1725,Z6866,Z1725,Z1725⟩,⟨(R u121 Z2956 121),(R Z7718 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z783,(R Z5554 u107 107),Z783,Z783⟩,⟨(R u7 Z1995 7),Z7026,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3315 u120 120),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4817 u107 107),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1169 71),Z5736,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2418,(R (R Z7283 u40 40) u44 44),Z2418,Z2418⟩,Z3617⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R Z6744 u44 44),Z1557,Z1557⟩,⟨(R Z2665 u113 113),(R Z7578 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3862⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1790,Z6905,Z1790,Z1790⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7750 u28 28) u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4295 u90 90)⟩,⟨⟨(R u1 Z825 1),(R Z5596 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2078 u100 100),Z7075,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3355,(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4630,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),Z5636,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2209,(R (R Z7132 u28 28) u40 40),Z2209,Z2209⟩,Z3428⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4851,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u121 Z1280 121),(R Z5800 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2485,Z7427,Z2485,Z2485⟩,Z3675⟩,⟨⟨(R Z462 u14 14),(R (R Z5164 u84 84) u107 107),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6802 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2832 56),(R Z7624 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z3903 u84 84)⟩,⟨⟨Z705,(R Z5417 u90 90),Z705,Z705⟩,⟨(R u117 Z1905 117),(R Z6966 u40 40),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7809 u40 40),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4396⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5672 u100 100) u107 107),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2323,Z7189,Z2323,Z2323⟩,Z3500⟩,⟨⟨(R u71 Z325 71),Z4897,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1381 91),Z6175,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2505,Z7468,Z2505,Z2505⟩,Z3739⟩,⟨⟨Z548,(R Z5333 u90 90),Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z6842 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z7694 u28 28),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z5532 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1961,Z7003,Z1961,Z1961⟩,Z3255,Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4787 u90 90) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5710 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7249 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3593⟩,⟨⟨(R u71 Z361 71),(R (R Z5105 u84 84) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),Z6720,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2635,(R Z7517 u40 40),Z2635,Z2635⟩,Z3830⟩,⟨⟨Z592,(R (R Z5355 u90 90) u100 100),Z592,Z592⟩,⟨(R u114 Z1757 114),(R Z6875 u40 40),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7725 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4259 u90 90)⟩,⟨⟨(R u78 Z795 78),Z5564,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u71 Z2010 71),(R Z7030 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3321,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4825,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1175 71),(R (R Z5753 u106 106) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2435,(R Z7288 u44 44),Z2435,Z2435⟩,Z3633⟩,⟨⟨(R u65 Z415 65),(R (R Z5136 u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1579 u27 27),Z6751,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u56 Z2673 56),(R Z7589 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3868⟩,⟨⟨Z644,(R (R Z5380 u90 90) u106 106),Z644,Z644⟩,⟨(R (R Z1816 u100 100) u107 107),Z6911,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z3071,(R (R Z7754 u28 28) u40 40),Z3071,Z3071⟩,(R Z4310 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5601,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7082,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3375,(R Z4583 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4646,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R Z5653 u100 100) u106 106),Z973,Z973⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z7153 u40 40),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,Z3443⟩,⟨⟨(R u7 Z305 7),(R (R Z4859 u106 106) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1312 u28 28),Z5818,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2489,(R Z7439 u40 40),Z2489,Z2489⟩,Z3710⟩,⟨⟨Z493,(R Z5173 u84 84),Z493,Z493⟩,⟨Z1638,(R Z6813 u40 40),Z1638,Z1638⟩,⟨(R u117 Z2863 117),(R Z7629 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3955⟩,⟨⟨(R u7 Z714 7),Z5513,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1924,Z6979,Z1924,Z1924⟩,⟨(R u126 Z3202 126),(R (R Z7823 u40 40) u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4417⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4754 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1105 86),(R (R Z5679 u100 100) u107 107),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2332,(R Z7197 u40 40),Z2332,Z2332⟩,Z3512⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1389 91),Z6325,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7474 u40 40),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3758⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5340 u90 90) u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1692 65),(R Z6846 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2940 57),(R Z7700 u40 40),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4042⟩,⟨⟨Z754,Z5540,Z754,Z754⟩,⟨(R Z1971 u118 118),(R Z7012 u44 44),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3260 u125 125),(R (R Z4474 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4791 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5718 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2404,(R Z7256 u28 28),Z2404,Z2404⟩,Z3608⟩,⟨⟨(R u71 Z365 71),(R Z5113 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1485,(R Z6727 u44 44),Z1485,Z1485⟩,⟨Z2647,(R Z7529 u28 28),Z2647,Z2647⟩,Z3835⟩,⟨⟨Z596,(R (R Z5362 u90 90) u100 100),Z596,Z596⟩,⟨Z1768,(R Z6879 u44 44),Z1768,Z1768⟩,⟨(R u57 Z3019 57),(R Z7734 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u78 Z799 78),Z5571,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u71 Z2018 71),Z7045,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3327,Z4527⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1201 56),(R Z5761 u106 106),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2450 u107 107),(R Z7322 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3645⟩,⟨⟨(R u65 Z424 65),(R Z5140 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1585 91),(R Z6760 u44 44),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2684 56),(R (R Z7593 u28 28) u44 44),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3876⟩,⟨⟨(R u78 Z683 78),(R (R Z5385 u90 90) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1828,Z6920,Z1828,Z1828⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7761 u28 28) u40 40),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4374 u100 100)⟩,⟨⟨(R Z859 u113 113),(R Z5612 u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u57 Z2095 57),Z7096,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384,(R Z4591 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25490 ok25490)
