import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s15878 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7969786150348663422988) (lf 155653) (lf 155653)) (lf 16040583343) (lf 6510321693) (lf 123155772080156)) (node (node (lf 1712273) (lf 828759099599880230) (lf 1712273) (lf 1712273)) (lf 12953559197) (lf 9076870068535266394278) (lf 123158993305676)) (node (lf 846764701413179532) (lf 14564270279) (lf 141303956185273) (lf 136354475212896)) (node (lf 125355399856260) (lf 123709085573325) (lf 3227973) (lf 1130496976098770982))) (node (node (node (lf 4630814725) (lf 6125039690877872898070) (lf 4630814725) (lf 4630814725)) (lf 105564995944592) (lf 53332689952801) (lf 8043699236229295472668)) (node (node (lf 7748434236364146507923) (lf 101166881472560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581121) (lf 199018987405386) (lf 102266795671606)) (node (lf 12819095707) (lf 119860593516738) (lf 1941693) (lf 1130512367516958732)) (node (lf 102816082665643) (lf 1728659) (lf 3391835) (lf 1130522265135022122))) (node (node (node (lf 9887797121270329483268) (lf 828750302701420570) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105015777091751) (lf 1153045214162190496) (lf 119858310889516)) (node (node (lf 153937533648916) (lf 108863999754308) (lf 153937533648916) (lf 153937533648916)) (lf 5033730115) (lf 24696963120) (lf 119859250413626)) (node (lf 123708011454623) (lf 1062963875027697804) (lf 3260685) (lf 1130507970141470742)) (node (lf 97318390292621) (lf 1777753) (lf 3285391) (lf 1130514569895690302))) (node (node (node (lf 1695903) (lf 828753601907441700) (lf 1695903) (lf 1695903)) (lf 16644571321) (lf 127558718603428) (lf 123156845821996)) (node (node (lf 981871590655615122) (lf 130857454469230) (lf 981871590655615122) (lf 981871590655615122)) (lf 127007083520195) (lf 8121147495) (lf 8043699260418551283784)) (node (lf 11476967587) (lf 14966989007) (lf 3457321) (lf 1130494776672829472)) (node (lf 4228259887) (lf 52232909905947) (lf 3219847) (lf 1130534362313244752)))) (node (node (node (node (lf 1204357) (lf 8191327223218675843084) (lf 1204357) (lf 1204357)) (lf 401455) (lf 12913153249393756454942) (lf 7084369465202851627036)) (node (node (lf 1204243) (lf 909828290939273254) (lf 1204243) (lf 1204243)) (lf 96111964126363120197550110) (lf 128108608659657) (lf 125359358771296)) (node (lf 4228128799) (lf 15638077641) (lf 1153058410315186360) (lf 138000521404464)) (node (lf 127005875298467) (lf 123709085556881) (lf 3490121) (lf 1130512369261789222))) (node (node (node (lf 10000375941) (lf 7305703369191469744150) (lf 10000375941) (lf 10000375941)) (lf 12282388643) (lf 12986944727638820388896) (lf 8412697168098940895260)) (node (node (lf 85771907383428) (lf 972878686393663536) (lf 85771907383428) (lf 85771907383428)) (lf 175926222913568) (lf 15906676909) (lf 112162400469046)) (node (lf 14966841503) (lf 44535388921869) (lf 17248821441) (lf 1130488178797658132)) (node (lf 95669055742114) (lf 1769682) (lf 3318163) (lf 1130512369932877872))) (node (node (node (lf 112710479093893) (lf 828753601639006240) (lf 112710479093893) (lf 112710479093893)) (lf 135802505322663) (lf 15504023779) (lf 8043600165833586163756)) (node (node (lf 50031738707987) (lf 972886383511928902) (lf 50031738707987) (lf 50031738707987)) (lf 14161600707) (lf 2023651) (lf 126456320278586)) (node (lf 864779649745649808) (lf 5436465227) (lf 3211535) (lf 1130525562327777302)) (node (lf 130303739125901) (lf 729161) (lf 3482023) (lf 1130534361105285182))) (node (node (node (lf 2214731789) (lf 828759099465662500) (lf 2214731789) (lf 2214731789)) (lf 1414164371814629418) (lf 61029808136231) (lf 123157785346106)) (node (node (lf 1286173) (lf 8191264204709729747014) (lf 1286173) (lf 1286173)) (lf 126457260597442) (lf 7986798647) (lf 8265123241897275113548)) (node (lf 12013854883) (lf 16040714443) (lf 3457325) (lf 1130514567882424352)) (node (lf 4228243495) (lf 12765570287955625000986) (lf 3441021) (lf 8191029985643268849676)))) (node (node (node (node (lf 1597587) (lf 828750302298767380) (lf 1597587) (lf 1597587)) (lf 532529) (lf 1008928926708908190) (lf 8043618171436002656284)) (node (node (lf 10403094675) (lf 127555698212902) (lf 10403094675) (lf 10403094675)) (lf 106115691372703) (lf 136355080093924) (lf 136354743648356)) (node (lf 6375596059) (lf 6107553867) (lf 2056411) (lf 1130485979237498892)) (node (lf 126456052375714) (lf 941365585509941392) (lf 3178833) (lf 138004279902246))) (node (node (node (lf 13422952580) (lf 127555698081814) (lf 13422952580) (lf 13422952580)) (lf 1499191) (lf 141302345490593) (lf 8412724189696705167388)) (node (node (lf 10604437650) (lf 8191246178216592326704) (lf 10604437650) (lf 10604437650)) (lf 106115288670369) (lf 909391) (lf 125356540198966)) (node (lf 4362346525) (lf 51132727140365) (lf 3227907) (lf 1130514567077117972)) (node (lf 1417261) (lf 6376071239) (lf 3490145) (lf 1130534360165761072))) (node (node (node (lf 918820095555379332) (lf 909828290536620064) (lf 918820095555379332) (lf 918820095555379332)) (lf 9076626847213796245654) (lf 15504007331) (lf 8412553061706957799468)) (node (node (lf 10404369013426501148690) (lf 127556906319946) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1017928978064261315) (lf 2056403) (lf 8265060184905422045248)) (node (lf 1008911880453062800) (lf 5302214727) (lf 3490073) (lf 1130494776270176282)) (node (lf 6936768500368374268044) (lf 15101272265) (lf 3375481) (lf 1130525565549002822))) (node (node (node (lf 5436088337) (lf 972878685588357156) (lf 5436088337) (lf 5436088337)) (lf 9224227824150620029098) (lf 131407277777095) (lf 123158187999296)) (node (node (lf 18143888187405) (lf 8191327260602071187536) (lf 18143888187405) (lf 18143888187405)) (lf 44535120453701) (lf 16577781943) (lf 8412724223781565628506)) (node (lf 8338730055520019054755) (lf 1712209) (lf 3244351) (lf 1130494776941264932)) (node (lf 11879702695) (lf 1126021967331868874) (lf 94568469331996) (lf 828752500785184780)))) (node (node (node (node (lf 1409392645) (lf 1044946174157078548) (lf 1409392645) (lf 1409392645)) (lf 864788446912544912) (lf 122610177917086) (lf 7527172387765978988572)) (node (node (lf 12013723795) (lf 7969786166841337839658) (lf 12013723795) (lf 12013723795)) (lf 864796144299327646) (lf 7449894987) (lf 7527109351664846848054)) (node (lf 10805829783) (lf 120410282221763) (lf 2056429) (lf 1130494775330652172)) (node (lf 19864616996) (lf 1728595) (lf 3342673) (lf 138000118349866))) (node (node (node (lf 1155085) (lf 1044946174291296278) (lf 1155085) (lf 1155085)) (lf 65425170161703) (lf 1153045214564909264) (lf 136349911810076)) (node (node (lf 2214780949) (lf 1044957171152568368) (lf 2214780949) (lf 2214780949)) (lf 9445602264933595480224) (lf 131407076245678) (lf 105565599039546)) (node (lf 6510092321) (lf 130305886871693) (lf 3514795) (lf 1130494776001740822)) (node (lf 26941055082509) (lf 7986733127) (lf 3457383) (lf 138003608961118))) (node (node (node (lf 1302673) (lf 127555698163744) (lf 1302673) (lf 1302673)) (lf 12886417590) (lf 1603345245797105700) (lf 109962706092076)) (node (node (lf 120409073885339) (lf 127557845844056) (lf 120409073885339) (lf 120409073885339)) (lf 11953832472922519257092) (lf 1728691) (lf 123158187999296)) (node (lf 2886000675) (lf 7449731143) (lf 3178785) (lf 1130517866014703642)) (node (lf 8707709974640019669132) (lf 136354476007624) (lf 3473785) (lf 1130522267282505802))) (node (node (node (lf 11879456909) (lf 1044943976207532068) (lf 11879456909) (lf 11879456909)) (lf 12953559227) (lf 131407143526567) (lf 119860189937736)) (node (node (lf 720662262378037388) (lf 1044957173836922968) (lf 720662262378037388) (lf 720662262378037388)) (lf 12101460473106039095364) (lf 206716307161204) (lf 126458467762266)) (node (lf 125905692565637) (lf 6510223437) (lf 3440961) (lf 1130514568150859812)) (node (lf 12819226795) (lf 6510321755) (lf 8264916049926136627228) (lf 828755799320117260))))) (node (node (node (node (node (lf 286739) (lf 1044931879968833548) (lf 286739) (lf 286739)) (lf 8781505959783715651750) (lf 6241755165) (lf 125354795368476)) (node (node (lf 11879587985) (lf 855785095410728998) (lf 11879587985) (lf 11879587985)) (lf 12684992669) (lf 9076843046387410583718) (lf 1671244)) (node (lf 1302559) (lf 15638012103) (lf 141303956054201) (lf 136354743648356)) (node (lf 125355869642884) (lf 123709085573321) (lf 3342661) (lf 1130500274633703462))) (node (node (node (lf 1155205) (lf 828750302432985110) (lf 1155205) (lf 1155205)) (lf 1466419) (lf 53332287299617) (lf 8265060165114212745244)) (node (node (lf 1220629) (lf 891813893100847152) (lf 1220629) (lf 1220629)) (lf 35738356162593) (lf 199018987405354) (lf 105565330604086)) (node (lf 14966579355) (lf 1679437) (lf 140754267504828) (lf 1130514566540247052)) (node (lf 102815948431523) (lf 14698569923) (lf 3440987) (lf 1130525563669954602))) (node (node (node (lf 9887797121271134814221) (lf 828753601236353050) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 135802505339063) (lf 6913040483) (lf 123156845821996)) (node (node (lf 153937533730836) (lf 122058139484228) (lf 153937533730836) (lf 153937533730836)) (lf 5033746499) (lf 24696717360) (lf 8412724206189379584058)) (node (lf 123705863938193) (lf 129756131049612) (lf 3293453) (lf 1130512368188047382)) (node (lf 130304007577771) (lf 8120967257) (lf 3375473) (lf 1130517868430622782))) (node (node (node (lf 1695919) (lf 828755800930730020) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 129757741858980) (lf 126455380754476)) (node (node (lf 981886983952629915) (lf 999907975236206660) (lf 981886983952629915) (lf 981886983952629915)) (lf 127007486189767) (lf 991351) (lf 112163608428616)) (node (lf 12013838499) (lf 16040730831) (lf 3195179) (lf 1130496975696117792)) (node (lf 7449485359) (lf 52232909840411) (lf 3375485) (lf 1130534363252768862)))) (node (node (node (node (lf 1335429) (lf 1044917586854330388) (lf 1335429) (lf 1335429)) (lf 4362477613) (lf 123710025195727) (lf 8486322014807327686684)) (node (node (lf 1812111379) (lf 936849888703545382) (lf 1812111379) (lf 1812111379)) (lf 11732412989545260630046) (lf 136904835915977) (lf 126458870415456)) (node (lf 6375612447) (lf 15638143177) (lf 1153058410315055288) (lf 138001460928574)) (node (lf 127005875364007) (lf 123709085524113) (lf 3195211) (lf 1130514568285077542))) (node (node (node (lf 11074117765) (lf 8191147084731138834454) (lf 11074117765) (lf 11074117765)) (lf 12282388627) (lf 141302345490649) (lf 8486484144393913319452)) (node (node (lf 1237015) (lf 999900284157935664) (lf 1237015) (lf 1237015)) (lf 106115691389105) (lf 15906480301) (lf 8486484158687564480566)) (node (lf 8191210140627843104918) (lf 42336231399437) (lf 141303889002688) (lf 1130491477332590612)) (node (lf 102266259734699) (lf 14497235092) (lf 3375457) (lf 1130514568956166192))) (node (node (node (lf 112711552835717) (lf 1044926383752790048) (lf 112711552835717) (lf 112711552835717)) (lf 7010591510958326464662) (lf 15369789635) (lf 7084387488397454164012)) (node (node (lf 10404224882845128286226) (lf 127556637884486) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 15235342531) (lf 2023635) (lf 136351925076026)) (node (lf 1008894837821505680) (lf 5436465223) (lf 3244303) (lf 138004279771158)) (node (lf 130304007577765) (lf 991321) (lf 3359091) (lf 138004682096708))) (node (node (node (lf 3288473613) (lf 7969786163542802956324) (lf 3288473613) (lf 3288473613)) (lf 105015911276699) (lf 13208400242012121219142) (lf 136351925076026)) (node (node (lf 18143888236565) (lf 8781560015069509140550) (lf 18143888236565) (lf 18143888236565)) (lf 126457663258823) (lf 974903) (lf 119860458373196)) (node (lf 15235080355) (lf 14966972615) (lf 3359031) (lf 1130517866417356832)) (node (lf 7449468967) (lf 12765561280206010400794) (lf 3473789) (lf 1044917586317459468)))) (node (node (node (node (lf 1597603) (lf 828753600833699860) (lf 1597603) (lf 1597603)) (lf 401425) (lf 123160269373598) (lf 7527136358968959959068)) (node (node (lf 12013707411) (lf 1071957877524906022) (lf 12013707411) (lf 12013707411)) (lf 105015911309487) (lf 128108541542600) (lf 1867876)) (node (lf 4228112407) (lf 6107521091) (lf 2056379) (lf 1130488178260787212)) (node (lf 126456052433063) (lf 1008921229322190992) (lf 3211601) (lf 1130534359494672422))) (node (node (node (lf 13422952580) (lf 1071957876451164182) (lf 13422952580) (lf 13422952580)) (lf 34638307680295) (lf 141302345441489) (lf 9150593952646429409308)) (node (node (lf 12215050386) (lf 1044949474571059248) (lf 12215050386) (lf 12215050386)) (lf 7121298999747529801888) (lf 16040902862) (lf 126456051843126)) (node (lf 6509830173) (lf 12249052440094493458500) (lf 3318163) (lf 1130525562193559572)) (node (lf 26941055131685) (lf 6376071191) (lf 3514795) (lf 138002266783818))) (node (node (node (lf 918828891648401540) (lf 936849888300892192) (lf 918828891648401540) (lf 918828891648401540)) (lf 9076653869361651826838) (lf 1035953273856082082) (lf 102266124582956)) (node (node (lf 87421711769747) (lf 1071967774337515594) (lf 87421711769747) (lf 87421711769747)) (lf 42336097181763) (lf 2056371) (lf 112163071557696)) (node (lf 1335331) (lf 6375989323) (lf 3162395) (lf 1130496975293464602)) (node (lf 8707709976289488486564) (lf 16711950553) (lf 3408249) (lf 138004280164422))) (node (node (node (lf 5436219409) (lf 999900283352629284) (lf 5436219409) (lf 5436219409)) (lf 9224227824150620029082) (lf 131407277777063) (lf 125357211287616)) (node (node (lf 88521223397525) (lf 1044953874765119568) (lf 88521223397525) (lf 88521223397525)) (lf 48933166964805) (lf 136356019617974) (lf 9150593986731289870426)) (node (lf 1351717) (lf 5436465225) (lf 3277119) (lf 1130496975964553252)) (node (lf 12819243183) (lf 1126021967331868826) (lf 6862963500321660567580) (lf 7969732107153134878732)))) (node (node (node (node (lf 2483134469) (lf 1044957169273520148) (lf 2483134469) (lf 2483134469)) (lf 105564995961004) (lf 1843297) (lf 8043681221830785957916)) (node (node (lf 14161207443) (lf 1044931881982099498) (lf 14161207443) (lf 14161207443)) (lf 864796144299262110) (lf 7449894955) (lf 8043618185729653817398)) (node (lf 12819112095) (lf 113263389532354) (lf 2056381) (lf 1130496974353940492)) (node (lf 1400875) (lf 745555) (lf 3359063) (lf 1130512369530224682))) (node (node (node (lf 42334217805837) (lf 1044949472826228758) (lf 42334217805837) (lf 42334217805837)) (lf 65425170161687) (lf 1013431976446263456) (lf 102266124582956)) (node (node (lf 5972877333) (lf 972881985465417790) (lf 5972877333) (lf 5972877333)) (lf 9445602264933327044768) (lf 131407076245678) (lf 8043699252721969889338)) (node (lf 87046201075363972919820304) (lf 130306155323533) (lf 3178765) (lf 1130496975025029142)) (node (lf 1351106279510458404) (lf 6375923735) (lf 3359083) (lf 138004682702958))) (node (node (node (lf 1433745) (lf 7969903254934091546656) (lf 1433745) (lf 1433745)) (lf 136352328261814) (lf 130307766132901) (lf 8043699245025388494892)) (node (node (lf 120409073901723) (lf 1071975470918910040) (lf 120409073901723) (lf 120409073901723)) (lf 1630279) (lf 1126035161941164210) (lf 125357211287616)) (node (lf 3422871587) (lf 7449862223) (lf 3277089) (lf 1130525562596212762)) (node (lf 8707709976289488437388) (lf 1794139) (lf 3506553) (lf 1130525565817438282))) (node (node (node (lf 14026940557) (lf 1044949473765752868) (lf 14026940557) (lf 14026940557)) (lf 12685107373) (lf 127008828350631) (lf 123158724870216)) (node (node (lf 846764701413228692) (lf 1071984269562069086) (lf 846764701413228692) (lf 846764701413228692)) (lf 119311039013063) (lf 1693419988264583256) (lf 136354072559706)) (node (lf 94569074278532) (lf 6510223433) (lf 3522881) (lf 1130517866685792292)) (node (lf 16040452267) (lf 6241869901) (lf 105563585773596) (lf 7969759128750899150860))))) (node (node (node (node (node (lf 548883) (lf 127555697999884) (lf 548883) (lf 548883)) (lf 1450033) (lf 1826911) (lf 136349911810076)) (node (node (lf 14027071633) (lf 101166210383910) (lf 14027071633) (lf 14027071633)) (lf 1564735) (lf 9076870067985174806694) (lf 123159932829786)) (node (lf 2214846491) (lf 128107668971721) (lf 136904835801273) (lf 136354877866086)) (node (lf 6912663591) (lf 123709085556937) (lf 3227975) (lf 138001058676774))) (node (node (node (lf 1220741) (lf 828753600967917590) (lf 1220741) (lf 1220741)) (lf 3959873587) (lf 12986944728738600517712) (lf 112160655638556)) (node (node (lf 10537312403) (lf 909828291610361904) (lf 10537312403) (lf 10537312403)) (lf 175926223028272) (lf 199018181902378) (lf 8265060179407863906358)) (node (lf 12819095703) (lf 44535388921925) (lf 17249018081) (lf 1130525561656688652)) (node (lf 102816082649251) (lf 14698569875) (lf 3490139) (lf 1130534359763107882))) (node (node (node (lf 112710479126669) (lf 828752502127362080) (lf 112710479126669) (lf 112710479126669)) (lf 101717107859607) (lf 827491) (lf 136350985551916)) (node (node (lf 1269787) (lf 15570763844) (lf 1269787) (lf 1269787)) (lf 5570617411) (lf 13651122103079349665842) (lf 123157785346106)) (node (lf 123708011454621) (lf 129756332400780) (lf 3326221) (lf 1130514567211335702)) (node (lf 95119232770189) (lf 794713) (lf 3441009) (lf 1130525565012131902))) (node (node (node (lf 113261375897744) (lf 7969759141945038684196) (lf 113261375897744) (lf 113261375897744)) (lf 34638576050203) (lf 129757943210148) (lf 136350985551916)) (node (node (lf 981886983818403986) (lf 999917870841004100) (lf 981886983818403986) (lf 981886983818403986)) (lf 113263121064130) (lf 8121147447) (lf 126457259802696)) (node (lf 15235063971) (lf 13893198023) (lf 3309867) (lf 1130500274231050272)) (node (lf 3154468903) (lf 50033349713947) (lf 3391869) (lf 138004683096174)))) (node (node (node (node (lf 1597573) (lf 828747003763834900) (lf 1597573) (lf 1597573)) (lf 401453) (lf 123710025195679) (lf 100066027552796)) (node (node (lf 1812127763) (lf 972878685722574886) (lf 1812127763) (lf 1812127763)) (lf 106115691405495) (lf 136904835899593) (lf 136354475212896)) (node (lf 2080595991) (lf 1663051) (lf 1121531562716496056) (lf 138002266234954)) (node (lf 100067236438178) (lf 1008921229322191048) (lf 3244363) (lf 1130517866820010022))) (node (node (node (lf 11074183301) (lf 936849887629803542) (lf 11074183301) (lf 11074183301)) (lf 12550824099) (lf 123710025179297) (lf 9150566931048665137180)) (node (node (lf 450583) (lf 127555698294832) (lf 450583) (lf 450583)) (lf 106115691389089) (lf 130307430383788) (lf 119858981978166)) (node (lf 1318945) (lf 51132727140421) (lf 3187075) (lf 1130496974890811412)) (node (lf 102266125508770) (lf 1720468) (lf 3408225) (lf 1130517867491098672))) (node (node (node (lf 112711552966797) (lf 828759099197227040) (lf 112711552966797) (lf 112711552966797)) (lf 9076653869361651925158) (lf 15369789603) (lf 7527109346167288709164)) (node (node (lf 10404368998033204142098) (lf 1071965575314260038) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14161633475) (lf 2023603) (lf 7527172407557188288576)) (node (lf 1008911880453079196) (lf 6376005711) (lf 3260687) (lf 1130534358420930582)) (node (lf 103915460010125) (lf 66526963769417) (lf 3391859) (lf 1130514570432561222))) (node (node (node (lf 5435957261) (lf 1044931881579446308) (lf 5435957261) (lf 5435957261)) (lf 105015911211163) (lf 13208400242012121219110) (lf 1523770)) (node (node (lf 18143888236557) (lf 8191291228506517274698) (lf 18143888236557) (lf 18143888236557)) (lf 126457663250626) (lf 16712130791) (lf 123158993305676)) (node (lf 12013887651) (lf 16040714439) (lf 3359035) (lf 1130525562998865952)) (node (lf 7449600047) (lf 122610245066955) (lf 3506557) (lf 828747003226963980)))) (node (node (node (node (lf 106663500726404) (lf 936849887495585812) (lf 106663500726404) (lf 106663500726404)) (lf 106114751783085) (lf 1008928926708908190) (lf 8043645193033766928412)) (node (node (lf 14161191059) (lf 1044949473899970598) (lf 14161191059) (lf 14161191059)) (lf 105015911309471) (lf 136355080093896) (lf 1884262)) (node (lf 6375858207) (lf 12175256455500821782594) (lf 25502318684) (lf 1130491476795719692)) (node (lf 3288653861) (lf 1008921229322158224) (lf 3244369) (lf 1130500274902138922))) (node (node (node (lf 1638532) (lf 999881586957123606) (lf 1638532) (lf 1638532)) (lf 34638307680279) (lf 123709622460577) (lf 123155772080156)) (node (node (lf 12215107735) (lf 8191327243009885143088) (lf 12215107735) (lf 12215107735)) (lf 9445602264933595545776) (lf 16040902830) (lf 136351656640566)) (node (lf 53330676293661) (lf 12249052440094493458444) (lf 3449251) (lf 1130534358286712852)) (node (lf 26941055131661) (lf 5973270551) (lf 3391845) (lf 138002669437008))) (node (node (node (lf 918828892453707908) (lf 972878685319921696) (lf 918828892453707908) (lf 918828892453707908)) (lf 9076653868811560468630) (lf 1876069) (lf 8043645201829859950636)) (node (node (lf 102815008792731) (lf 972891881070067792) (lf 102815008792731) (lf 102815008792731)) (lf 55530505183301) (lf 1859795) (lf 8265123235300205346880)) (node (lf 2617548835) (lf 7449731147) (lf 3195163) (lf 1130500273828397082)) (node (lf 8707655931444491223180) (lf 16711885001) (lf 3424633) (lf 1130534361642156102))) (node (node (node (lf 1187981) (lf 127555698196516) (lf 1187981) (lf 1187981)) (lf 9224227824150619963546) (lf 135805324288199) (lf 1572928)) (node (node (lf 86322065875085) (lf 1044957173300052048) (lf 86322065875085) (lf 86322065875085)) (lf 48933703852103) (lf 2039929) (lf 123159932829786)) (node (lf 6778363941) (lf 6510223439) (lf 3309887) (lf 1130500274499485732)) (node (lf 16040468655) (lf 1126021967331803290) (lf 7527046286976412385308) (lf 1044925282898968588)))) (node (node (node (node (lf 4630618117) (lf 6125012669280108625942) (lf 4630618117) (lf 4630618117)) (lf 97318457409680) (lf 53332690018385) (lf 8265042150715703230492)) (node (node (lf 12013756563) (lf 127555698245674) (lf 12013756563) (lf 12013756563)) (lf 864796144030826654) (lf 7449698347) (lf 8264979114614571089974)) (node (lf 14966595743) (lf 119860593524939) (lf 2105581) (lf 1130500272888872972)) (node (lf 3959791659) (lf 1794259) (lf 3408215) (lf 1130514568553513002))) (node (node (node (lf 9887652997286160605188) (lf 1044957169407737878) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11437512784544503578646) (lf 1153045214564909216) (lf 105564659515436)) (node (node (lf 5972959255) (lf 999903583229689918) (lf 5972959255) (lf 5972959255)) (lf 9445602263833815416992) (lf 7449747505) (lf 8265123232001670463546)) (node (lf 106113677910173) (lf 129756332400842) (lf 3195149) (lf 1130500273559961622)) (node (lf 1351106279510409228) (lf 12618104422856315781190) (lf 3391851) (lf 138001460527166))) (node (node (node (lf 1695889) (lf 8191264183819008819232) (lf 1695889) (lf 1695889)) (lf 16644513974) (lf 129757943210210) (lf 112161729380396)) (node (node (lf 120409073868947) (lf 127558248497246) (lf 120409073868947) (lf 120409073868947)) (lf 6912811079) (lf 991349) (lf 126456722931776)) (node (lf 6644097059) (lf 14027448523) (lf 3227943) (lf 1130534358689366042)) (node (lf 3288719403) (lf 52233044189211) (lf 3539321) (lf 1130534361910591562))) (node (node (node (lf 1319057) (lf 8191327236412815376420) (lf 1319057) (lf 1319057)) (lf 12685107357) (lf 131407143297191) (lf 1638472)) (node (lf 846764701413228684) (lf 14027399367) (lf 206716307144792) (lf 125359358771296)) (node (lf 125355869642914) (lf 101553310987325458780586000) (lf 3547567) (lf 1130525563267301412)) (node (lf 12819226791) (lf 6241869853) (lf 112160655638556) (lf 1044928581433901068))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8191246158425383026700) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 35737416622125) (lf 6510338139) (lf 1277980)) (node (node (lf 14027202705) (lf 891813892429758502) (lf 14027202705) (lf 14027202705)) (lf 35738356244535) (lf 136904835916005) (lf 1785946)) (node (lf 2214846487) (lf 14564335817) (lf 1153058410315186392) (lf 137999850315814)) (node (lf 10847144912193109418018) (lf 114912724066449) (lf 3293511) (lf 1130507971215212582))) (node (node (node (lf 1351813) (lf 828759098526138390) (lf 1351813) (lf 1351813)) (lf 12550856883) (lf 12986944728738600517664) (lf 8265123215508996046876)) (node (node (lf 10537312389) (lf 936849889374634032) (lf 10537312389) (lf 10537312389)) (lf 175926223028256) (lf 15906676941) (lf 8486421108292781178934)) (node (lf 14966579351) (lf 51132727140427) (lf 17249018049) (lf 1130534357749841932)) (node (lf 837765199746654370) (lf 14564352149) (lf 3277151) (lf 1130507971886301232))) (node (node (node (lf 112711552868493) (lf 1044925284241145888) (lf 112711552868493) (lf 112711552868493)) (lf 105015642841239) (lf 843875) (lf 1409068)) (node (node (lf 50031738724379) (lf 130854232637508) (lf 50031738724379) (lf 50031738724379)) (lf 13624729795) (lf 2056439) (lf 125356808634426)) (node (lf 123708011454609) (lf 1695823) (lf 3162383) (lf 1130517865746268182)) (node (lf 130303739125925) (lf 8120901705) (lf 3457393) (lf 138004280098878))) (node (node (node (lf 1187857) (lf 1044928583044513828) (lf 1187857) (lf 1187857)) (lf 32439015923739) (lf 1892455) (lf 1490998)) (node (node (lf 981886983952621714) (lf 7674755370644922777670) (lf 981886983952621714) (lf 981886983952621714)) (lf 1035941177416278210) (lf 974951) (lf 136352864600136)) (node (lf 11476983971) (lf 14966972619) (lf 3391789) (lf 1130507970812559392)) (node (lf 4228243499) (lf 12765570287955625001034) (lf 3416479) (lf 828743704692031500)))) (node (node (node (node (lf 1335443) (lf 1044919785877618708) (lf 1335443) (lf 1335443)) (lf 4362477613) (lf 123160269373646) (lf 7527109337371195686940)) (node (node (lf 10134659219) (lf 999900283486847014) (lf 10134659219) (lf 10134659219)) (lf 106115691372719) (lf 1117020816129425608) (lf 1835104)) (node (lf 4228112411) (lf 6107537483) (lf 1153058409375531192) (lf 1130484879725854732)) (node (lf 126455515504802) (lf 8265082710607389065360) (lf 3391821) (lf 1130525563401519142))) (node (node (node (lf 1179780) (lf 972878684648833046) (lf 1179780) (lf 1179780)) (lf 12550824083) (lf 123710025113761) (lf 119857237147676)) (node (node (lf 100066162565266) (lf 1071957878195994672) (lf 100066162565266) (lf 100066162565266)) (lf 106115691323553) (lf 909415) (lf 8486511180285328752694)) (node (lf 6509830175) (lf 44535388872717) (lf 3195139) (lf 1130507970007253012)) (node (lf 102266259726498) (lf 1769620) (lf 3440993) (lf 1130525564072607792))) (node (node (node (lf 774704907479523460) (lf 1044931881311010848) (lf 774704907479523460) (lf 774704907479523460)) (lf 9076653869361651925142) (lf 15504007363) (lf 8043618180232095678508)) (node (node (lf 10404369013426501156891) (lf 999910180299456586) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 15235375299) (lf 2056419) (lf 8043699256020504772672)) (node (lf 1008911880453079184) (lf 7449747535) (lf 3293455) (lf 1130491477735243802)) (node (lf 130303739076749) (lf 8120967257) (lf 3252619) (lf 1130517868967493702))) (node (node (node (lf 3288604689) (lf 936849888569327652) (lf 3288604689) (lf 3288604689)) (lf 102816351084699) (lf 135805726957799) (lf 112163071557696)) (node (node (lf 15944730714125) (lf 8191327257303536304202) (lf 15944730714125) (lf 15944730714125)) (lf 1646665) (lf 16712130743) (lf 126457528238156)) (node (lf 15235113123) (lf 16040845519) (lf 3211583) (lf 1130534359092019232)) (node (lf 11879702699) (lf 122610245001371) (lf 3383707) (lf 828750301761896460)))) (node (node (node (node (lf 1089541) (lf 127555698065428) (lf 1089541) (lf 1089541)) (lf 106114751766673) (lf 123160269275294) (lf 105563585773596)) (node (node (lf 10403111059) (lf 828759099868315690) (lf 10403111059) (lf 10403111059)) (lf 864796144299327662) (lf 136355080077512) (lf 2031736)) (node (lf 10805829787) (lf 120410416455883) (lf 2105595) (lf 1130493675819008012)) (node (lf 19864535076) (lf 1008921229187940496) (lf 3260753) (lf 1130507971483648042))) (node (node (node (lf 1638544) (lf 127553415708694) (lf 1638544) (lf 1638544)) (lf 34638307581975) (lf 141302345441441) (lf 126454307012636)) (node (node (lf 100066162565266) (lf 1044953872617635888) (lf 100066162565266) (lf 100066162565266)) (lf 9445602264933595545760) (lf 16040706222) (lf 8043645209526441345082)) (node (lf 4362346513) (lf 130306155323595) (lf 3482023) (lf 1130493676490096662)) (node (lf 24741897609229) (lf 6376022087) (lf 3359079) (lf 138003206307928))) (node (node (node (lf 1216014783430770704) (lf 999900283084193824) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 136902151184567) (lf 1603345245797105732) (lf 9150449846254446313516)) (node (node (lf 102814874558611) (lf 127557308973136) (lf 102814874558611) (lf 102814874558611)) (lf 42336097181701) (lf 1859763) (lf 119859653066816)) (node (lf 2885984291) (lf 6375989319) (lf 3293467) (lf 1130507970409906202)) (node (lf 8707709976289488486540) (lf 136904298930377) (lf 3449251) (lf 1130517869235929162))) (node (node (node (lf 10805715085) (lf 127554355232804) (lf 10805715085) (lf 10805715085)) (lf 9224218816401005428890) (lf 128108608413863) (lf 112163608428616)) (node (node (lf 88521223348365) (lf 8781650092559614853200) (lf 88521223348365) (lf 88521223348365)) (lf 48933703852101) (lf 1693419988264583256) (lf 125358956118106)) (node (lf 125905692565667) (lf 5436448841) (lf 3350935) (lf 1130507971080994852)) (node (lf 11745452199) (lf 1126020317460381850) (lf 8043555121041219354652) (lf 828753600296828940)))) (node (node (node (node (lf 4630683653) (lf 1044919786011836438) (lf 4630683653) (lf 4630683653)) (lf 105564995960976) (lf 53332690018337) (lf 109961632350236)) (node (node (lf 14161240211) (lf 8191291210914331230250) (lf 14161240211) (lf 14161240211)) (lf 860289795624386718) (lf 6644391979) (lf 8486340043499488362550)) (node (lf 10671579287) (lf 119860459299010) (lf 2105533) (lf 1130507969470382092)) (node (lf 10994520702001000833058) (lf 1728707) (lf 3359067) (lf 1130517867088445482))) (node (node (node (lf 9887797112474236461060) (lf 6125039693076896153626) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 105015777091763) (lf 1153045214564843680) (lf 109962706092076)) (node (node (lf 5972959253) (lf 127556101013566) (lf 5972959253) (lf 5972959253)) (lf 4765294659) (lf 24696963152) (lf 8486484160886587736122)) (node (lf 123705863954589) (lf 114362968260748) (lf 3244301) (lf 138001058545686)) (node (lf 97318390292645) (lf 12618104422856315781142) (lf 3457387) (lf 1130512370872401982))) (node (node (node (lf 1433759) (lf 1044957170078826528) (lf 1433759) (lf 1433759)) (lf 136352328261814) (lf 1062977070778040484) (lf 8412724198492798189612)) (node (node (lf 837756402579759250) (lf 1071978769453793374) (lf 837756402579759250) (lf 837756402579759250)) (lf 12027736546106405347394) (lf 958565) (lf 136352327729216)) (node (lf 11208532131) (lf 14027448519) (lf 3309863) (lf 1130493677161185312)) (node (lf 3288719399) (lf 51133398212635) (lf 3187075) (lf 1130525566220091472))) (node (node (node (lf 1450129) (lf 828755801064947750) (lf 1450129) (lf 1450129)) (lf 12953559213) (lf 9076870068535266394310) (lf 119860458373196)) (node (lf 846763051944411276) (lf 128107668906183) (lf 141303956185305) (lf 126458870415456)) (node (lf 1026915284114751620) (lf 114912858317001) (lf 3195205) (lf 1130534359360454692)) (node (lf 16040452263) (lf 6510321741) (lf 119857237147676) (lf 828759097855049740))))))
set_option maxRecDepth 524288 in
private def p15878 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf8c31749e193c21f1408d876c86270994002831301a127ae13286b8847706cc3294235847608d42f1497f92fe1f541a887dc93d31f14093874093cf151c02b464b8546099432549e593a607843cb41ed93ca07ac0f6878693cb1e4c0f487c892ef25dc3ed49e387c61b5a11cc5110f3a0f8c37c4233847208cc2f149e1823a04a43b345cd8bce173426249cf8a22144c4e782870d81277e28886d693bb0ac43c249db805a02a2144c2650511276603089d780be12da4d2c05f0a26054c0ac89a493ab1e940df877e93a7079c0ee87a693a311f425d495d86b625724e7c5110d591cf61a980568acb1e9c11b873c8abf001c02b855f0a5d153e2a7819f0b5215924e5c08f13991d764e5875c837f05840df49cd824e02c24e5c2650f49271e04789c68b03173c2c049c982c2075a4e3c1190161070628981c1035527160fa84b6930f261c02b49c382c205ea0dfc513037e06b2120c24105710fa61fc839b080e0fa24dfc4070df91d5602f8754937726ac02b49b784160aa24dac51b0a32144c0ed81d903de06ba3b9c513136d01e60e981d900f226ea3aac059043d1ca64df8755136a1ca4012802f00b602043b98759097a1d724e0c02502a126fe4da8729137b009449e45998b3215dc2a245438aca16a42a149bb83e2087a2bcc5d50af126e61858036936f059c0fb81ae936b028c26883ac9367106c20749b189f226be28a85d30bce17922b0c5c90ac126b600480230202039214cc09113520a624d5c5c10a9926a602c8970934f023c05945d783ea267a2d0c5e70b4117562eb85d4934b06bc3cb49a18a2626824d1c121053d26860d681ab001e017c14c4963823e258a4b4c07712d1267e1b184b6933b0dbc25b4773804a1dca395c201096d1c4e02c895e8e1f1cac4ce870f01d61c4a4cec0f101da1ca2395c72b0e9e03bc38a4773805e017425b47178ee61c5c38d493b804e24ea4cdc5110f3a24e43cd4773837206d43b94999897a1e324cbc07300ad265623487d29327021421a814e932310643d1471783661c5a4c7c78b08d21f3229ec5e10a79178e26285150bc6172a4c6c1450579262e1b5897a931304140768057007e261e2a385df0a752616011804e930700c44c0c51b0046009407f497f86aa0d643e6497d897a1e7a4bdc511083125e6288835506b21eac49c87a892ef24e43e84975804e24824b8c025005d25b61ae806492d303dc4af452d801600ba157c30b0751086610c897512cd086610c8971055e1dbc28d85190a5a07644b481250e9a02e44b64969843225c40f9851312d125b639a802d127925a64b4829a92cb17842aa452d8e4e08644b882af0ede01a44b281f30362144c28881bf035e1dfc0078013003625b43ae80ed007a14ec296855312ee0a6c0308129024a0c843f1874d0fba02341f180cc92ef08644b489718a36146428981d703b607e44b849758432146c28c851300b2016c14d821700ea075c4b9c1db12e305840d7496b86ce10622afc5e10a910abe08d851303e60abc14d421984321eea29ac5130a22038a10cc51312d614d43d882ab0536016410c45358abe1e9429a81b30efe06d4393802b12df01d4017496d82420a624b5c05b0abe1e9429a81f30f6206cc3bf81b50e4e00ac017496985561eea2afc513030514ce299855e92cf008c01745bd8bce16f24b1c5130a22258a0c1c1f9035505f60be800b0305259608185130a220414083875d0e9a258e04b80e692c303a407580ed0e6a1c9c4afc029009d2576288835706a6256e3ea89390fb91f2e0af818c8a6b1f9429a89550a0a1eea332c1fd0b8f057c0c745358fca14d433245378a6e171a29ac4e30a69196628c84cf004e118a29ac955078213dc2ea85350b8a0c2c32c84bf06ee19741b8851112b624e43ea82f10f95256e28c833c92b30034009817a92af01d4019495589a20ea214cc5130a22039a14bc36b083105ae14c805f052d05a60b4816b09b5254e245850692a310040998426808b01141a2494989c213da2b6c9490ad9253e1ce83a8877b139c16e83bc929b13bc29382570a15252e0b280148ad717bc2b5455180c6105a11ec0ad047914e629c85508b3f17bc2cf49498bde17422cdc5ef0b3509d6289827304ea08b40d44453801e00442294143808a050c07e494789d60f1405683be928b07e40d3494383ee06a22d7c4a706790e5e27b84250baa175c2d7438d871a01741cb416382c6058449a494184e624d40b0893f83f206a249ec07f005d24ee185803492730d941638320926f149428742778a2609ec13b49358a2609da499c05900ba1042498c27f0a4505960b1816509b524be1b282e4925b0d9c190492b810a24a61838030924f01f408c8148924b13b4286492380fa04640a5415180fa00ba0a6c15100b20532490c3090065247e1b08394923301fc01944138562087a207c41300c2103a217c35f1231105608e842f06c2105248ec35f05fa0b9a48dc35f05fa0b9248cc2fd072913ee27283cf09f5245e1408522922b0fec187891387ce14542cf85e38bde178a488c1fb0355243e26e84f908b224362e985b58bce16d22b4c5150ad217242f5490b8956148a484c3fb061e0faa1c1c38307160192483c09f01c1241626e84e509f5240e1cf83a10029240610784c284d30894143826891ff0fe420388fd87360f9a27bc4dd09ed) (q (ReplayFast.packedGroup 6 0x1f0432c8796800b00143ab8a01022500165008a168007000c0028729022a07d438684d3098e0954289826505b61e2c3a282370d410b6e16d84d3098e09541a382650a22144c34d83e3093a281c3f141f5822a001438684c7000a133c24281150e52134c00182550a2609940fa878b0e8a1f744c782370d3d07d608a80050e52134c263800304aa0b144bd836104ca144428981f5068e1a6a0fac26503ea0d1e1198297893a1e4a119c2370bc507d628c851305f50456002872909a6131c00182550a221e5c3c0873b046e022416d82970a2227c43564089899e131c3cd848507721aca002c72900060014044836d03ea01fc032408989a6131c12a8115140202243df87c507761d02044ca01138a175c13280890d3a27cc1a382328d3b144428989cf0d360ac4056873e868f146428989f307c61e3c11b82fb861e0cf434c40898a2e10fc36089f3011208ce3e683bb0fb502261a3851307c627cc3c7876d1436023411b80710d3a015c2a485e10aaa04cc065400583ea01fc002836d00c9001639d8a010f360eec3d140038e9e0014044872900061afc08a870d13160b6c39482650ea212743b4897712ba27dc362823305fa015c17d80690e451d464c582db12b627da39ac753124d1afe35f870d8cb21f0235fc2650d92144420c82c5893a07943f140038e9e0014044834700ba045428884cf098e144c3ac840513160d8424280030f821c343c587cd0ea21f74132846900ae1afc2a4854b0bc2173c162858505be0bbc01b4003811200143ac8361022a19641a3805d04ca282c39a849d0ede01c402b85490bc215542b18003019d1cd6132849d068e01743c9876f02b201c402b85490bc215542b1819f03620c3c4b080cb0002022c4c487350e4e00a44b7475993060d7c3ac87c10fb6099436249838eb21f0413286c88eb31d64491c49d0fc51d661f189f70cb3127410c44138612124c32c8032815f15740574089882602223a9c98102a11d3e058855d80120542209c08303ea134c26380b508260932044c5d7022a02243ac874f00e215744e24089938a175c002811506de1574044875103ca1db40388a1a8ea31f5c038876883cb09941f186c081131f0c0388766800b0454288879d0ea601fc0f287a506aa001404480d100ae1d4403f87530a2e1e8c11c8151006e260417e83010872248a068c5110a9a17042d389910f3a1e941aa875307c608e4204841b078a248c3d08301130502263ce87a506aa0454288808900ae03443a8c4150ea21e7a068c07f0f3a145c3d183e304720b6c1af8a1f00da1c6c0118031060210e40684239899e131c3cd8485077208e2044c7a506aa01fc2a5854d0b9e17042c285a70112286416183b905be0bbc0188009016102261aa83e30812106c06840058f3a07943d2835500fe1d4c08a87630112001402b806912ce1c6a17dc0231231001628884190a9a17042d385490bc215543d2835500fe1e043d183e313ea0334506800505f502263b1879d0f4a0d5408a84cf098e022402b80710f3e28741b0835f07721e8c242823881131e941aa854b0b9e161404487a314320d8416183b90f3e0b7c1788798811315242f0855501121e5a0f2c07f03ea01943ce85d70f3e0d2408a836f06da079402b875180da1c6c0f3c02312dd07963ce879b05861d4c3d183e3069215242f0858b062a0c943cc4115822a079c0f28786822b04543cb455d86de0d1c02b854b0a9a173c2e0855d0ae6274c3a889fa8f731ecc1f187b893f701744f2c1f5043d1d4602e8751046202bc4efc009005d1d4615089e50512277c3a849e58f0e277e0fa815913f6061a4e9c5490bc215543cb879d0ea61e8c044c3e30111258e1a3835113a21efa2f1c5e30e991d6e3d58795093a1ec23a4c9d313ca1e522f1c49d0e750ede1db874487731e942348780876f08dc35941e987720edc2f1411583d21e02089c113022a1d244b1875a939f273c4ef49778a2225da4bcc9790f610a2e14587a4943f28744fb87c306be1efa50ec79f06be1e6a50dc36f06c61f7a360c5110a261b0250cc7a306d61e6a50bc10f02221f1250ac4210de9283628884cf098e0b6c5064a138bc2162a508c1ef00c9283e3c081c10e31283624284690df127be38f81c10f2d034602e84d3098e02d40a782b104990226058810f00c6144c0078089011e06bc06880cd04ca27ba505c7d7093a1f82504c7a503821c9a4e8c1ff13a1281e20c836b06de1f52162c555000a0b1406583fd1225281602e80630439280e0ff84b694030dbc4e2428b85161e7a4ffc06308311f261b08418893707840f4878287c314441eec36f083107060f781c0843308643e4428b897a1e52119c3e30f16099424d870d07ba0f84088854d0b8215cc119828a93fb017410f46c98fba133c2638513090a263c36446c58fae145c289843f0d8a1da24fdc467096927e60da864a93370d8c0fd84b6871f1d0c3cd87bf011a099406842fb8a9a17042d385490bc2162c3cd899b0ec61e8c18a83230812106c210841f0f3e1e8417d838e93ef144428982650d81000e3b787c912c209940d880d10006067a4fac7630f4604cc20449f38e920f8c3a2495b8fc60f8c4ad45318b9e14c24adc51112b527c64cd83e30f4527be3b180eb0e591b1621086c493db016402f821c8e671d243998725011a03bc065462f8a22) (ReplayFast.packedGroup 6 0x18c1b081ab038a0d1e25e81950ef50d062888341083100c620d8075004604ec0748051070a00c21a0c51300c606ac0e282c5832a1dfa14bc003000e079c28b851b057203f409b805b052e146c07e876d0c5e25c4387429785460a5c1aa8135019e1c9214bc5110fc61c9c1f180ed0c2901ce28b851b0572126c08785110f061d944bc87b1026a1ebc0ac802300ea10641b0836b0f5a1ea403982c308d2152c2e7858500660bbc16f41598a2227fc09bc51b0a32144c4b981aa826b126c087851107c61b5c09c81370812015c4d585a68227000c003849b021e080c3ad81c1022601d40328361058a099450581350a9217842b1834102b20a5a1a0c075004614640cf81b105f70cf402942c592fa1e92089c003000e145c28d82b90eb6146428981d701fa0b1408981c10a221f2400180070a2e146c15c875b01fa0b140ac849b021e0b6c2f0854900e6282a16dc2650ac612740cf81b50e4d0b163b1871b0546033e0768616800f146428d8003000e07ec28981ab035e05840ed800b12dd001e4ec80068197000c06581150466033a065c51b0a32075c26984c704aa14443ca87810f461cec1f1823701961922089c76113f21c62003c003000e1e741328085022607d63ce87ab0a36146428981d70e4606d432940858f3a09943d5851b0a2e0ae43b482a30a261ae2003c0030a22001c0fa8415010a08cc089811584ca000c24d810f0a36144428c851303ae04540da806b0c9e0f8c188878f00ae05642a7423384ca144420a851b0a32144c26887af07c602ac0e987750c9e06dc38e802312560ea2042c511082a1e8c0428753029610d43d083b307621cec3cd80b10022246a0fac00706c6144420c81c083db043c28887950e361d8c076806b054604ec30a855b062226ea0e0c5170a36000c15c81e7037f146c28c851303ae03f40df8265038207b41f1876d13f21c920f6c5110a261adc32782a3036a1c520e0c5110a261d9438e87af01da0f8c30841bf8a221e5438d87630f4603b415183e30c29001e00180070f0209940df81130f061e043c6851b0a32144c0eb83410e320ca40da864c837f001c3c0826500061e0c28d85110a2e144c15c876105461adc1f183dd0f1d001e001800707c204aa09ac349132d04ae067811380460542067c51b0a22146428981d70682033c132811502261eb43ef81b507c6193a08ac51b0a32075c28885130e3a1c941f180cb0c9d044e28885130652193435d81b507c61eba067c51b0a32075c28887950e361e8c3cf83e30652196c065c7170157009c0a840078006126c28d85110a2e0ae400383dd00ea043c044826502b2040c2a485e10aaa158c0cf81b1130a02ac07480cf019602344f9410380e61eb43b587df00de1cf2039c34900ae01cc0388764815701d428d898501f6023c05840898a2e10fc28887950ec61e8c3cf82a307c6108436a40078a2e146c00182b90a2214641a080fd07ba146c28c81d70a22145c289843f000e099404483e30c221aec35e86b70c9e00ec09a8714800f145c21f87950e361d8c3d1879f06520a8c21086d080071ca400180ab000e018402c84cf098e00bc01b800d0606120417640ab93b2000a044c5130e4a1db43ef80ed0652183a003c003020601844e2897f03da02243e0878704321efc4d282c301561d04046849d0f2e27bc0df87770036001c29785e10a92015c1dd806913c102ae3c38061138a08643df8469098e133c242851b0a2202ac08c89e90ece0f8c24e879713de070407680fd0c550226263800300c22714267848509a602243c587dd131e07d403089c50fba263c26384cf090a146c28881190d921be413280c70f3a18dc0e080fc8113044c0018061138a131c267848500b2017c28d84d30a260ee412a812b023a0b14044819b037e07040d581af01fa06c40a9823305b61e2439c8761141e1dc4161808d01da006c0348007022a00f216dc23708261d2a119c23308261e42119c23308262652119c5110a261a7c35580c70c15022626384cf090a022420982330f210b1626384cf090a104c3f2412b800601844e2805900be144c16283470471044e263800300c22714267848509a6044c3c587dd131e04ac0fac255076d04ae3eb85170232049c3b4843f0fb6108437f4113800601844e281ed098e134c1dc8255022604740958039038207d40448233093a283a044c49d011107d628885190a261e4c3a6875d046e0bec34d412b898e133c242897f0a3614641a080fd025607d43c687190ec20ca4076862483eb14641a0869d0bae14c2095c5130f261d343f087270d4e08dc19482650d31044e26984c7077209540018061138a133c242805f0a32144c162812b047206fc0e081ab035e0d0408981b102a602340fa82db0a7e0f8c34e89dd139d0ee60018061138a017c2898127058a0ee411cc2390f451a9e3f08a0913aa1dbc194806d0036262234ec519068208dc3a387110e860ca423486ee8a7f07040cd85310bae283c29f878c8a63144429886aa8baf11a43e787210a7f0ca43544531861e1a9a0fac74d0fc228244ea87d5011a07d2296c08706c20192001c513000607bc1dcc1af00fe14b21a3c52d035d0b6e3ef87d10efa1c940fac2c300360ca40368041000e0456298853e822714641a0851113e61d1c38883290dd500164c380408007000c0028729021e))) (q (q (ReplayFast.packedGroup 6 0x15f42bd42658b6616c2122c5b30b4908ee2d98588847317242df42378b9216e20e0c5ef038108d62f785ba846717bc2db42318aee160a10cc5c10ab5080e2f0857e83eb17b428a41ed8bca14520f4c5eb0a2907962f485148383172c26241bf810210ba0acc51304e5055e28883f2829314441fa41378a220fda09ac51107e10456289827082270b1c497410f804e2462081c08112e902be08c80ae819714a4044c27f12150216216811d082d020e15d851f056501ce29d80578bbe154a018c06b0372006c01e4003800614442898031022e1574073403180060a6402b851b005e25bc02c803080af009428d85110a2626b2018c1010a69000e3948073000600c402b87a700fa1dcc3cb87c10a361464055802f0eee074c0128023130206cc397871f010a1ef2039c0890062000c04180cb0e6a040c03987ba820707fc26984c7049e273c4ce87b8819701f42638517006e00bc4c0814d029209841eb811d0a0e0c2421c4083806201f4044826500061dcc0418749021e146c28b85190a260a8415a80ab006e00bc0e9800b004a008c4c080cb020608c4144856f0bc2044c3d587310e461c5c07785f2822712743d8877f02ae0b6a081c4cf098e145c12e81910916141c180847e8197000c018807d0a2e020c28d82b5005e008c012800b006e0bbc3b982a1011209943a4810f03fe032c0c7818d08ce08c4122899d051215c42ba85cf0b5216142ab873303ea043c189835307c60b7c1c740898062000c3b9808300fa1e743ca851b0a3202ac01781d3004a008c4c0872d0e361c5c3cc8085868603bc19585f4810700c402b800280e712743d9406f83e2087202bc06f0046015a037c08303e21dcc28d85190156044a02bc083005d00c6001877300e600c43e087970cb207fc4cf89630ece04143d3806f0ee61d2406587bf00ae15242f0858b05861e5c38585170a22144c3e18a0306de10fc3e283e308420c5435e849f064e099c0f440318a2e146c03982b900061dcc28980310f561da43ce82a313d500c600180730a2e146c15c8103011200c41328115026a099408a80810ee6146c28884cf0a3200cc184845d010a04dc0e98053070a103a09bc15f0301021613280850eb61274151876e826b146c3b9851903ae020426780330612117409a849d0a3614640eb85130f621dbc38b864a826b057c0bf40318a2e146c15c87730e921e943b987950ec60a8c09a87a300de0d54087851100ae151c2ef8559026e00c420741378f2a1d8c15181350f46146c28880fd136607b209ac51113c5022600180730a2e146c15c877302060a2c1328115011200bc288812b80b2017420c40898112079413287af0eda0a8c0424103800607fc4cf8102822b144428c8513004a008c4c0870f06861844187860e8207000c0ff80730a2e146c15c810f0ee61d24501805d06de06fc0448023020615242a585e10b9e15542c28313096a032c2338473022a0bbc0194115822a0b7c3e9411586a20d243e7407380e6000a089c1d90439032e1b689d080e7146c003807f03e21dcc28c821d12ce0762003c0271279000e3948003000e01cc3c387a7015606543bb4073800e000c3e080730f8e0864065849d0f2e020428d85190a260c244ba80330016008c0ed81ac819708643d384bd0f8501ce065807281a307ec25d40cf804e00ca065c36f13ae25ea039c5170a360ae43e283e300e6266c3d382110f2e020428d85110a32144c35b819d0caa074c4ba87c680e71d9c3e283e30a2e14443e1843f1429001e001800700e6032c06881150a2210543ad89990a2210540558346819701cc00180cb01a202ac08940cb80e60344001800700e60454065849d0f45032e03980cb09a6131c1f189cf019e046412a41158f621e4c05582c4819701cc00180cb0f161eac05581950ef1044e3bc87ab0a361464289879d03a6099411d40cb80e6032c068c51300fa02ac017800b004626d40d640cb819e000c28d80730a32016408c813d019602ac0e98984819f000c0038073019e044c1aa80d100ee001c001820300ca127411c835f025503460018073019e001c24d810f0196045438d823900d601f4095835f01a2015a089c51b0a22146428987a50eba1f8c05583e303a61dfc0d9864e819f1e54119812a80e7001c001849b0a36134c2638517057201cc067878b0f561da4151806f02261f6c093825502b21d12067c07300be145c28d80030572001c28980cf080a049c09a81ab026e07140e087610eca06543af41c189a6131c12a89cf07be0f940e082a3052e126411b87070e7208d43514237832a1a8c11b8736852f0b143c941c189a6131c12a89cf07ca144c3c187090aca245435089cf018e183402686a8826b134c26382550a2e146c15c849b0eb604d43b1849d0edd04d64e7810f054601bc18885e300ae15342e08573026a12743c08159846e1a8a09ac10f0f261e9411b8288819f145c28d80030572001c0e082970eca25e409a87ae810b144428986b707c6248a039c5170a36000c15c800709361444039878b0f561f743b482a300de021408987db06c61da428d872301fa033a089c769021e146c288851312ba015c36b86b90a8e031c2ef86170ab2260407e813b00ea108420f87d712521f62039c003000e044c039829702b214441a084190f260d844cc43418a220d041b1c4190a26) (ReplayFast.packedGroup 6 0x1c461ce845701b21c3e09b83670252105a16dc37907fe0b6a24fc407093e23fa386c4870a19162e14682270b151c2e26a844d08961a6c1d64709875e0eb427f852e8b8b17142ea82b28253017c09482748deb129c2bb46d5894e169a35cc4e5056505960b2817a859f151c167831d0d720c7a308c4d50de90b3e25386b70a8e184402d806306420b3416783a90daa117418283948e0f13bc11386f384fa056408a80d501ae1bca37cc4a708c51bd61d684a709ae1134167868506420244030835d0daa0382379c5d70b1518ce278845109b518b631686f307fa18ca316c3f9080218b2376c5d702291b1626a84cb0d891bae34383f90d1d1b5e02483448dab0d1407a83ac8d0b24d449f81588c031b5430083fd0d091b561fc84010bfd1b2636486d187f20ffc37546c98dda0fec37a46c583121212208c4dd08211b0634684010c091afe35f86810806180235fc3ff080217f235ec39d005a0eb2308c6110351156e2ad82968d431a8427b4611889a184235dc175121d1ae603180130351095e1138547051a13bc12b85d7049908ce11985d08b4f144c2d345a5859a169235bc279044e0a340ac46b380f601422acc5590ccd1ab6264845c8d570b1c1b2831a813f0b3404f80148d4f0d741d4839f073a0c82350c5d30b4223fa34fc05d06411a7627f830507b11a6e052801489f713ec333469986420d741a2453584fe14d232cc4dd09be1a422dcc5b908c9195605483ac8acf138c2b3465380c60c822d5c1210535127e2d0849e846b1a3c34a867d095e128411a85aa8c9f252434a464d870e01922e1c5250a4508d611a85c28c97035407e4649859e0c820b7c16f02c2117a08fc11f012e03822d5c37b097d167e2cf85aa8c5f00340c0462b80be053a235c2dd08d518460b084628c1f05e4231423989be111411c460d935e0a62305c4e50ccd17ce48286668acf0f0c208442f879e10ba195c07d006d00f6035803c81cb0d842b3404180360102034c06d0655006600c80688117025c045406f80fe01ba071c5110a26039400880e300c20c84090800289f7137427d414981b205222f8c379084917be1e884388bdb089c12645eb8a3a17a61d484cb0a15110e0ba84428bcf07c40c945e582be06422aac4c30aaa0a622f1c4d904a103461b480d0893b2344470849d11391786278844908fd177e091853088e301b41a7800485cf11c417345d782ce250a2e7c07d137112d62f881750c0512ce25980630969080e1a582bf05ee0cbc00e806d078a0b64101837c8b9701fc4dc45c9806e00d402e800d05c917060ab83208b7f0fbc07045bb848608fc26d42f981460eba039c4cb09b20952034c0f100d200fa00fc01f00e508ee22e81c189aa0eb2020c1b90081057611d82f882b705740ad81c0847708ec2ed45b9892e12542dbc44908c516ce083883e862b12ac026834485870b0c18a457b89de095c2bd45b1857e0b62216c513085914fe141853e8b53135426c81708117047c058407380da044407783e3065601cc045458d8046255a1b6c31505b216042c642e786da0b9a045c08b01de03322d3c27d0a4500f60ee803c8b4b0b3c26d442f827210bc14c45a3828e0e2421f458f86d20b3c18d458b816209522a3c2790a8d105628984148b1314a44984585804a00d22c1c3d507510a5e22282968aff0b5414b4577889215da2bec51d068a10cc1d444a1895e111c250420b82ea082c0de457b8a4e14222bcc3d30a1515de244845c8aa706e43fc44278aa6109a2bac811101a03b43f3457389ca13ae26e89b08517111414543e7861e0f9a11ec4eb047915c60fb8167031d15be0f885c682db05b40b784da8a2f147c28b822d09b605bc49a4567882e159602c83928ac7158c477842110b5158e20e842310b9157608e80648ab724341594559935e24122abc4c10aab14dc2ec45438a4a067e12c850a807b06d401e8543033d154e13281f48a9f07e4032454d889e13c426d405588c6129c25480548a97018c02e818f001600ca2a4c11f012e02da110c19b0229086e110805b0435151e1468227022914fe0268100853f07cc14f4353857a0d4c220444388860a2a29ac5270a4514c604880de8a5f135422e452d83f20a7228ac40b063512e61b784b883d307a429b84c289fb0fe421344f9873a0eb2262c529087108e60f48239094912ee0a282b6893f16b4212449b81b2055a101c2030b25126605383ac88cf1134225801488b30e7409a445781b210d61ce8156885f15e4153442d84f6148a20fc3d10751105613c8522882705840d44411935e13da204c3e90b46175427b43f7888a12921fac1f904da268a1f9c4ab06850fc602e805b096d0f96048811701e6037a1f0c307006d0f7e02c821c87bb049405843bb810e08721dcc3db08210ede1db834d06ae239a1dbc8ed069623a2165c2cb0592136a10fc087043d0e461a68270801f003c054438f87f207921b1c08707210d4e0f981290a590d1e211837c86830dac175432b865e00fa189c0811241073e02d8059053507360e781cd0a45058e0b1817a8623080425c41d5804e00ba0e8c1d50a42074216dc1f504ca1092129c08f135202c2125c24b099a094a162c06913110aee28989408567137427c429989ba13f214bc4df08ad0a2e26f845883db179c0f642898bce163a139c5e70acd09c62ef89e684cf)) (q (ReplayFast.packedGroup 6 0x3540a183c90dcd050e02483c10e0d04fe107890105520dc4096844081ab01241e5869700920f042a780c50782150a04fc94f013d0126062827d0a2601242948523095a144c062827d009214a42918145028604fc2a386b7051a035415c81ef043a017420c85a2827f031402481450a2609f42948523028604fc062827d0a26182c27b85db0a7217442cd8529028a1a1c333839b015a0efc202868d0bda03020a1c39d067104fe28980c504fa01242948523095a1c6c094c513018a09f42948523028a110421e833b0ace0ea407e839d081501260248227029209f42898129095a09d419b4129844e17cc2e982230252182c26f84450b9a0e6c343412989b2126406c870a81af11142bf40498092052409f80d70a2a137c14c85d3040207b206bc3af014e03140a1809f0cea0a642ee826707520e64265839f0de60a1414a8293054e04b406b82350876101420c836f06d61b141de409f870a0ea41d7839f013e14741a2833d01ee04a209fc149027e145419b413f8092052427a80c5028604fc12d849711b104fe1c283a9075e0e7c04f851d067a04fc094c92d0875027e220843901ee24b419f4049818a01241e88257029101260fc8149013e0a642ee82670ba616d413e828b02e60eb426586f3050a19d4153812d020203ec024826d120616a40c486950886191a04fc149018a182c27b85d30b7a16d40a181f904fa0a2c0b983ad09aa04a428e8433086e0cf436b82fb061a027c06a83f707020882094c3ad073e050c13e812901aa066c024864d020204544c9829d0ca60cfa0cdc12901aa1354062860b09ee174c2da828b02e611142de827304fa240c1c08115033606942528235061a0cfc01c86750416191a1c0c71d053a07f4031855883f303141e8814903f2095e14c85d30b6a111412b43378a2e080634183fb0d0d07e60a484f503f203141d380a707a21534259848f04c21c4447041f9818a04fc100814909ea096c0fc420182860314094851d08660bea0fcc149028603141e8827d0a26035438c840d0a460e241c08337046a13d40fc81151422125c38f8859115a0a8c45f41f983f2080438745c383361c822a7c4cb07511456062827d073a036434280130a2914b61d484fb873e1a62205c51d09f61baa0a1c0c504fa036422b8159126a050c2b3840b0a9d04fe13e813f01e614b20a4c1490d2d067e45488d5097a236a0a4c71b018a14940a484cd044e067a0a4c0c504fa144c2e184ad0a4a1c6c0a487248e0f031413e85130b8612b429281498e0e0a5414981490e4e13ec21e472793820eba392c0c50a4a09f428985c30e3612b409486eb01b2035420c8381088203cc1d7451588ae145409b472389960eb2326c00b001a01240d4810100c6264c3264721861a129238ec05b00b20a72385c4d90e1604da38dc0c507a61a5a2a6c5130a991c661d380f50af90bee13e86850a5a03f4005801300b2018419082fa881b03cc07a843f12d60cfa094c0c504fa144c2968129027e1032387c49709391bae1d780f30879126e056882e84eb09d4291443189e21202206c68d01f909d60628529044e136413e80d9093604dc206840b08620c6c07e8275001a016c029468d8a460cec21f433984fa036419c813688d712bc235456784fa035409444fb88320e04220414984fa031406c814300ca0c5c2058148846b0e241c08064818b031411a86fd018a1c3c11a84fb07f21bda27dc72109ba159a12bc67d0afe1a0a062c0c50796095a062c257018a1c6c3214257818a095c34644098e3a0fa2062c7190e461c8427d86b7018a102227dc6670e421c8c20384fb07361baa35dc4450d751c8e38786868a9b153431980d68e43095c34b4409878610222ccc59906f91bb637682988e3f18f438dc4e302ea1c2627b86ed921a0a2a375c9470b3617422f6c0a30201167611386ed0bd9095e34782350d26137c38d82570e1e1a1c375839b03da1674384471d818a03ea38dc2350d261c6638783c509be121c33a86eb0272109a251c44509451c4625786948e1f0e7406c827d0e1e126a385c3190e2d0ce619c80fc89d301f4080446d888e13a4257818508d91936190833e8b4b0da42d2832086ff0dfc32647098cce121c4a3440989c610222aac2110aa91b5604d80b28da308342aa449f893e04da327c30f094114b649a852d02b1130610784c084eb0a7413a461188921182306c4a70dad0ef614c85d10d2a19f42cd83bc8ab305c40d280648a5f0de41bd867689ff0f641d4423584fa1c4411a449f86ce105a11ac68f078a08d215dc3a90a3a14ba11ac2bb0d1e121c207823507aa123447c4235857613fc3478487081e0e3411a88f506f6127a243c4070d0d08d624386870d060c3c11a449f8da219dc24f867889ff129c36a8709014e193c1d484ff0e16117228bc4dd0ab10aee15d869707960fae34786d1059f137430642bb84fa129c1f582cf08ba119426b844b05750b3e36a852b07d6193c1d483d90dea029c253827d060a0cf41a282cf0c2203d427984630a2e05ea327c4a704fa135426c839f08c60aee15d80f50d310fae253827d075e0eb41ec83c10732135426c86f508c6117415d8305018a0cf418686970dd6193c2e986870b420faa06bc27d0e2e005406b86848e2f08b411780148be30ffc2f8449f86f20c3c24f46998d320d0a38ac1ef0351) (ReplayFast.packedGroup 6 0x22c12a461b83120ce230cc6e10c32186a2a2c2050a891ca602680fc86a714a40a2869c81ef05141a980f682db05b40d646e187fa100c370461987f6186214ec29d01fd039e073854287cf0fe41f347258cf60ffc33b446b850611aa242c4d509b21212390c14708811c7e108813182620aa2216c42d009114d6255853488d712ac02681d8845f08bc054429d853a0402218c1890861026e04d80b0888f111c23545579192223423488da898314a4140898c897f2114439842110dd12be25784c0811b02341ed80cc89631384257855684df0a0c02684ab03b5069e26d826f034d08ee253823a857712341ea82bb0a0d0dce2588373097d1c7626585828bc7121c3474515900a03c442c41b383661fc223bc4770de513f613d811488f7240c1d643b3876a0ecc45843a58a22136c1d283a3002911e646d84bd1151007e41b883b0fd6207c405883d003e20e223bc027005e016c2e3815f08ee11cc23c851488ef13f423b847a89fb13f4013802f00b6171c0af85e3030111ee013802f00b6171c0af847b0a2916ce25586de869f228c1da882686930d2c1a7834911d510e60138180810f087c0318086823b110408e84388ad300ac0c0410d80ba15a2082c5b3020a043441045b38b6620722f1c4890bc10da61b4831a84d704841358634872b05d43234087810e0e52242c2cb090917361d080a889870ea426a86f888ab0de4261436f8dae07f42f14235846a19b2115c3e1068902de04c80b6812f08ac04b435187f60dba024c4550091027e1e8809e85870d4416140f78a521732028c0f700a10ef618383bc8c6708a4319471b805a252a2f1c4cb0bc51c660fe819288530ffc2144225850e0892388c0c50956169a382c3d5129d0d8648f83610ad3016420b44bb825e001211ec18902e10896112823c86a714a414083530975155e2ab82b2885b12ac216449b8796126a0dec4af0e0900ee01d84030ad206f216cc167032607f408a4251849e09440fe81688463007416c8231007d03e608080f904fa0cda172c305071900e601c81b504e90b2e16582e48e1f14a420a456580c21592385c02d005603fa383c45d08961a62359c09101c101de01486b280a301dc01480508197131c06546f3804e00d2375c46708c11b9e1bc84be812f1adc2a3828d012e15c412a43ed8bae0fb2008c011001a02a22aec3670ab91a3634688030fea06cc3fe46df870a0d1236dc4bd11711b5e26584d9049d12ee294828109751b2e140827901bd1b1e25784be8d8b12a423146b589560312358c4d70992093234ec28105711a36346889b036e21b2346c1b9036a219a1c8c071072105a60b4818e85fb020417e454b86060b9e173800d006911de18184770a960baa2bac3090ab10d661ed832085bf0d6423482de8ab3020401b40b7824a02da17ec2fd0ab2247204dc09901350b361b382cc81df03bc2ba46538d621b6c14386c68c9b2414358427784f609dc09081148c6b027406f43bd81020ef22b6c07f006d10a61bc842884d324142b682688c570f441d7461789ea09822c4c4a90b11183e1ea83ae8383070437c44fb880607b222bc4fb0b0510ce254860e870311340bb86f8810b12a4216804d062a0bec3538433010a1a6434e8380810b0c5417d835d009a09ec22b80d9010a03f22f9c40103d917b634481750c85177e06c86b68b9b051421e43ed89e20952192c4af064a1282166c2cd07da0c820fcc24d04a204940fc80b08b8b04dc2ef81348b4711242cdc4a708b9052e03e814a8aff0ddc2614567884204ea2a9c52101f9148e288852287cf138c20383968713008c1c4436f87360f9a168c36f0e5503be16880ef0aa50c66253846485a303c42a941fb86320b4204ac4cb012906be0fd81ae8ab3003401945538fde03ac3f640ef81de21022a6c1750d2115162e284c28a870a0407e41a782da069a299c3db01c1145e09380b4846308c42a243e181020f8228ac027030205ec0a7c4a908b9046603e8119029d07de0408309072a16341c6835d0685059e0b381f7031913f63e5802700b600ba256c19300be02d2252c07d029d0d9605a80b300b2002401942c786ca0b1c1764331866206f2247c4830db204cc30b4483827204c431a434785ea0d1a1adc35b069e1092238c40709f90c9619284be88bf240c1d4415d82ba13da221c3fd03d906860d080c4886f05a40c8440d895215da0c3c533030d102e1ff81ec87bb12a41e4c1c108c50bee02683f280d712ac307404180d6010210bc4a905f5085610b821500c90efe1fd81e4877b009401943a787a210f21c4c07500a50e06225845c86770a040a28100867313c42414337873a0e8407342fb889a05dc22f416f82de06ba153c05b0c550a7608b80e68443088436f429b803a11c20ddc19d03750a561cf83ac850b147c0804275912e154c431425b84b6226440081b710d5096e12d81b303721fea12dc7f3036a219212bc66d0d2a191c223819d094908d6143866683df07bc0d54069803a01a2111c12101cd066e0cd864481f709441ee824c81a707f40c740a181a603ec08c80a084431b2c14386b4841f13c40a484da841704e44db41f984a2026e04d84da833706743354149845208ac00a409589b20932049c093012a136a0a1c22b049904a608d829a81ab138c159404980920f0409480490796031402483c1013e)))) (q (q (q (ReplayFast.packedGroup 6 0x146073841f09aa1b141e8894f0a5203dc0288a0513da019420c81f1074e0ac404a405181ce107c26a86c50742132c29483d10c5601444a783cd01ee025c054800b035a08ca04bc52904f21adc04b82b902820382073c0e7078205b62c283ae8273002414e40e78ada04e414080e7095215aa073c13901ee08ec07380c509ea11242dc851902da08a41ec823d875e029c22f40e789e211242608353047e0a34148872f0712039a0a3c529087d04e629884af0a5203dc11d844909e216dc2908147057208fc3978139059d08a6114823c82db13c42eb81ab122205b403184848477096c27a849508f6135411d83ac84b714c427a849504b61484232425b844a096c18d84f884b703dc294828d028e0ae2119c4e304b60c9c275422589c604e427541438286273412541e9896e1042073c145089e039a0aec6370c3e18941bb82dd02b904de0a28529050207ca07bc0f70ccd0496362825107b903de34184e503d2021407b8125050208cc09b840d0d2904de25485490a8903de27280f70d0604dc27540f783d2021427a83ab04ba03dc1e086830c8e145c33e41258952049426786c483d307a41e684e909460f044a785ab079e08922d5c4e909ca1afc27543cd89121842112c4dd0d4a0f3411282b283d307a425484f50b7115162a2856b8b1a076a251c4e90a610f3627084e50d5d07a627484dd0d7e14c4251854903d2083431f83cd0c8515261bb852f0cf514c635f82ce8a2f0ddc3684147828e00da274c4e90c56107c1d08025015113a62b684f504ba0214257c529006e161403e827705790c6e008831a89471a041e68676844b17541df85d309f608940f644a1878e18621fbc3f703d9127e1e183c70cf5120e32e86d3095e1bba23dc49508c111d6294852288db0dfc1a2417182e2136a1c5c38b0b0905c60b88902845714840f3822a83af079c00381d6843f0e4c10f446783860d4a217c211085d04863428121120d10ee2f3869c885f083432b42338d7208cc236438387061102027c4f9009d0e2e4e0838b005d08b6314822c825316ac09480fc80ef0dec1bb862280a3014403b84408243017c0d48115822a048449a438b871611021fec5490a2e10d21d2c00d00260e9418e43fb8a4a142a1fbc3fd08021ba21efc9bf0ded055e24f8156837b06f447d83c98e02101c37d42e9916622540ca887a8597235c462832f10090ade00682e8853f11d416541f3857a0adc14f81f307bd0e8e37286630cfe1bba027c04f03810db6095843a80f70ffc1fd84030c4d013e25382950d3200ac23d8381009e017403d83210b5d04e609c84030a610c9e193840307f617da193c5f507fa196a13dc27b0d9e0ff430942a98c0e0ff434342a587ee128c160835506d906ee10681ba850f07041c0817908f509ee20183fb0c2909de29083c8845b1bc41fe8630844b0ffc31341398bfa0fec2ff413184f608b40d1893504ee1aca042c3cb0cce021433a84e5026213da050c37b0da1021605084f504be19d404282110aaa0dc409c821b11520f4410584a70c19082e34183770cf904e627284f7014219d42aa83710bb208dc2368695081a19f41bb83150d05021633a80a109ca13dc2ee82670bb208dc208821108da155415282a9050e04e404280c50cd1021610882a902720a9414386690d160214206868106ee1c92098c5dd04ce084409886068143028427a825f074602b424b836510610286050842f0bf60c9c3384175806e16342c284e88143028427284f70ba215ac0ba80c504161aec112863a82eb139427b85dd04ce174c2da82110aaa1044154837102720c5437e8297065a1a02050c4e509ee174c2da8175014219ca128c0a7014a119a105c4e509ee177413380c504a2194410586c2885f13d412f814d0906216442a830b07b10c9e20082ce82eb19cc14580b382ea18f2050c4e509ee174c2de85d501660282134c3fd07f61892128c269050e10bc32f41e58d7e07b205ac4a1064e1b1a059c709088a05cc2e140a189ba09440f24099816602d404c80a08a271ac431042c985d20b241d444578e0a115a1f3c3c307cd0d1e038834689cf01c4273443188a210c2123c44b0b3502de12380b681c7260400480e30a36144c2888023053b009414e456789be07921c8c4a70e0d00e610280388217042c1c8434786960d1a273c10b0acd111e27384468b8711ac2e182fa818302b4060467f86ee2402298c3fd0cfd0fb646288cb05e2235a025c00d00950c6e1f6831b00c214c4398462987f21004314449b89c613aa227c145067602442a143ab87a2097407b43a387a20eac24d41fb889e0b841d181fa8dd7147428f81d2875702cc4d383a107551ac61fc862286a30d44343402d805a0eba337c3cf0dfd198632e83ff0cc110fe095843e84d3067413442518ce20ffc337423b814a029c37541258a52245a047c59b0476132426b84cf09aa094404780b100be049435844b789c2198a1c9c05b00c60e4a0c5c18b096d1ac6226818f0d6118363068045005d119637984648e6b114c049417f802600340bf47338dae05a2398c43506ce0fb61ce85c481b7175c06d411f844e0a34062811e81b71adc06d858a823f1adc2a3811f07d91cbe288839d09b51cb6341813787fe1a3a025c04b0d31048e20b8123026d15a60e9856903ad1c86186845880cb0e0c39080648dc3) (ReplayFast.packedGroup 6 0x2214000807d1092033409280811116019c0748005108601fc03a88810fee154c00e832f00d201142a08219097a224c168888301060a8c0f0813b0d9a0b14211834b111a0c04443400581d22214000807d10920334040888b00ce01fc03a88810fee007419780690032150410c84bd11260b4444182a303c204ec1ba8004819b04240838883016e209200cc00109ae133426c805b036206d406d887e800302044458001110e01fc44084bd1126152c44840018002223400c888480831acc421401980fa212403a87f7024a0204445832f003a0d1c2ca85810b61000602080d1110e01d43fb88850102222c197807d10920204445834b024a019c02c810d0256106c1ed837d0b262594509853d035e0b0c00c80011112204c1f781031396210c08280cc835f019c02c8019007e0b0c0ec40d1808201743c2889105fe0a7c1a040418082223c040888b084208ea020c88f00ea1fdc11d808111160d3409280670082042c11b4041838a0204445834d00fe22040f081dd110621fc06885930a7a0204445806700b608cc020886102c2104c0d781b104da091c02140d1824a0204445806700ba0df41918329112222242c7836901a211bc1d2424781da210a122c0750fed08ee03e8848846f16441be8233865e22120ecc81302062222092c891024a0bbc17381c591260204445807f097a2202092c0811116221c1788884820703a40768843012216fa02ac4cf095211742548055024a0714081412589a6133c26384d104650156267806b0a360054254812500aa0762023c047005d049609284d1055e1632092c4a90207040c1a24015824a00540818314802b04941238283002a02ac29f80910e5107d61bf8314825b101c1fc81f5084e0914096840882bb0f140ae423388c6146426d422184420084329422989321a6a007c00b001d089e1ed840e844b029c48142238a9a191210bc4ed0e19068e0d180c4812b13642658094842b14741a240b3816619ca102c5270d3907e628f851d04361d5450881d8835703140d541f187861a820f4c6f900a1079645a83b310560ec441441cf80c627f208bc4ef07f503fe28f828501fe045c25241bf910e0d5c44741ad835a069c20f417987aa253200ac217002a05e418c407780ee18720d6c4a9089a05dc23141a789aa10cc481419d8a2214d20b2c39d0a221af40b240f981f20eb20c4c4df081505761f4859f08e10566292857881f703ec33285c7049e017c058415789de1ccc12541418136114c058401180220a5209fc3c505b504de28e8521057904be1ce8156819f1634067810181020d12079c1bf067d03061d485cd075d0086010808480930e1c02240218182012409e80f3004203542e982fb062a0d7410a826f02e60402024c0c101e6008418a853f05f60ef4353402189ea008429480c101e610b412e813680430304079804901e613d406a85d30b7a16d4271832305160a5c010868f025e126c1fc839d0c8e19b427f819d05de0a92097c68f09d60fe43434129822a1c6a079c03102e6182c0794115802618ba080c5b5051503de1c285ef07a2107c3158441059a25a419f40c18cce182c15984eb0bb60aa429c84f9129e028c1e080c081e7111448740e78e3a0aea06ec02908bd036e4d081a681a7040404882228077083401d40b587ea154a018c0510d261a0c03280e9016a1a3c1ff83cf0532174c2ec85db0b6a0a2429b826506f2115421485f10dce0824109812f080a0d6c138853b051600c419a87210bc502d603280510d261a0c294814509c6156c15982d50ba619f42d083d1074e253c2028350814b14a42d3828d08ce151a032c6830c0e100c24d40538a8e1adc06e80da80a301441e683cb00a608041674053873a16141d6405180ca04941e5805300ca014404b846109ea098410d82990bb214dc16783eb129e120c1728661041a229c19688a080a7019402880f709ea02d41e8862b083e255405380a504c2132c26a84d903f21b1423185d70a3a148406980e70dae0dbc0e780530251039e4e389cd0879034e2ce8115126a0a4c0798382816b0194092805109c613ac15985d90a6e174c2de8483016a034a03dc2270dc20562032c4dd00ca0f0407384e30566174c4a784eb00f60502073c0650782014427182b30bb2177429b826701ce107c4a784d50d8a118c27583270a3a04fa073c06509c60f04275894f0941019614c85d300ca014414c85dd04ce176429b815d07a2107c4a784d509c61b14231851d0822039c09fc13f04f5057614c85d9046e057437784470dc5057627182990ba616f42ec853709ba13ec0ae83250c6d05061fb851281cf0c9c0f440d387461b72028c0e7079a014204ac18904a90146028812501ce014407b8095051e0a3414884e302820f2c16784f701a61b242e98a05073a105c09a830d0b7a095a069c0e700a203dc147829102820a3414082cf0d92025c288839d01a6118c28e85bb05790506294814501c30f441c1409581c2081404a40e1879601441a980c505020b3c04b84630a3a0ae409e86c901a70e7427c83e502ad025e26a825107590256258869480a3039c04b83cd00a202542e982b309c219ba04bc2990ba60256028806589ba0792028c0510782253c11240518a52039c07b83d10c56255420f83cd0996135426c83a100a20a3c14880a90016034c1c182ad03f1)) (q (ReplayFast.packedGroup 6 0xc1c180830b0996135426c833f0b4a0c8423f806300c205040c782550b160ab404a80fa80af24f415589bd00de27b40048057075901ee0f384ab07e60d14032c3070d4d009e013847700ca0a342a38279138605840e38181034e01ec15786ac80cb02ac0ea805900b6001c0b980d50ba609cc2da868f00ca0c2c071827f01a60a2c34940d383aa016c06940e382e6024a069c4a902de075a032c3cb129e1a1c1fc82ce8047144428c800d01c6008c34c806481a313bc28440a5814a0312064c27d027a192a063c0d10c55028617b867c8137086c434403984ea00e40d987fe812b0a04069854281131bb430140798266031c0ae40758ae201e2029c4f100a500562248015081a07a437a85770a4214641e584f101aa176c13285d309ba01d40b28089005a00ac1e8868f023e02542f981390bf9025624385f081132564244844909e205ec10780eb08620b8c4ec872b0136025203ac61701d1005622481e9002a129c0674015802a19f433a820b078e155202ac9010ce90056150844903d205cc06a85d90a6e15842e985a10ba2137400a852900aa12a413f808908ea19f434380750d06138c0cb819906e60e6c187890906ee077c0ad8213019208042d0828911fa0ccc08882d305ae157a02ac49b089207a402a801502e603542e9827305520294049c647037619b202ac4f102c9005622481e909e203542ed82650d1e127c00a852f00aa059424386c90849015622481e909ea05dc0d384fe802b11240f484f10142005414380550126276a050c49f0d1e11240f484f101aa174c26e816501fa07b41fc80a10cf103f603881650c8103b6253834481d30f34224848901d211dc19c40e9891203a423e82e105c613c4308802702921cac12640e9891213c42f084890892120437a86ab091211240a785d70939010e106804281c313c419c818b08fd02a62f2812a80cf0cac070403984ea00e40db8868802f172401b807d10b201fc456808111ae019c2c6880511960d2c01a86f30b0a005c43a8817118a0b2c1f681b90a2a02a410484ba803b007421c40e183ce09fc2b686f3026e076a065c57d085601a421a40b584f21a1203ac6750e1e19b2036c3d30005012e4708831100a22b442c88c50596235c08381e3053500f6255804a803b27240ed401984820af2003c52901c1000e39385270242000c08583a9075e029c22f894d0a4e04242d480cb0346000c08583a9075e029c140845f129a149c08485a909a2245c09181c3039202d415c40038752000c085852709961344283845b122d000e085894d050201d407480cb0006149c0be8115129e0ea41d7831f0996134405382250a0e245c0e6815302c2072c37980ab03aa03f4189811d05de03b415c805d1266098c188813b03ca001c1a483b706aa23da003c0190286049400e8007007a227a00cc8f110122394003c06d0032001c1608562828720d41da88e28277032c2f141258fd20ed4403411d86061722080c5ed026612d2065c3af0a4e036a001c527024a04ec0ce80cb0a6a141c2ba81010a4e1314220811d08320ab41b380028277149c09280f70ab20494293832b088104ae0b385e703a5049629383af0752042c140871101fb079c4e089a9066e03f2091c18303de0812090c4ed0a0e122c0b6410b875e009406041098e3210ea05ac1db016a0742082c1e703aa076a081c28102e9040629385e881f71804167404583d6011207ac8471096065442740f18956013429640ed89da254a075c4510c35023e2d1808e81bf136409040db804a0e2a052c1450bbe0a342a380a506a61c540d283bb028e0872044c055011103461c2841f07a203dc10a839d12be25a41b640cd839e0d8a05bc58d020200da059c2110afd02a60368018813b132c26c83a101f502662258462811b0e54349408b849205a203ac9a70daa0262039c0970b3501c627183e703e20dc418685ae80d300a404880f50151015e0588072808b0b7c23481870b0d010608d814a807f086c0be8041008a083401f4045808205f410d826110d2010e108863c808302cc108804104360114021821b04c20c2c45640438436125c021404584c20f2c454404384c222b2020c21b02fa10bc111803f84c221a200dc123081d00161e4802107bd0006000888b07c2001442482f91382204a000c1e7110a1fdc4488001006e0c2c181888d0406221a002c001000a209405c89711025001e1978230800b022c0008005102602fc44689df110a210c40980eb139a223c00382ef060e0c0444581bf00e2108400c81e70fed001e0008036800b25c4000c245000a223c03e88490102222c210834d024a019c02b837d0b2616442cb853d04320004273803f0036042c43080071102081c0214001808a204c03e88490002016407480ed0081015e040823311150116040888b000a223c03e884908420d34092806701e2015a000c005086a0914000806901d2027402c80df00fa21240788045102501a611d80750fee02044458005111e0d3409280670842015e4428019865e16640344005800a01f4424800100b201d43fb801901da03c442188130c6a0116012822e80332214040888b00ea1fdc002800100fa212406680690a76015c00c80b704d604ac412808d1085006603f8881000a000403e884909ae133402c87851106020c151809b028620940568608800b) (ReplayFast.packedGroup 6 0x24ec1ea858504ed007e00780030036172c282804f00da149c15e80410569006e007857b009e000c1ea806d0a4e16342c2803507c200dc1b2856d06561724379801b0016002402d805900ba0ee4299818d075a134426a8461006209fc485802701ea007c05c803e806303d4080887710f600c443c404f801e000c1ea8102809b1bbc0c286a88097161400d40498aba011e02f85508073000c282806d0a4e15640f380670656161401b85cb0de600d409b808300b2017415e800b0012245c13c86cb075a2514077801d007217e425a83b9097d01162b4815f0dd500fe40c881b07c6203a01ec0db075d00ee41680b910a500c6178867c805f0bd433e402d86f619f2015c2f30cf900a616e867c804f0f6c18e40258e3207f4045402383ce00dc2c2807d0043016407c400f801e1a5a00ec39d0d0d005610886a280231634087801c801f0044007802301aa174c26e872d03d900460088023001d00460078021002a003c0088511004a162406a85d90a6e1a0c0d6867d01660ddc36386dc804b03542ec85370ba609cc007805102e613743418647004a010c02a833103d9009600780210d06014406a85d304e605cc26e803b0126029430340218d0600440078511010a1624028817309ba191c333803b0d72181c2e9802104e6024a008c687004a021400882690ae6199a012c00f0d0e03542e985bd002a1a0c3278694801f003c349402181b20082011c005094e13d406785b8804309f43858162801f137400780d50baa00841ce83bf0d0d008606a85d30b6a003c06b867d083e0624347400f801e1a0a00dc4f90d0d003e06a85d30b6a0a2c0b985bd003611142e185d5001e1a3c30384010acd003e01080d50ba616d414581730b7a006c22285c309ba12ac30384430d0e13e44a7800f0a45008606a801b0bba099c13f80210e3e19d2010c01b01aa174c2da828b02e616f422285c30c0d006e06a85d30b6a0e541454019826a1a1a008c5290206079c19d83d101b5003e1ce80ca800f0f4c1c0845e800b00141ea8003000e096400283d5001e183c05385eb0049003e00283d50006001c00782590bd5003e002860f07aa003c06e8456800b00643438021000a006c038868e800b00643438011000a0084347860500f219aa010c0210a3a12ac07b40218c561b7c01483d10182001604f8027075e00141858072800b00640088027000e103c002802305020ebc1e086870cb200ac010864d0baa0e3c37e402b8cb21a1c0968700804f004400c8007081e00ac0028027004500ae25380970df201240ea4027800e0a04008825d004e147425589c103e5009e0538025809200ba011c16b04be088445e40118032004401180250d6a0a5401340258022008c012801100461ad400c802b047a029c3888345060a0e44062802d03ea0324295402d83420604235402b8d6a004c013c699004b01340624023813e004600c801107a218ac06385b302620372008c019000e0044253802300420f2c11682ce8047004425380190c5a0f2438184df00460f0401283ae804707b42d680230e0100960088019095614841d4800f01bd0046003801100320f24207825d11ba0c2c0854011800e004420a80848023001c271802100321a1c29583cb09ee174c2d08011045a0f7c01240118032013c00780110d3200a40348717008e02d2012c3cb0d120e5c1b8833d061a23f200cc0190dea006e003869700421a4a00cc0190616253a00cc1e70036129c00c401b929e001c12e83d107fa13e417788c510620e7428884f3003612cc39a8437119623840948001057e21d40aa80ad0089001e003802b004a009c01f83d50215001e012800701ce09840184007804e001c0128387007e183c053802e804b009c003838502f200ac012894f02fa00b4046840f0bc60f2c43e402d881e05f411183c910fa0f14347402b800e012c01e86bd005600b418283908097130c1828318807b001c1c3802e80631bd4003808f060a0ea404e84c2804f001c1f0894f01e200f4060402587c2001e00384ab03ce0d12011c9510c71001e0138511129e13e41ce870500460f0400386f503f618cc01f805304520e7427c8025059e1a3c20084b5011100962e2830d0d22066c3608238800f00c40138023073a13e400384a7013203b42d786f900d20c5c04b85c10e26105a003c027004613e40038091135204ba003c0270e0a124401f803100460e7427c894f03ce08ac01289c1127a00bc10a8655057a016c0d580070d1a191200dc39d058e11641b5801a806305f40f380ec804f015c018802303ce0d14076833f0a420c340138321002600340bf802f00b606a40f3833f064200340178933052a094c4e0839f055e24f4324893901c21a3402580070379009e0f3868700c60174017800b004a06a41d6803f0cb2151c1cc81390c02009a02bc60f0b060e7c01281e7005e1a7c19f4031806200941f8802e80630eb426584d109b216940f3833e804f126c1e489128047027c0634007800e185a00cc34500ca0d0a003c3cb01aa176c29c81e7004e00c40118151005e016c02c805d000e11b420b83f10a42079c017805b00b211b428c8081042a0544003807b00ae006415c823f04860a340c181710d1e13541d682af0146030c17484210db623ea011c1e7004e00c41e5800b001200340128023075e18ac27c83ad0382))) (q (q (ReplayFast.packedGroup 5 0x12e4347841d115500a602a8379000a01c200fc001030a005c04a800300520b24451401980760e341848093071a00c41c98041007200ac000805f099601e404082fd009a0064187801e8083019c042805f0a3a1ab201cc17d011a00e200fc077003e03941c985650082233a00fc011002e00c400f80770122026c086804711a601241b38099082e02f40938832813712cc46f40918076004403b84bd01210266008885710a20d9c20b8127076a208a048c8a511560d9c0868049082e213409380bd104d01de00f83b1002100ae2b881930b8e01e43758056803f005c00f802b00750106040896c806301b4044402b8612232a00fc8a3002e12f446588cd00da12ca00bc011003e0e3401d8017005e028446088a105ce12f403b401f8b1a0044018801f005e00ac1b0803a8063044c079402b80560ec4461401f8022230405085590075004600f80750112015c28e8011006211e40fb803a8063007c044806d004b01d402b809b00fe043c2c6809c8023004403f80908023007c0448473000201d402b851f0a3a01b404c88a900220654438401f8d2a12cc05188c90aae23643db80a50062147429080570996133403c802505b2007c45d4031806215c43db804100ae132c2668079004a22ec27e801e814b019c01440418a3e15c401880410ade0112051c8d90146026c1af819e81470c0c175407791b602844634047808e12e200cc3930aca03944b68018803f08d400f4015805a01da007c4070d1d000e0018014800f001c00740438006010a04fc0030199027600181f88137000c0e74099842e003a04bc00301fd021e0018086812b045c00740938006087a048c00313c9023e001848e811724dc0074089924a003a042c50f001d020e283800e80fb1404007407b8a4a003a03cc4ef001d01d6276800e80e70f54007407180061b4a037c003029901b6245800e80d3000c10d4067891a003a032c505001d0186284800e80bf143400740578a16003a02ac0030db1014e281800e80a3000c12c404f81ce003a020c00300e90046008817c80770104429803b11aa02f405f882d04a6205201dc00f07aa01042c28035006e20540048059016200ea020c00f0f6a013c195805107ae0102028c003001e0cac4e081e7029a0a9c252811901fe046c068848b02ad013e4e080af0656205441680bb11aa0c2c46b4041801e235408b8041102a269c41680bd1382214a020c0bf0176214c057882c8037153c00d403f803a0ea400783d5009500e60018043013500c6001817d011a010c10d886a804f0f4c007401f800619d200dc159001d000e007800307aa006c00f851b0072003c00f801b0006) (ReplayFast.packedGroup 4 0x1e00080270881000628e8001000a02da000c00100f6001c005805500e20f141bc88f301ca00fc20388f88017000403d800704221a0c34783c506f223cc04988b6800301f4000400980ca0002003c0530001000e0288001801200040f380070006173c01089b88007000c0f380070012025c3918060801300040398584800f000c000806f00e616342c28037006a0f84025805900ba0024006803b0a6603bc00a8359067d000e01380018002006c347800500320de434140018002006c00840018002002c001807b0116015c26480130076027c034849300d6001a009c00b00020284017807f00660adc46040038d1e000c000400b804a0002001c087005a00ea000c00100ea0224036805700f6005a000c6950006021402f851d09921174001805f00f2021428f851d007202a400081850ccd000e00980670072002c00081850006016c333807900ae147428f81048027007c005c00300c600a400588a90322004c17684ad069d002e001806300520644009800b03fe0bb42568313007612f44668833076a236a014c57100f2025402b80170a3e147403380450071000e001802b0326171c03c809500be010c434808d00ce005a001c001030a00a402f8079000622b2014c001030a007c333809500220c2401d8303005208444518469115e)) (q (ReplayFast.packedGroup 1 0x13c00e868f080e1a4c34784df027e1a0a003c55906560024003868e8013106c195816d0012012c1138023001a002c42f400d8836003a005c41b011d) (ReplayFast.packedGroup 0 0x38001000601cc01e40038002000c03c800700e6020c1578007000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15878 : (runProg 6 (evenMask 217) (s15878,get4 s15878 0) p15878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h56 h63 h64 h68 h76 h84 h90 h98 h106 h107 h110 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u12 := (R (R (R (R (R Z4798 u26 26) u63 63) u76 76) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z5389 u26 26) u63 63) u90 90) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z5414 u26 26) u63 63) u90 90) u117 117) u127 127)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s15878 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6988,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1175 71),(R u62 Z2364 62),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z7578 u28 28),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R u126 Z1542 126),Z2661,(R (R Z5366 u26 26) u90 90)⟩,⟨(R Z704 u110 110),(R u68 Z1853 68),Z3115,(R (R Z5852 u63 63) u127 127)⟩,⟨(R (R Z914 u84 84) u90 90),Z2058,Z3635,Z6404⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7189,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1234 u84 84) u120 120),Z2463,Z5004⟩,⟨⟨Z436,(R (R Z7689 u28 28) u98 98),Z436,Z436⟩,Z1606,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5430 u63 63) u127 127)⟩,⟨(R u71 Z745 71),(R (R Z1923 u69 69) u117 117),(R u126 Z3208 126),Z6076⟩,⟨Z1051,(R u121 (R u106 Z2119 106) 121),Z3735,Z6480⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7297 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1372,(R Z2506 u110 110),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R Z7741 u28 28) u98 98),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,(R u1 Z1666 1),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z5565 u63 63) u127 127)⟩,⟨Z794,(R Z1974 u110 110),Z3376,Z6200⟩,⟨Z1105,Z2242,Z3823,Z6580⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7491 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z2610 u98 98) u122 122),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R Z647 u69 69),(R (R Z7768 u28 28) u52 52),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1794,(R u57 Z3020 57),Z5655⟩,⟨(R u65 Z843 65),(R u71 Z2012 71),Z3512,Z6300⟩,⟨(R u7 Z1137 7),Z2308,Z3868,Z6688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7031,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 (R u20 Z1189 20) 56),(R Z2425 u63 63),Z4953⟩,⟨⟨Z387,(R Z7591 u28 28),Z387,Z387⟩,Z1574,Z2695,(R (R Z5397 u26 26) u90 90)⟩,⟨(R u7 Z713 7),(R u68 Z1863 68),(R Z3119 u122 122),Z5910⟩,⟨Z958,Z2071,Z3658,Z6424⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7241,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1276 121),(R Z2480 u64 64),Z5030⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7693 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z2816 126),(R (R Z5463 u63 63) u127 127)⟩,⟨(R u71 Z751 71),Z1928,(R u126 Z3306 126),Z6108⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z3756,Z6508⟩⟩,⟨⟨⟨Z291,(R Z7413 u28 28),Z291,Z291⟩,Z1385,(R u121 Z2535 121),Z5214⟩,⟨⟨Z618,(R Z7750 u28 28),Z618,Z618⟩,(R u65 Z1700 65),(R u121 Z2955 121),(R (R Z5580 u63 63) u127 127)⟩,⟨(R Z805 u76 76),(R u7 Z1981 7),Z3384,Z6224⟩,⟨Z1112,(R u43 (R u12 Z2251 12) 43),Z3830,Z6600⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7512 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1469 u30 30) u61 61),Z2632,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z652,Z7820,Z652,Z652⟩,(R (R Z1815 u67 67) u107 107),(R u57 Z3033 57),Z5725⟩,⟨(R u65 Z851 65),(R u71 Z2019 71),Z3531,Z6328⟩,⟨(R u7 Z1146 7),(R Z2318 u61 61),Z3876,Z6914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7072 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 (R u20 Z1200 20) 56),(R Z2449 u107 107),Z4971⟩,⟨⟨(R u65 Z418 65),(R (R Z7595 u28 28) u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1585,(R (R Z2714 u84 84) u120 120),(R (R Z5406 u26 26) u90 90)⟩,⟨(R u7 Z720 7),(R u53 Z1885 53),(R u126 (R u121 Z3156 121) 126),Z6036⟩,⟨(R (R Z967 u67 67) u84 84),(R Z2079 u120 120),Z3689,(R Z6444 u52 52)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z7255 u28 28) u52 52),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,Z1341,Z2490,Z5036⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7715,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1649,(R u56 (R u53 Z2828 53) 56),(R (R Z5498 u63 63) u127 127)⟩,⟨(R u12 Z770 12),Z1939,Z3321,Z6148⟩,⟨Z1076,(R u43 Z2194 43),Z3762,Z6532⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7447 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1391,(R u121 Z2548 121),Z5229⟩,⟨⟨(R Z625 u5 5),(R (R Z7757 u28 28) u52 52),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1706 u98 98),(R u121 Z2959 121),Z5601⟩,⟨(R Z810 u76 76),(R u7 Z1990 7),Z3437,Z6244⟩,⟨Z1123,(R u106 Z2279 106),Z3858,Z6644⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7527 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1495,Z2645,(R (R Z5345 u26 26) u90 90)⟩,⟨⟨Z663,Z7843,Z663,Z663⟩,Z1819,(R u121 Z3059 121),Z5817⟩,⟨Z859,Z2030,Z3609,Z6352⟩,⟨(R u71 Z1161 71),(R Z2342 u110 110),(R (R Z4921 u26 26) u90 90),(R Z6949 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7161 u52 52),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1229 u84 84),(R (R Z2453 u107 107) u127 127),Z4991⟩,⟨⟨(R u65 Z427 65),Z7639,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1602 u127 127),(R u53 Z2731 53),Z5420⟩,⟨(R u71 Z736 71),Z1902,(R u126 Z3197 126),Z6052⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z2083,Z3696,(R Z6464 u98 98)⟩⟩,⟨⟨⟨Z247,(R Z7281 u52 52),Z247,Z247⟩,Z1359,(R Z2501 u110 110),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u12 Z547 12),(R Z7730 u52 52),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1656,(R (R Z2876 u120 120) u127 127),(R (R Z5520 u63 63) u127 127)⟩,⟨(R u12 Z777 12),Z1960,Z3337,Z6184⟩,⟨Z1088,(R u43 Z2206 43),Z3789,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7451 u28 28) u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z2582 u52 52) u54 54),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z635,(R (R Z7764 u28 28) u52 52),Z635,Z635⟩,(R Z1734 u42 42),(R u121 Z2963 121),(R (R Z5637 u63 63) u127 127)⟩,⟨(R u1 Z823 1),(R u7 Z1996 7),Z3469,Z6276⟩,⟨Z1127,(R (R Z2293 u76 76) u107 107),Z3862,Z6660⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7550 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1530 126),Z2652,(R (R Z5355 u26 26) u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z7849 u52 52),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1839 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5831 u63 63) u127 127)⟩,⟨Z909,(R u56 Z2044 56),Z3616,Z6380⟩,⟨(R u71 Z1169 71),(R u62 Z2351 62),Z4930,(R Z6972 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6990 u52 52),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1177,(R u62 Z2368 62),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u71 Z368 71),(R Z7588 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u126 Z1546 126),Z2663,(R (R (R (R Z5372 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z705,(R u68 Z1854 68),Z3116,(R (R Z5862 u63 63) u127 127)⟩,⟨(R (R Z916 u84 84) u90 90),Z2061,Z3641,Z6408⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7192 u28 28),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1235,Z2472,Z5005⟩,⟨⟨Z440,(R Z7690 u28 28),Z440,Z440⟩,Z1614,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5442 u63 63) u127 127)⟩,⟨(R u71 Z746 71),Z1924,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6080⟩,⟨Z1054,(R u121 Z2126 121),Z3737,Z6484⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z7322 u28 28),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1374,(R u57 Z2509 57),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R Z7745 u28 28) u98 98),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,(R u1 Z1672 1),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z5566⟩,⟨Z799,(R (R Z1975 u98 98) u110 110),Z3378,Z6208⟩,⟨Z1106,(R u43 Z2248 43),Z3826,Z6584⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7502 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1447,(R (R Z2611 u98 98) u122 122),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R Z649 u69 69),(R Z7800 u98 98),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1797,(R u57 (R u43 Z3021 43) 57),(R (R Z5662 u63 63) u127 127)⟩,⟨(R u65 Z845 65),(R u71 Z2013 71),Z3519,Z6304⟩,⟨(R u7 Z1139 7),Z2310,Z3873,Z6708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7051 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1193 20),Z2429,Z4961⟩,⟨⟨(R u1 Z392 1),(R Z7592 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1579 u63 63),Z2700,(R (R Z5398 u26 26) u90 90)⟩,⟨(R u7 Z714 7),(R u68 Z1864 68),(R Z3120 u122 122),Z5918⟩,⟨Z961,Z2074,Z3663,Z6428⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7245,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1277 121),Z2486,Z5031⟩,⟨⟨Z493,(R Z7694 u28 28),Z493,Z493⟩,Z1637,(R u126 Z2818 126),Z5483⟩,⟨Z754,Z1931,(R (R Z3315 u120 120) u127 127),Z6112⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),Z3758,Z6512⟩⟩,⟨⟨⟨Z292,(R Z7421 u52 52),Z292,Z292⟩,Z1388,(R u121 Z2541 121),Z5222⟩,⟨⟨(R Z620 u5 5),(R (R Z7752 u28 28) u52 52),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u65 Z1701 65),(R u121 Z2956 121),(R (R Z5586 u63 63) u127 127)⟩,⟨(R Z806 u76 76),(R u7 Z1984 7),Z3385,(R Z6228 u52 52)⟩,⟨Z1115,(R u43 (R u12 Z2252 12) 43),Z3833,(R Z6628 u98 98)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7518,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1485,(R Z2634 u52 52),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨Z653,Z7822,Z653,Z653⟩,(R (R Z1816 u67 67) u107 107),(R u57 (R u43 Z3034 43) 57),(R (R Z5731 u63 63) u127 127)⟩,⟨(R u65 Z853 65),(R u71 Z2021 71),Z3572,Z6332⟩,⟨(R u7 Z1148 7),(R Z2320 u61 61),Z3877,(R Z6915 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7097 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u56 (R u20 Z1201 20) 56),(R (R Z2450 u107 107) u127 127),Z4980⟩,⟨⟨(R u65 Z421 65),(R Z7596 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1590,(R (R Z2715 u84 84) u120 120),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R u7 Z722 7),(R u53 Z1888 53),(R u126 (R u121 Z3157 121) 126),Z6040⟩,⟨(R (R Z968 u67 67) u84 84),(R Z2080 u120 120),Z3690,Z6448⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z7256 u28 28),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,Z1352,Z2497,Z5040⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z7725 u52 52),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1653,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5502 u63 63) u127 127)⟩,⟨(R u12 Z771 12),(R Z1945 u54 54),Z3326,Z6160⟩,⟨Z1077,(R u43 Z2196 43),Z3763,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7448 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1392,(R Z2556 u117 117),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z626,(R Z7758 u28 28),Z626,Z626⟩,Z1713,(R u121 Z2960 121),(R (R Z5607 u63 63) u127 127)⟩,⟨Z811,(R u7 Z1992 7),Z3441,Z6248⟩,⟨Z1124,(R u106 Z2280 106),Z3859,(R Z6648 u52 52)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7528 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1496,Z2646,(R (R Z5346 u26 26) u90 90)⟩,⟨⟨Z679,(R Z7844 u52 52),Z679,Z679⟩,Z1820,(R (R Z3069 u107 107) u127 127),Z5821⟩,⟨Z864,(R u56 Z2036 56),Z3610,Z6356⟩,⟨(R u71 Z1163 71),(R Z2344 u110 110),Z4923,Z6955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7170 u52 52),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1230 u84 84) u120 120),Z2454,Z4994⟩,⟨⟨(R u65 Z428 65),(R Z7641 u52 52),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1603 u127 127),(R u53 Z2732 53),Z5423⟩,⟨(R u71 Z739 71),(R (R Z1920 u69 69) u117 117),(R u126 Z3199 126),Z6056⟩,⟨Z1023,(R u57 (R u43 Z2095 43) 57),Z3716,Z6468⟩⟩,⟨⟨⟨Z267,(R Z7285 u52 52),Z267,Z267⟩,Z1360,(R Z2502 u110 110),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R u12 Z550 12),(R Z7737 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1657,(R (R Z2877 u117 117) u127 127),Z5534⟩,⟨Z782,Z1966,Z3372,Z6188⟩,⟨(R (R Z1098 u30 30) u54 54),(R u43 Z2207 43),Z3801,(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7475,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1443 u76 76) u90 90),Z2599,Z5260⟩,⟨⟨Z641,(R Z7765 u28 28),Z641,Z641⟩,Z1765,(R (R u121 Z2964 121) u122 122),(R (R Z5642 u63 63) u127 127)⟩,⟨(R u1 Z825 1),(R u7 Z1997 7),Z3472,Z6284⟩,⟨Z1128,Z2295,Z3863,Z6664⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7559 u52 52),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1535 126),Z2655,(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R Z701 u110 110),(R Z7852 u52 52),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1849,(R (R Z3094 u28 28) u64 64),(R (R Z5837 u63 63) u127 127)⟩,⟨(R (R Z911 u84 84) u90 90),(R u56 Z2047 56),Z3619,Z6384⟩,⟨(R u71 Z1171 71),(R u62 Z2356 62),(R (R Z4939 u26 26) u90 90),Z6978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6999 u28 28) u52 52),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1182,Z2401,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u71 Z369 71),(R (R Z7589 u28 28) u98 98),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1553,Z2665,(R (R Z5390 u26 26) u90 90)⟩,⟨(R u7 Z707 7),Z1861,Z3117,(R (R Z5868 u63 63) u127 127)⟩,⟨(R u20 Z926 20),Z2067,Z3645,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7217 u28 28),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u57 Z1248 57),(R Z2475 u64 64),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u106 Z473 106),(R Z7691 u28 28),(R u106 Z473 106),(R u106 Z473 106)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u53 Z2744 53) u54 54) u61 61),Z5457⟩,⟨(R u71 Z748 71),Z1925,(R u126 Z3302 126),Z6092⟩,⟨Z1060,(R u121 Z2128 121),Z3739,Z6492⟩⟩,⟨⟨⟨Z288,(R Z7401 u28 28),Z288,Z288⟩,Z1375,(R u57 (R u53 Z2512 53) 57),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z599,(R (R (R Z7746 u28 28) u52 52) u98 98),Z599,Z599⟩,(R u1 Z1674 1),(R (R u57 Z2948 57) u61 61),(R (R Z5571 u63 63) u127 127)⟩,⟨Z800,(R (R Z1976 u98 98) u110 110),Z3380,Z6212⟩,⟨Z1108,(R u43 (R u12 Z2249 12) 43),Z3828,Z6592⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7508,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1461,(R (R Z2612 u98 98) u122 122),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),(R Z7812 u98 98),(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1813 u67 67) u107 107),(R u57 Z3022 57),(R (R Z5701 u63 63) u127 127)⟩,⟨(R u65 Z847 65),(R u71 Z2016 71),Z3524,Z6308⟩,⟨(R u7 Z1141 7),Z2313,Z3874,(R Z6712 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7058 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 (R u20 Z1195 20) 56),Z2431,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z7593 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1580,Z2706,(R (R Z5401 u26 26) u90 90)⟩,⟨(R u7 Z716 7),Z1871,(R Z3121 u122 122),Z5930⟩,⟨(R (R Z964 u67 67) u84 84),(R Z2077 u120 120),Z3665,Z6432⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7252 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1279 121),Z2487,Z5034⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z7695 u28 28) u52 52),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,Z1638,(R (R Z2821 u117 117) u120 120),(R (R Z5487 u63 63) u127 127)⟩,⟨Z758,Z1935,Z3318,Z6124⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z3759,Z6516⟩⟩,⟨⟨⟨Z293,(R Z7434 u28 28),Z293,Z293⟩,Z1389,(R u121 Z2542 121),Z5224⟩,⟨⟨(R Z621 u5 5),(R Z7753 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1703 65),(R u121 Z2957 121),Z5587⟩,⟨(R Z807 u76 76),(R u7 Z1986 7),Z3386,Z6232⟩,⟨Z1119,Z2259,Z3835,Z6632⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7520 u52 52),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1487,(R Z2635 u52 52),(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨Z654,Z7834,Z654,Z654⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z3046 121),(R (R Z5737 u63 63) u127 127)⟩,⟨(R u65 Z854 65),(R u71 Z2022 71),Z3589,Z6340⟩,⟨(R u7 Z1149 7),Z2332,Z3878,(R Z6922 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7132 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1210,(R Z2451 u127 127),Z4983⟩,⟨⟨(R u65 Z422 65),(R Z7625 u52 52),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1591,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R u7 Z725 7),(R Z1893 u5 5),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),Z6044⟩,⟨(R u20 Z971 20),(R Z2081 u120 120),Z3691,Z6452⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z7269 u98 98),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,Z1353,Z2498,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z7727,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1654,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5508 u63 63) u127 127)⟩,⟨Z774,(R Z1948 u54 54),Z3333,Z6168⟩,⟨Z1079,(R u43 Z2198 43),Z3776,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7449 u28 28),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1393,Z2560,Z5239⟩,⟨⟨Z628,(R Z7759 u28 28),Z628,Z628⟩,Z1724,(R u121 Z2961 121),Z5625⟩,⟨(R u1 Z814 1),(R u7 Z1993 7),Z3443,Z6252⟩,⟨Z1125,(R u106 Z2282 106),Z3860,Z6652⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z7529 u28 28) u52 52),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,Z1497,Z2647,(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨Z683,(R Z7846 u52 52),Z683,Z683⟩,Z1823,Z3071,(R (R Z5822 u63 63) u127 127)⟩,⟨(R u20 Z877 20),(R u56 Z2038 56),Z3611,Z6360⟩,⟨(R u71 Z1165 71),(R Z2345 u110 110),Z4926,(R Z6957 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7175,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1231 u84 84) u120 120),Z2459,Z4995⟩,⟨⟨(R u65 Z430 65),(R (R Z7650 u28 28) u52 52),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1604 u127 127),(R u53 Z2735 53),Z5424⟩,⟨(R u71 Z740 71),(R (R Z1921 u69 69) u117 117),(R u126 Z3201 126),Z6060⟩,⟨(R u53 Z1032 53),(R u121 (R u106 Z2115 106) 121),Z3718,Z6472⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7290 u52 52),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1364 u28 28),(R Z2503 u110 110),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u12 Z553 12),(R Z7738 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1658,(R u56 Z2888 56),Z5559⟩,⟨Z787,(R (R Z1971 u98 98) u110 110),Z3373,Z6192⟩,⟨(R (R Z1102 u30 30) u54 54),(R u43 Z2210 43),Z3803,(R Z6572 u98 98)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7476,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z2607 u98 98) u122 122),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z644,(R (R Z7766 u28 28) u52 52),Z644,Z644⟩,(R u43 Z1773 43),(R u62 (R u57 Z2966 57) 62),(R (R Z5646 u63 63) u127 127)⟩,⟨(R u1 Z827 1),(R u71 Z2007 71),Z3501,Z6292⟩,⟨(R u7 Z1132 7),Z2299,Z3864,Z6672⟩⟩,⟨⟨⟨(R u71 (R u68 Z365 68) 71),Z7561,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,(R u126 Z1536 126),Z2658,(R (R (R (R Z5362 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R Z702 u110 110),(R u68 Z1851 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5842 u63 63) u127 127)⟩,⟨(R (R Z912 u84 84) u90 90),Z2052,Z3620,Z6392⟩,⟨(R u71 Z1172 71),(R u62 Z2358 62),(R (R Z4941 u26 26) u90 90),(R Z6980 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z7019,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1184,(R u43 Z2402 43),(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z370 71),(R Z7590 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1554,Z2694,(R (R (R (R Z5396 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R u7 Z710 7),(R u68 Z1862 68),(R Z3118 u122 122),Z5902⟩,⟨(R Z943 u3 3),Z2069,Z3649,Z6416⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7238 u28 28),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u121 Z1274 121),(R Z2477 u64 64),Z5029⟩,⟨⟨(R u106 Z484 106),(R Z7692 u28 28),(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z2815 126),Z5459⟩,⟨(R u71 Z749 71),Z1926,(R u126 Z3303 126),Z6100⟩,⟨(R Z1070 u69 69),(R u106 Z2166 106),Z3754,Z6500⟩⟩,⟨⟨⟨Z289,(R Z7409 u52 52),Z289,Z289⟩,Z1379,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨Z609,(R (R Z7747 u28 28) u98 98),Z609,Z609⟩,(R u65 Z1698 65),(R u121 Z2954 121),(R (R Z5576 u63 63) u127 127)⟩,⟨Z804,Z1977,Z3382,Z6216⟩,⟨Z1109,(R u43 Z2250 43),Z3829,(R Z6596 u52 52)⟩⟩,⟨⟨⟨Z334,(R Z7510 u52 52),Z334,Z334⟩,Z1464,Z2613,(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R Z651 u69 69),Z7818,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1814 u67 67),(R u57 (R u43 Z3032 43) 57),(R (R Z5707 u63 63) u127 127)⟩,⟨(R u65 Z849 65),(R u71 Z2018 71),Z3528,Z6316⟩,⟨(R u7 Z1143 7),(R Z2316 u61 61),Z3875,(R Z6891 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7066 u52 52),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1197 56),(R (R Z2448 u107 107) u127 127),Z4968⟩,⟨⟨(R u65 Z415 65),(R Z7594 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1584,(R Z2713 u120 120),(R (R (R (R Z5402 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R u7 Z719 7),(R u53 Z1879 53),(R Z3123 u122 122),Z6032⟩,⟨(R (R Z966 u67 67) u84 84),Z2078,Z3672,Z6440⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z7253 u28 28),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,(R u121 Z1280 121),Z2489,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z7696 u28 28),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1640,(R u56 (R u53 Z2826 53) 56),Z5489⟩,⟨(R u12 Z765 12),Z1937,Z3319,Z6136⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z3760,Z6524⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7442 u52 52),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1390,(R u121 Z2547 121),Z5227⟩,⟨⟨(R Z623 u5 5),(R Z7756 u28 28),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u65 Z1704 65),(R u121 Z2958 121),Z5600⟩,⟨(R Z809 u76 76),(R u7 Z1987 7),Z3388,Z6236⟩,⟨Z1121,(R u12 Z2261 12),Z3854,Z6636⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7526 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1490,Z2644,(R (R Z5341 u26 26) u90 90)⟩,⟨⟨Z657,Z7837,Z657,Z657⟩,Z1818,(R u121 Z3048 121),(R (R Z5746 u63 63) u127 127)⟩,⟨(R u65 Z856 65),(R u71 Z2023 71),Z3608,Z6348⟩,⟨(R u71 Z1158 71),Z2336,Z3881,(R Z6936 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7135 u28 28) u52 52),Z35,Z35⟩,Z1222,(R (R Z2452 u107 107) u127 127),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z7633 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1601 u127 127),(R (R Z2718 u84 84) u120 120),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R u71 Z733 71),Z1899,(R u126 Z3195 126),Z6048⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z2082 u120 120),Z3692,Z6460⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z7270 u52 52) u98 98),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,Z1358,Z2499,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7728 u52 52),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1655,(R (R (R Z2875 u117 117) u120 120) u127 127),Z5513⟩,⟨(R u12 Z775 12),Z1953,Z3335,Z6180⟩,⟨Z1082,(R u43 Z2200 43),Z3784,(R Z6556 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7450 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1427,(R (R Z2581 u52 52) u54 54),Z5245⟩,⟨⟨Z631,(R (R Z7761 u28 28) u52 52),Z631,Z631⟩,Z1725,(R u121 Z2962 121),(R (R Z5631 u63 63) u127 127)⟩,⟨(R u1 Z817 1),(R u7 Z1995 7),Z3447,Z6260⟩,⟨Z1126,Z2285,Z3861,Z6656⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z7544 u52 52) u98 98),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1498,Z2649,(R (R Z5352 u26 26) u90 90)⟩,⟨⟨Z689,Z7847,Z689,Z689⟩,Z1829,(R (R Z3092 u52 52) u64 64),(R (R Z5827 u63 63) u127 127)⟩,⟨Z897,(R u56 Z2042 56),Z3613,Z6368⟩,⟨(R u71 Z1167 71),(R Z2346 u110 110),Z4929,(R Z6961 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7186 u52 52),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1233 u84 84) u120 120),Z2461,(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u65 Z431 65),Z7679,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1605 u127 127),(R u53 Z2738 53),Z5426⟩,⟨(R u71 Z742 71),(R (R Z1922 u69 69) u117 117),(R u126 Z3203 126),Z6068⟩,⟨(R Z1044 u5 5),(R u121 (R u106 Z2117 106) 121),Z3733,Z6476⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7294,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1368,(R Z2504 u110 110),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R u12 Z559 12),(R (R Z7739 u28 28) u52 52),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u1 Z1663 1),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z5561⟩,⟨Z788,(R (R Z1972 u98 98) u110 110),Z3375,(R Z6196 u28 28)⟩,⟨Z1103,(R u43 Z2212 43),Z3806,Z6576⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7486 u52 52),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1445 u76 76) u84 84),(R Z2608 u122 122),Z5292⟩,⟨⟨(R Z646 u69 69),(R Z7767 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1788 u3 3),(R u62 (R u57 Z2970 57) 62),(R (R Z5652 u63 63) u127 127)⟩,⟨(R u65 Z840 65),(R u71 Z2010 71),Z3505,Z6296⟩,⟨(R u7 Z1135 7),Z2304,Z3866,Z6680⟩⟩,⟨⟨⟨(R u71 (R u68 Z366 68) 71),(R Z7568 u28 28),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R u126 Z1541 126),Z2660,(R (R Z5365 u26 26) u90 90)⟩,⟨(R Z703 u110 110),Z1852,Z3114,(R (R Z5846 u63 63) u127 127)⟩,⟨(R Z913 u84 84),Z2057,Z3633,Z6400⟩,⟨(R u71 Z1174 71),(R u62 Z2362 62),(R (R Z4944 u26 26) u90 90),(R Z6982 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15878 ok15878)
