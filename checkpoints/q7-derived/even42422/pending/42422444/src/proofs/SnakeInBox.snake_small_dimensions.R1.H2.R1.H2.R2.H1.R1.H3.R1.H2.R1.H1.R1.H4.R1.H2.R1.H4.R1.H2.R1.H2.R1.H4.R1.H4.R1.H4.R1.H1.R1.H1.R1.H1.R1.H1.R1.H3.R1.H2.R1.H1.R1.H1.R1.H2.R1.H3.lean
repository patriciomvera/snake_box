import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33214 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 7969885233938512265236) (lf 90117)) (node (lf 12013887651) (lf 136347495776267) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 9150611981338590085174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288167125515646877738) (lf 134701181108260) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 900799099506311300) (lf 1035913685531148316) (lf 792718203792261146) (lf 900799099506311300)) (node (lf 59926403915789) (lf 1008892085552283676) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151123) (lf 8412697187890150195264) (lf 5839151123) (lf 5839151123)) (node (lf 2023655) (lf 7969660047360073564168) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 1008906378532012043) (lf 882806693175001126) (lf 10134659219)) (node (lf 3691405347) (lf 1026915279752052780) (lf 3691405347) (lf 3691405347)) (node (lf 1117015867454554312) (lf 1008922871206690900) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195157) (lf 7305703361494888349704) (lf 3195157) (lf 3195157))) (node (node (lf 981871590655615114) (lf 14227767307) (lf 999917871512141912) (lf 981871590655615114)) (node (lf 1581121) (lf 125351037157428) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1103512759717183496) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 765688905285763084) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 3424633) (lf 855766396733489174) (lf 1138823)) (node (lf 125355399856260) (lf 1008892084880834588) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 1035937872303685690) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958095) (lf 134702523875376) (lf 1958095) (lf 1958095))) (node (node (lf 95118293082253) (lf 1008900880973791243) (lf 891803990382395424) (lf 95118293082253)) (node (lf 103915460010125) (lf 819749694074175532) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995510293) (lf 954873079279550536) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007725) (lf 6125012661583527231496) (lf 1007725) (lf 1007725))) (node (node (lf 10182981046450943836164) (lf 116553870163979) (lf 972868785957175334) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 900819985864507444) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 1026940568519524438) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 7453340364479616499720) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 868359) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 134702523645972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408201) (lf 747674510937079820) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 85770966892555) (lf 792716004769005590) (lf 1409392645)) (node (lf 2617548809) (lf 864776896133988380) (lf 2617548809) (lf 2617548809)) (node (lf 119860392116362) (lf 7114244154) (lf 119860392116362) (lf 119860392116362)) (node (lf 811091) (lf 1103490773510832196) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 116553870114827) (lf 6494001601647080685604) (lf 1187979)) (node (lf 7449468967) (lf 94565114003500) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 9150611991234194735176) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510599358) (lf 74773770272776) (lf 16510599358) (lf 16510599358))) (node (node (lf 10671546515) (lf 136348770959418) (lf 891809490222497840) (lf 10671546515)) (node (lf 12953526455) (lf 7114014772) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 8486529214475047567450) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 1071931485487693832) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 1117009264881107028) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 8486403093894271664182) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 134700241584150) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 8781559983183671934988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7231862348606289805445) (lf 864776894657298443) (lf 891797393312579610) (lf 7231862348606289805445)) (node (lf 58827831861283) (lf 136349911810076) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 9150485886046581620800) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 630578716770140168) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 100064618299446) (lf 101166076461092) (lf 1140957193)) (node (lf 4362477613) (lf 900814490588217388) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882121) (lf 16643981398) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529))) (node (node (lf 118757323341960) (lf 13422878792) (lf 130854232637544) (lf 118757323341960)) (node (lf 35738356244527) (lf 1117002666804314164) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 1103464381204840456) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884652048) (lf 1035947770123173978) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276696404100) (lf 9150539923744552026166) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273498697) (lf 134703730999328) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 101165002129428) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 999880488116797460) (lf 155655)) (node (lf 3557072931) (lf 774704903586414620) (lf 3557072931) (lf 3557072931)) (node (lf 48933166964805) (lf 900825483422728250) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 134702523793446) (lf 7315742765) (lf 7315742765))) (node (node (lf 352267) (lf 94567328546860) (lf 101165405372442) (lf 352267)) (node (lf 11068532857727317475340) (lf 9150611967044938924060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 1116998268758081600) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 675614713043927048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403111059) (lf 100064887128118) (lf 999900283486847014) (lf 10403111059)) (node (lf 100067571941522) (lf 8265123224305089069100) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909905947) (lf 1117009263874195540) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 792708308187611144) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 14630838362) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 1117012562409111604) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 1103473177566429196) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 891789696731185164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3539321) (lf 6272631657866327261206) (lf 1204363)) (node (lf 6912663591) (lf 7379517370382741323804) (lf 6912663591) (lf 6912663591)) (node (lf 13490495625) (lf 704570) (lf 13490495625) (lf 13490495625)) (node (lf 16040960177) (lf 1103503966308384816) (lf 16040960177) (lf 16040960177))) (node (node (lf 774698310208405636) (lf 1116987274916986924) (lf 882802288551657504) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 7822239236948668891180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400518164) (lf 1035937872303800392) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007277) (lf 7010456377123196321800) (lf 2007277) (lf 2007277))) (node (node (lf 10537312389) (lf 9328836666) (lf 792726999885283370) (lf 10537312389)) (node (lf 101717107859607) (lf 1008906378532012084) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 1026943867054456918) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 7969876220142187741192) (lf 3178785) (lf 3178785))) (node (node (lf 846763051944411276) (lf 16644104312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 1116992771199549494) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1103466581167652886) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 765688909446594572) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 9060401163) (lf 7453376400973216923670) (lf 4630683653)) (node (lf 7046750217) (lf 7822320292945868685340) (lf 7046750217) (lf 7046750217)) (node (lf 6375989323) (lf 1026943867054456890) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 1103503967784779846) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 119855827861556) (lf 747687705076613156) (lf 1695889)) (node (lf 12819243183) (lf 7822284272944942678060) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 14227783764) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 828752500516749320) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 12886040640) (lf 891817192172601406) (lf 819742003734659206)) (node (lf 136352328261814) (lf 954868679756480564) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 9150621008329054142554) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375405) (lf 6051198665889813790732) (lf 3375405) (lf 3375405))) (node (node (lf 86441664369572614550798358) (lf 123154362794070) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11953940559313576148996) (lf 12214517814) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118569510) (lf 1103473178505953306) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277145) (lf 6051225691885624573972) (lf 3277145) (lf 3277145)))) (node (node (node (lf 319495) (lf 10469212171) (lf 6493992588950267789338) (lf 319495)) (node (lf 96218878664867) (lf 8486457122796149047324) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695945) (lf 123158187999296) (lf 1695945) (lf 1695945)) (node (lf 2007269) (lf 7010393326728413020168) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 12214919222) (lf 1071946878650482724) (lf 3288604689)) (node (lf 11879702701) (lf 119858310889516) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 14630600794) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 747672311913824264) (lf 3178765) (lf 3178765))) (node (node (lf 118759605043336) (lf 109960491614280) (lf 972881980096708670) (lf 118759605043336)) (node (lf 34638576148511) (lf 15033172020) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348696) (lf 1103472077786349576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359035) (lf 7231799293808627335180) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 1035951068926492768) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1035927976699150390) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274569) (lf 16442523680) (lf 7047274569) (lf 7047274569)) (node (lf 3539297) (lf 909808493555613716) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 6272586621870053474326) (lf 286739)) (node (lf 6778429477) (lf 9150359765465805717532) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964745) (lf 1035933474257109050) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 1103492970520854566) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 11543830572) (lf 747687700647411744) (lf 1400971)) (node (lf 95119232770189) (lf 864785690750517292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 123158724870216) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 6493929528659879837704) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 105557411708939) (lf 855775195645329446) (lf 14161240211)) (node (lf 1387172460461588500) (lf 8412724198492798189612) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357895706) (lf 8412724220483030745172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 891813890416492552) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 15033171979) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 1035953265466703924) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 1103489670241091596) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 7969732107153134878732) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3391869) (lf 7305658333195195957270) (lf 1597587)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 15435874362) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 134703731900490) (lf 974965) (lf 974965))) (node (node (lf 253969) (lf 105562176487476) (lf 12348882976) (lf 253969)) (node (lf 3288719403) (lf 819749697295401004) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 981894677043822664) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941693) (lf 738665108095631368) (lf 1941693) (lf 1941693))) (node (node (lf 954848892909928580) (lf 125351036928011) (lf 972870984980430890) (lf 954848892909928580)) (node (lf 135802505322663) (lf 105557411708980) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 1035953265466703958) (lf 6510321693) (lf 6510321693)) (node (lf 3293473) (lf 7969885227341442498568) (lf 3293473) (lf 3293473))) (node (node (lf 8117414155484147122316) (lf 116554004594699) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 864791189785149494) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 747680009770287126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277139) (lf 972878683977744396) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074084997) (lf 85770967089180) (lf 999881587628425238) (lf 11074084997)) (node (lf 7046832137) (lf 9150485866255372320796) (lf 7046832137) (lf 7046832137)) (node (lf 7449862223) (lf 136347495776314) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 134703731245130) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 125353386082356) (lf 7969759141945038684196) (lf 1302663)) (node (lf 16040452267) (lf 9150449846254446313516) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 126458065109076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 7969732104954111623176) (lf 3293443) (lf 3293443))) (node (node (lf 12416376969) (lf 981890280943468608) (lf 107764488405060) (lf 12416376969)) (node (lf 11585104751532957843482) (lf 1035933474257109044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913148743045081579550) (lf 9150612004428334268512) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 828743704692031500) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 126452897726550) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 126456051843126) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 134700510019610) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 7010456383720266088468) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 7305658335394219212826) (lf 1368199)) (node (lf 95668988559498) (lf 1008892084881113116) (lf 95668988559498) (lf 95668988559498)) (node (lf 1646737) (lf 136352327729216) (lf 1646737) (lf 1646737)) (node (lf 8121147479) (lf 7969624018563054534664) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 954863185889493046) (lf 828759099599880230) (lf 11879456905)) (node (lf 11879686289) (lf 11543593004) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 15033253984) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 7010528434717234380808) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 1026930675263766600) (lf 8191327254005001420868) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 16643981364) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401323098144) (lf 134702523547656) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3506491) (lf 828747003226963980) (lf 3506491) (lf 3506491))) (node (node (lf 6644097059) (lf 1035953267949748324) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 981884781439172662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1103478676735262756) (lf 8121032777) (lf 8121032777)) (node (lf 3457381) (lf 7010510426915794632724) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 7305604289999667413014) (lf 1138821)) (node (lf 125905692565637) (lf 10469408796) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 954873077803057210) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 1103478677137915946) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 954857684640038923) (lf 765703198936973344) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1008900880973856812) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 136352864600136) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 8191029983444245594120) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801122323) (lf 1105978) (lf 8191246172719034187814) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 1035922479409578028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 8486529211176512684116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 101164197412872) (lf 3277083) (lf 3277083))) (node (node (lf 10478164980977407000588) (lf 15301959780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624272048) (lf 12214288438) (lf 106115624272048) (lf 106115624272048)) (node (lf 55531981545509) (lf 134699570495500) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227975) (lf 828753600296828940) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3506557) (lf 828755799991205910) (lf 872488965)) (node (lf 1035927981061849222) (lf 1026906483658801180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 1026937269984591930) (lf 120410416439491) (lf 120410416439491)) (node (lf 974899) (lf 134706147819630) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 1105972) (lf 108858631045152) (lf 385035)) (node (lf 3154468903) (lf 954857684640153644) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 1008916274808094792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577847487) (lf 882780298318970888) (lf 16577847487) (lf 16577847487))) (node (node (lf 10256632915856606773254) (lf 7114014731) (lf 7305793455477668479024) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 119852807700532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1117019159478976598) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 909801898499457032) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 1008922874092453972) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 9150449851752004452406) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1103489670912180246) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 8781532961585907662860) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 819740897712504843) (lf 765696601867157530) (lf 13221601413)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 8265042170506912530496) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 134706147213416) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 9329000500) (lf 7305703376888051138596) (lf 1695903)) (node (lf 8781505959783715651750) (lf 8043681230626878980140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603593) (lf 15033172054) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 6494001586253917896712) (lf 3514795) (lf 3514795))) (node (node (lf 14563844233) (lf 1035933476472012864) (lf 1071965575314260038) (lf 14563844233)) (node (lf 12684992669) (lf 981894675969933364) (lf 12684992669) (lf 12684992669)) (node (lf 15101321423) (lf 9150621013826612281444) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 7453151215494289850380) (lf 3424565) (lf 3424565))) (node (node (lf 53328528777233) (lf 136347495612427) (lf 53328528777233) (lf 53328528777233)) (node (lf 954873085387358340) (lf 8265096208204882935862) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071983720075411622) (lf 16443179040) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 7969687075554907602964) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899086345) (lf 1008892084880637963) (lf 765696606027989018) (lf 4899086345)) (node (lf 24741897609229) (lf 1116978477548617756) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 8486457142587358347328) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 6124985639985762959368) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 981884780365135883) (lf 7969786164642314584102) (lf 1543675923)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 136354743648356) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 765686710423339016) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 109960223342664) (lf 8191327255104513048646) (lf 120407060603027)) (node (lf 12953575583) (lf 1035944469373550644) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 1103492968507588616) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 1117018061242564708) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 1008906379203444790) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930564976683) (lf 1103490771363348516) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539303) (lf 972878684514615316) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 8191246162823429537812) (lf 155653)) (node (lf 15235113123) (lf 136348770959466) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1035927976967716918) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288176132714901618730) (lf 1103512761596231716) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1138699) (lf 1116978478555529244) (lf 855785094605422618) (lf 1138699)) (node (lf 11068262641749675245580) (lf 9150593952646429409308) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102157552558725185994768402) (lf 8486511185782886891584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023607) (lf 8191020976244990836744) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 1008906381418037302) (lf 891813892429758502) (lf 10403094675)) (node (lf 3691405331) (lf 1035922479141011500) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 1026937269984608340) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 7453277314084833198088) (lf 3227925) (lf 3227925))) (node (node (lf 981870491076804746) (lf 14228217940) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356162593) (lf 126450683002932) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 1103463281961631756) (lf 6913024067) (lf 6913024067)) (node (lf 3473729) (lf 101164465258508) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204359) (lf 3449251) (lf 972859988789952534) (lf 1204359)) (node (lf 1026915284114751620) (lf 1026906483658752028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 109958276907066) (lf 14564270279) (lf 14564270279)) (node (lf 1958063) (lf 1103489672657010736) (lf 1958063) (lf 1958063))) (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 972868784883023904) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 7084369473998944649260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632900) (lf 9150539933640156676168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007709) (lf 6272586614173472079880) (lf 1007709) (lf 1007709))) (node (node (lf 10537312403) (lf 116557561364538) (lf 8781623047872106397734) (lf 10537312403)) (node (lf 101717107957911) (lf 12214255668) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 1035947767908483158) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490077) (lf 855758702970912776) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 1106026) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570601027) (lf 1026920777309962294) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 1103489670777962516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457353) (lf 828755799320117260) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 9060171787) (lf 855785094336987158) (lf 2483134469)) (node (lf 7046750245) (lf 8412580074508629049372) (lf 7046750245) (lf 7046750245)) (node (lf 981897982089117834) (lf 136347495612474) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 1103500669115629636) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 9060401204) (lf 828753601907441700) (lf 1187975)) (node (lf 7449600047) (lf 1116987273641410604) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1035937872572366920) (lf 52232775720983) (lf 52232775720983)) (node (lf 15973728446) (lf 6125057697579801018376) (lf 15973728446) (lf 15973728446))) (node (node (lf 12282159251) (lf 900825487650652224) (lf 8191327243009885143088) (lf 12282159251)) (node (lf 136902151184567) (lf 136347495383092) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008927827197329564) (lf 1026940568922259546) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244331) (lf 5534689831825006821388) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 1117009265149542484) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 900819988146356278) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1103512760656707606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 972854492306014220) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 864776899690758172) (lf 909811792090497050) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 954848888681562140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 116561118134336) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 6124949611188743929864) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 100059450884107) (lf 882795693897973796) (lf 2214731789)) (node (lf 35737416605713) (lf 9150485875051465343020) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332425) (lf 123159932829786) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 118759605059732) (lf 13422911560) (lf 7305793463174249873470) (lf 118759605059732)) (node (lf 35738356211759) (lf 14227767348) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 675614719150833672) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 6051207673089068548108) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 119856096428122) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630279) (lf 981884780365398070) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 134704670638112) (lf 7047274597) (lf 7047274597)) (node (lf 3440993) (lf 855765297221861396) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 1071938082557460500) (lf 155659)) (node (lf 55528894275619) (lf 8043555121041219354652) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259987013) (lf 12885426234) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 1103486373450989606) (lf 7315693613) (lf 7315693613))) (node (node (lf 614411) (lf 819749693805658123) (lf 7969849208440028119066) (lf 614411)) (node (lf 11068532859376786243596) (lf 9150620974244193681436) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 116561655005256) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 6051207670890045292552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 1116992772206690358) (lf 101166210678822) (lf 12013723795)) (node (lf 1387172460461703204) (lf 8412697176895033917484) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 8412697198885266473044) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 8781442887394336833544) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 14630469643) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 1026943867054456884) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 1103475376589717516) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 909804095509102604) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3187075) (lf 6493992586751244533782) (lf 1335435)) (node (lf 56628540137507) (lf 100066027552796) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502109321) (lf 14630469690) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958065) (lf 134701986414640) (lf 1958065) (lf 1958065))) (node (node (lf 774704907479523466) (lf 100059182432267) (lf 891809487940616224) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 819749695953223724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 109958277021768) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 7305604282303086018568) (lf 2007261) (lf 2007261))) (node (node (lf 14295474325) (lf 119855827861562) (lf 909828291207708714) (lf 14295474325)) (node (lf 135802102669479) (lf 1026920777309929524) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 1035951066443415638) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 8191237149027105013768) (lf 3211553) (lf 3211553))) (node (node (lf 990878240020267148) (lf 16643981323) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 7379562420672666271798) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 134700240994326) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260747) (lf 7305703363693911605260) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 136348502523915) (lf 8191246163922941165590) (lf 4630814725)) (node (lf 3288637449) (lf 8265042150715703230492) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 1117015860944044090) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 134703462809670) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 119852807651339) (lf 6494019616045590200356) (lf 1302667)) (node (lf 16040468655) (lf 864785692227010604) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 119860995244116) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 7010501413119470108680) (lf 3227907) (lf 3227907))) (node (node (lf 10134659209) (lf 954868683179196480) (lf 104465953521726) (lf 10134659209)) (node (lf 34638576050203) (lf 105558888153140) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 1117012562409242714) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440941) (lf 6124985642184786214924) (lf 3440941) (lf 3440941))) (node (node (lf 10671579287) (lf 123151745466379) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 119858981978166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 765696606900404250) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359067) (lf 6125012668180596998164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 10470121500) (lf 7305649328194964455450) (lf 581639)) (node (lf 783720904639398026) (lf 954848890023739420) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843407) (lf 125357211287616) (lf 1843407) (lf 1843407)) (node (lf 2007253) (lf 7231754255613330292744) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 12214951990) (lf 828755801064947750) (lf 9731940489)) (node (lf 12953460911) (lf 123156845821996) (lf 12953460911) (lf 12953460911)) (node (lf 12691792317210438565960) (lf 136354072559706) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195149) (lf 8781397851398063046664) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 981894678989979720) (lf 7969885260326791331908) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 15301640244) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517664) (lf 1103473177297993736) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391803) (lf 6051225687487578062860) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 1117015861950873696) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 100062672371766) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 134706147213344) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375461) (lf 972858889278324756) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 6493947550754970746902) (lf 548883)) (node (lf 29140078338053) (lf 85765799706652) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 105560230330426) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1103500667102363686) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 11543085067) (lf 765702099425329184) (lf 1663115)) (node (lf 103915460059277) (lf 900814488306352172) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 125357748158536) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437720) (lf 7010438362724686807048) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7748434236364146507923) (lf 109960223064122) (lf 8191237165519779430438) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 8486511196778003169364) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162395) (lf 909828288926007304) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521685) (lf 15033524320) (lf 51129505521685) (lf 51129505521685)) (node (lf 869299194305118384) (lf 1117018059967332404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139264581) (lf 1103490769752735756) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342661) (lf 738667311682322444) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3416479) (lf 747680008495218710) (lf 1597603)) (node (lf 127005875364007) (lf 864776894657544220) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 868410) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 134704671424600) (lf 1007735) (lf 1007735))) (node (node (lf 385041) (lf 105557411659787) (lf 891820483057057824) (lf 385041)) (node (lf 3288719399) (lf 9150404810258172526636) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 9150566955237920948296) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 747672307484590088) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 126452897726522) (lf 972878686393663536) (lf 1237015)) (node (lf 135801968320663) (lf 109955995090996) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 125351439925334) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 8191246156226359771144) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651824268) (lf 981901276059746388) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161600707) (lf 8265006136212335362102) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 1103478675795738646) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375445) (lf 101164465848332) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 85765396856843) (lf 1071939182069088278) (lf 13221568645)) (node (lf 1333122667527847972) (lf 116558702215196) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1695947) (lf 109964048269376) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 134704670769240) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 125351036878859) (lf 765702103586127908) (lf 1433735)) (node (lf 12819226791) (lf 109962706092076) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 14227947604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 738665112659066888) (lf 3318163) (lf 3318163))) (node (node (lf 14563860617) (lf 981890277923356683) (lf 972886383511928902) (lf 14563860617)) (node (lf 11585104749883086422042) (lf 13422362676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 1035951066711900256) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 7010429357724455305228) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 126453166162006) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 12214681654) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 134701180551200) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 7231817312605183361044) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 85770967367708) (lf 6494019610548032061466) (lf 1630343)) (node (lf 1417261) (lf 1026906483659030556) (lf 1417261) (lf 1417261)) (node (lf 1843345) (lf 954868679890862144) (lf 1843345) (lf 1843345)) (node (lf 8121147447) (lf 630578721601978376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187977) (lf 100064618528822) (lf 7010555472807673069606) (lf 1187977)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 15101272277) (lf 136354475212896) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 7305676339897124077576) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1026930672914726923) (lf 972885278631592004) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 116554004594740) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321437) (lf 1103486371437723656) (lf 15101321437) (lf 15101321437)) (node (lf 3522875) (lf 7010456379322219577356) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 125353386131556) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 9150566945342316298294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757368004680) (lf 134702523777060) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3539301) (lf 7305658332095684329492) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7969687076654419230742) (lf 1204357)) (node (lf 94569074278532) (lf 954848888547082268) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 109956934729786) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493358686254) (lf 134702523826218) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 9887580933094851559428) (lf 94567060389932) (lf 792724797103849504) (lf 9887580933094851559428)) (node (lf 130304007577765) (lf 1026915279751774252) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076869) (lf 954873077937373256) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007723) (lf 675614717875765256) (lf 1007723) (lf 1007723))) (node (node (lf 46732801187861) (lf 475147) (lf 891803992664358950) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 1116987273641803820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1026937270387376212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 1071957875511640072) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 15436144742) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115490054320) (lf 954863182198292534) (lf 106115490054320) (lf 106115490054320)) (node (lf 59930430971973) (lf 1103472078591655956) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260743) (lf 7231871351402665394188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 7231916392896497319958) (lf 1409359877)) (node (lf 1035927981531652230) (lf 7379562406379015110684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982089117834) (lf 1117009263874179130) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 1103490773108179006) (lf 1007715) (lf 1007715))) (node (node (lf 647179) (lf 425995) (lf 118754235842592) (lf 647179)) (node (lf 4228243499) (lf 94563771826220) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 9150593976835685220424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040845503) (lf 891787497707929608) (lf 16040845503) (lf 16040845503))) (node (node (lf 10256777031044682629126) (lf 9329000506) (lf 882802290967740464) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 123151745237044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 136347495776342) (lf 14832853149) (lf 14832853149)) (node (lf 3408169) (lf 8191327221019652587528) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 1026937272333533268) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 109963377180726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1103490770423824406) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 7453376395475658784780) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 819740903416971292) (lf 101165404782618) (lf 11074183301)) (node (lf 32438747504683) (lf 125354795368476) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 8412616123096857378880) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 5460866824533992112136) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 136348502523956) (lf 7969786163542802956324) (lf 1695919)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 15301640278) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 14564139157) (lf 1035933476740448320) (lf 972888582535184458) (lf 14564139157)) (node (lf 105565801250972) (lf 1008916274136809524) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101321375) (lf 1117018059967381604) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 7969660049559096819724) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 136348770959446) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 8412670160794827784246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108012517094375590) (lf 134702925594656) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 738671705165398036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 1008892087766876188) (lf 7305703371390492999706) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 8412697168098940895260) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 1008911876090413120) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 6493920521460625080328) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 981884783653765174) (lf 8191147093527231856678) (lf 1812111379)) (node (lf 3959857203) (lf 8486457131592242069548) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 15435907174) (lf 15101272265) (lf 15101272265)) (node (lf 3293455) (lf 828759097586614280) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 1117002667811340360) (lf 972886378143219782) (lf 120407194820755)) (node (lf 12819292335) (lf 1117009263874179124) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 1103500665089097736) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 126453166194790) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 9150593966940080570422) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 1103492970386636836) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 7305793440084505690132) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 891794097059708948) (lf 286725)) (node (lf 8338730055520019054755) (lf 774704901304713244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 9150620988537844842550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 1103475378334548006) (lf 1941613) (lf 1941613))) (node (node (lf 106507) (lf 1116978478823964700) (lf 891813891624452122) (lf 106507)) (node (lf 11068532859376786292772) (lf 8486529180390187106332) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 9150593972437638709312) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 666607518621007880) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 909828290939273254) (lf 12013707411)) (node (lf 12282388643) (lf 94565114232876) (lf 12282388643) (lf 12282388643)) (node (lf 51133398278219) (lf 1035944469373567060) (lf 51133398278219) (lf 51133398278219)) (node (lf 3277077) (lf 7969786148149640167432) (lf 3277077) (lf 3277077))) (node (node (lf 981871590588432522) (lf 1106006) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 136347495612468) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 134699569905676) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 855760899175350284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3473785) (lf 82470351667222) (lf 1335431)) (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512009) (lf 1117002666804314170) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 1103490772168654896) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 1035922481355735084) (lf 91266444738592) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 7379517379178834346028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632852) (lf 1008916274136924232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 6493947543058389352456) (lf 893021) (lf 893021))) (node (node (lf 14295408787) (lf 9060401210) (lf 7305703380186586021930) (lf 14295408787)) (node (lf 105015777091751) (lf 954863182198259764) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 119853881704534) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 7305793433487435923464) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 868363) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1035927976698921014) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 1103500665894404116) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162443) (lf 7453250294686092181516) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 109960223064075) (lf 891813891356016662) (lf 4630618117)) (node (lf 3288653833) (lf 8486367050803601473564) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 1026940568519524410) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 134703328591940) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 5771788299) (lf 7305658340891777351716) (lf 1302673)) (node (lf 11879702699) (lf 7379562415175108132908) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 9150620998433449492552) (lf 48934106488855) (lf 48934106488855)) (node (lf 135255903944894) (lf 6272631650169745866760) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12282224791) (lf 12886007872) (lf 972874283515314224) (lf 12282224791)) (node (lf 16711622839) (lf 900825483422728244) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 9150612001129799385178) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 5682263784414951669772) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 119855827861590) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 9150485880549023481910) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 134700509429786) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 1071933684510949388) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 900805696709787676) (lf 972862187813208090) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8265096193911231774748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 12885606464) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 6272523563778688778248) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 864791193073483830) (lf 891802893152731172) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 116559775957036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 125358956118106) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 7969741112153366380552) (lf 3260681) (lf 3260681))) (node (node (lf 972878684649324680) (lf 954873081225707592) (lf 882809987549134910) (lf 972878684649324680)) (node (lf 35738356211743) (lf 704564) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018337) (lf 1103466580228128776) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 6272568601973985820684) (lf 3424567) (lf 3424567))) (node (node (lf 10625756967207516209168) (lf 1117012563684425818) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 47834058006599) (lf 1008906378532274230) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 118755510911008) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 882786895388737556) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 693636808134836246) (lf 286731)) (node (lf 3557138469) (lf 8264916049926136627228) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 954868679756480570) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 1103489671985922086) (lf 1941733) (lf 1941733))) (node (node (lf 1155211) (lf 94561892663307) (lf 7969885237237047148570) (lf 1155211)) (node (lf 97318390292645) (lf 819749693805723692) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 13422477384) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 6124994647185017716744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 1116992772475125814) (lf 1071957877524906022) (lf 14161207443)) (node (lf 1387172460461703188) (lf 981879283881033772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 981901274113589332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 855785093397463048) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521691) (lf 14630871130) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691421873) (lf 1035951066443415604) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 1103478675124649996) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 972854491231813644) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3219847) (lf 6494001593950499291158) (lf 1597579)) (node (lf 56628540203047) (lf 819740899860201500) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270217) (lf 15033172026) (lf 14564270217) (lf 14564270217)) (node (lf 1941681) (lf 134703329247300) (lf 1941681) (lf 1941681))) (node (node (lf 774704907278172292) (lf 3892740107) (lf 999895880608120864) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 8412535047308448284716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 1117002666804428872) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007229) (lf 7969687068957837836296) (lf 2007229) (lf 2007229))) (node (node (lf 14295408773) (lf 119852807700491) (lf 972878685991010346) (lf 14295408773)) (node (lf 135802102669463) (lf 1035927976698888244) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 123152416637014) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 882780300735184904) (lf 3244321) (lf 3244321))) (node (node (lf 990895282651873428) (lf 16644137080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14161584323) (lf 105565330604086) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 1103472078725873686) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293515) (lf 7969786150348663422988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 774704906874748956) (lf 891795196571336726) (lf 9463472261)) (node (lf 7046832165) (lf 8412616103305648078876) (lf 7046832165) (lf 7046832165)) (node (lf 6375989319) (lf 125351439925306) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1103512763877933126) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 119856096297012) (lf 7010528450110397169700) (lf 1433739)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 123159530176596) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675))) (node (node (lf 12416376981) (lf 954868679756480523) (lf 891820490707484740) (lf 12416376981)) (node (lf 11585104751532957909034) (lf 981890277923356724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105784551419033653416149022) (lf 8486529217773582450784) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457325) (lf 6272559594774731063308) (lf 3457325) (lf 3457325))) (node (node (lf 12819095707) (lf 125353386082390) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 123157516910646) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 134702523695130) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 6272586620770541846548) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 954848891969896476) (lf 6272640667264605274138) (lf 1122439)) (node (lf 95669055742090) (lf 9150539909450900865052) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843401) (lf 126456722931776) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 954863185621057590) (lf 7305676356389798494246) (lf 11879456909)) (node (lf 106114751766673) (lf 125355869110316) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900407449987498056) (lf 125359358771296) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244301) (lf 6494019600652427411464) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 981894679258415176) (lf 8191246189211708604484) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 15435874356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457348640) (lf 1103475376321282056) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440955) (lf 6125012663782550487052) (lf 3440955) (lf 3440955))) (node (node (lf 2886000675) (lf 1117015860944044043) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 1116992771199778870) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032805) (lf 1103473179177041956) (lf 8121032805) (lf 8121032805)) (node (lf 3391845) (lf 6494001592850987663380) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 828747003898052630) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 864776894657495068) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 1116998268757737530) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076833871) (lf 134701315325990) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 11543863340) (lf 792723697592205344) (lf 1155085)) (node (lf 130303739125901) (lf 11543150636) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 126457259802696) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708437688) (lf 7231799291609604079624) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220629) (lf 109955995090955) (lf 882796793409601574) (lf 1220629)) (node (lf 30239992635415) (lf 8486529189186280128556) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 1008922871877861460) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 972878683709308936) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875818004) (lf 15301927012) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115624304824) (lf 864791188308705334) (lf 106115624304824) (lf 106115624304824)) (node (lf 59930162520133) (lf 891789700288266252) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162439) (lf 6272640659568023879692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 8781397859094644441110) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 10469457948) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 16643981370) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 134705074077790) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 109960223064116) (lf 107759119400992) (lf 647185)) (node (lf 4228259887) (lf 900814488306401324) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 8412724213885960978504) (lf 121510330671253) (lf 121510330671253)) (node (lf 134156258083004) (lf 765686706262507528) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 47832446984211) (lf 126453166161978) (lf 101166881767472) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 475188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406669852) (lf 1117018059967332438) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227943) (lf 891787499989942280) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 981901273039798283) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8486367065097252634678) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 134702523662358) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 7305793435686459179020) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 85771235524636) (lf 738675003700281370) (lf 10000375941)) (node (lf 1333122666856742920) (lf 10469687324) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1695943) (lf 7822320312737077985344) (lf 1695943) (lf 1695943)) (node (lf 2023603) (lf 1103512765085892696) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 126452897726516) (lf 828759099465662500) (lf 1695879)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 136353669906516) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 8781388844198808289288) (lf 3326211) (lf 3326211))) (node (node (lf 14564139159) (lf 1008911876090232843) (lf 999907981276201030) (lf 14564139159)) (node (lf 12953559213) (lf 954873077803057204) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 9150621011627589025888) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 9329000534) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 136351656640566) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 134701314785312) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178845) (lf 7305604288900155785236) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122313) (lf 85767678558219) (lf 828755800259641370) (lf 1122313)) (node (lf 26941055131685) (lf 1035913683047989276) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159128375440) (lf 8265096213702441074752) (lf 123159128375440) (lf 123159128375440)) (node (lf 7986798679) (lf 5682263782215928414216) (lf 7986798679) (lf 7986798679))) (node (node (lf 1450129) (lf 100064886964278) (lf 7231916401692590342182) (lf 1450129)) (node (lf 864788446912544912) (lf 954857684774584364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136903762026697) (lf 126459138850916) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 7453250292487068925960) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 1035937874518523976) (lf 999906876395864132) (lf 87421711769747)) (node (lf 12953575607) (lf 1008922871206674484) (lf 12953575607) (lf 12953575607)) (node (lf 15101321433) (lf 1103489669972656136) (lf 15101321433) (lf 15101321433)) (node (lf 3211583) (lf 7231817308207136849932) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 1117018060974129252) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 8412724203990356328502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030211084387) (lf 1103486373316771876) (lf 61030211084387) (lf 61030211084387)) (node (lf 3408231) (lf 747678908983590932) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 693636812966674454) (lf 1335429)) (node (lf 125355869642914) (lf 85767678754844) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098123534404) (lf 981894675969933370) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1958119) (lf 1103500667370799146) (lf 1958119) (lf 1958119))) (node (node (lf 9887652990688889487364) (lf 94563771711499) (lf 101166210138144) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 1035922479140732972) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133264076821) (lf 8265096218100487585864) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 693629111553441800) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 1138746) (lf 909818391173873702) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 100059450884148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 9150611997831264501844) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 7231979435594699227144) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186389) (lf 15435874315) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 100061329965110) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1103473178103300116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293511) (lf 7305658327697637818380) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 7305703369191469744150) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 105563585773596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263322349706) (lf 123151745466426) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007699) (lf 1103500668712976446) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 1138740) (lf 130849266532384) (lf 647199)) (node (lf 7449468971) (lf 1026915279751823404) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 8486529204579442917448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16510730462) (lf 909801896485847048) (lf 16510730462) (lf 16510730462))) (node (node (lf 10256777044239291965446) (lf 136348502523962) (lf 7453376415266868084784) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 125351036928052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1008926170412744794) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 972852293282758664) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 1026937269984591883) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 900819986804178998) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1103500666028621846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 7969885229540465754124) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 85765799510027) (lf 855768595756744730) (lf 13221666949)) (node (lf 58827831877675) (lf 126454307012636) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 8486403099391829803072) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 5534653800828964536328) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7600842271574581133446) (lf 136347495333899) (lf 792723701350400036) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 8412616112101741101100) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348809) (lf 15435874390) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7010510420318724866056) (lf 3383707) (lf 3383707))) (node (node (lf 14564139145) (lf 1116998269764829248) (lf 118759604682840) (lf 14564139145)) (node (lf 1564735) (lf 1026930672914726964) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 1103458883646619656) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 8191020978444014092300) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293649) (lf 1008926169741606923) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670170696942895236) (lf 8486457137089800208438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 134703328296992) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342687) (lf 747678904554356756) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9731907717) (lf 1026906483658555403) (lf 7969786158045244817434) (lf 9731907717)) (node (lf 59926403964941) (lf 9150566931048665137180) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 1035933474257289280) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 1008906378532012039) (lf 792724800862027814) (lf 5570207763)) (node (lf 3557187603) (lf 9150539918246993887276) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 136354877866086) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 7010555456314998652936) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 1117002668079775816) (lf 999907975907491910) (lf 711654513434574986)) (node (lf 12819292319) (lf 119852807929908) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 1103503963624030216) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 738667307118886924) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 1117019160485757030) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 8486529194683838267446) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609034) (lf 1103500666968145956) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 7969876226739257507860) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 972858890352525332) (lf 548869)) (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1116992771199942710) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 1103478676869480486) (lf 7315742821) (lf 7315742821))) (node (node (lf 221195) (lf 94561490010123) (lf 972878684917268506) (lf 221195)) (node (lf 11068532859376786292748) (lf 1026906484061798428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 1035933474525855808) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 5682272789415183171592) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 972878685722574886) (lf 14161191059)) (node (lf 12282388627) (lf 1116987273641639980) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278171) (lf 116555346788436) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162391) (lf 8191147077034557440008) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 1138774) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 1026940568519524404) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 1103472078054785036) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 882782497342226444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3506553) (lf 6125057705276382412822) (lf 1597575)) (node (lf 6912598055) (lf 819740897981153308) (lf 6912598055) (lf 6912598055)) (node (lf 14564270277) (lf 14227767354) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1103500667773452336) (lf 1958125) (lf 1958125))) (node (node (lf 702640716170477700) (lf 1035922481624170540) (lf 101166478606368) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726246480931749908) (lf 1026930672914841672) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711434936395595868) (lf 828747002958528520) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 117108525670547) (lf 5771837451) (lf 7969786166841337839658) (lf 117108525670547)) (node (lf 105015777091735) (lf 100061329932340) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 1117012562409111638) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 7453367386077380771848) (lf 3490079) (lf 3490079))) (node (node (lf 121506572181645) (lf 1138794) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 100062672142390) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 134700107366420) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195211) (lf 7969759128750899150860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 1105931) (lf 882787997316579350) (lf 2483200005)) (node (lf 7046832167) (lf 109961632350236) (lf 7046832167) (lf 7046832167)) (node (lf 5302214727) (lf 1117012562409111610) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 1103500669249847366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 9328836660) (lf 7969741127546529169444) (lf 1433745)) (node (lf 11879702695) (lf 105564659515436) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 1117002666804592712) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 6493992579054663139336) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488019) (lf 12885426187) (lf 1071953475720249392) (lf 100615985488019)) (node (lf 16711688377) (lf 12885426228) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 1035947768177016922) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 666609712812425228) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 119856096297046) (lf 6375596055) (lf 6375596055)) (node (lf 11953868501719538221060) (lf 116560447045686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214755541699262988326) (lf 1103472078994309146) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227993) (lf 675621314945531924) (lf 3227993) (lf 3227993)))) (node (node (node (lf 188423) (lf 10470088732) (lf 6272631660065350516762) (lf 188423)) (node (lf 90068884532267570048622602) (lf 8412670146501176623132) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101190345) (lf 119859653066816) (lf 15101190345) (lf 15101190345)) (node (lf 2040053) (lf 6493884492663606050824) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 900819990092513334) (lf 972867686445547556) (lf 2214731785)) (node (lf 106114751783085) (lf 11543429164) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 126458467762266) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 8191102041038283653128) (lf 3326217) (lf 3326217))) (node (node (lf 118759605059720) (lf 109960223178824) (lf 891817186803892286) (lf 118759605059720)) (node (lf 34638576148527) (lf 14630469684) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555800609) (lf 134699301470216) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522871) (lf 6493929530858903093260) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 1035951068658057312) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1026920777310191670) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121032807) (lf 134705073340448) (lf 8121032807) (lf 8121032807)) (node (lf 3514795) (lf 891794094777696276) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 6125012669280108625942) (lf 548875)) (node (lf 6778363941) (lf 8412490002516081475612) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745223) (lf 105558888153146) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941677) (lf 1103490771497566246) (lf 1941677) (lf 1941677))) (node (node (lf 1269899) (lf 900814492534374444) (lf 972862188887408666) (lf 1269899)) (node (lf 97318390292621) (lf 94561892728876) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 119860189937736) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1693419988130267224) (lf 6272568599774962565128) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013756563) (lf 105562176487482) (lf 7305766428382346068006) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 9150566939844758159404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961242) (lf 9150566961834990714964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 882806691161735176) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 15033491552) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1117015860944044084) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 134702523580428) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227973) (lf 6272631652368769122316) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3375485) (lf 828753600967917590) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 15301640250) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973843120) (lf 134703463465030) (lf 15973843120) (lf 15973843120))) (node (node (lf 139275) (lf 9328607284) (lf 96764002959392) (lf 139275)) (node (lf 1433647) (lf 8486322023603420708908) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 8486484168583169130568) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 693629116385280008) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 125353386082362) (lf 101166479114282) (lf 117108525670533)) (node (lf 105015642742935) (lf 1116992771199516724) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 1117015860944044118) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 7453376393276635529224) (lf 3277089) (lf 3277089))) (node (node (lf 990895282651873420) (lf 116557292945492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15235326147) (lf 7822284278442500816950) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 1103473178237517846) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 792710507210866700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 774704900767711243) (lf 8191264178321450680342) (lf 10000343173)) (node (lf 7046733833) (lf 8486403079600620503068) (lf 7046733833) (lf 7046733833)) (node (lf 7449731143) (lf 126450951569466) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1103500669518282826) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 123154631229492) (lf 7231889378995314442276) (lf 1695883)) (node (lf 12819226795) (lf 8486367059599694495788) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 125358553464916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 7453223270889304653832) (lf 3285391) (lf 3285391))) (node (node (lf 14563860629) (lf 105562176667712) (lf 999906881764573252) (lf 14563860629)) (node (lf 11585104751532957909018) (lf 1026926274868150324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 1026943867457142880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506477) (lf 6493920523659648335884) (lf 3506477) (lf 3506477))) (node (node (lf 14966579355) (lf 125353654517846) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 125356540198966) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1103500666297057306) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 828747003763834900) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 954848888546885643) (lf 828753601236353050) (lf 1237127)) (node (lf 94569476931722) (lf 981870486714236956) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101141137) (lf 12885770304) (lf 15101141137) (lf 15101141137)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 954863182198259723) (lf 765703203097755686) (lf 1187981)) (node (lf 12953460909) (lf 126455380754476) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493385) (lf 126458870415456) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260685) (lf 828755799051681800) (lf 3260685) (lf 3260685))) (node (node (lf 85231410240267290920763402) (lf 1008916276754251848) (lf 891820485338775620) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 868404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315872) (lf 1103478674856214536) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473723) (lf 6272586616372495335436) (lf 3473723) (lf 3473723))) (node (node (lf 3422871587) (lf 1035953267681312868) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 8412697182392592056374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258185) (lf 1103475378200330276) (lf 7047258185) (lf 7047258185)) (node (lf 3424613) (lf 828753600833699860) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 7010456384819777716246) (lf 1106053)) (node (lf 125905692565667) (lf 900805692213329948) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 13422362682) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833839) (lf 1103512761730449446) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 24740957921293) (lf 954857688062918700) (lf 972867685371379744) (lf 24740957921293)) (node (lf 103915728511141) (lf 981879282806980652) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995624981) (lf 13422641224) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531563521802424) (lf 7305586267904576503816) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004465171) (lf 109960491499578) (lf 7969885243834116915238) (lf 29139004465171)) (node (lf 34638307581975) (lf 9150611975841031946284) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350227) (lf 9150593983432754987092) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244315) (lf 999900281473581064) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875817996) (lf 15301640203) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115624304816) (lf 900819985864540214) (lf 106115624304816) (lf 106115624304816)) (node (lf 59930162520101) (lf 1103500665357533196) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211591) (lf 6494001588452941152268) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3473789) (lf 6494019608349008805910) (lf 1089541)) (node (lf 1035923583015338118) (lf 85767678803996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 116554004594746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 16443179112) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 109955995041803) (lf 972886377069330464) (lf 253963)) (node (lf 7449485359) (lf 11543199788) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 8486511190180933402696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577847519) (lf 792708304429383688) (lf 16577847519) (lf 16577847519))) (node (node (lf 47832447049751) (lf 9060565050) (lf 855780693203468336) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 5771837492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 126450951569494) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 8781541966586139164680) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 864791191127326774) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482311) (lf 1103486372377247766) (lf 57731273482311) (lf 57731273482311)) (node (lf 3424597) (lf 882782499758440460) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 819740903148535836) (lf 747682203089240090) (lf 11074117765)) (node (lf 1333122667527831560) (lf 119857237147676) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1827023) (lf 900825484362317888) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 134705073422430) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 126453166161972) (lf 7010555471708161441828) (lf 1433759)) (node (lf 16040583343) (lf 900814489246040108) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 14630469718) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 6272640657369000624136) (lf 3449251) (lf 3449251))) (node (node (lf 12416360585) (lf 1026926277217255488) (lf 108864000032838) (lf 12416360585)) (node (lf 12953559197) (lf 109956934729780) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 1117015860944126048) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 7305577262904345001996) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293663) (lf 136348502523990) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026937276696404162) (lf 954863182332723254) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846502) (lf 134701583253536) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244383) (lf 7453178241490100633620) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4899020805) (lf 981870486713761803) (lf 7453250302382673575962) (lf 4899020805)) (node (lf 26941055131661) (lf 85769021210652) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 8412670166292385923136) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 666607513789169672) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 981884783385329718) (lf 7305703377987562766374) (lf 1204243)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 15301689444) (lf 14564368585) (lf 14564368585)) (node (lf 3244303) (lf 7969759126551875895304) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 1035937874786959432) (lf 8781650085962545086532) (lf 120407194837147)) (node (lf 12953575599) (lf 1026937269984591924) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 1103490769484300296) (lf 15101305049) (lf 15101305049)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 1117018059967332363) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8486511180285328752694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930565173291) (lf 1103489671851704356) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457383) (lf 792714905257377812) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 792716001010778134) (lf 1597573)) (node (lf 1026915284114751620) (lf 981870486713958428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1008916274136809530) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 134701583761450) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605194) (lf 981879282806915083) (lf 855775192826560544) (lf 9887652997286160605194)) (node (lf 130304007577741) (lf 1116987273641361452) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 8412670170690432434248) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 6051225685288554807304) (lf 1007675) (lf 1007675))) (node (node (lf 10182836931262867980292) (lf 116557292929082) (lf 8191327237512327004198) (lf 10182836931262867980292)) (node (lf 105015777091763) (lf 864791188308672564) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867162) (lf 1117009263874359380) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 7305766411889671651336) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 15436177510) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 981884780365168694) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 1103478675661520916) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 7453232280287582666764) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 85771235328007) (lf 7969786155846221561878) (lf 4630585349)) (node (lf 3288653861) (lf 7822284264148849655836) (lf 3288653861) (lf 3288653861)) (node (lf 119860593516682) (lf 125351037157434) (lf 119860593516682) (lf 119860593516682)) (node (lf 1007667) (lf 134702925938750) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 116557292929076) (lf 6272640672762163413028) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1035922479140782124) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 1026930673317609544) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16510730430) (lf 972852292208558088) (lf 16510730430) (lf 16510730430))) (node (node (lf 84023517546408279781031942) (lf 136347495383051) (lf 8191246178216592326704) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 126450682773556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 9150593986731289870426) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 999873891047030792) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 1035944471588290644) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 8265042165009354391606) (lf 46734143692867) (lf 46734143692867)) (node (lf 56631493189671) (lf 1103503964563554326) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 891789699013197836) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221798021) (lf 85771235573788) (lf 882790193923620890) (lf 13221798021)) (node (lf 58827831894059) (lf 10469851164) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 900825485704495168) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 5682227753418909384712) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 136348770959412) (lf 8781442902787499622436) (lf 1187857)) (node (lf 4362477615) (lf 8486403088396713525292) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769431) (lf 868438) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 101165137297544) (lf 1116998270033264704) (lf 122058139566174) (lf 101165137297544)) (node (lf 35738356244535) (lf 1035937872303685684) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 1103463281693196296) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 666609717644263436) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808796176) (lf 1026940570868416602) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276495052932) (lf 954863183674900534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 134703462531104) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 765693303332274196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490069641) (lf 1035913685262712860) (lf 8191147086930162090010) (lf 13490069641)) (node (lf 26941055082509) (lf 8412724189696705167388) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 105560230510656) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7305577260705321746440) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 855785095410728998) (lf 1812127763)) (node (lf 3959873587) (lf 1008900880974135340) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 16643981418) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 7231916385199915925512) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 14228185172) (lf 972888577166475338) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 123151745466420) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 134699302060040) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 747674506507845644) (lf 3408193) (lf 3408193))) (node (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1026920777712959542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 1103503965503078436) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 882786897804951572) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p33214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b404046958cce1a5234bc6670d2d464e047919282ff023c0bf417d811e05f20c1c08f030510060398400880701cc20152c58cfa479a8d9c3b1236546ae02891aaa31301c48c452c385ae497293ec08701f606240b74fe98eb61d36407874c83570d5415241a983561acc0d44f8b9f16062c0c48f589f173e2c0c78fe8a4eb070493e927503bd49f60e08069062e49f2960c38305c94afe15a82e4880b01cc20247798fb61de23d7c77b0f5d1c4e4158712a57b0214072827f0086026295dc0f902714ae62168162a56f00c41ef52b5811e073c92252b38062006c21483dca56300cc1ef52af83e60882956c14302254aae2dc84c51a624aa62f68d38a33302448cc46f980da014404040bf8df202fa923c0e3248d4a4e07a845501b9491607a870b88ae037204ed24501391c1640487048def019405f80650dee206c385929302714a9e1c181dea54b022492a52a38f2a1b7a94ac3a525294a8607a80dca53f1e5c3d3c82d0f4d4a7604882c501b91e6617880dc8ea702fc3a9813a8de702fc37986f71056206c36f879900f6001c1f744438126110a94dc071058e037221fc09308a610fa94cc03901394a5e21184748dfb1bf405f52958bf610da949c31304694a4637980be902720cc4098646a51f0ea425983d8a51b0bbc1cb528b80ca00fc20c807a8eef20243bb522d802a02fc91686c88e8f1f6c3a3522f812248ba942c1f525091e3e40d878ea51307d4154479f8ef61e7a922d245017d4a1e0fa821a8deb1bd405f526f812249ba942c091051a09ba941c325072d48de0f99236a4b7016c92d528180ca038404c807b24ff1b8c376527d81fe04e2131c34b04c549ee294847d0a8e143a901c071240549e60448262a4ef0b841c4476b90661daa93ad2390e590ff6039845507520ff2378c7470fb61bc2939c0ed05320bd2925c08d01da0a64925527190421e02937c1fb059a09c2936c2c7046949ae34592698d4e207c4198830a4cf1d6c39ec80f0e79486e31583968db31b643dc5203858e486a8e9d1d30ad51f3641987cc8ed3480c3b448219046208237dc6fb017d49961a083948f6b20cc3da52638cca0bec18652618bbe313236ec3850dba1da292fc2fb06151c06380882d0dc1497622c80dca48703ac921525b83e6086a929c66505f6494a3a0c265017e48b43a0473f90561cfa92cc1ed0b8208ba39ac81b0e69495e39686e390361b8a92ac067017e1d4c09f5253861647d41a75251907a1da2927c093087d4936332830b24161a2a054c08d01511bae41686eaa337191c353919b1021492e02b80a4a49320b43a05247836e062c05f809b248b1bcc41586e8a487023402680a4a4831bdc05f523f90361e6239cc7390fb61e7291ec3a5099a0fda91dc09308a60372367c6cf017d48e640d870a8ea71c2c40d86f68d9f1b3c37c46d38da61d4a383c82b0e0d487e05f921f0dbd48de169923580e20c9411a471990121c62919c08d01de02a2386c7950e511b3e367870d0271029e04680a6a46306fc09c4715905a1c52917c1f504e11e564158794a45b20b437a522b8e5207820c0c08f030148a606282f48e6f1c344048736a44f1c1c41586dea44b1cac911c82d0e0108960488224a4431b4c39c47ff90661ffa112c2cf04d9087610e801d0449061604781090309487e41586f2a43b01c4169921b83e608d290cc0730752100290bc01f242b00cc10d51a380a6468a417c82f0d4d484e04781848ecf187435f46db8db61d9a8fad1f50ed107f60fe81ff0cb9484633d920f89f2199c1a386968d27199c27a86928db31b64413520d822a05828f5d1eb0ed1482e40f875790661d5a36bc8210dae1e041c252098cea0fa426752078cce0d1434b520583f200d236ec6dd0ef9480e36e877d070d48061c3831b0efa1d8641e8760a3ff13fc8f351fd8ad21ed441987e0a3f7076c1c351f9825606b28fbc4df160147d641e8754a36b0c343acc6a7236a1d62346c65f0d1947ce17c82290631205640a8646a3e31c843dbc8230f6d1f2e3e5883d0e3947be33d86bea3db20f43e551eb907a20728f4c6b1072d479e3338692a3cb191c3e788231029478e26791e18f661ef641e87bc8b1f163c32e51df90461d628eec2f305d603722c7c02f0062163a8edc3570d694766166826aa3af1a248eac56923a7208441187e2a3a319a42d586af096d473e33184d908f2128a8e6c01b00620f628e5c355156d4726049845b0762110a8e3ccd50bda333a8e2c0c5019215828e1c46103a615828e0c3550d6946fe03983fca37b1e6c8ddc8090e1946e606780d5006946de35387ef236b208c41a41f983ee07e432e51b380e6116c1fe51b188ca03728d7c107091d1a6633e8698a35b199c33d8696a35701b40788080a35315cc35a443b81260eac21d51a788aa4696039841f07520ffa8d1c06d01e610a404051a180da115421283fe8877114c21d519f88aa10941fe519d8d4e0e1441888330efd466e41e882ea3330b4413651978cbe1a2c2d19195903e1fb641987ec88cf119c23780dca32704440bf51918cae194c2ed85d505aa08d28c7c65f0ce61a328c6c487091200d28c5c69f05fe0d7c1a6518983f60b3411e450d8a521a742a3847d0a19461e8c384df09c231628c3cc5709d231ea8c2d185177a13a45f2518589be13845df46898cbe1a228c1c3e90839) (ReplayFast.packedGroup 6 0x1e029d1c53d27454ec62be85a2a75f11e426b84a4a75b14f425b53ab8cfe1a529d4c10302f94e9e32b85aaa74b121425b53a38af20e6c9818394a743183435a539f8cce4e761ac83e18c1e1ad21ebc3d7003e0f829cdd1e70ca216b29ccc7bb272f0be43af830aa72b1ee440b53938a5215aa9c8c539090a12e29c7c60726b94e3624284bca7170f4425f53898cae16b42d5805f075a0f629c3c7fd0e914e163b691df24c54e0626d938109494e0e3f08568a3a30f448e853818f72209c346537f8f6e12929bec81f0d194dee41084a50c6e1a329bcc5890b0e00d29acc53126b14dde242851ca6eb194c28e479985d21e629a7c52b269d4dce311862126a14dc631180dca6df49c41c3536d825612e29b5c11b03314da626d935aa6cf200c3ea5365a4a21c729b1c6a70c661a329b0d2690d114d7e17d8352a6bb022c0448600a6b749a43465359810e02149abc1db032d4d5693d87cf10421a329a9c45726a311cc06e46018afe18029a7c47b0a254d36045844b0fcd4d2e00d821aa5e7077c9798098a6930164053436f86960dba8dec05b0441206e03384cd103646f409f53478082019c0719343102a4d1638386e8a687064404c53418cd2088299fc53f03654cf601f840d07e23f06951807a9f773f042e08fbaa677072c084817ca32714648c9533981324bcc0f05337838a0c5c09c4839857207b441c533582fa0604088851ca66718a435a53318a061582997c5bf10254cb62a086b4a6571a0c35e5329876a0ecc32e5327875e0f62992c42308054c8e14f80a8a643188435e531f87221ad298ec05501514c6e1c7837ea6330744164838f064e0dfa98bc2cb05e94c56974807aa62718b435a5311857a4902987c6e901354c3606d8474a617005c053530983aa0dfa983c055014d4c06076805726014c161ac860f05554c0e16481d524894c0614c80a8a5ff07548d852fd873e0fba97dc10102914be602f83d8a587074403792c2a5ef078497ac09b25e71bac39552f188c210128d8c2d723614bbe2308402a5db1c0c37652eb875211848df48378dc61c0c91c883700f54ba637086eb01354b9e17d834ca5cb497c8fa834ca51f017494752e387b600cc11052e188aa46fa96fc30b0eae4b763bf8384a5b704ec8dd86cca5b3115423a52d7834a1ad296ac0ef034e029a969d251105d4b461d491bea59f0ea41ec52cd8cce1ad2965c80d023d4b26266813ea4571f9c91552bb893e0482929d25306fd4a6609092958e0a1b32949c02504354a4602b80a6a50307e411152598daa1d52929c2d70d7948f622a8404854f013405342a3854e1ac415147c38f861c9a41ec05701de029a41dc3a907b920e604c86f104c920de09084d9027520d63538787070d0ebe1d783ad0cb920ce91392309063061c0534775902e1f942b4433da4921dd219ac3350caa0cf239cc73907e11bde03886f6905b114430d409d810a0272131c08904c520ae0459294904701ac92c481b889248f240cc085250120560dc92ba902301cc949480f810a4a62406c69f24a5202e02d821a80f7019403d46038d36180a300c69b0c0117fe34d85fe8bfb1a6c2fe45158d3a1452288c69d0a21169633085a48b4f19842d3416f810e05ba132c08904c905c6043817082e7021c0b943f380d60fca1f8c06b07e102660428098886b022c21a43ef80d60fba1fbc06b07ed0fd603583f4845f01a4117413f80ce04fa09dc067027504f6033813c8273019c09c4433811610ca04dc0850135027e042809e861f1994187430d8cca0c32188c665062112a633184a8894f198c25344a58cc61292185c665061510de04584368d17197c345434d8d3e0d32289c69d0a25143e34e850e86a71a7c1a943518d3e0d421a7c69f069d1a3e32f868e8947198c25142678112099a2d0c6610b41168e33085a29013208c40a47c190461f023b2c8230ec91fbe41187ee900f20cc408471f90661c7a365c81b0d951f1e40d87c68e07206c38147e790564a42363c82b0d8d1e9641588068f1320ac3d247878f121e1a3b9c7890ee51d7e3c4875e8ea31e243a847258f121c920e4c7e703911f963f387e48fa31f9c3e847c38fce1f0a3dcc7e70f711c8e3f387229007203c40147f7901e1fda3d1c80f0f451fc640787f08dab20f436a47fd907a1ff23bdc77b10191f763bd87dc8f271dec3c947db8fb6202a3fdc7db0ff5120e40484828fb320243ec47c990121f22397c8090e5d1b2641686c88f1b20b43c646a790761a9a40bc8390d4d204641886a68fab20dc35347b1906a1a9a323c8190c8d1c9e40b86468dab204432345358faa14d2241c7b10905072639381c8802b1b5400a46d18da20052366c6cd00291b2e36580148d931b2400a46c78d8e00521b5c34b03820aec1b552c7859e09c2918c0ff00ce48c28fcc54123f149f60db927ca4db01c4936525f8cca497a93dc69d24f5476604891d88d33199c34c519f80e6467a056c08d015916b633485ac846b01c411a443d812610f2220c093088108f6038823c847301c411c423780e208da11dc071047509c6048827084d70244135426d812209b2137c09104dd12e633584b887ff01cc1ff414980de0522052c08d014902ae04680aa8b5719a42d545b38cd216ca2d7c6690b5d16c633485b0897f19ac25f44bb8cd612ea25bc66b096d12f633584bc8103)) (q (ReplayFast.packedGroup 6 0x463425d50afa15e091485247ad8d061afa28cc51924251bc60fe823482df10d430c87db0f5900161a58277000a05bc00180110de1001638d87190e8e1bbc13180050131511e28581728de30ac43785445837e03fc09f544387721972a20c51b239150fe15c822e821b04340a4543d81d60202a1dd36f0d1d50e60ce93a8a86f0d640d7933f0206484aa1ac45f077210f2a19c7fd0ea9164e33087550ebe1b5441485930d1150c64529209111d50be3e58196a85b1874a09c6810d7950463378688a47b48f421753fd890e0f6a9f7c3c327c315fc2d0531d8c6e18e4a0852b78d060dd436045a78c8212642d3512b8d621abc0d790cda63a06b2853c5850b550f361e683d30069419e00d92b6a07313cc9c850158cca43327f0cedb220210348814f8fa1d644142fd910c9b9708a488549d5a17e025a4c1c7b123be0c2a49dc4f90d2d24261e8842e92071a6c49d4097812e24723b3c6770b02466a1b4c6810ecd025e04b8369135923ee1ae8f8491e3024c047853b0a4123ae15c87e6911319f434a4871874a48b2393c02b04690da673282818cf61a5213ec4fd0d2d025e47594091cca225404b82810ce60da4435827d28325034466941b0cbe1a7c35388070ebe207c931868d022a15b626a816284fb197c066808d012200ac047852d02da0bfc34f90751ee2405413e86a70ee60d3c18b823520dd0da644a80971cca0a0443589a71306097430482ff011a02442998dcb1f46062c85342819d6a15b4481427b8e4e1ee42514097912a0234047809704f60a041ab8f8e8503025c435427b86d215b473283690ce6197c34f808d012221c429784e510aa1a3440f8757100e497c140827b1f4515b617f865f0d3e02340478357035e06a42938115117a0c343af94190d4d0da62b1865f0d3e0234047890910b60d5c1b493fd11e214bc40b87b9035e06a429d811528250da61ab9066812f225432f869f0a62222404b890911e220bca0691ed11f605b493d88f4812f5024732809711290d9e2b086c2812f19cc298865f0d3e024c04680830122023ca0c8817100e1f9440f868d09be275417f853104ba3e1483a90391f4644ac1b48367012e062c9f084490ad9222644a8e650a6213947f087b90922061c34f808d00520064444811b0262129431b868d1ea24fbc40f488989ca14c432f869f111223aaa15c61306ba1afa444d18f103e22244034fe18cbe1a7c4138817231e24227e7cfe11f9e062c7a84fcd8a6e3f32a11c81f0eae498a732ce65284550a608d9427861a50963af88290d19508e85f8894a843184c35f541b8a5a2632a0bc08d00320244015822105555016046809105520a8c30893ec89df13bc25b53fb8b46432e3f8875aa17f0d54046809105de501283cc2f906193996732891ca0cf02340478f8f8a8204ac0d84eb586ae4fea747cfdb03163d22732c347135a5024a0b941b005609cc00c821b1cca03340158235012242fc74790cb048e434a747c08f0122419c066802b046a0e3c7c74e65819a00ac11a8091041a41e4a118e651dae093c8774e65811a024412094211d1e39941c78ef11d6a0c5c0c5885aa847055c7c08854a0f30244047906d048641e2a10c241047e3bb2866c75924bd3e3e8668f8f10b5507e40f941d8eae497aa0dc25d134d424e2bf85a29fbf09747c04fcd8126023c2aa85209f0302447e68f810316063c7ef4f819f9a02340488f4d03123e027c7c08d01223e3c0c59092a6f714bc32f84e5102e1ec43dc937aa83318244d3541786ae023404793fb035206bc08a812b0a4e14ec45e92630eba1ee49ff8983282a2632866d0cd20520c5c85f541588f61292a09c4a508f623eaa06c093011e14e4a065411894a0c34a07c75f0f7550362428522a8170064015821aa813032c0148148a5a7023404790571f9606447b64dcb8d3e024404783531b964b4aa03d3410555501630782a8a803182412e83530bfe1dbe401876ea0b31f543f885a09f9b0234048808f1ede41640c88fcca7ef0aac9f6c019005608829b3d3670bfd49fe93f868a91b31a7c40348899112182446c4f858d3e4fb27b9c08d011e3e147b94fe38ce650027c2d3f71fc6063c7c254038ed61d8a7b9cf7320b93f463af8fd0a8030c6c346927f8db620a2484c6091211203e01c807b24fe203a9ffc99309ca260a9fec8f109ca240a9fdc08d011e14fc0d746d98db21292457c11b115d4dfe9bf87b0a7f34e542514fd190521a2a7b9cfd103223dca9fbc18903163d4a7c6c18f1f193ec67fc9087031e3ec29fac2cd03f608da9f9d28b244e04e29f8c2c727cd4fbe3328757100e0a0418853ed8c120974417925106994fae10082030cb94fa604482b10df54f9e0f98236a7cb48cc1ac80a6a7c701a40f486c687eb17041fa53e181fe1d4a9efc08b08921f9a9eec25122154f6e2318402a7b34654345499592c20f0c4ca4fc19f820fba9ebc50b08651bc613b80990de249e29eac5fb08694f4e0df80ff02dd4f46164837ea79f0b2417a52bb80924aea9e6c091059e03729e5c43b1eb14f2624f84ea8e03105c24f870100f54f1e07c80ff1e891c063808120a78b183c05453c3821e484a3a9c0670ea54f0602f8034a77f162c342865ca77b0ac40f5827504c94eee22785b907e14ee606d80c9046e007404053b7839604240a453b5839a0b3c1bf53b3a3be) (ReplayFast.packedGroup 6 0x1b40ad8e849cfb056c73e4ffb9ff610647ff914d22de01cc802514da09a01cca494ffb9ffe41341fb8073229a056c7fd54398c1a429a7ffc413081a41341fb80732926056c7ff541580de01b40de81c71d1145e6160809ca2df056c1fb516b84ba462a826c3f72007101c0f894909ffb034401192129d0301bc036815e87ef0fdc20380270046005ca48853f0a7a0f647fe81311d014006338868c9ffb008c00b813100e601b47fe8e7f082e3fea7fec411081239f2740c07300da3a04800840d1ff93c5e345920b061921fe20784151e490fde43f83f69e0b3c148b5841b22dd3c1620b841922f53afe4f38e47082e39024f3c40d082610448b9487f8a8a101c2bc944c87ef279ca488f1707ee21fc8268407081a10448018f05082645cca4786b500e2009475f90e722e309048905003a00615cc8b8504d9e2e0fdc43f8411082601c479bd121048a4512782d4a31c8521fe78b83f700e601c443f9117049245ea75fc297101521fe78b806f00da059c1fb841b082e52444f38f1710fe15cc203807322de392c75f948f0d6a3cdc78291669e6f01bc039904d00e2446c18b88e89e0b0e2ca3083489d7f01cc038911b048a45040398e4b00e2446c06980c306820bd498982970482439244dc2db048a51b243fc40700e645e420b941522d90fde78b806f00da059ca4889e71e2e5274039807100da21fc1fb840f1dc2226c31585d91e6e16ec4cd489b80da01cc0388ee1048e3c121fbc87f080e15cc039806d07ee226ca5583e11cda1024735489b80da528c1f08e7287ef01c40368ee910fe01cc0368ebf1e6a101ca51948f23520214037806d00c63a6c76084c50372038c44d862b1e820b0422785c107ed226e036806f1d361314784943929523be413b889aa953034c012826aa87301b4760806f1d361314068835928723abc0c588729d7f01cc0368e719e6a102479643f78ea6527c00983f690ff01cc0368f3110fe3ca42058f3c90ff01b42b984071af60f847388027002e0f6c79e8573295a1ac40368ebf00e23b946bd80731e6203442de94a923820d64a1c8ead031621fca2992c50d0a0d22a54c06d0ae652b43588d7b01a6030ca5794a905ea3c12a57c07100da091c77254ad80da35ec0398f31080e1ad479e948f08163ca21f0c0c3002e4f941f09232a95701cc0368d7b1aee10246ba4f0580e601b478254a980e601b48d483911e0b3c24780840f1e09529e7e89078a94b09dc13f8ec49ddb09e477654a3804e005c335866907b95276203807300da3cec79984091e5650562bc9003804e005c25a83d89e2f52444f3806d200615d40ad8f16932b26544bf514f8a565052801d49113ce400c20680730aea453a801d49113ce15d48015425a84a498a8a7c15b22a9400e20384f32006056c8a75003804e005c1ec4f0f9e32102c7874e838c720c324f3d49d1d0601b40398e7f2006401420d90010aea1f7c4f585e528ae279a741c40701aa030c74184130822401c804857508e907c6013801709e60f620f7c1f103de1b52741c06d1d0601bca50c1610aea5242a4fc79b247e46ec920800b027552762b19490a93715fc30385a2a93316142d6545ba8b63ba2a4bc88303b62572923c087248d4d369a686dea92b1e9c39945dd8eae0c422ecc5dd0ca21762a49d493083210348ab5493a29a104c8a85491880e5132a41c07300e2440c1249156a617030c98550618322520a7c4c17d1eef3ddc830818f1f113dde0c881891eed4e8633493a0a91f009c00b860d07b5515e3409456a91b121429c815b0979522e06a8027087952261d28432a90f04c40af5485903e508e3ab830a9d3b084492f4e77a8461a3a730ce5f1cee396c0c58e749cbf397c730818f1d39397e0c881891cbd520e04d92eda5da04824acc47912b24822a40c52f0ad5260e33282f9041a18244c1547f8c1a16aaa3ec03f00f60f243c686e0a8f711e4904547986aa0bbc1cd54778cfe0d0c34a5475844251ce30886b4a8e311e425152df85f24b7aa37c67d28a54cf61cf933ca8db01cc038806d28d73b84a34d0c5049643daa33c23f04823c12a32d0cb0615518e4df822911d91f7e3ef94618cf6479aa2fc9d1045223caa2ec22f0e6e04faa2dc23f1e1125be9f1896f0fcd51661238ec6a8ab3acc1238eb6a3c30924128909a9fef14ec35a4e7b9fee39ec1248fec92b347842514849848a090486a47df8cf61a5427c84ff0cf613540398071068e0d140ad87df28aa01c4036884912ea279c4df89d1120e14bc23c86790ad21f843f187b50f82128c267840b081a3ba2424c07300e201bc4ac8967139221244d788f3129e230c2f4852f0cee0be4852903322363fd42b481dd03ae03e41f387e30ea61d944b7c36306312566a2c896f12ca14bc4ac8568a8b301cc03885e928630fa488d495988f21f843f187570f6a1f042519209077a239c45a82f90616081c108820d12e250c447fc6110b651f7ea2b89590452239c47f88f30fbe23b2a2bc07300e2515630e85dc92b3279c4df890712b2235429782f90ad21f843f187e90eae1f043c3830b047e0e144e884790cf20c5c268545380e601c4a28c5850bb51f0e33a87c324111f7e2978479241215a43de87dea89f01c403783750669513606a80c308e9501e3569406a40306fc0e09200a8970e7c20483eea893007c013802d0066))) (q (q (ReplayFast.packedGroup 6 0x25960f78964a7cb0b4431753c58cf61b02656c1030261138e27184e509ae32b29d7c4a5273b19141865269a4d21a3a5a0c69f0d362d029c3c4e509ae2e129aec3491c654d0e26f935a82df112c0b753398a7e50da002c2b500094cc607193389137038c44d51e18d52501a857d1e1215d372e2f38dcaa29b039c0f0481b838e206a1b7c2bb06dd3e263388f889deb023477a4f0581f645324f3c9e71e094cae0e19446a647181c9f7530b81de4f121fac44f07e94bce020934284c70aec131482b888e20aa411c2bd1045206601c881889df14f42774831839e20c296ac04129254a4e29793aea3b303bc9f251b181de4c8a40ac067102914660e7851892071a7c4815193809a50f286cc1cf2325419602a92d4a0a3021c044935e85130a2445d504d88ca0b4406e4997825612f2449c1f304690a2630689970c1e18140428089112608544d28289270e4d72823c3750f5940ee1ae87aca04f178c107860b27613f06163823a8e771fb439d46f3805e006c11040018de600040078fc0a00707cc11c4ffd8616191425143f3873e0fca7fdd2fb02d102ae07780aa9f7f07b4a1f4f8d80b604c27b4c52b1ed13e2626d847909a53da62998a569e5736547c690649e4f14f425c4a4d96ba327c08d8a4c8a33044428c4ef580da03ac8d842a781d60a9a767c1f5043d3af6242851e9d33073c9d44e958b1a00d2744c1fb23b13a06a34824521b139be995837e9cbb39745028211141d3976106820f144536e630782f4939314fc9ce43338bb217541998148936f07cc11e441d86ae0e521fbc2c7046d0a4614889b709be26ba148c4e509b627220f8c2f9233507be7409491052210740f783f7080e397420684131b721ac40f84db99b7215dc03786b5291e411a6dcc06f294636e20f8c4130aea01bc0f88e6f037a4142737c06f204907c6209806f204a10342038e6f018601bc00b93e503e23da2737c0e70d5a00ec2bb856300de01c40c8933904e652749498e6f048a092c8134e6f881a101c03781f120753976037806d052207bc6b08e6f053a3e2472e806f00da0a442ba8e99282a3a242b183f70082038c0c88e9b1d2a09cc99c4e9580da0a4403780711d1a4a4c1218e8a9cdf101ca478e949cbf14ac23d84a2932b1ed43f08570913701047fd42919d02400c14848478aea4cc2418c51b02fd0a46a458290853b15dc35a429183de20c4423829d07ee03e4069807100da018c01289951d7a3b8c7938f0303720e7c02480e90566226c37586c9289a07a477a8ecf04d609cc14893431cdd26560f78e8110620a741fb80c3002e111c7df93e5108e03e420380d5018601c403684750aea13cc4ca8edf1dfe3cac15984cd1d7206e40748752932b1ac435980d10046005c01289951cbe3ff428e817d0cae0d647ffc21b0b61397e08a806d1cbe06a44334fbf9d0220c414e840701aa030c23a857709e63efc35a807100da3ffc76f8eff048e3cb27dfc06d0cd226546ba4fb78cd6199c2804f898186005c9f24f7ba58e0e5a44dc7090dea0f9409d462d8322038c979429d83de20c41fb841d1d02101c06a80c3113601b42038f890c5a3dec06a80c326260a7427e8474853b01b47c4931f293a0344036802304e60d6414e834902fa0c4c72f9347110617c47394f899afe102c6ba4f7b80da3ae42058ec090633a04801883103de104c20690b4913715dc23a483183de104c20683f71d02101c06a80c308ea039c07c8027002e158c2ba84f310620f640dc80f91ef648e439681e103223eda418c5630372039c0618017113620c47bdc87322e9226ea51889a906348e4396883103c13c46247865c9d030fdc08a8e7e9b2b06440c48f7a9b2708fc1c4489ba91e0354061801708ea4f9482686b482cb01bc0b24873838e21b6266813a908345bc21d47a3883239020f7cf1103de1e8a41bc0c3002e02a23d1c07300e2428412490b8883b0fdc1f0c1151d0107be0f781b900de01cc0de904b07ee01b408a94a083df101c06a80c303de11d21dfd40f239d07be78883f71f121cb40f7930b01ce00ec039807100de0efc8188e0f01f220dc1f09116877f01b408a806f04820efc0b083e18aee0f821dfc073002e00949a08df883df3c441fb803b0e561bac08a807300e201bc036806311364cfc6c9884102c2135427984fd10da21cc441866308f219c42f88689104a20743d187bd083a134c1df80f929261b247ce8d9503dd226e78883f701ce00ec39586eb00e61ac435686b31f7e4d0c1399483293a4a4c44d946d21b3090486c5293802e4a4aa4ec0d301864c7c17a4fbf80e601c47ce82491f7d3e262b18f1107ee039c0688073004607840c3930b1f11364e0688187004601cc1fb8f1126163ddc0bf85370322101c6c9948f1f6a10647df4d9380e6364c35a530b830e4c2aa49c19125ed513604481ed0d914bde071809aa2df4e441ec514d8082063c09050618e061c5a826c027002e14f41ec4ffb83224bda788d4910ac601b4039806f1d2e35dc1fb8115080e009c00b8ebb037239fc2bb84f307b20f847928e6d0092064407192f69e1f010407190609cff01b403781609cfb195c25e43f79ff64134039806d07ee3c3c78843f79ff60fdc039806d1cfa056c73f4fff8c1a265620389949cfb41347fd8e7d07ed3a56037806d1d2a102c74d4e7d9ffe01b42058e7c9fff) (ReplayFast.packedGroup 6 0x164e3398592aaff0ef4abf55358afe181ca9a4af589be139457a55e9842a0be4af451958c0e46529aac4df26a92f8e338867317c554d62f695349637182c3038b1aabef1874a1693030c5d57d61b48aaeabe71e243745093a1261a3a2c9c66105f21b5413d8593103a0c2c2ce8688a6fb19cc9be55f1889610ca8cac6892127465484955ef8f7a2072af6d5c70ea957ae1e18c908a9b02fc3ec854cabd319e492c951cabc34f14af08560abcf0be4404c679101157962bf85fea36f1a6c8db55e38ea21fcaa32c2150e77519484942578e76095a6a1c69d0d36350a2e2c2290b8957868f784652789577e22e8560abbb0edc22155db89f25182a8bc3c316a55456a8a9516abb34ca420254d98cc25362aebc2d50de157562d5805f0435574e27f9460a6ab19c49aa55d181b211d2ae7c3e922f5573606d82d106cd572e22e924eab93488c3cb55c7a3da143aae2c69d0d3633a2ae1c4ff2ad957062a287deab7f0f342d5521580be48541ec55bd868a1a52addc02f0066123aadcc52f16c556de22e843cab6b0b5411a54f9a9f233caad9c5850b5d4da63389368ab63151436055418c1a5262a98d5312a8156be1de95ad8c1a16caad5c3bd287156a65e995a78c122a9a8ead1d50d195696669860915c9546ea8d8b6ea6c7007401983d89a7b1a7434d8d3ca6b74d8c3af830b0c7e18e49ad55a399e21824575496183de2582ad0c69d0d363432a93c6730cde2f72697c2f90ce60c6268bc2e10709326e341834889c7345c2718c9b2b41345e68b95271a5d345e6808d1709c23272697ccbb09b234baad0cd0909ba328aacfc4df16ad567626f8b7cab37493caccc45d08be548aacbc6730ce22c9a934c65f24d156562948b668363023c04681b0a36b19948da55938d3a1a6c6a54bf18d3a1a6c5f8536390524d8aac8c5291795563e06d8560a44b048491281e0ab1b0eac21e53838a8e4e0c286558b99fe182457955898a8204ac27b84beab0f04ac0d9558589aa12faa64c4770c8a5322ac1c6530956479aac0c20d061555fe23b84b6aafb176c2eb8463237d55ee08a9426a993532425e557983f2086aabbc20d2a3955d633994e6a847465c40f8643284555ce31c9464aae314a4674556f86ba1b5aab6c347235955ae08a93b189f24e42865d0cb276132ae26f84e9195555a62948ce4aacf0b1c317556599d614a46795563aac634fc2968a82aac714a42988a7c932f15044cb5561970e14a45c5555f8cbe4d6aaaecc690a52319a9b0c65f26c149c60ed9270aab746543445559822a41e256dcadb09c22bfaaabc4e11a5155562708b7eaaa729842988cf2aaa313dc25c554f99da14c452d554d98d214c451e554b96d214c450c55498a72121402f805b09793ffe3068ffeaa83550466555478c0e333aa34d46904d51b5e36b868aaa8b551468953d98c0e4f649f0554589be3412aa1c47d1a1155062948cccaa7f11e469354ff89ca53faa9ec52b19c946de8db93e0aa771f6c3ce55398786325aa34c58928d154ce3af9532aa6f14ac5b3537d85f2204c9be5535841e465aa99c639061554c6295852f19c52fd62728bf4aa5f192432585d4aa5b11e436a552b87d21794270868d104a1fdc2e1552985f219dc36a54c7a98e3442a57d4af20f14eae1a293aaaa4f136c2738ca4a7f3198c9fc5485a90a463aa92c5eb2645548e33d86bcaa4319dc33085df24d5547e10a951d85f20c2aa21c47909490ede1db9442aa2b181ca8a4fff8066007c7ff551b8c122a52a8cc0f505e9545e67b860b15e154563048aeca7cb09ac16293e49fff0ee41d58ffeaa271394a88c11b2961543ea858a532a1b14c4666550b8a5e14cc52c550989be298aa83c4df1991541616d82a4aa07177ca0855018c0e31aaa58d31d296153fe26d8cd8a9fb136c5bf54fb854a20f415454f989ae3382a7bc60719d953d63038a5aa9e7482c34454f1a97e10f2a77c211276153b626d8a72a9d7114c21e539d8d061b02253d39d094d53a62728ceca9cf19949ad5395a72a12a2a62d4c51aa153961d8845b0879538e26f8d10a9c3181c40354df88f611e469054dd89b629c2a6dc34902bd536634d857f0c0e535e8db85a2a90b0be4a4254d589be3492a50d4a10d19534e32f8661172534b627484e11a5953461af936ea99f07bc4bd494383de250a4bcc1ef12f1533632f866511b54d0e3389342a7071f349c154cb81e60202a64c1150619531e26f8d028c03181c30054c589ae34d2a61c6730d15530634d85810cde204ca5554bd88be0b44a5e54bf87720eac2d54203840607d42d6503b8c2640eaa5ec2710066110aa5dc4db09ce32aaa5cc4db1a5952de17c925920f152d61de85aaa967072c084817ea9631a349d7c81f0eae1ed49d754afa81e1292a56d4850d1d52ae40f868a9d07201c3d8881f23be3a0c34554a98b0a52a29f7d3ef094952a633e85d4a9471d541854c9b89be13a464d54a18bba207aa4ec67b2641524e02f8220a4e30e24938868aa87f11e4a1f5491803e0882a41c6490d694e0623c93809ff73fec0b3546d85da0ab23b3c69b05f21d9a8fad35f23ea497aa34c1f50b61513608d9292932b135c08d81db132a4a4aa23c0d3006950fe08d93818ce24e029b7d36f231d50f610c85b0a86f197c3318b7a916b07bc45a541582c610ac0af5407823612a49f7d40f0621)) (q (ReplayFast.packedGroup 6 0x24ccb63869f24be26fc9be82070a5e51c42cc9343077a27bc30285b08a97046c83c44c78cda137c346881f0992151c32f84c70a5e15142a596c712fd131e336868309be1a3440f8757099213342a381c70a8a197c32884c70a965b1c476891f05f21a7c92f88132686081c2be86050b5a26ea2a5c1ef0eae19b4329854b12d626cc34f82fb24c613dc40981150afa12ec1e889de8eef15040959550898f1ed426f929302361ddc2634843a0a2210a263c64911ee215c29d83570d6a238430284c68eef07bc1c0807300e20f841148ff3222d152e49285471255134e17d834e898f1a7c9a143a789ee4e421b6c8b92d9219b4340868306da23cc4e882f928be179c93f831c86db1a0c34085451172263cb64865f0cda137c2a585470a92131c48389e105f240047f1881f103a1d5c3b0831d06da11e4b6389be86db0e046b182bf0f7a07bc037806d09a61b541d383f10f361ddc1b6925f2ca2090411f88a505de3a426b1c06f00da358a263c98f2d92137c45c866d098e1a3440e87611b620be4114831c9b6319b426f868d103a1ef4269881f0eae197ca318db10cda5b426d8c07100de36c436a85b720655b46037806d0b7e1b546b1cd6304820c2aa31c68305f62382263c98f0a8e1a0c340854500e601c40378479098e40c4b6896c728c55b46039806f00e240c4341822911ed5b1e32996c6ad9f0bfc18c50a1822a057a7f9c07300da01c4770815b1fe6428408d811d2d9b039c0ef96cba4ae01eab64c67b13515b1e29c948b0a395b1627b9106ad8715048ed56c187a251fab5fc53309515af62669108ad771a7c17d86d4ad731d5c34f82fb0daa201c29394c88db31b6434456b785fe0d7c18c56b5840e096415256b38c1e0bbc31756b18682513a73ece7d0b61429e30683d1214d27ae14889c109ae27aab57d3eb04e15ab62e9964086df07041b745fd8c0e17f2af2c6072bc95436299950ca7c3181c9f04ef583aa3bd2979c0e325e505e629d8178ad131844b4453a58a724e92a69c66529a509f633f834504f907c633281f0905b0b0c41646cf80ce1b3a900c1b72401527e033949ead5706e4b2f53958cc64e52173c2ed05ce0372b54c58b237d5a9e33d86bd05ae4f12312c6810c4a1afab52d5f706d15a8e08d9262ad4301741ec569f89e63c9a9b8c62126e15a762ac9320ad370de41bb80dcad33076c298856aa8db0284a36569780b201740d45657811e024c2914f2993ce3ca4b2b8f3cad2b194c32a8112ad2703ac0545595ab2a2da2b48c587079e16aa002c0e5000958f6b1e85b2a88f0334a23568f8e2a1b822e8c5d10cb94cfe1ab933ead1b322c2978c90ad1712142449212ad13162410b85ac8407080c1385687860e484ab42c5892cd145c69868270a1cf439c8b88f3cad070aac15682e904e15a0609584f30af206a428c84b8850b09741425611ac16334a62bd61109b6139c62b5537aa6e2d8ab3fc12b272159f62798578a8670974b2894330bfd59ee0e781a8a70714a49c15679879e121c25e5127a24e30b2b3bc6091865449e2948c2aa1a3497c13a92e69f5b18246374fa799aa14bc6794f919f22449c7d6827921b53e467c8827504fe3e9a7c8cf9104ee4342b3ac52f18c559ce06080cd05e9588606180d305e905be1d285fb0b8205ba0bcc1792c4159c6162826cacdf3ffc21e566781b6599ab36c25d069959ae3069439242a5262ae8c0c52ba148a606b9228acd318342d6566781920bd2aeacfff088509be0fa826ea69719640fb95d4a61b031c98651f5839a484a8a1c25d23e9447e017934a9e773cec88f82452285599602f85aaacc711042c383ab0b61598600587e6acbf03e409d565d85de0ab27bdc2ef1ef60a92b2dc5fb04c944ce32b85b09e2b3c548998245220d14263b588130a120d3aa1bc665286d596619b8155067d3cde79b8f3cacaf102c79851b98a7612340bc91b92a8756dc29151b98a76589428f843d02f246e2a9fd5432a7e343ab2ac1770a3d594e0d381689df717ec0b748499df63b2442490c284a708341295651841a497ab27c4790c124fe2b22c3052c89593602c9232ac97074c0b3564982860582b1dc2fb2983197ca604efbac763beab23c4532b1959161838034ac87115c23a5137a26e3c8c1229110a1f73a6c2668f349e0f3c1c87d82511dcd3c1e12382491e0d590616a8236ac7f11d422c862eac7b0f642c385acac77092c11f8edaac7305dc0d656379e3244d4122910aac6b05d409181a8ac6705140b056318cb60cdab17c4e718353bee87888491df558b618483ae800301ac00043358d76074c19a562b8a7e4b32b14c105020e1972b0fd61f21e2092477d5627a42606a2b12c53b0a39588e1a2833697430bec17c8ba09aab08a46aa533981ba028499c5621891a147a96fc35f25bd587e12382511db52c761148b1cac3b14fc35a561b81420aa2b0cc50102c1585e1ac80a105da0aa2b0ac48b0879584e00b802700da01cc1ef842ea97752ec65084e11a0d584662a84e118e5583e9db81608bfb15fc2fe560d8a562f2ab05c52b19d1578e27e91e6ab8f571c417428babc60a2ab04cceb0a563352af4c6612bd1581e1e18c98ac0b1564361560389fa5182b00d3730d79550e23d9542abff14bc66753438cbe4d0aafec4df170157ee2728cd2abf347741cd5573aae6168a74ac58b1d29) (q (ReplayFast.packedGroup 6 0x6ec0f187310da642dc8a98ea504ee09fc75192871d3d454e3359152a2af0e9422383f0a16f42dc8a9d31f1d4d42de1c092bf1d4942b6754838b1d4d42ae01c807aa10f038c756901b007206e4b6581e2a0ff4c4c23584732d360e5a822c6730ce22ef2821d1a3204714f427981690af2058425c8341021b074c086434f85fe0d3a80fc1cf02f91a4e02f8035079e1a4a7fcc089010e3dba7f9c033006258b2793d047012d3af602882210436379630885aa9b6307ec16682349ac7353468c84e51ab1278622d83b10809277e07a89a3884a02024c2c3ab2b6d1866a9d861892df019c034831c8357183c0d5496b8a6e155428f495d85aa08ea4abc19103163fe474c908692a3254431a957292a3508c345494f823614cca58494b8a8e4e4a4a1c2d5136d243e332937c912318742ea44f589ea2bcc44888950bce17b45778aed120f1834b52469380be088a27ac4f52ba62b4c2f485ef15de59ac57644f5920e13d4962869315de194c32885e323a22bb2483cad309f217a49628aee91d308c410d48e5822a3c9a458c6570a3e148c1dc95b68427084c92f489786aa4a3242bc2ff0a624d5c1af871d24a20d3a428c50b20dd212e2e085bb22ad21161d2844700d6022c0df86fd0dea1ebc92486eb086649e40b6809e90870e8402586cc8fc700ec07d818901ce05c4b47807a8fc3071c261965e8fbf1134a2547bf81e601b40ea870a8e03111c1d283ee8c8f107c97545cb81f606dc0b845c9882e4c522dfc565037a45322c1c109106115be01d87008ad7071c9644549a5aa4d1440a44d1885a03cc1f5c5752c850e9e0778453014e007c221436da0f6404c266907e86cb42b485584cd203d04d62e58135063908b629c8ebc845708a42e441dda4c6503c94941d78c1e47020e4c35d2b6104d626586d4823b1e6c8dd813a823301bc036816680c719ec1b6806309aa01bc0368c9b02cd018e1b6811903921f7ca6688db074e0d943ef86530cda263c08e868113fa1a0ca67890b05f215244e084790a5e0fac1f6884b0ca201c403680630ad6075c0ee856f0ec61efc2c1822d09a204d4115422d8fbe1a0c485866d2d6e24f2115c2f9045a08ac2df922d0c8e09ec02593968adf1d5c3da951d28e215bc40385838d3e24f22b7c3bd040e18142cf85b113e915ae23c94810fc21f8c3f487570f821e1ca8e84d107120e1c18b824b1d6515263ef898f00e201bc27b884d2aa6525c811856b21463794265932f0fc10d9608c81c90fbe0db4a67865306ca04640e487df11b61a0c48582f906da0e9c336806f00da270423c84cf0f7e1d5c44b830c874f04640e487df13ad072608c81c90cf6275a0e4c67b02321a0c1b6868113fa0d240e44365931e01cc27b884d292e42da0e4c90b01a60344039807100de07248229103062e0dfc1b241c980e201bc2668229205d04de8ae91530b7a441a08ec67b12b904661b68119116204dc4c7866d0ca204744a7868311ca250ca4282070d1a207c3da82f9290a509c08a81c9074e252a0e4c52f28e20ef4487869f268618142cf85b112ad04764c789510a8e253a08cc137131e04642a389848233046445c86830cda1a1c1b681c911ed04661b681190a7214ec3438023002e04c4037806d1936057a08cc98f026e22e4336836d0ca6151428f816b0ade06f40ee81db02320be4a1381150626358a08cc98f0ca619b4346881f0ed6210c3ab81ef0cbe018c483854910a21a0c422885711c223b44ef869f05f6134c92f836126be11e408c811d248207ac40985830d9515be2b788e8920f1a0c47948e98d0623a2428c68311cd15be4c7856f0a6214bc336868d10521e1c1c381ef06260d7c4f08913117219b43298856908b1a04483456f8cda263c34688270fca15c21b2c07300de410c2669148826f1a0c3408136839301bc03682f9112e509a09bc98f0cda1a3441387e513465a644c2881d0f7a1d8440f875703de1a1c037806d10a222d44738975108a0be4a8e9427022a25bc09b81c912d61244b0c41c9904e1f940ee856e826f075c09b8365240207224b7c0f9090213424b5c04703de01cc038806d00c6048437f87050dca01ec4b584cf1dc211fc9f1496b87da0fac4b74851931e19b434688270fca268cb4c8985103e1ed41b686531b6221444b58777117d25ae343896a9b63263c33689851346194c1b6868d104e1f94b4c885713be04546b1c68700de01b4a6d49e186be247a4efc68d103e1ed4949942705f223b242bc06f00da13dc426885702c20be4abd49a3930a263c1b6866d00de01b445888e512860be44d1894b09ee4834a1349a38d0e1a3440f87b512d701bc0369293112f0454a6d484d8a824db2264d57b2721131e29791d486db0db445c96c9131e035406884c709921584426866d112d24de34f869b126d225e34688270fca15a42988866909b19241ab853b0d6a19b4346881f0ca6522c291816b12321dac9af860f1346097444844c9ad92263c45c84c706da194c264884d29165892426c4c90ca603440618023002e05f428f86af0d6614e4053866d0d062134a318857285223b2426c2f9290a509c103820d2cba225c08d884c914b05b493d44c98cda1a3441387e50ad214a44c444c7931e137c4c2436d9172263cb64836d130a19b4340868309be1a3440f87b50eae13242a385450cbe1944263890713c2) (ReplayFast.packedGroup 6 0x5472694c3491c6d2a665c5820f15313426108820d16211fe63fc86671a1213946704d098ff233643338ce109ce11b46464d078c860c2a3fccd2924b6341a36dc6db0ff1341e3358b730cd2340c3338d0912a2181c683528d8cd2014411081f5043a1ab4354919323560aa2943c7950f89496e334866b24b60844681527f8cd219ac688821116e949ee9518700a103182c84051d18dd64b528e1c6ab0c9a470c9db89e10a452a26334866723a22a2293ac6670cd6328c5b0811b14a146de30391b6a4cf1aac0ea8578a4b719ac5b1416f9bbe37ac6eb8dd502de3782916c29113ad20ee029883aa44b19a4335883aa3c7199c3358bdd180a13942368bf6a3a319a43358a6709ca29fa694d1b51a52199c6704d298cd2139c27285ed1a5211b465351b58cce19ac8da8d08a37b10948c951b58cd219ac2f68d028f4f1e9c21951a78d5619340679149acae1582724c4c509863922892c2fb06a709741a945c58cee171286bc60d201218ba86ac95d1f8218ba129d26704a543260818830a1170d7c8c5838504b25412843c0a10559421629991b483e31a6c2bf81f0a10719ac1ac932ca10308544a8507d82da203283dc2d3064a1bc2835c21112a1417e30885aca0b708a4b675043959e321c12e8c109da7410ca2d8ed2a087410c122824121b9410e864824b21f93a5e032806700d63a5a81fc24d047e3ba281ec1f32379406e1ba8398a02719ac29c86b4a013548c98191eea00b13cc25f4feb81f206e49124fdd8d5e1acc1544fd9809a5a4a7eacabd04222a3a7c1d52509ce556a5c9d47108f2478a556cf83155a2e4a7e5c54109793e0e0c88b929edb06440c48f6c9eeb45242de90fe9ee3194cb184f0385a209c277cc67704525ada77bc45508051b768c5835f0db93bb677690e1226a08fc8854eed9dda093412190f09ddb435412390c29d975a6c3604ec78cc614cc4034e8b9d16063c0c48f869d173dd40c8905e9d133a2c7ab49239d123d2a457c8af12453abe9708ea5803e020274ccf5b1fb2062c7f54e8b9fce062c7ea4e899f96062c7ee4b939f0606247b84aad831e416a398c20d041e2e4a393c7271656083455647278422083c546469380a255e2172c72701b907961228fa0813f00f403d40439d1614f481e866b0d6a470407191a30d26410c75783810ac60794396872b0dd6591c809901b208212cc2bc87290dc63a640218e890e621b4c752809f24b60b9204fc0e3013e026c01c94a51d8d3a961c5816685cb3a941728ecb048a3bdc779840f1df13b2e7658ed69d4b402487b90fd08263b62748c23b046e0cac0fe4e8ba07a14f433591c10d6a038c8d1869320863abc1c0856303ca1cb439586eb2036410425985790dc63a64744805d02ce0e2c7454e898a7a12cc3358e888087010c744d31f02cd010e021809904e64af40428e91200a3bb47528f031e023a2407f83a527c63b62802c27904e6081c04a90051d123e442089124a07b11b483590429d2340fc7488411207941ae29e86b10cd6523c02e860d07b600b483f506980720262820d043096612bc426501b88da0ff280cc0ff0275404e349846d208604ac523500981c640241249137208249d484050099dfa3a9493a8e909d9700e4128809904ee43ba745c0e31d124a1c80490131d163b0c86390c5082242aa745c2451d963a2c93a8e9ea02740ac86b906924ea4302804c0e3257a401477e8ea51d2249d476c5005a1560904740841121f13abe82191a3029a14f425985791d5e0e541cc835503a601bc22b91dd0c561eb404b4eaf8a7a12cc7574eed80864af477680989d5f15e40e983751ff53ab61ba80969d4f0d5c0d74e8789c219c42f886892416560273ac1b92d99255e80484cd20091a4e821853d2026468c0c3818b0d2612cc2bc8e991cea0e2c3238ea70316255c20890849ceb14f42598579030e3a643359013080e468c0c586931cea0e6c1fe8e871d5a3aaa743cead20f64064122923720e139d61c693128d27404c8d1853d0d26410c2598579030e3a64259840703160ff475690848d2714f4b3e9013080e06440c58187234614f42ba869309720ff486c8fd51cea10447ec4693830e3a64335853d2026101c8d1818b08ae40741cb805d06aa1ac42ba81ef0702158c34983cf1d5a3abc88f85ad1d0e16148d34eaf86aa1ac475785890b5a496c8df8eab20f6091483850178376405a743c0f702023a1a757c03506823992349c05d03de101c1ed8033005a00c41d4869320323ab67568411081e3aba756cead0826423a743c0e3010a3a1c03381b903c61cb439792390276406426283e5211641f415a80bea0333aac835824b20f53a1e743901b0822406280ec3912625404e84186b12086062c8d1908723a20e6c0a6922d1d0e404c128901ca45b420c35891d120860e5c29e84b30af207540c393a8a3a3420c358853d0cd64c4a843c53d208612cc2bc818723460e042b184911d32421a8a9c2bf0fcd42de26284ea85cb09dc15882e4a10f06e4099818b01c6421c0f1872d0dc61f1c85584eb098a3aac856c41f07f9420e29e80e32346062c82184b30af2061c3358e990d6a0e042b190ad21561b9439781e3036a06ec0dc90b7210612cc0b3837525f5255e0c38956a16f0e2c0a69016a15b14f407191a30316410c2598579030e19ac74c91c10d6a01741c08563215a))))) (q (q (q (ReplayFast.packedGroup 6 0xff476484070c96192432786ad0c1e18ac2ea8e731c8a390420784131c8635d40ae919302a63bac19d4e73880e39ca775d3f527e20aaa764c667069234a47178e2d0826468c6b843fd9e323bac777840707fa0a647648df7049e35d21feceeb1dde101c77883fd1ae93bc622a8407237e3bcc1468f191dde101c334866b07ae3bc278cceef080e19a433583d71c893bbe17782731e3201d40328417081a10647298e4b1a520c4c790815502b63bbc6d38de901f220549a391bb1b320a3c14c8e1f1c02539404481eb10863942790cf19083238da78dc455028a46fc01688109e33101c32586490c9e1ab4177860f1e3235fc694862b251a464c77585d50556392c9fa84091ca605740a9833a9e33199c177840b1e320d247178eeb1ae13c6620a840b080e192c324864f0d5a183c78c8d771c8e18ac0ae928d2326054c2ea833b27ea0aaa78cc40705d23bac31584551e3246fc01982711de53c666c086690cce0a3c14c8d6d1ad21674a728d790bf617c46ad4d298cce34a2779c033003e4782778c24f1bed3bbe6b084191b813bae20382f11d5d3b9e00f92e09dc7057471b4ec980b24892739c6690cd60f5a733c753293e004e00983ee9cc7398c870910b04823c62731ce630492090c7644e63a186093c76d41e583ca39cc73382471cc539ce12482511f2d07967d781e51ce53b4eb0f96369d8b42bca2a8ec09d0b4d2c10e4e7b82ba1f5a73cc0ef2c85203e73d880f1d0a09147fa4969821e05f2407c969048e39e23ebced3101e1f5a761c59d193d203e769824d049e090c76c47d7901e1f5a744c0f113e3014c040499f803200ac4f8402180423a24486899e8043179c01048658b0a187434088650ba924362c2861d285a1a0448685d49d53107c2d548918cae194c44849fb88f2136c25248a782364212440c08d011e06a444089fb1fbe229a750d18f23d6462a74ccf2b1d313a7ea0d886a9d27024c046808f1f163a4c83181911ef13a4e049808d011e3e2c7eb44ef87a24e9c2774e8f932614a44c64e89804217b44cc4e69811a024498249f184365502486c647287100864d68021019e00b4486840492d309241288fec921b033c0168021237e19f48ff4871811a00a400c808f035e04c2432c0cf005a11b48df486382da2212072c6550cb21752010c0e5004226b219ece8f1f910b967be9055031e3f6a010d3ab050221941248251049e518406680cb06fe008406780c105ca023404784f902b606a419e886310be216c96f8854867b0234047833d1ee64b4c491834b115d2196a3b89d4901f0924128824f2181143e223887087b711f4287433d811a0244047906d1f2a062c84c426181c2203a072c0e5275626b208ec18f1efd039608e80e5019e0334065802101820b94a28867d135903964ea811d01ca0cf4130867b011a023c8f3869523fe056c0d48e6107b50cf619e8611018200640158081217e098427f91ff27361944422d1a31d7909861a48260867b033406089d505e9098606680cb06fe00ac11e890d12be25044ff835f1ee9097e7bb8e8881cb039406680cb13aa0dfa072c11d01260234048808f12d20cf4432890d1406257ca04894113e20d7c7548ef11cd23c8477e8e9304be097413080e5108927e6306862e93e302440478ef328523aaa432d461278a03042ba84ff2c850f6e44085e910c90cf619e896907b6257a4b4c08d0122025c308835505510f6e486894106be0e0401080cb019e030406682e507b627fc1a48f7487b7468ca1c411d823a0f6c4b44977819a032c4f8496992d227e42f1897693e3025c1bf497793fe033c06680cb00420304172861d0bb125a606080192ba602024adcf490b3a3d5246bc5370a450f6e08e89ad0cfe030400c808109fe481a19ed46102ba0a0208ec11d1dde4f8c46b94270b7216f418980cd011a0064048802b011e0a0411b82211d863b5c7508e631dd607ac13c83db1dba0dbc19e826287b70c9c35d8e8d07b63b9a46bc0cd00320244015808f13e227fc49a947712b608dc11088d70422497c74f8ec51d861d5c1a5824725b91f5ea2c8ec2823b3bbc9f180cd005608f40498091023a1f5c7718f1b1dd616e44fd411d823a1f5e2de89f113fe51842de87d6823b04744f889ff28c21f5e27f85ef12ed047601480cb019a00ac11e811d02923a3208ec0cd005608f40498ee3088e0234731808f1d42024476b806b019e032c04180ff037e0f6c77386bb1dba0aec1a5811d098a3b942ba85610a0605cc38c80bf01ca18ac76c411d811e3a840df80ff01263b8c3eb8407023a1c023ebc9690bc2273a1edc08f1d4206fc0498ee3074a111c0168019099a142c2a887d7247e0fbc203840b07b63b7a78dced70bf63baa789c18b03c13bbe1b492350502280c04980911dde3c4c30e85fb1e3548d630e80cd005648d42ec53e3a8464f8c4d6542986963c7a9f1c67d0d2a0d14066802b046a3b8400c93e2a84f178c4fc5423819a006401582371dc24f8e12182211d994e5e019803106114e4e2a0937d86ae4e827c1d55b27c117ae2f58f82a6db1a94835c5ed20d54d7e298852f14cd4d5eab88cf0a68b18441ea943c85fb0aac07680a6822f0bf408b830ca4870a3c921532f8d5a1aa4048808d0552025a996c37513a94bee0f996aca5934a6c2eb52bf8cce19ac27152bd84223472951c6731fa2) (ReplayFast.packedGroup 6 0x199c6e18349062600f46df88148d8f3664147816f0d8e093c70f46c79b3201d433382ef1b8605bc1a48de11bba058433581391b0a066c189827303d636dc07386c69b6f376c6d58da91b891b1e33382ef1b8605bc1a48de11bba1b1c1278e3e8d8f05bc0f58d9900ea199c1778dc302c219ac09c8d8503360d2418982730d8e36f46e78da99bae48c2363c16f03d6366403a81610cd604e46c2819b007a09cc3638da904c61d0c3718db68d8f06ec6cc80750cce0bbc6e181610cd604e46c2819b030e0d24189816f1bd24534396824f24721b1a6f4c1bb02de0bbc3338dc306920c4c01e85631aa236fc09e4ddd829a0ca46ee4de185de199c6e1834902de01d408a81612c6601bc19481e91de209047094ddd848236726ebc7092492098a6e1c16f049e38da6ccc3fd02de09cc130824f1b31364626287f89b0b015409848338cd219ac93a85ed14990f7e02c86690cd60f7a0b7c2e905de05bc07380e11ba649cc6c2474180ba04c21efc3ab07bd0f762de8dec82df0194325864905d20bbc31583fd07ba1d046e98ddd1bd649cc146803f1de6375c15e88331bc6364421194eb0baa4fc40b748338c5637ac15e8d8507fa13544198d91a9d637842fd8c96906718ac6f586690cd609cc23494eb2c2607a46f081b5089602723a0c3dd07fa18ac325864905d20bbc30782730e8216d42eb85d500e211540f488330846370c6fb927303e64d046c8805b103206446d14dc3836a019401f8dc3051e0a646f78e03057a53946fd934d00f5370e01f80751b8607cc901934100b658ca6e1c1b500e21ab41398dfd0556361c6d8807b10320c4c36f818b0e0e371c0a292b51b5a37fc261813c9067115433491bf0066007c1108df704e2380c6f782bd29ca37a46fd474187fa18ac03286690cce0ba4419807127e208dc9fa8e011c0600cc0f38def0e8210046fc85b91c091d063158e03057a0224139846929d607a46fd81b50bf6112c3a0483387ba0ff431582e905de20cc939828d1de638446e18025002e4d02708c4011c1a39146948e591c2a387c7258313073e1ce622788230b821ce2706c6690cce1fec702ccc50bda32f26e1c62b07fa0f74419828d05de0ba49398ef300ca09cc234843d03d206d46e18e451cb236647288e15007e112c8bc4dc39b86092470b4dc39b8609247068e051c220af46f4c3a11df5370e03285bb1b12381470890ab057a4d321eec62b0cd2192c324866b05d20f5c20f85d507ba08dca4988339c0209246f643dd8cd219ac00e92b083d319a435682f10c1e1e6494e808d27ed04e6334866705e20bbc00d86f307ba04e4080810303d20d240918313106636b46e38dd32462039c8dd86e507fa42ac0538d86906719a4335906707ba04e4091801b05e2370c419824f1c89370e07380e1014e3612419c2ef0cce07a41a483130272040c08083dd1b8620ca6e8c24f1b81370e1278dc290670bbc33381e906920c4c09c815b020604041ee8dcf07fa36f4419809e9b87105c04f86df0e0e1b1e6e092311ba107a609c810107ba07a401180290f3201d4795816683d304e40808db50206373433486f31be60f7401786ab0c9a0ba46e181d51c6a147c6ec80e71bd238b47b986c70dbe07a43838e0924620c4c9364de98cd219ac83346c787ba04e408086690de637cc0818dcd1bb2039c6da8087007a019407b8f730dbe1c1c3638873074238bc8e48e309b8719243278339046a1e961208e0882730f7403a86690de603dc33382ef1e3206d40a0815f06920c4c3d28d9b1b5a374c01d813901ce36fe8dd86e51b6f0ff403d47a585d200bc78c864f0c9a050408981cd0c920bbc33383dd00ea057c1a4833f046e16d418981cf01ee18ac1fe87a50dbe027c073882d849e37a23d2c1b50e0e1e9409c8dc31b6e20b46df4f199e32008c0148f2b0f313dce1fe809e9e57199c335846908d6140278ccf1907ba19a43798dfd049e394a790c66726b93c6626a83dd00ea008c01482f105d23bc406e814102c13bc6333866b08d211ac2714e4d9aa21fe2720cd511b5a13146fc4d518cce19ac6a88e4109ae137c5bd4e419aa2199c720927e9aa319a43338e4d24fe136c1088d509c9b19a4333866b09ae137c95e45f38cd237cc71c8e331b6a38bc70484c50b822e0c1088d3087bb0bc41ee82ef05d217ca724c4c5098236fa6ddc4c30ff125ce6dd8e471c921fe2421c463080917ce00d80810cd21bcc0118029005e192c324866b0c561094959846d08d210b42ea80dd046e06d40a085f31c8a37dc1218e0c8be7192432585d50cd21bcc07b85f31c0236b46fe8df90ff6131466e45f38c9619242ea804b0be634a472c8dc11c963854189806702720e7c0f485c12376267436645f38b3a17cc3fdc7fb0b7616f472647fb9c2e16e470745f38cd2199c3358d630486384a1eec2ef003619a437980f7006200bc33582e91ad23b2418981431ac218ac1fe8d7f1ace06e409c870f0ff60f7423683df1aea16742f98237048635aa2f9cd7f0cd2192c324866b0b6a17542f984231af653a4a71925a87bb03dc177801b1d92050c6b0831307fa359c0dc8139237635fc31580670cd21bcc6b480310c961924333866b07ba35d42ce8b5d198225cc10485e7108632f46bc91b30ba93bbe26d8ca69d93199c1a48d709ce7056c6b84e4189b62e3a1fec2ef1dde)) (q (ReplayFast.packedGroup 6 0xc4c19583211eae173c32e811110663d5494593f32cc21b7a2e9c0d70ba64f9a6d4c0e7036a104c266844d00020b0c15a8f611b4718ac7a74d9d9b42396c6d48f57089e36746d14da99cb636a46cec1f31b3936a607f8da11cb6368c2258f591b3a0ec40da80d901ae396c449831327e63d5420f91be9b4703fc04381b501ae1bda6d0ce5b057a0adc7a68f4f250a36761278f489b330c4c11a4d9788d24a6a6c8c1d10291363e1638237058e01c47a88f5f01e200841a08db92d4910d61d084348e6b109475291a0845f16d41668f4d058e3d3c16a8f6100ce0abc9f487db0c3500360e28067062e002c92092550e6a0044117400b80160034a2e4d89855e0b1c1648f4b1ea607b418b8d81845e1cdca224d79837206ec7a1832f1ea535ce6b980f31cb535ce1278f5e9adb158c0f14d6581e6357672d8d3584a23d7a694d31b1ea12ab67a892371e912a2603680f101b9277e0dd82b50fcd268e04482bb248125ce1248f5e90e309147a748398762467a419c3af278120b60fd81f3054600744ef48159e9209347a747bfa896468c7aa46c986523d42363c3251ea117ce1238f5e898705747a843ff81d23d1a1fec1511ea10fd69c284d287bf0d6405081b28777345c9d9958085330374146c4572641099617f8f8484af2ab47e741e983d209e413a8f6683d33d8c13b902a813f14ecb2a403d807a027c6b3809f0cce0bbc0f483491bb107a6036809f0c92193c12b815d02a2378c6d585f30ff21314261833f1bbe379c0ea81e884af027c6ec41e988c207a209ccdfd1b5a36446fc409f807a0bc4177809f06263b2409c804f029602040ac8f210cce0d246da86690c96192431584251a5238e471785d5255504e6177803d013e0c4c764866706921aac35682731b4204e40d98d8f25e61bb491f862b23460ff46948e391c5a20cc2128e2f03d70e7c9dd413985de199c04f8313069200f47648299232637cc2368e4d085a3c8204fc139013e00f4325864905d20bbc31581eb04ae175411d8153065235c212bc42307fe3c6c76441eb8c5604e404f864903d61afc01e82ef04ae108c773425793be3b241928d7083d70ff43158139013e01c401e864b0c92193c35682f105d2183c2ea93f11dd64fd411b823b011a00740f3825706724c0c0f5846d010235fc6c08d611aee35f42dc84cd1951095e0ae815b1ac235dc74b8d691ada357c023808901f2205438486c9073e0e946ba83df1af107ae1928fb7085a35c209cc09f00e204e432586490c9e1ab433582e90c1e07ac132862b04ae058c027813107ea277c73485d51dd608dc11d819b00660ce4a7593031b6a373471c8e2f1c6238d407f881b0b7238da12bc62b00e2192c32482e904ae0a3495f8469084a07a42ea814504750a3631580710272192c17482ef1e42394c0a2802103d22044234833327710996146816683d7027c01e81390cd2199c177834906520c941328d6102c235cc81e8d69077619ac139828f1b0a35b40cd81eb1b5235921ddc6ad0c1e49bc1554265813e192c32486ad0c1e099431583bb1dd60ffc2ea43bb82ae468c6d18da71b4a199c33482992326366c2368d510b3a46d4a748d3484cb055c33382ef013e0d24192832904e617cc6de83bb1c7a019c07c8815051e0a643848e1d1bfa492404481eb0576099402386c9073a18aca758e550bf6393a2f9c2ef0cce0d24194864b0c921ab430787f90c560ffc2ea93f11dd6464c2368e4087ff467c00f89de82df118c0b743f58cd24aba0b7d6ad0ba600cc202409f807a09cc04f8d6b02de384c704815702a236746d787f9268e13146c491bd1c1d05be0ae8e08813f00f404f816f051a05546b8428d80de0bbc01e8ec9028a07a47788d7a82df027c0a581511b42027c177814b02a6095c0a8803d05d205bc719425780de1aac2bc846b03a607a20b7c6ab0d5a0b6c1398e4d1be649cc14681b31b1e386c071819125e6010441c8a890dda1cd47df85e304ae526a04fc273013e0fd40b783ff02ba36d49a3815902ba36821ffc15d1b1d05be1fa809f05de09cc0b783fe827b06e4262813c87ff19243278f210776055c19d416f87fa0fd4315864902de01b432782e905de3bc40f480cb07fe0cfc3df89731c921fe21ffc6490c96176c6948e0d0ff6478a1fac16f013e00f4324864f05de09cc7648d611aee357419d81b9268e357c0ad8d7b098a04f4388879f0c560ff41fa8d8082df027c01e86ab0c92193c35686670cd60ba4177827302de0d2419f83ff1ac235749a38d5f10e2056c6bd80730c9619243158811260635fc2eb8d8124ce35f42dd84c30aca34aa1ffc6490c960bc43158455084a175c040801f07fd0eee6cb8dbd268e36920b7c03d0c92193c17882ef04e60cec7648d8f1b6a4d1c6d0804f1345027e04f8299007a0eec8de816e877746f46b4409f8c56192432585db0c9e0a641478205007a0eec8c9809f085a17ca1ddcd6902df090c6bf409f811a04e4355864b0d5a1934178806d009a464c0ab91a3006a11a41dd81e9014e58e4927403d8d8e039c6e182ef0cce0d2401e8327064a0c4c6cc816f02720ff404f86df0e0e09043358daf102a48c46ce8dc903363612363cdc305de199c1a4803d064a05bc1208dd4807b05bc4168dc30d8e055401e8dd102dd00f60b78dc30d8e056c01e824f1b4d00f6073816f05de) (q (ReplayFast.packedGroup 6 0x2244b94235805e098a117c00b1e9600bc117823507fe3d3c163826386de16d411b42359ea61c6c7ab80f702123d0c117856b2472002c7a581c7099a019c0ff925513463d3416682c0845f002c7a587191e9e0ffc18981091e86071c0178239045e08d2005c5f31e9e1c6c7ab836b1ec2170422881091e86071c26681ff000e098c057800b001a0c4c3bc42638be63d3c38d8f5706d63d842e0845102123d0c003826306de0c4c3ed44518e363d5c0848f4301ee0b141648f4d1ea60c5c39b856a86d717cc7a781091e86071c38d8f57099a07fc07b82cb0d921d4c160c02f0112153a131c1091e8607fc0e3871b1eae133407b875282e7098c0b98f61004600a400382cb254205cc22c8f6084c705cc7b084591e9e0ffc0848f43037e07fc043806705821bf43ee836b1e96098c18b8f5302e63d8435d8f5d0e363d5c0848f43099a06fc01885510a06142c6d142c182123d0c1b58f4b04c60c5c7a981731ec21c6c7ab844d0d763d72131cf4f04c60ffc1b58f4b08a2008c0148007088a037407987d884c70ffc0b98f6106d63d2c0848f43037e1c6c7ab80f70062036c16b82d11ea63d3418b834b04c636a4228417386d63d2c0ec85d101b61c6c7ab836b1e9617040848f43037e03dc00382c505923d347a981ed1b120d2c18b82c1098a208c7ae8f5b0e661c5442381728ba31c6c7ab836b1e9617040848f43000e17443a283ff06de3d3c3edc3170ef334a47a9474582123d0c1b58f4b0e363d5c22781bf03fe021c03386fb0fb6170430d45d18e363d5c227836b1e9617040848f43037e021c0ff80f706261b3c1b7c71b1eae04247a180f7004600a400380df01ba115c2298f5d10363d621b5c02f06de0dac1ff83f71e9d0dae1b785d1005e0dac22846c788ae15d42b045d18e363d5c0118029000e1114227844d1ec23d7416a92450e8a03721b7c02f06de0b4c363823486df0dbc7af445182123d0c04381bf01ee07fc367436f9ea605ac38d8109004600a4003887105aa0dbc222845101b90dbe084871b02d621c416a86c91e8606fc043806703fe1bec3bc85d106de25ce9378f4c90e35a5407285d50cae044a38dcd351e9604247a1871b062e3d4c4b98e5b10e20c4c0038f511aba4c6c7a74d5d92e61f62438c2c910e134d64b98e5b0e360c4c017926d1a6925ce018919e908b04247a180230052001c98180f51ea64a6c18b8f4a8e37115401891bf084a396c69a81091e8603dc38d82cb058e0b241628f611e963d4c7a68f5f0b763efc910870f266d1cde39b8fbe8e3700a400388108e330b1c2e8c02f1b310dae189823884c71c6c3bc874703da0c5c13182e106d507662f98f4e821304242e88f4f058e07647a545d187fa3572084c1091ea617447a585f31e9e4c647a841d992e62112084c1091e8a03dc01781d91aca1c646d0846508be35cc7ae4da18ba23d2c0148da11ebd36a60b984470a06368e2218f589b43001c12382491e9e2a2472d4d739eb24cac1a5854e9acb07640848f450382021c0ff85d11e9601a436480bf0052008c00384450f5603723ecc2451cb51eae07a87459aca3d3a364c0230052001c06f925c83b304247a281c101ee008c014802f000e3d8436480df01ba115422b84531eae3d747ac850b03b21eac415854f84e23d320ecc4571eba114c7ac850b016a1c643ec81710a9e07647a346c99ec204247a281c10ba23d2c034802f04e23d340f6834b0d92098c7a8827302a2396c120911f1e911b2604381ff01ee1d1492487190dea05cc227844b0a063d5c8e48f588ba31b242e8445181ea03cc2284aad84a2396a2e8c02f046907fe6d082af005e08d46d085d11ec20b0c0ff45d188b236841578023005200bc00380dd04e23d3415d8f531ae62ab22e6c5cd0ba136867a582b91e9a0abc6cec02f04e136060dc8f4685830b0426685c11b0134d669a8f4e9b1f0b2c92e486d81ce01ea3dfc2bd2cb5173e2e78f4f1ebe03cc37c824d1e91173e22b80f3000e3d7c010929b04863d2a1f9d49f07dd090e12182471e9246ac7a74231a4423efa003c0071e9603143df8e5b1e8e3d7c1218f511e92057437c81511eb610941f98f431eae1e6c8dd80071e9604f411885ce908b0ff472d43f39ebe1efc72d80071e96101c216842508523d6c7ab8f550b7a0fcc26084c51eba074c7a147bf8f7e3d7a416c0e71e8d1efe00385d384923d2a2e7c3171ea508c60da81d1039a07547a193c710da3d720ffc6c71ea507ee0fd8270800f07fc7a183fd000d07fe0ff8231000d07fe06b8235003a03140038081084a035c11a81f31e9207fc7af824d1b4507fe06b823503fe08ec34085d48463173c1188f5f1b1e3d3c1268f4900a208842c288448b9f3d1c06280d727ce08dc11d8f4906263d7c1268f511e9e05741a082f51eb620b47ab84c5027a1c443cf87bf0c56113c7b040079ebe396c06b824f1e923d444498329064a3d0c0038f468223108c8d940079cb6039c7a981b501ae03440658d8302223d84228824f1e923d440f9889327e2174c1958321062616d42e68f570cba104c6d48f5d039e3d149e3923127e61c448dd8f550f3e1b94419807b091a001c1f88447279511462288e5a8223396c088845184a23d3a088ce5b01ce36747a281cf1eba11446d08f53036a035c06880cb00ca360c1278f491ea207cc4498da927e2) (ReplayFast.packedGroup 6 0x36a602d92049b47038c7894da1837e40626ccc27720d1365e0e693cc83d7102c0f54d8f8ca219642ab4d89825e049c74a4d8385a608ea37bd42d0dee0da26c0c4f7271535e63079082845717a41154d738452171a6b6c67720b5359611b93f10b1216b26aec62f240642b42ec4d358c3a411a694d1d32001348e2ae93209a0f19f4a54945129320b5444944c78ce213942634777890a1dda556c35724c9271e23e9208845719e41f4822a934713c425c497389e621324adc52d02da571a438c66928e5211e1ae939c908b0d7c1a7818926dd20b690d86c2905714f4b3e4823aa36557a40dc5e90452446a40ad54925010e4e1aa83928fbb046cb5f47dba66a14823ecc6610cc6327a2c6c58d04e1042e085830883d33c0c1514095812a07a47b247c7a72e4ca219dc33906760b4c11847afa1d60d2c87f47ab85a608f20fec1fd2c811e761148b028ef719cc3bcc65f24d51dbe26b8b068eb308442d147458d3e0bfc40945a38cca1f5435387f10ebe168a39bc60b042a1fb43ab85a39a0e168a0a1c143067d1cd626f90008e675a2c0d4471ba3ba090a38cc21d0442183c944470f83720782385c659060e0c141e6947e889705f40c181cf0a39076622581d8812b02540f4902904fe40da37ed329237d1bde16993088db709fc13b90ce87df14cca0340b589d61f143e387950e5a0fbc05e80b503c11b3e226856509820fbc94384ea8d93494c36046c583a20b4c1bf456f81f615ba34bc44927ad143e045850e8c771ec431d85a08c6f416c36d85c48c3717fc3b7834c858b0d5416245f3820605fa2abd3290801027e2ab809e8ba713949b045d18ba2174c75b82412135174e125823f1d65174684a8eb1048a42422e7c60f22550a2e14585a28b6b1a7caaf458b83aa0da21dcc3b9088115ae10882fb249915463038ce88a9f19948ce44c389fe19fc34b44518c76465a222c6710cde271469189c7088a241c69044458ce22df483586071a490ffe31b86330a664dfa1fec359035908d611a8faf1f2609d47d443f1839e577a1c9c2ef07250ed6b4e9350827f01c409f436f85063fa4185433387a212ec32b947e865718442d843218eb255da166c5410972109c7e542c58c1e404a160d3b70351098e32c8651066d07fe07481fe84870d5c1cb4235846a44a413c90dc846b09fc13b90d2845f07340d441d987424f52003c7ab000d04fe0f988328017137c2728c72800f3d7c003813f1559001e7a78f5f000e16d40ec4007827e396c00380710ba5001e010813f1cb6002c0038d83045e09241278f4b1e923d4494d920303e60cac91b8445064220b44198f55046a4cf47ab423588c21b12118c1fd046d08be01080070019076609f8e5b0492093c7a593f11e9104fe7af81d9027e3d84010806d000e08bc0068f4e845f17cc7a541d9827e3d847af802100da001c16a80f324b904fe7af813f0b6a16e47ab817381e61cd209fc13f1eae113c7af91a31eaa102c1cf83f10f3a48840b981d91e9608bc079802100da001c2f98f4f07fa3d0c18b8f53059211a406e422f81e63d7c03680071f7e091c7a68f4f08d24a720ecc1d9133a05cc09f8f57089e3d7c8d18f5508160e7c1f8879f01e601ac0108f47000e4fd47a682bd045e35e437e83ff1b2e3d3a117cf5f1f82400c40a41d9827e3d5c2278f5f23463d54205839f07e248fc035861300423d1c036800b000e17640ec805103e600d42c585d506661a147a192031b6248740dc8f4f1e9a3d4c1ff89a283b3184c09f81d90bb107fe15b924083b33d7c0b980f30042001c6cb881482e73d7c09f8f5723463d5420584c31eb603cc37c895b0b9e3d742608ca92b66329a09fc4551ebe0084036800b027e3d3c123824d1e963d2402881f3006a0ea41da8ebc827f3d7c010800701e24a6c7a58425048504260de93de801b03d46c7400b80621c6c7ab81731e8a002c222844d088e098c7ae400b9e8e0034160800b1eba08bc16681091e8607fc07b81b90ea5003616682351e961c6c7ab81091e8607fc09f836f1ec2170400681d91ea504fe06d82cd046a3d2c0058f5d0e363d5c0848f4301ee02c41ff8f4f108a0b2c162813f1ec23d3438785c104610dbe16682351e9604247a181ff01ee0b5c1688f531e9a071418b92a4859b08d47a5800b1eba1c6c7ab81091e86001c2628f5b059a0ffc1178f4f01b615d442282cb058a15847b08f4d0b823efca4a8450859b04247a18d810599076616481d8859b0dbc0848f43046a3d2c2a782cd1ea6002c7ae806703fe1bf43bd82290d76186c7b042cd82123d0c11a8f4b03fe03dc18b82cc8a9f04247a181ff01ee0b361b786ce84c7098c7ac423580163d7411a82cd1e9a0b547b0808903fe0b1c7a783ff02123d0c03382d31ea6071437e87af08a21f9c39480db000e3d1c1c181c51ada1582228c1731e8a1c6c7ab85030a3620ac7ac436f80163d740b98f450062022c7ac836b88ba098e28d8442846b002c7ae822f02e63d1438d8f5702123d0c0ff80f7004600a4017800708ae3d1c06e81b901e6396c11a84c51eb615d42b0851b1eb2022c37b423580163d740b98f450e363d5c0848f4303fe03dc3a98001011610347ac8f550a3610ea117c0230052001c06f870a801700bc0058f4b045e0b4c6cc800b1e9608bc16981091e86071c38d8f57099a07fc07b823524aa)))) (q (q (ReplayFast.packedGroup 6 0x34e1f080c3068a07bc06984f7299a15ac46d89f513ae270449e857d08f219d434f8e9d05f649622b5c1ef01a613dc2f3856b11a227344dd892f08f20beca6089f28ad722e433785e70ad523560f783e101860d14489890911aa0f84061834513ae23540f789cd122619bc46a88e71185244e46a945713a123560f7945707c2030c1a288d513de27f445ac5ed116923560f783e101860d1446a89098bce178c4fa48d591aa263c012801707c2030c0f78221068a01c4036890911b6137c87349098cea030c1f088d5131e07bc1a2806f00da239c4fa892f09be4834a1248e781860f841a289a90ad715ac48c48d588da034a45ac1ef28ae0f84061834513de23544fe86710d16207c74a893283df07bc7b58062911f0d6415247818d3646720f7c0c303de0f841a289a883df515c061807100de07bc1ae833f05ee19643c088b5040e0c2c3af88291d66223c49948b580e201b43eb905f2c41223e34f80d31212515c1f080c3068a53344df89d10ce2136c23c868d15ea207a3c0c0d3018601c403781ef06ba0cfc17b890928ae235445f88c30bce11e4a608b6e83df22e4069890928ae01c403681ef1bfe266c759881f0eae497c48c41ef928a515c06983850f02208475989bf1eca40044e840d387c2030c1a294cf116a034c0f7821112e208344478611040e2514038806f00da37fc82f94990cb219444ba833f0bce19bcab740d387c2030c45a8345299e07bc06989751d66207c3ab925f1225034e0f7868528a625c44bc85ed26da5362061ce5503de26bc4bd88b501a6030c038806d002e3de43eb8db911ce08444b88f612c79239e0f78e5511ce26bc4bd89670cf222d417c86652a3a1d54a2b946112ea13e44bc89650d361604a964f7983de239c45a82f9002e009410382212a3a51bc3aa89750ec219dc114831906ba19ec9e295e32b8134a626f8d28921301cc03684f7121102c6058807a9ee7489c6d04e5587c20d248ff846d00c526be72a83e187c23dcc7b58f79135e19c4148806f00da057c08a8f7b917e509448f4f7992c201bc03684f702cd3dce14089a887c30a047b988db07c2263c4b084fb02310f861f08f7311850f8623c852f09ca400440f87b507c212927b9c06f00da42847b94f75837a07827b9c28112c2046426a8f73296214bc27d898e9ee7275c27d898f03bb077449e4f6b88da25827b3c11513f53d96272846d131d3cee038806d1e7535661258ee491e719c433988f2998b3d946ac85ef19893d962f485e31981039632c86550cb6176caeb80e482cb01b40b24e0d859e3832594c2ff05f62ca27b1c541097d3d8630684f92735399e27b833295ff19acb1484af1b512bde2c481f30b592bd617d875724be204c103857b2cd12a6657a8aff09b62bda19ecd0915310b9619e82e5032206247b54005831600123eed1e90c5d0fce3ee811b1c1d003e733800f07e53af6042808b1ef10fde0f98ebd2c82014411083f7043618443174f5f9ebe4124224904a9ebf1134223904e9ebb127c3674f5b9c0612ea60ac34b18290f2e24f804907953d662468f5887fb14fc1fe4f59891600d275ed1a303e6014411085851d793d5e5298a6114aa3da46eb4f55a7fe26b27a9c1071f1924ee25791ae838b0d1433f893a8383015c11041bf838206fc0dc81c520b907067a981b7038240827a9d01720193d4622f843c9e9f02448264f4d839a25a27a5cbbf17ee0fa45f247c38afa08443e14f49a83e1a227a3c1bd038e40927a2cf9d21ee09dc8764f43898a1c02795c1a9036614ec8fa4f219b1e4a7c3804e5b8c22396cb4483cc8517182c170820f0515356e32a86590bad2c6e58d8b170c12356a78dc2111d3a178c8654f1986b22982789c55528593bee103925e9de70dec31247c38bc6169226ec4dd08fa151c3e14ef1860e4ab2775ce4928063be2773c661236d1da61af87691c913b26a7992629d07197c7414eb78d821f942a296989d6719bc2f3868a8b8b16042e24eb18692058a752cddd03d13a8e04682a29cb7396c2d54e958422507273cc031003e04c272dd379043216ca16cd00305b139660b695ed24c53946728872c9cab1a1c1a44e51a4723682727d1cd0e8139366168531146939261af834e944314bc5104e418cb20cea71ec9690b1e05f271cc2fb04221cea71ac2fb0e7538c661384e51859387e32c83072b7d3876839906d048a3a8a70dc6b30d6222c42d84e1798c62d1c4a78a3c85770afc15d90ea9c2350d428e4e0fa81e0c3a706c6550c9e196cb574e058896148a267c67108fa151c34495ef099d380e092812d0069368e0db8da28fc706dc3f142858c120a126ffc24b207d37260178dc89bf70d5ca364dbd9b7a0da26dbc0d71b6d37de299936a800b07040024deb848a4f726c7c4472911268e29e89a28d8b192c6c744c3868a130a197c32f0d8937a62b98e789bcf038485541ab85de06aa6f1c0cb234d1f7e26087de8b9706242e54db58c1e36d26f0c53926ed377e0428ff8830b072c0c24ddd81de4d22284c69f0a11376e3078f7a9bb307d48b84dd78cc64da213dc66304f5375630796828e77181c39d4dd18cca4d6a6e7c6712a55265629989949b9b13cc9d14dc9803646e26e2c53f2d01370e30494649b7f1994af34dbda8ae57da6dbc3772b9936d61aa965c9b5f14cca894dab883e4b621f8c51b07e1) (ReplayFast.packedGroup 6 0x236e00b8d968e17005c385471b802e1c6a1dac0170769235600b923a9067005c419400d802e003214cc0170531234600b93789193005c76548c3802e241a45fc017201122e600b90d685cf005c17348a7802e5a6a441c01726e1219e00b9600906f005cb22482f802e4ce2404c0172bf10f3600b83cc8fdf005c94e47d9802e4f323dcc0171b991e6600b87988ea3005c9b946d9802e4d4a313c01725fd169e00b93028b37005c95a4509802e4912263c01723b9037600b80dc88cf005c2334035802e00d2250c0172319059600b919081a3076c4a540c38c1e36f2039cc8b1926030c29387a500e6305a061c0d1182e030c0b28c93098e12843d280738fb201ca263c67b1a46199c2aa86c1285a10740e6817d091a38f220ec55512d65854290416581a2030c33d8d23182e1f6429d939f02ca327c20e853b273e2b54305802718aa1424b4686a70ea2328410782e10509059606180d10a764e7c33d8d2302ca10761a3841d1d5a005c1ab8347083a0de4afc41658186034429d8c170fb214242638509192214ec9cf816515a614bc01387b123be2d4ca8f93ab177514d626b93f8898f4e7c0138c5b196a2b742978cbf0c121a9c3a882e1098e0a12284c0170a7619ec2aa8fcd0d8258040e6809f069b148424594ea82331ee44fd40c39916189c061859b0232305c3ec84e3069a545436c850906ea0da42d380710a6a2b8a2d3c0270f6220842d346d9aa2a138c2cd87d9004e329c23c8a4d26fd0d362cd8c9319321e9485f860f004e1ec41a6882106ea0da42d34627802e046406885551f9a14dca1692b708e611acb4d8ecb0d86194c32486230c56189c28e91c1087a15e41cc8033003e08f41118e7a869b0d342ef8dbd1929030e06881190c365a3460b87d909c6324c06182910a1332643d280270f620d3428485df192e2eec64a82ff11f60da2061c0d102321f6460b861b2d1a138c64987a50a0214ec1eb80270c1e470472180712a7215fc64680c308f219c48cd461b802e0d5c29d8fcd0c3641fa2d3d5031929046608c859b0b4e1b643d2c607192d1b6608c8c1716a60bec01388a7148d169e6608ca7149a4e022cdc533148d07769ba806c8233305c08c8c930b4e5a343ec84e303ba166a2d3c0d1182e0464649853b0c1e0d6435a83d709c614040ee8e428233305c06887d90aaa3f34a168c930c36272431e95150b4e32646468b53192e325433885df023118f600b86830d820df4b00461b802e3f342aa864d0c92027cb0045a78b4e009c417925118a6325c12e918b1775169e0138ae315be5484552459b95a614d630580270f624fe49ca87ef08f2169c10a8b5683bb138cb46802700e257ac5a98c8d05f607749a14509804e2b8456b8aa50afe11e417f8808898f08345ae44a18a6614bc52543e184ba186a1c7c9571f8d063617f8e4906be3f8c900838701fe06340b887130a690d36013904526c10b3e1038db4853f08442be82f92a52528a148c375155907762cf859b295906be1388f03059e1afa0b2c60b0c0e2b8208cc2fb27b2128478b40d5868e0a02068c7d9191e305c6458c93192e181c2958073804e1ec48ef807281870bec5a940739d3a2d4a038cca32c0e3302037c4f923cd01b62aa86bc80c715542bc40278d3e305a00bc0c3002e0d1c1f0402585f2045478b40238c6618f436c401792c23dac00b80230a720774293806f01860d0429d80251216236c4e088830232275a012c97f1172544443340239ed6005c4c780250046236c45f88c91186151c263402580e601b427b81af1cfd008e4d48f6b002e1aaca66806f01860d040388063004e008c012854505221b0424788f306ba0c24346865d103e15ec068869d02ca0bec28440d191ee26cc4e2892b08f21d12038c0c3002e3dac03783410a4e263c03888f7136619cc27291d480e3030c00b8f6b0a8601bc1a080630d561acc35780d501a201c403680270046009434e8561091e077447986c10d1a0d741c78309103e3cec783865d0ed6056c2bd8f2b106e059417d834d2d6a3d220b2c91f11c2249423c890e80df005c7b5806f1351046623c811b295d01be0b2811909ee030ca2788f30d1a207c3da806f00da23540af853b022a23447bd416580e601b426a829102ca06be25a842e802f01c40368017004a1e940d782211cc506be0d783d1053e56b23d2c1af0cd6030c038806d053e1e9246ac06f00da008c00b948683bb27ac91641af835e3dac0118017026201bc036815f00c60a7c0ee47a5a03a1f5a0eec0c300e201b43eb838f0c561afa0d7c9a91ed60a7c0d7829103ba056c46a87a500e201b43eb48d581860d5c41b81b28f4b0bbc06141dd81860d5c0ee88d50d690a7e00b80251226086a0eec07100da005c01293411af6384c1208dfc835f030c7b5891906ae263c038806f00da005c0128167083a057c26a835d022a07740d786b5268237cc3d28d70835f030c1ab839b0c0a24bc14f8937035e05ac499937b11d9077646d89c103ba275a499d18f103e1dac9bd88bf09a6247a497c07100da005c012821b1cc52466b5880c29227030c1aa8017004a4d04a3a49098cd614f435a48e7939202a246ac60d2c2523468a78988916b14e49c6456b9d8a06440f244438a06110a0f7c50302e1034e0d691d90351030e46a81ef28ae0f84061834501a627bc4fe88b513a1)) (q (ReplayFast.packedGroup 6 0x358a3b2c76519f51bde8d195ac87f317b472a42cd8be2050c68883f9208a187434080210dee0b342eb43f98be211b401088c31a32050ca16836903aa18742f8904506fe1bdc16485d907f2467c2118f14a09756e45b45049979a14bc5e34f158d0e0d2478a5029aa2a40a2822c02106d240fe1bc83771b2d40f65158531179940de6318533147940ae2998a5a87f70fec2b04d118042230c6885025978e14cc5154d11a04a17c42f6846d2a9d27d69af89f51a214096a8a902509e940a6aaf86731c2140962f89029204a197c2f68a4d0f62477cabb846d2bfa2e2a5bbcb7709b62e02814d0250ce617b4526955ea04b050c2f68bce9c23050c2f687271ba22caa64ac69f0d36313a5aec6710ce62fa2171ccfb14de2f42109c67305c6084c6104a6f95de31b48008c308ecb197c3468a6f103d17c62f385f116ba325224ec53709391b767b582a48427330c56f821318b912763288e1085c7330c56f8c2120023172109c25d05f2197c8c5835f0dba1db43b58f8505c6477c3b2877f24c6084c18d8387093a159c7f55021a03258fa80ece032721325e5698609192d3d362aa8f4d0d81406e274918f104e1f940ed85310ae1406607782a8a02f14b45e5500d89d2138466c50098a5a33924bac97502ee15543644ffd8d1a207c3da87570b0a557c30285ab29320ef41038ffc96bb2d7401088c28ebb14dc7024119ad46046c08c875c9a0713842738d02a00309747504ff98042030a7f6c0d72b1d3f8e3d6868312e20ed2560c69f0d362b02708c6570aaa38440364fdf86b221c27edc6710cde2e0a7ebc84325e21af27e7cb7f13f62dd27cad3f51f293f2688f92170436123c0fc43378d060d0419b4fc780ae016c0d94a218b0a51441d4957c84670ca40b04143846600840a18a211b721a0c010870b0f5a230c3608fc703a6365a7e3d3e7067d050e11986830042230cb34860d0b123dfcad68a21079a36e40a14fbf8f5a1a0c2388375256e03747adc1d3067d050e32c81429443008411988c31eb5286e5108a1b0a622dd2609c69f0d36304a3d6c37b0c461eb27d7c53f23b53ea62bd94b49f3b589499d4f97a34605a27cac237058e0a927acc38b0d692b7600d83d51eb25a4433480210b56195c3288adc94df1a6c403860909e9128e53784a29d4b5a2475285b29f27049c7e54f8b87a25622783cf8b0bce3c1a7c5c5e719dd3dfe11b96412acd3d961e884f71ec92df67bf8b7d09be31d27bfc4e509b6179c6954d13870a385a682c15b02ae48f263ac5e71a252df62f38d0494df11ec23c8b7d0c8a11ec23c83f314dd002e0058c7b09b631d27bed5a309ca5692532d4dd14c93deea3f8f79a5f216b27b5d29105513d96b4880210b56195c2c489069eb717c42f38c949eb300842d985ad07aa23427a7c659269616b279dc58911ed25c6341837d12e13c1e2978cd09de7184c3d64eef8c0e33ea0e4d699039247ea765c90b0a493ab664184df18f93a7629b86b49ac7179c6b1421f8066007c10f4e95a572057a748c01b0151293634f8a4c9cff0d5cac342338466396e2f68e5a9cbb179c698445d845a11747014e5b8bce33d272cc6870bbe4aa272ac5e71a99387e1ab853b02ee383a135c03304d526be2f685f1135d32e60b18167009e532a655ccab1971383e8668ea69c07121429c8dcd9c0a040c2914dc59cba14c419e4db986fa0dec6cb4da98cd6121432e4cc182c20c9c0b448e18bda553a30fc01f08790b3632b88e1059908ce0108b5d0c3e08cca16836903aa365a30fcb5d0c3e50b4010847119820da26cbc4691a0311c406e4a7194e234044a78b7e9b13183c3174d198d0e471c2f694e89983075465fc37b01b932f6358862e994f25e46534cb593e20582654c47301b9329e3d2955e993f17642eb84612d51070615281c10551316e01e9228989b006c0518f2a96bb17b42f88c928f4b1e946494affaa2a201a56ec8fb0979187e30f83fb0bb12056242881495b7115437e4a218a66288256bc1d501b9119e7798466955b040c0c14a85a56e119482349bb8a5a3962233c4fb1376119a031c53700c529ee299943e8aa714cc2958a7a8873154c28e843929d529fe1ba9264902b19ac40a4a4d8d3631321b9c37301b927f623c811b1c1e12924f9c9f31a3127d69af853314fd27ce5c88daf150927be4bd8a46832b1d846974043832a010c0cc49eb9dde327a4ebc6af0c5d26ce0b5822c86730cfc748833880e726ccaed807287c30d7c1f049d18abe4f140e6822c939b158436449c586ea225a4e0c66b2d8526fe34192b70682348c2af84c7203526ce4d98c989377156c2bc49b399261e944d948e588ee23924d9cc9320d62d4a4d7c5e7197926a6a17851293370974af2498f86ea411c1a0800d07311ff61de81152b091fae3f587fd2bc9262617d8f1692ff14f4031497b8a5a323a4bcca470a6232424bbc37512ee229a4bad1f5242625c62ad86c092cf484c7534965877a3d8a4b0c3bd12af5324487494595b6137c56b493dab3e2d6a49bd09316dd24ce65b84df195124be9cb86fc925715046e28973025613cc7b1857900b21464069491f8ab6247c1cb49258aba1b0a48fc2f3098e220cb0249198ce21de200bc01715fd244e00b8f4e9217005c7ac4907802e3d6a47dc0171b5123de00b8e0291e7005c72d48ed802e387a470c0171b11) (q (ReplayFast.packedGroup 6 0x2a4633986d10d0e1d1c7638689103e1fb43ab8a909d8f318c4b9c53f06b206cc051897309e64ff47b147478a7e13ec75893b7035a06a42bc81d323b2006c0a446d18ce6045409594a716911856634874701ca19cc30a800b0d36318c29785d30c0a31944a484791d8e36f43684ec78d3619cc17c8ffd298231b2368c47916a21b44a60474798d2185433980e518d61a6c30385d318c5185633980e50c2a461c76394aa8c2b1854095869b0ce61d1caaf8f6b2ab91d1e7a687469ed71504b3c80e51ed205ac3398689103e1dac5a38c0b1e9a44945634f69890a550c116461581ca31ac2a086149d8f56241de87ed27c23e2c63546cdaab22dba241cbdb26da2c921d1c69b0ef103f683c8b4e802b19cc345881f0eae41e49518047103a1d8417c896f0ffe1a6c32f86070afe4e3c9ec820b01fa3b1c3bd8813022e14b41d186cd002a120c3c984e1078d03f6023868b103e1ffc34d865f0afe4e3c9ec820b102603f41d1929525751b4617c86d09ecf0844a8e46d78ce6547436b823f1a5d3d961f485c69df316041148ef90b8e2ad41f48aba824f04bc09388d09e9b0d6479fc54127413c8e1148b509c3f41e45b54b318a6249a2566c69b24d12a465488acd2aee2d3a548d49b0422083c54847478c122b1a368c2ff16611256303918f103a1a6c33982f9092a539a2fed51f0a09141e70f8a948a0b012c9c7857f0d3619cc17c90790416243c4b783a301fa1b4436687470906141428385fd0c02392415e9278862b11e433983149e0f11e433880e50d1e207c32f8bcf0d3615fc4098b2305f62e6218ac58129820fa42e383151f113af680b8a2a8c2b25845a345998ef6149c2cc45c38b0218541f685c292af2f9c8408aaa899f0fa426747658eca295a2ccd485077a16644ab45c981c21722754c6652d7533161ab81ac935f26bc66244cf89be133a6ccc0e11b31114631984509a271954689493b839a06021d6c3ad1275219643288c29b9300c46e44ea7810e3af274ac6652d71256e34f895a8c771a6c9b346378cc218ea318c6770c6d07c630381f08a1f01ac28743ff8c620ffa2e9c52f0ba5172602285c89bb70d546ed4d65858e3592228c6a108a1277e07489de9cf739ec7764e5d8cca54a272dc69f202939662f58b629c3f45ac59a4dc385f2370a4b0c68f103e1d5c3f6869b0afe25849f04e03943214b45b34a6594ca1394a844d63a2ea45f42068f3e9abb459c791840d22c9356eab48cec88bb380c21e80d9275211726a3c0e52b8a54c49344d138cb63d344b54d11ab8a49a263ac65d075e12bcb504c499d1e49a224ac65f0afe4f6424a86d497fb290c2968c8097b331242948c4497af297c2968ce896fb14fc99f81031d4d2b7634f869b174d29c60628e1e859b059c1668d9093e7402452d459389b611e42c943f993e60fe45ec49f389ca137c5eb48e1a3ee2c42351cf690d4614b466547658a522962378ca190a662d8a351c6a31ead18a627294fc8be319c43398be6859b05a4080816681cb0b342f880e50c1e3d94314468d87a256b22e6c65b0caa1bc46ad41419baa069c0b240e5859a17c4238846913e6050431480e50be2050c3438349059a0d649d0862b2d120084479846908e2183c2f381751e060aa40d3816528fe468c213965282cb195c32c86510226074c0e886c081cb0b343149689028617c40a0802111e611a4343834901ca08e434682e90f320594939963482cb56b48d18e6281cb5a24334860f02861614a1c95411d52468c07281650eca18ac2e68ed28ecb183c0a18d5c8c5318a472d468d9b120b32314cff9059912a6339866f17f90fe626d8be4828317c4238814108d217c20f4c3550c1e3dac0d54141859a17c401085e707f223cc00d80a713e611b42f882cd004223cc018843d0eca18a4166860f004236f45be814316ba54c470b868d10521e1c41387e5103e1ed434383492d1217c447990d5028212a431781e9040e2384a3f865114e21b041ae83871d2a0454a508fcf03b62862538cb7d0a8a15a474a8c751ece29c2470c68706922382254c143059a183c0108dbd16ba2df434688290f0e209c3f2881f0f6a1a1c1a482db052e56b4b34865109520d7468944a9877a54c45be85f10d821514a0a8115095231d4631969914a527ce0108923914e225a1fcc5f108da0b3430780211b7a0fe2470d1a31da518a601088f3274200c421e87650a85179e30780210f32220c31743f98bce0fe42f689f289eb59ec2b044c98b025002166c4f5059a17c42648add1cb5177e06283790b9e090c0e785de899317c427a846d0c520b341fc84c909be396472e46298c1a3d92264c2cd099213d22efc6290d85132647085f109ee358c49186730c7e1a6c2ef84c916dd248e47090288bbf1a7434d8d430bbe351a27ac5f108da0b340a184f516fa179c1714765891a157c0bd8524823b248c7b6811d20ad13d6688876526fa14ec2938143059a2d745be85e72b8a13d23b2c2cd16fa179ca87814316ba1d9227ac4f52abd34462f8846d1a213956a9e8cce9a230b346888143059a2d7472a95151e0e557a78ad02b199d395634f869b24c2325267dd4e9298d247e35d891e96bb19bc5ae4add8c1a00842a096c107a22b7432b8f9311a113d627a860919f50f361e6947e9c2357fc6764d63aa2a384268ccbf709ca2f72688c5ed0d0e) (ReplayFast.packedGroup 6 0x2cd20c6c015008e039434392a306c614040c64363840e5a14aa086872b5a081c1a4823922ba10ac73142e38ce60394345881d0f7a20943fb86092b4a2b4c171831515cd011e02384f301ca0636343834922b9011e023800b031a28645b481db29a22cd20c6c0470ce6002c072868b103e1dac6bc8506808f19cc072868b103e1d5c3439079022a011c07ec34901f9011e00580e52546081c00a868d008e063452a8cd9203632320c6c69b0ce6002c07292a3040e0054aa0868d008e1a2c17c881d0cbe06341b1847f19de338c2c0847d1cb911fe339868b104e1f94b4c85472036323a1b1c69b148e296452e8a570b0213720c6c673001603949518207002a1a34023868b103e1d5c83c81150a7259e47b4816b0ce61a2c40f876b1c9228d460b901b1859011e072800b002a082c023818d224d082e339868b103e1d5c40e87610c29063607292a3040e19cc345881f0eae41e408a940d116a37241ea80d191a259a2023cf8b1af2002c07292a3040e5504339868b103a1d8441287f70d36539c17186091df1005607280d1008e00545bb86730d36181c9ec818d09361de20c6cb7309c22d5423681178c522dcc26f8b74802b19cc345881f0eae1a1c00a907919f604540258747199e152ca76404b9a0627aa023c0d1001603942cc85a1008e2dac3788996808f1b440728563008e19cc34d8f1529cd011e339868b103e1d5c83c92a3008e20743b082f912de20a43c387ff0ed61a6c303857f1f064e3c0258dc304161254a73890f022e14b40c9850508fe0634a1d86cb06c61d0c3d492792bca57c430045a18b422dac2d0859901a211b43398e5916a51686339800b01ca1a2c40f92a3040e061c02588290f0e1dac2fb83590c1e17f22ccc0d101ca16642d08a1b132e2daa2d0c59901a2002c07285a10d3619cc4fa94e70da3551c4a794f48b4319cc345881f0096543454845998b322dac2cc86730016039434588290f0e207c3b592a3040e16842fb860506b217f68458c2e8b43166406886730d363844a734599830e0344339800b01ca1a6c303804b0903412c3bc404b8ce646547c1804b0d16207c3ff938f0afe181c40e87610ed61d5c34d82f920f2082ca73890f092a25bc2fe847f09024a622b3c12b0e8e25ca068c67300160394345881f0eae1a6c32f80d10b32159c59d85a11256239457f45678ce6039434588290f0e207c3ab869b0da2238430492772aee1dec2b38b8a8da3135434d86730c0e15fc9ec9197002a1dec1de833d0a524e94ace45998d0e0d2407286d101a2002c07285990bee1a6c3398607232a37143bd459981ca16642fbc5f71536400459e45f78ce61a2c40e8761103e1d5c95185f70c2b0d7c36b45f7aaee3f522ccc69b0c0e18543bd40d18d0e0d2433980e50d16207c3ab80d10b322b2407e85a1822a387a2ccc0e50d0e0d240688a1509aa04ac7cb8f6281a3002c34d80e501a213cc29e892b0bee1dec2cc897f13e5166634d877b0ce61a2c40f87ed103a197c7c185a112c20ef417f93a5142614b459c40d1801635e42cc8b6b2a9e19cc072868b104e1f9440f87570d3641e4a738115147613dc9c894f529ee336c0688ce48b3303946bc86730d16207c3ab869b0c0e3e0c2cc8a3296770394564c015148b11b4521cb5309c22d92472d03913e517de279867301ca1a2c40f87570d36181c2fb8b6b20f2239448745f78c0e17dc7508c2e947719cc34d8ca729ee406ca7a4a15942a0054519d54b132d285667684df19b5265e34d86070ef518562a0812b0ce61a2c40f865f0afe3e0c4b083bd132e22d423b8745167614a459c44ef9a26197207ec53d09e63e5c25f400b8c2a039400580fd0ce61a2c40f87570d0e0d242778c63142a315c5a54a158ce61a2c2778c63103e1a6c32f847909b628fc51d8533142a2bd45194a3f89f64572277c60d09de314c36884e118c91b46279915c81fb03f430a80e50ce61a2c40f87570da22d3c521854b18ed1b46303869b206e1dea07ec00b0c2a03f22d0c69b0afe1684abf86d481fb0394339868b103e14f4279865f01fa045481c84bf077a4f645fe86d081fb19cc345881f0eae1a6c32f80fd20f2181c9ec8a15100e0ef429693a51699002e0058615181928ee3398689103a1ef441287f7103e1ed451d8b4b168a2d2456491ce947719cc344881d0f7a20943fb881f0eae547410395411476152c62a8c731a0a31e251dca3b148228fc18a8a44981b30345a380e50ce6461c34488250fee207c3ab951d040e55046298c6518da34162c083e91ae530360728673230e1a2440f865f2a9a1b4634d9501100d002e30a80e50da23034339800b0d12207c3068b472a9a1d5c005869b0ce6197c17c8c631d8e315e2a58a40981b183427b83d11cce429c34696911a0a400c8ae910b04523ab2548c69b0cbe5382368c61501ca553434d867318d6181c3bc461581ca18543688a91125611b429f886527420d640728c5718193b1e3da847928e23ea44094c0d8ce61a2440e87bd104a1fdc6298c65062a29ba564c3bd062a50e45a84a918ce62a4429f892b27422d2462b8359181a2b241068f48952319cc3438f8b0e8e00945a446d18da2039430a8a910d0e1d1c339849118ae1a2440f87ed18d64c8c6294a91822a19cc072868b103e1d5c83c8b468da3039430a86d10d0e1d1c548892b18ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43d420690f68d47279c738441d8a6e107231bd159221a16f48b046158ec635b2300c53b10e104be1ea812f1169159e2b38cd68bfb339c2948cee8bef30a42a38c2c8bd7336c26d8cce8b4330ac2968a348ae319c422285678a5a29522a9c9710d0614dc2aa806d0fb6117c21e841d006205f224dc68300d9125e2a98d0b0a5a299a241c67119b10ffe2968a58878b0ffc9b0400b80162f4c2d085670a4e126c1e285710016120c24b8dc90aaa11ac2dad66f083a589432989748acf0f142b8800b01ca159c2d0c49b001628ac5918bc914f62f1a2b3c69b092e569c2b38778892f18441ac84968acf24345ae449b8ae20f1400580e509e625fc5918bc917962e6423e890d05f653045e843c5878a002c5e74483ac1a2f1a1fec2d50d7d0f161fe8571001603942b383c5103e1fb49f083bd0b42120c24d8f071791168629384f3274a12fc0958ebc8acf159c2418bc90ce217ac2368bba8acf1a1c27985670b4219c40319017145916869ec83bd274a3af22ccd25f173d15c600580e50b4215c42939049207a16647c5812b2cf23da40b59185179219c4344881f0ed640f48248b23173244946bc8aa68ae315c42da800b07f116d6072800b0b4215c45e38b2317921a3c40f87b5103a19c423c9471077a50e45e885811d522e622b8c00b0ae22f3426f8bc88ae3039400585a10b6a1a3c5158827175a2f343f281db0ae116d634d8f8b230a49a43048f4d154d168600580e507fa412481e812b179219c42cc9391116a13541de8f83179d1666ac88bcc8b2b2fd45ed43fd87fa002c34d83c10cbe1ec441080e507890ff600583c101ca197c34d87b110421a2c3388b5d11ea030a1e2c68b0ce2255cacb43c18c0e2f3a07ec5a10e89002e0058b6f01ca19cc07e868b103e1d5cabb8af08603334c2978cf0831b1a2c40f88210fda18da07ec00b060203f433980e50d16207c3ab83fd16dd03f60c6867301ca1a2c40f8757001603f45b7418d8bfa03940058b6f2546081c339868b103e1d5c34383c5031a0f042a58d1524e25a14aa082db069208e47764593a3260ab21e0c59500160c0433980e50d16207c5b7818d0d4a1a841e286112546081c3da8a8114d613941e08a76831b0f1430886730bfa0394345881f0eae002c5b79079022a4a8c10383010b2619cc072868b103e1d5c5b790790ed6297c0c6884518651656180800b16de19cc072868b103e1d5c1fe80e500162dbc95182070ce61a2c40f875720f204541e286110b260c0452f8cf1031a14c42da8c328b2713dc1e885b10cae12ea1e2c301001617f41e286a50ce6039434588270fca297c6788cdf03b6137c2b843c58ce60394345881f0eae2dbc1e283fd94be152c66943c58ce60394345881f0eae2dbc83c8115104e1f943f6882114be33c467b8cdf0a62076c31b84df12960ef445a8ce88603002c18085fd0ce60394345881f0eae1b341fe876b02d639246194301801617f4300830119e214bc30a86110ce60394345881f10521e1c3da876b06b213945b792a3040e422c62083c188f217dca3843018c0219cc072868b103e1ed40c3800b0cbe26946788cf719be53fc4d0852f08f251c41e283c10d461a842ca85930b320c0440946a396de33c429795750c2b1a7c6194601801635e466945fd801631ba2fbc90f077a16862bd85b08557024404682aa8a0f464c76d45058c1e505a24bc6692c3911fe7348799210e03720d6c47f0359124e35286a2860719547818e0d0d7d0c061818301252911fe7ec960e86671acc3588e7c808f50347474015802a139c2708b72802b2d5c26d8b548017002c0238015148a135408b82e3127a0cccb608125025a22f446842e389d25552109cc1909c230da005c47f01ca0054023800b042611b4171431589c23322171c0e52546081caa086730d16207c3ab88250fee0b8c2a5831488ff039400a80470016084c339868b103e1d5c07ed079022a1a1c07e42138ce61a2c40f875720f204549518207042629942a582c1aa0e3332109c4d5031a0f446c084bb0d5e44ca0c6d00d191a137c648400b8ce6002c072868b103e1d5c83c81152546081c17c804709aa005440e869b0d0e06341098747069205a40b191930581084e07292a3040e5504339868b103e1d5c83c81150ed6084c54c916b1c61084e0c382f909aa0394426833308ee5304109836389d21384695418d86b23d34b42818d041714fc9d0418daa82183433986870cbe59a42bd83491f2a1b546e584932a89011e0c68047002a0394105847f0d0e0d8c1a48a3e86c72d8c37886730d16207c3da8b650a0a0d8a23fc0e50416063402380152546081caa08687069228fc23f894f062b19cc345881d0f7a20943fb8a4714ba0c5452a447f8ce61a2c41287f705c733446458cc908fe16047b2420b831a0054005820b0a7e19cc072868b103e1dac9d083590a0d082e0c68047002a19cc072868b103e1d5c3439079022a1d1c00580e52546081c339868b103e1d5c83c82f90a7e1a6c9d0954106b20b8ca73820b092e5304537420b8ce61a2c40f87572aee082a2ccc7b50ce6197c23c89fb10260c0c08f4505ab5651c224aca6314d20fa4524447f84523342105c20b15710d8e339868b103a1ef441287f716c62d945a9831516d9063600a818d008e412c306867301ca1a2c40f869b0cbe2d8c5b28ec705fe) (ReplayFast.packedGroup 6 0x2dca171c53f16fa259a105c341073103f61ba8394804b009407e9393001503f6105802500160d5c334860d2d0a3fdc07e82e3035503f607e8669004a002c1ab860d1fee2fc4aa0820b20920394ad4895681fb002c07e96851bb503f6012800b272603f218acaeb0a522ba207ed5410c1a0c541fc820b2a62571433980e50cbe1a2c4ab94a7103e56945b98f7d0f6a28ec1de849901f90c56105867301ca546c18a44818ce61a2c40f876b152a0d4c59a43f9804a14ec9be800a862b2d0424042e39b6e09c2105c02504160d5c0054025804a0fe45e3802507f2002c2e28db509ce0c5417145c58ba2550401283f92a4e03944c48ae4862b0c5464543a387462dba171c00b0b8a17440729541004a0fe4a938689103a1d84668822905c634ba2e2c5d101ca00941fc85c48ba300941fc8b628b8b08ac57244e788e24d24ad643f98ba2136c27380250b8a2ef423683f88c53046c2fa45d18ba200942e2902501ca17d408d8a2a8beb4c749d786888ba32c8c2e2c5c50ba25a140058ddb2a3517162e880e5004a171431486f100851716072800b0ba2009437885f50ce61a2440f87b5104a1fdc2368b6f2a8218343348b6d0b8a0d5485f8db5238211cc6f486d588d60b922e2c60d0b8a184c36a83bd0b62194435f969d08e625da36ad47116c917d627384db08da2d5a2e8d5412d0a08e400580e50ce61a2c40f875705f23c5c08d9577140e0bbc6da84cf854e1f5a18dc55f11050b8e1ae88968267565c3bc412d89ca2cc2012c68d0049010e5668b6e804b04b40058355008603941718db505de464c267839706ba461426a867305f21a2c40e8761063604cc0128160899f002c09681ab1b6a464c17782c52a820b8c1aa804301ca0e5c2e88bcd17762f445e584cf179117461ae8db10ba20394347881d0ec2207c3ab95411a5e08a466e8cef19ce29749aa818920f10b8e5918043173e0394005812d05c655041628b5316da2d9c2678b6485c7010c096861100160d545ad95411b6a06ac1778b8d232636c411486d5274212c45bf85b107d21b14a35422b8ce653ccabb412d80860394aa0822b025a0b8c38f85f50c6619bc339903d178117d6345881f0eae55dcac0903d0c7e1de2171c043025a08acaa080e5179e19bcaa5877905c6009a096c00b0c1a08ac09680e50cbe1a3c40f85f5140e14c446c8b3123961a748098ae88beb010c575412d8456010c07285f50d1e482c09645f5808608ac072868f103e552c32f88d9166908aeaa08043045617d44a2804309d2568a2facb9f0bea28162748c968beb2f34677957724163aca115cc9701ca1a3c40f87572a36281441287f72a822bbc553866f04522b9c11583e90b8e17d45784a05aaee59445cc49899fa255da38fcaeb09d2009c4bc877b154904b61069577207a3742021c68d0a7a002c02180d186aa21c2021c04301a214f407889f1010213cc38f40d18016025c811812d024a0342021d5410a7a13cc239804313e2020438fc12d097d010e0059023022a13cc05580e516ba010c38f89891852138460b471f9d9229bc55b4043801620ac27980ab08ae59bc80e9023022a025c096812511a216bc5ae8e031486002c072868914de207c5028a8f152e1c7c0b6804297831dec5fb84e917812f3e5af84e917192eb62b384e113dd2116ae28845100d2e7e5cf84e92b3d2e7e5bf84e116b52e2e0e780dc947728ecad28e5f15d12dde30685891efe439a5bac60b154d2dceb3b8ab6969b092487c41478d06051a5a4d0a31b26425a102c65d040a12821fdc61d07f52cee1be8cbe828f0df40a3833e967320f47ee4ad3a38a15840678298924b131c9998924847f3a04770823f1e011e763ce8aaa8fd71faca4d4ac9989630ec26b8c4286a70bfc1a9463b8a5e2b922eac25d1f0a50ac31d447f8c1e11fa1fdc68128261afc2ea81d507f5255e4ab9268958701c48a84ab9a7d606ba312c3770c49255e4ab87788cc318d433784a90cc2083c5574a9b94c214b46754a99a98a3472541ca8317da19d46024a838cee19e469c4809872a0de46918808950352e468a4a779a76355c26b8d1e94df1b546d88f9094db135c5f04a6981ea11d21e6c8d10799298e1f4881a949305742b54a45950629b426b8a78947f0de40be4a3bab4a182472f8ce89467349c9498d3e9437373421e95b701b24ea428f4071878601c23d5c6b11c3616c404788d087fb08f43d583fc942b1adc6f04a1384be104c73049fb86be2b0a4fac69f0d3631424f5d199044a1afa4d0c181039a265e0e786c08bef17dc6154973875e3c424b7c6710cde34c24b0c6350cc1255e33786731a31253e04f80dc92971364536493d9aba24f478e841322c524f620c840b1e3d243eb258ffa91eb242c28f48e58ef61652470cccf0c162b9217ec2fd05490f0e47083c31a392256a0c889487870f0c67c48e18786335243fc8a904ba25021e2d4eb0a49008e01183c4908b14b4416c53119c5198633094d690270f0c5724241848239823a3c24522751a8e79489e710fe1a8a2b5c56b101d1d1612f8e61081a3a2c003874503163f4a3a2cfe5081a3f9a3a1c60d0b1216c2172c8a710590906172824102391b5e29e91c08b771b5c2dd85bd22b11b5e88185b922191b5636a94671da2091486d46d5a1f2356486346d1881a446a366c54724111b2e1bb82988d5f)) (q (ReplayFast.packedGroup 6 0x438a1dac6c30ab2156c26387dc87470464136c26d16dd0d4e12e90d284db54d454a42058ef20bf434f820f1fa905060a0820516e90466012811904da34d4aa7951506a6293432f87790d4e18e4337875f2b022c521a9c3a30cde2e42136c0250be200945b58c2f0d160bec40f87572b022bb2115c4a91a861de208cc02504562dac08c8d3504da114208cc0250456154c5b589f3076a09b408c8a0e8457025c11583158c4a0da4a1683790db108ae0128315095208ac21c82fb08a20834b288f490eaa1354928897f07f229cc6998be71a4205b41a9445196022c5441584f308da01cc97784e12b9d10e655e8ba3187e0be41fcce87076f11b4039422b9e2a0ed41fc83b704560466580811915f10fe65178bdb02322f9a115c5eb04550ede5078a6714e6136c11543b5947230e461f84db0c510e6617781ab1b6a36c4267438989aa259219dc81f103a0cce1de8e94865f3ad429f8439129d0c560128b6a85fb11444b0877884db0834131c34121c1084eb288b6a835b15041ab84d5025606b42d742058ce63f420e4d51716c505d6079963e828b38449b6904a8283182c5ba8f67152904be9cb83b68253023c0498520814733943058ae880fb0d5c7fb40618426136cb17404386b21802012d5410392018402180252d0a59a473488f306b21eb49d0846908fe05d40a04061ab5a009402182632d0a59a430683d31efe0184b3986f080c311a432c87ad11a2051c68040438392010c6bc968506b218346ea80a32c79010e30680250d060cec0e480e500863cfc03095c5025216c41998127022a011c44a8a4300f904a602183d50676072401286831e7e0184ae287ad04da098c0728669025e13542e2884d0cae196c094804705f904be02181c902560f3c1ea833b004a1a0c79f80612b8a1eb4136826301ca19a4347881f0eae1dac03e88370252195c2c488d1109a08dc956965902d60d740979269224e5654b288314825f546c2698b72825304ac3d68683040a1974255814515a64e74197832502c501f644a83f880c33724a06812f11a21eac6d483cf106d010e19d860d01ca1a1c03083990b6215ec271868f07121a1c27195c50cbe010c6a395a3192e2dcc30482fb15ce2bbc26e8ae880c300943d6860d0d0607243348dc91a463fdc1cc87ab1c36006409481770342037403e806087331a1c19d850109c6183407296692c7a014c5bb4043a096546c021433b88da0cec49581c886770cecad64389903e1d5cae2865f15e20e6440f9611100d0cee0e480250d0625c419d87ad239a484cb4b83d9005a0ed219dcfcd0aaa219a119c69d0d36535469e41c9846613540e488d901ca1a342e895c5175a1de4338894485fb1de4149c6710cde274a119c233004a098c46c860d03921a0c07283f9108a1744809835b0526523419d4233804a072407285531fc63a7c68841c9804a1a0c46c80e50c0a072426a868d0f5a08cc5028b9f0b8a0e2417d84af0cde530478b8477022a12ec25c86b305f912be66e84df19dd0e2648184df185908ce0e488d90d1a08cc7f180248467258c270898683930e2401287ad11b2039434788290f0e209c3f2881f0f9a18143418263145618244b381c904660a4c3a185b104e208dc32c85872cb2262447b835d06660a9416d838518d2319451e8c67114a302a149c7ad0d060f541e782fd095612cc149423384c6009434180e50d1e209c3f288290f0e0e240e4860511b208cc48341c9932621ac0e4894885271eb43418669106e19742c488d1046e051c95689a11a461e647528cbc8467098c01280e50d1e20a43c383890f5a08cc015899310d628ec4a44233804a236434683890ba21a0c30287ad04c6039434788270fca20a43c38a2b0c12259c17e86b3079e0f5440e87bd106e281c23b823314aa295c52c8a5d0d9a291a119c02504c61a0c072868f104e1f944148787145618244b385d10c0a1eb417e86b3079e0f5441b8a07095e195c4d096630466456c7d885f9052644b2119c0250d06268433486831d320a4c1538233040928ee11b81db1691051606281451969281e334865d1e7612e217ec3d50cd24e8417e84ad2d5d259e4b38a3b140d0e2646c80e50d1e20a43c38263004a13cc7f1808f0122023444a82a305b622f448e894910d639dc6ca838894873a0c3bc866f179d2116ae2865f0d1e49a4422881e94770724ad14a2b90521e1c41387e519e231bc0e48a5e920f16c43a186570b0e241a502cd2d1955262647b88b492cf3eb45634845908a1d92481cc3d09d2306a46cc8d9004a03944b38c271992240c26f847d1996154c666496791b20094341826301ca385c347882710521f943c389670aa6294c0e48ccc92cf23640728cc9184e332c23e890399a63344b1d8b6291b3009434388d92a16124e2a9849291b3039448188d892af1a7c34d8c409207136c61489030ebe20a434589458cde3372481cb652d46295246cc0e50d1e207c3da88d916ca18a452a42c1a9fe0b0246cd5af28e1209623c8ea8847f0fa4740823f1d99049e32b81271f951c7e32b8e408de310a43eb4263804a0dd4aa0834104c6082a2e8d01d27224e941d5845c8b8b2814ad145af8a8239fa171ce9105c5139e29f83571c1d098e1ca86b12cd235941314499a6c61d0a1fcd40d1206312219dc6690b5e0ccc32b8659029e0cea1ccd51b2ca2) (q (ReplayFast.packedGroup 6 0xe8434b95f30135264e22b8ad6931f195c32c8112911f183c44749898a8a4e724bfc0892621259e0c58fb28b5f16bc54f4965843a3804398c9650e62084454f49658e622c5a4b1d3651bed224e35395330ef119f62c2867d2afa224c06d82d5237e52a2129c2292aee0b8412944818a6612024b0c609286524de1038060872724dc1c9494f85c225121f0c60907c1252640f8207283925161068285850a3fa4b284937912e0d22499c3e911d924be10c8217006924965328a44923f3c3487f82492295241e30688ea83ef53e466a410b83ee042a481cec50ad6203c0f2804125da4bca476c8ed12063cd41238ee092070944122911a91db4504780824921ed23aea5f94ea91d344dc4748251049243ca474cefd048e3b72472c241146228445128a7914a22a2c10683e90452431246cc06b0116111c92048cf81ca0e22433c05f00b25a0a1c4c92b025635e42c89515071213549c888672b8a06321c4c5912a2a2364467418d831a0e2493448d9a0d6083c54a48cf92a224da43fc4930015219e9b6959485fb050c17e48479a9208a45f947658eca102c20c8eba908b24bc8df483782564012416c0c7018a0dfa409c08911d5004e3838795099a113400988728ffb56ec0fc47eba6523f5a3eec35f15751eae56d86a28ecb42cc2098eb88e874714b21473b818e03141bf95e08e6b360c4ae91ee8e4f4bbc9ed86bc8b1f0c1c2c7471b9fa20c42378d103089a442236ac87f14050fce46789b907e621ea366d4150b551a1633a8b928b6318442c482170b61128632b93450941198630696c11cce5a4479d45ff8c12199417d825d1f0a40ec2ff463b8d0a50e4aa08a2100be23a231ac67117011816338866f1a551806331866516a917e636292190b5517d611b95bb046117ae4b8898e8b8701c41eb90e2844b135c11245af95fa046c50845a58422536207ec35501f90ed65258ca516b6307c1da8c9c8b432a142b092b68b3f11e433a827a8ae32e3c9c38b7a89df18ec57543378eca0cdc416429b853604b21b1c3631265139e2a0812b07bd1376a6c8b6e899f024475144b9abf62a02257c9770d7d118e23084630d85129e1088b6e893b00cca4842e389ce0b8c90944938676164408cc06108a24fb41778119048640fc30782ef2c7e3764b0b4451843a018221cc3bd0b490ffe1ff85290a5a28321ffcb090a62282a19dc0e5067604b410389510c0e4a8c5e9433b8bda2c8c339812d040e1a2c40f87ed29362dba0a0d0bf018504b60308025025a31ac52d814119da076caa783ff0286336c26f8d2928761514423414187fe009409689991fc504b6096814120d62cd4aa58b690d3e4d0c5b24141825a0ffc03086070d06337c678873509be28aa096c12d0a7a0ffc0a184a709261a0c21c95c5093a11442b8833b0d1614b440f81411039129e30389a71fc51276934818d0ffa0fe2249c143166a1a7c341843916ca380c48c414194be28640a08a34825b0ffc0a18493025a1274303906a893b127452f412d94322d8c5b78b690d36181c096449d99a636bc678449387fe1a1c24983ff0d0e12742538a5f0aa61a6c3038f56894f41ac3038cd314f6337a24ecb6316de1a6c3038dd716c9120608d83110b3e129a19dc1430aa611145eb868b27b215fc19d44398cd610e2228c66b0b42393421cc485093a13ba1ffc0610015063632f818d0c6a18cc82c40238236008a1fcce830c6618fc78b43b585f60892181ccbd08e611ac4bb83968403080418143a38a723da21ccc6750b85051e1838146866f14a41ff4333811e32a218ac665296d0c163088ea4853f14b44d4426d8c421c6a0f4c2ef03d1098e1ba833684570d6462642258a6627f20d6c665053d04ce18288ec80c30394030829101ca0184099860f05de42fc6fd824306f2220cb59413384c600940728061026618740d6822b2a2a0e64aca8224845718744ea862101ca29c438d86bb2a2a41ac5ae951516821de413689b3209506b6099802501ca018413195150c3a2934254831513aa18840728a710a761c6c1ae822a8267098c01280e5035a0ccc1cc95c52a2a56540994399aa2a41aa199c02501ca098c0d695c52a2a17c418acced2ad21de2102c8e524d106b601280e500c2098c0d6835d2a2a0d5c29d822b20d654545b7959716460c54102422b86ae17c45b5822b02d633148fc8115028a33ec2fa8ec918710c56825848102d647e2112c0e5044909b65b78481164508ae199868a835b025ca8a80e504860da435f86490cda0c540d6906b04d906b6a8a822b1c2255845ec9569035a34247a4431586ae29c429d892484c7039403083151d6a0d5c48f82628667207c3b584d3185d0c5675a83b506ee0de436c82639d6a0d5c23986d4828315fc19993d880c301844e2839900c1046685f96b30c42225c23988a680c30184823861302320504108826282832dbc54a820f0fd6097459a4061823201840a0906a80c30184aa580250232050418a8353841e0bf218aca8d0ce60812112c2050c6619cc33040618232009403086390ce61c9c5e9873b2b2d018604b831502320e8c108809708a20ddc11283f90e6e207c3448439042211b4a5d835300c10fe61bb80970232009421c846d07f1114601283b50c4611b403993db21ca10e41fc83d70e6e438c40f84090d1110e6415855b0db10fe603983d71026) (ReplayFast.packedGroup 6 0x26c88080030ac6368c39686e32472379c20380ff1406441a07fc003096615d4b509109029e0ea4817910301fe21ca0cfc42125d5066e04d910102cf14bc0ac842902961762091d3a107ad026e04d80e32139026e001809b220e048c8178159030e158c76d909d0e1e294c396412382ce026e091902f013613dc09dd06f0006158c20b8de70dca1cbc05ecda32139026e091902f030e026c8818409008a003c27b409ba13a023c02281870006158c297809b0dd21bbc3c4872f03c202f40de81bb221243fc230944111b6189c8828f8f0869048e0018045030e158c04d86ef0e5e1c3c84e404f88da46ca007cde701c24ba2001d09d2216066c7cc813b030e0dec88081a5080e0764881839f0006441c0ac8edb1bce206436f82730f2a4eec886862b04de43c2001c37b2202069409d819b03b2135421791ad087e052c81781b922061314027837b22020e7c035819b1f32038c02280850276000c04981a5080e3824091811703c64b6c07f906f07e206740cf800f1485078e0f38209079a088486141d99f32038c0228187080e109498a8eda822f045c2b8419b833604ea007c1b92206131488486f100261594007872905be078a09dc43f000639e4a754003800604ec0b3c14f220d04ee09d8f99087e000c0b3813b1f32066e02a930b20ca382496b41678202361209dd10b0042000c0a5837b09aa06942178edb220244141d084070b92379c07086df04c251f43c482730b221674861805b1d9e4274875818b04ee076483790f1221a072c1658810800740bc882813b220e000c027805b1cc504ee0d2840702b2108c76d9103027628c43808f990f363b4c73191bb0986492a09dc1a50846440c22381591db6442c033808b06f6440420384cd221204ec0c3909d027b115c01f91030042019c29780e7037239d4945933d0dbe16ec38987e70d760abc87f80dd06c2073c9e9906e827706942119103088e0564885808b080e1c3436f879522ae16ec35d90ff213a277c5154003a05e069426a8003098a440c2128166800740bc882837b2202069420385ed084a440c38087970f361bac8dd8da120de000c0c3819b213a3e6402292f680070694203842522061c043cd91bb1b4241bc84e81b9027a04ec1898003034a101c380879b0f921e5c3c6837b22020e8479083c90a060cec2f984ed039e274a2f6d02f034a101c21f8edb0bda1c3436f87071b421e4a386cedb1bce3b4c731924b1f3117b61bd9101007e069420381870b923e640cd909d20de3dcc436437b834a101c2138429083e441c76d910306f640bc2629647220a28c43808f990f3637748dd84c3833628ea1bdd6470a5e06948858021213a107c88184291db6109c8838407220a0dec0e5933b030e17b4884845701ba1eb49db437ba20a10fc0d2909d083e440c2148edb084e441c203906f06f637747cc8a310316130449291090986243a1bdc52f034a442c010909d083e440c88284291db6109c8838407030e17b4884845703a60374487856106f614ec7b885228bdb130438685be8b9f4c1c7cc41a5a13a069429789f102b217b421f8e79029e40bc97091031fc2323426696432211069652289f10a5e056476d80e714aa29640d281a70b9e4b3252cc5ed220227c40ac8edb007e061c2978f9901361bb43718de725b23f8252ac5ed220227c40ac8edb007e061c0cd8f9901361bb4529c6e314974a2c8854a4593e210fc28045ed8bda27c621f9107235a138a2f6c1591db6053c81785ed220614bcb219109221613342098c8c8f2732b4837470d8e1a1c022f6c43f00ba4b3a2ecc9f102cd13de0a58eda887f14bc2ec9101087e4b64b219103221213dc0ac8fe1191a13342f644f7a212440c88384090982323221fc5d9220210fc88283a1092214bc20384f7220e04ac9838f99008a0f1c3c587930f2a1b9c6f38edb084a052c8818f43205d10fe297845308ea5b142ec84d5274a10fa521d31321e117662978dab148610a425985d90c563b4a521c52f1b5612cc23a84590bb3442c8d685d90b76039467e4a3d882228c251dcda120dd28c693d8de6945718ac8784a21a15a440a137c27704fe43ac13790c294231f8c8374a0f8316140c2f9906e941b054c8174a0b8826442a503c4192215280e20d910a93fb20c483749d38aca44224dcc1bd0376442435d90fe926f004c2f6c14f205d14be07a90f101e637ac76d44ef95ee56d2180c67b2a464c2435f41959b4e1ad20a2c145032a274c180852f129e412a0cac195028a543c293937d1c22124c0a190812095065682585272a1e4df470895312a1e0514139819500423e9ca3b8a7120920be429784ef06ba09b48f744ef8602051410a825d25c906560a28215060238d42974145828a13bc293950f273e3e9c0ca81430bda207c3ab852f209624dc92f4195aa1e149c249937d1c21051629789b9032a17b40a2881e8bdb3e9c160868e828b1d5c7d3904b24be081c0128144832b3e9c4e98143209217b470880252096081c297951d25be0d7c3aa8247032919fe33f962293a759d4634452f985a14bc61349b989de543c293939e93671364a3d49a988ee148ca9f49a780163224603835f18a10c5623d811b0629153e29e900486330be418c42598cca1a7c35387731cb6081c2a792e705b6096444745df8bbe09b24ccc0e72455110e22181708d2f)))) (q (q (ReplayFast.packedGroup 6 0x59346ee86271326169c1398187221a3e3c15790f10f7e25fc13393bd002206dc965413ba21204ec29783ea827b038c07385071f3104ee2138407009e441409d9103088e01ac04580031fde14bc8808457085a3b6c88580e7267a4a2c01085bb0dbe26e43f382af01ba073c0e9906f205e062409e413b8a5e11842ba929682630194817811182a63b6a04dc2a713923f62027d09d009e044404d40b590e61334388879f25f9013e00181311f32013c0268167016a4404210814a816b06140c381670762116c05a906f027644240e180031fde03ec88392bb0dfe1c4c221418582623e64027804d0a5e029a0b3c1311f32013c026852f014e04ec88491072206013c0018fef016a41bc07d818700ba0762027c13b221210c476d804f01ce427209dc13b003e56da09dc985220204c47cc852f014e061c84e80031fde441c05a906f01f64aec381818f03a604ea05ac1311f3214bc22980b5030e187c05340b582ce44242299107213a10f42b280031fde0e741d583b12202440c24f8409098202d20b3c51b039e0dac01892128263441c0018fef008242740718191026244240b3906f0a3610ec880849f030a40bc7f5856307e1061628d818482cf4274098910900063fbc0c8910701f606dc09d81d3031e1c0c95d816722021cac21d871503dd063e39681a4826310c40cd80031fde441c07181bd032215940f0818f0e5a440491f87df0261066e76d80e1009f013c882417180063fbc0e58a112139013e0018fef1db600ec2978453009e11d4203807b0dbe1e54b23910722021f7ca729102809f114c76d958d220e000c7f7803b2202105c03d86df0f2a1f7c0279102801f03fc0018fef0082003a0a5c3ab22de4722080d02f000642b40b1910309a25af2069c0031fde5aac8e88708817b5aac817409ba206114c2978e09013602f476d842d09a211d488481011f32013405489c9054d02f604d910300063fbc03a80e701a61b7c37287950e5e02f40c381911f320e9c6ee851b1fc24424009933b205d02f6297814b2202442c0f5910d0c5626e40cd90f111aa048c05e414b88a614bc1d5842706d611d488485631ee9034e07380031fde00ec8818a0b00f5026e88180031fde41bc07d8189036e026c76d803b01ce034c396872b0dc61c5403d817102963f82069d10301363b6c07380031fde00ec83781b70312135422984310a5e07842b18475080e109c03d87e322021b7c37193830f2a1c1c0d28da125fa40bc0e986f0813741bc22980030a5e10b42688475221215dc04d8f99009a034c053416780063fbc0c480fb220e059c95d8edb03b3063c88041a58a5e235422980031fde1c5c93e81a521e21fbc16487ae834b000c7f780fb036e1c5c0b885030a5e23540cd910d034a472488141a5836e021c035844f03fd066e16582d721e2048c87f418f8756014c214884082cf000c7f780e70b7e15bc88491010c8e10ec881850308221f8a0a5c503087504ee001856c826320e4881412381d24a9a080c563213a0214226806b00063fbc29781bd01c6064491581e1055e1cb446a9239039640bc266965e8137000c7f78041010a1134035856301f6070c0c7909d01c6368c998922b0e5609cc157871502e249f4281825b088209ac875405d8fbe572495d4055898213345069106800704048818455024646fc080910300ba026c02a800307664eb473c412388da000a083c4152215040e01f886c82030174880809b220e0154001856308120404248853d096e041c081902f098a42dc3e287950e0e004c3808da1221227f488241038006040402e809b274a4404883840900aa158c29794b3213a41bc0a58edb007e039c03d86e50e5e368c2e741018136441c02e91010812015429793071f3204048828103205e052c76d85c91bce28f436f84c10f1244246c7909d03a6283a081c101220a111c02a805d2202026c8838409098a4bf4790879b0a0646ec6d08aad20dd04062978055260e3e641f1809b220e000c2b18103205e131408086f1213a048c864906e824739446d141038136441c02e9101081201540a58edb1bce1b7c3ca87df2212160c09d410180aa026c883805d220210240018563098a4bf43cd91bb0f923684276906f025a040c7c640bd839a43fa02ec09b220e01540018563215a440c6ee8f9900ba441405e81671db6379c51e86e5098213143979109205e074c84e8da3275241ba05ed0ad2206026c883841101fd017685691030136441c8d18edb0822026c8d18edb00aa37747cc90ad220601748838de70dbe1b94383872f0f9202f424881310202040c817906f098a368205ec09b220e01540018563216e13ac81784c10202442441880bd20dd026e091809b03364a3c880419b8006056476d819b1f3200e40708575213a44240d2910508920e840c5906f03b2294c3d441d98206441402a84330a06060a0c5c18b0d2d0696091809b2365066e2978055260d048e04d8055024644042598e4e8247000c84e85752212056476d80e72206103401f807b126e1b7a04dc4fb00050156704800301363e64297805511cd03fe8d18eda813703fc837819d213a066c76d809b2202000c29f81a5220e12cc2138122834b023c07081870ac614bc85691030822379c37086e50dd61cbc0f085bf0376442487f845711b6169c8758d9921e103fe84e819b1db6) (ReplayFast.packedGroup 6 0x44140018fef00aa01347cc80e325aa226c37686e90a8e48e408496ab026101360088013001e00240de804f220a000c7f7805d220604f446c8065247201347f040658026000c7f7800f2202012400481bd009e441409e88d9247e1b8c0524055809e441400791010742000c7f78009089201947cc805d22061e9c02a40a580f61c040528eda80bb14bc704805c80cb0e8496a95f308650176970801f26164b6405391d92c390156009804f220a002422481bd011601ac09e86f4809b054c02a80bc8023441c0079101009e44140018fef001201748378011009a01940838c8c8023013c882808b001e44040048449037a004c0088edb00063fbc24f83a1080e1094367910280cb072c2a2804f1c1213049db910308aa4b8420183b3277e3e74b43405d81f6062428592bb20c2172a009c0090a5e01740098edb00ca02947579102814b01540044065884a10b488184c1220d004e05982af00063fbc00791010092013c88280090892019405a840700f61b7c05280132205029620380031fde14bc2118455220e442c3f08021205e029406e40b5801e4404503800f00ea0abc0019101001214bc05a910308aa4b8401680dd014a057a05ac0031fde0124059807b0dbe013c882844907c6004e99e8013205e02d4878862b0b76442a052c04f220a072c428817080bb02cc007910100ba3b6c0528a07191902960018fef001e4404024804f220a0024224840700f61b7c37287950f924bf48818423220e15949e4405d809e44140079101074200240018fef00ba101c212842d22063d74883405d814a40bc05a90f1055e003c88080031fde017407d906f011e072c4089103191a1024074405d814a40bc05a90f100ba43ac15e862b22190176052902f016a43c4157800f220200240018fef012218ac88682c321fe0744408910301a60174074c153220d034e0018fef030e06449218f98816b14bc15a82b1056e43fc875910d01224b0a052c00f2202000c7f780092d56019476d80d31f32464c0018fef01f2013c8828449080e109405a910280cb46ec37280b3001e292c880400f801e468c76d910b08262882007c00f014a441c074906f011e03fc0e58111009e44140048449037a000c7f7852f00ca00ec073807b0dbe1b943ca878902121cbc15781e101ba116422a910d22060e9438091570a8e185c21b40ff8012000c7f7902f01fe3b6c01d80e700f61b7c0098a2081ff0294883842702023232074c0a5220e0024027910500063fbc07d850b0fc6172c76d87172472054c8178873144102960078009037a000c7f7856501fe00ec43692572299003e0018fef030e06446ee8f988013013c88291090012111c881800f0c8e4402007d1090276013c8828009088e440c007910700063fbc0528edb007621b4370878d093e0e841e340a5a21204ec02791050012111c881800f220e000c7f7842525d6440424f804d03a64bbc9708699006251248858ca302860522026c00302c5003e883840725d6041c88040098276441c0048a031db6003c8d19100801f04ec88381070013040c886800f21fe06ec09d91072212013c882808b00063fbc29780091db600ec073886d031e1b9415a82bb0e5e43c44898185039e3e64837828f031215bcb2691008013040c886800f21fe04ec88480030a5e0294004804d0576244c0e98162801304ec883910900063fbc033800900d640bc881819f2202127c0b340a581d228aa026d10902064434232800f21fe06ec02791050116000c7f7852f0df61f9c3698729030a3e64046804d0296061c0c480a520de09cc0e780dd05964b04878414b8376013c882808b0fce1ca40a541858376000c7f781910297048c5154103801e43fc0dd804f220a022c0018fef0586040c880814b1f320104071818501fe063e032818e830b040c880813b220e44243239103081e442a0a5c103220244242978e09030a101c22b964d029637720c2c00f21fe0b0c0dd804f220a022c0018fef030a3b6c032803b01ce063e90f886c830b040c88091090a5e382422b964d1bba10a40a5c3590c1e46a423a4103801e43fc16181bb0276441c02791050116000c7f7849f00223b6c0818067001240bc7878f990296059e02791050742000c7f78049078e1e2c3c887890e0a10cc0908503030e0624a59906e8207013c882808b0276441c00790ff03760b0c0088edb00063fbc081814b1f32038c8e886f48297101c8c94103809e4414045813b220e003c87f81bb0586004476d80031fde127c1de91090206038c0748f9921e201348d8910b02961e2c3ca81eb220610948d58de9218616cc25f8ec28297013c88283a100063fbc1e5859d2602430a081c04f220a022c0dd82c30742000c7f7849f009249043c783c68023019420b80e7243e040a007c13b000605a40018fef0276441c0079101093e44242978011221a3bd43138f99011e3c3c07d906e8023000c7f7800f2202012488481d50a5e115c3ec90eb02760af400885a7011e023483781a904ae3e6441f9246802343ac15e804f220a17ec30980031fde441c880849f221610540089103084a275c25f8ca0802307ac2dc8618801f03fc09d9107001e1044510400f80063fbc01d910910da00447cc8191001d004637092230dbe1cfc37180e700063fbc01d806503aa14bc22b87d921d60d740279105011a)) (q (ReplayFast.packedGroup 6 0xb24169860f043e052a0fece4b081a39120f3c06d08b201942aa86c103ce07ae0e6833283cf01b422c841c809301040248e6a83c7071c22684cd13b21532084c47300c613cc7e681090aaa232429b86490c3605c2084c1e30aaa14dc06d80c901b2114c22c81090fb5078e2aa853703c6186c0f3851d08a6186c7e681ea83df42e485a840d1d8107ae29b855503c6079c28e8355087a00c40be80c505c9079e329848d147e1b020f1c5550a6e0d344b541e1842235120e5c0cb0b4227520dec6211106157c464419f836e3f220b8c5550af21554a16855308da13f402989af02e2075c10e812d0e62170a0b8c3d700160d24561414f9f6a3ee42e08f9a80b3444c8bb85c122d9014e2368053120e14dc30681130a3a053c2ba8473033e235c9db80590c1a044c0b8419f8df21bda0b8cdcd02c1053e02985370c1a044c02c847311d614743ae8dcd0aea006c0409648822712149c440598c1a014c6e486691d3a0d5c02185370aaa3f34235863d0b69014e236819f00b213cc30686510b564d8c0db8053037a13f464d405380b21a0c0cf84f308da183402c86510b5a16ac8e681b707b2044c005936309fa014c334821b13923e34530815f296620f412b4113a8f2485a02cc60d00b216ac0cf84f308da06dc1ec802d02e219a431e8ff280b3067c279846d0c1a162402c963d022614fc7ef821a822716142c4860d1efe11b40cf805900a6053c08994b302be06f432c84fd069224ecb2c41bd89e61834b1e866904360d5414e414f833e13cc306846d00b258f42c4815b037a067c0ad814f0cd201642c281cb0e3e002a0e5c19f022a13cc306846d2c7a081c27e84d52a7e58240e593ef19a9072e0cf84fd16e1044e0cf84f30c1a11b402c963d040e19a432c93270b0a1b142c485870af64e2427e84d500a605c408981cb006a3bc400595931506078c0f08b6083c707846518cb314a20c545e241e1907a1d1453041cb8b0a1b1401081cb05261a3c40f8757117a00847a4831103b322bc42f41cb811a25f43a2888482271964306963d0b12161c9c48113006a42fc95b80968227044c0aa81bda8f2086a02cc1bd00b218342d9805b003205c436080530c1a072c1c5838d02be11cc961862e839718340cf8669053906f60cf801b00b218342d9821900b6006402b81bd0cd20d6c14e41bd82e2183433481ca80b3006c00c8587033e13cc23681710c1a19a4b508059037a072e7d781a90c7a25d20dec19f09fa017c02c858708da13ccb50801b00a615dc1dc860d2712112c01285850b1218347bf81d0833f18340cf81b70ca2479c306819f036e05c4236801f0b0a10042bc801d0a7a14fc02981bd004a56b46ee96a102c205a4a5981cb069252cc19481d1848229820e5cdb506823dfc47241bd833e05c42bc86b3003211ac239805300b605840b482e506920c9c9ce41b7acca16b20cfc46d0c1a05c42bc853d0a7e11cc02986692c7a067c2d5946107b24d8c10d8e4f02c205a40db8349065a0c8c1d7419f88da014c0b885790a7e14f4306963d0ca2161c8f38585080216a4351819e836f42fcb5992c3112d014e23681710c1a19a40db85ad2b5a1964328805310564c9a0dbc46d00a211cc04041a5a112259c858419f991a32645a98a4714f6322a0b8c19f02e218342ad85590f321d44317419fac0606940cf8c7116e233fc579894f186906960b8855b036e0c0c31186d8833f00940b881a50c1a058c43285590ab606dc239819e834b05c40e5419f910625dc06e904705b105c60b8819f208e27520cfc46d034a219400c802b033e59cc10d81bc833f06940b8860d03a218ba0b8c0cb034a2194060819f02e2081c45e846d135a076414980211fa10766185925f0c86245c4948dcf1269069606586c728c1067e0cf857528c1067e0cf81a50c260764793967283b3067c0d281d190ca11b42a2860d0cd246a414b8025005a033c8df808d011e27fc4f289db12fa237c78c894108fa0fa47bb89ba837b03340158237005a033c8df80c10032020401289ff13b608fc4be419f8c2606940de81d1117211ac239855b253611b4432819f19fa4bbc1a4804c83a30694334860d05d611b428485750ae6074c98f8cb8837b11b40de81cb833e002a0dec2eb004a46ac30686690ae614242ba931f2c9506de2ac855b098d069630989f8833f156c3d686d883372f745bc957715f5063e6128cc715c62d840c4c58112c106161ad93a082e3220c01289ac82cf29446128b6120fa32ca002d14b211242c48979135000a3eca0b1c1f527c9054e3988df282970d24424413d8a6618a209dc331046104c63318665164904462f48bb482131af41718653065d041e49780248207081c17e410181ca4f6207fc1db28761a3c1ae8eb7104d03a6114800281cf195c2d484bc81a712e453b40bd8cca0c8205ac0e5123102ce29f812c8163168c26e40a5990a355c5898c4b129e2e3a032c55500da0b5c360405d90864e5caec404f8fae07f4027805d1e82092c874405d84a2093476a404fa28e3c2c12790de809b000c4258636802707e42d640118196073c4c78034801f031c16592c88007000c84e400980924bf43cd879f23761b9c058965e800700240de804f220a000c7f7800f220201240098011009a101c21684231db6440c073807b00ab1b8c46c404d8022004c00481bd009e) (q (ReplayFast.packedGroup 6 0x25c48787b923461ac49d68657025a16ac10e404780da011c00a412b80a60872023c04700a624ac09682070319041e005801500da24ac096805300974fb47f14015802a136c669804b00da005426d812b008e181c05a404b80da005426d812b020e011c68d95470169005666f8107046601b400a81b1020e011c072804b10fe02ce82383750c56082a025c9cf0bd61dec5f340158362041c036804701ca002c66f8233002a012c4e78b810ef20774059896e802b169446380150ef253647ed80b3840e02cc23342338c0e336a0d8c06d0d3a1a6c02c82ba82570164ad0410780a601b2080c69b03b901b616080e5020e0454095806d19be019c0d8406d820e04ac02380e500da019ca6c406d80da1a6c0838115008e039408082c319b504063bc83f90c6901b60368107022a03940128207020206c626f86710e362da2080c9870cc101b60838115008e03945028b9f07f2181c0808025121a081c0368362831b03940d84107808e0394083818d09d2137c646812d040e399c0d8ccdf29b2336a0c6c10709aa4e44119804701ca2da4616812d040e077492f82670ebe20a4345890d0c09041e08384d51ec60ef49c88233008e03940d880b5031a336a0d8c04701ca06c4161c4df04cf53dc67841b199be3b9c66d410789aa21342a093910466011c07280251f16081c5cf81dd0b8a0d640d88489090e041a080cc9309d20b2a023c04704ce0404236801482030404023826708da4db40254267808e24ac13342bb9a4a136c686426785860aec07282d10ce21a2c40f87ed04ce2f5a168c2bb05a20b0c9b68a1c85870aec161856685a314b466b42c38576011c27082c305a214b44bd9009131a1982161c2c305a3014c24b42c393de27cc435866085770164023410180a6011e0238337008e13542e88144808f051426a967f028a0aec335852709aa03941618a05109a04ac23b86530cae196c2438489097e2da41de8047090604041658025027e55f4616963b0bf90b2eaab8c928587051415d81451f1656249ab8483077a040467642bda4c630b215dc52909d2137c646877719ad0ade022818a85631abc76c42a785d2188c317429da4be30b2147cb6f01ca526a13dd599087909be6e4835a84d715f47b382110bc64fea133c06729350986b44860d00a60672081c1030259096e57b8f7e84af4e64a3841ef8eca07ba091c1bb024509060348812809319ac36b403b8076012211fc1051f19089e5ae8a82843f07349e14047808e051210dc15b14910826359839a83ff0d6423f41e78a7e410441b41e380a6324a0eec65f11250596306816480631844ae9803102cb50e4aa08d07075219f2018cc2d03c600c45b481dd0692079c0ff82092bb62fdc6958679006227a466684d908f219eca3093c50d92056c0e6821b11fe51fc10c816511a1086e6668145185a1a7c5b48ba10c2219a41de8ff304f615ec7bc420980622da40ee834903ce078c1048ccd043619d433b8be4843730b40ff8ef703ba5a2411c821b0d3e1994a918613043e190457a8614843f17a4318421b985a07fc34f866511fa24045f28f4b0bd2136423c917d223645ec57a822702aa05740ad87f51e8e43ec1c790b917f2046c1cc8998841300c40ee95db069107fe34f8665177e323465b86771ada1d8c3ab8af524be11e41038f611999079e308803103ba0d240ff81e32d1208e4a30815d03cd07fe35d81d527a218ba0f3d1ef0c5623a20f1c03116d207741a49689047219a41ae81e711fe51fc10382190cb219442c391e723fe155c26a815509f2056c66693c50a8a0044af08043185a0ed492f87550f7a078c5fb835f1905078e0f1947b06be2f920f5c61110e237a415441e7a15a0ef41ae803116d207741a496890472576cae99461278a051466684d50a8a079c5fb8d531a560be434d867928e211e43dd827b0ebe15eca8e82072cd1079e0f181e706be30b20f4c5810b3d079e5f28f4b0d09078e5d98c5914c631ea0eed6890472000c005828102f335545fd40318c225a240ce9479068e05e417784710061067603292c7112d00c60ce824300610676b598459217e229a0bec20720f900c617796b3060a086422c9689217e0d54308963f03d223cc16880311ea221c444b85431326236c7654179ad1242fc308866100ca4b1c1c941719e9230b20acd0d51dd1053e1ae8d6c81fb0d0c07e414b8f5a23cc0a38d9682131a6ca70409f8bbe270204dc99b285659b204ad00b1f8a42f42a4905280db19bc38d4067840e04b2032c35505de408202ccf130a6e016404f903902b210740bb80650c9205c202cc1ff00b1018e55989fb15a1016602985550d860424036865312d6073404f817d1cde0b4c157849b27a205e403184fb20724ed49db85370a3a2784a9185630a06026c7958359001633f4b2394eb00e2087c02c8af3012a052c0a7806701c61b6c0f19138829742a436d8f8681371554361806d0ca625ac0e685370c92126ca9181a12906067404d814a82fb1554361806d0ca625ac0e6817d0062067629b85550ca6147421e81598aaa14dc229845903b9027e04f81e700c6155429b86530a3a0564a7540658aaa1b0403281ea82b313cc73c409f80c605642aa853703ce194c33d86830a3a25ac04f8453033a520c21e820900a6052a104c653013e07fe7e68750829704242aa86c31cde) (ReplayFast.packedGroup 6 0x83c02988d281fb0b8414581a301fa021c042808905061d2c3a791df0e464d640cc8df703260c4448088ef022a40e4097421f8e9a1e0c93b419983460b84042808905061d3c39193590e9247b407e808701162da402c88cb052a4d3c0cc82d11181064e17c808501120b84106836e809326acaed8193043e03f402480870116021414488cb1166214c5b488c108f6076c14f42898512064c10f804905b2046c16b82fd12590b664da8ccd129a0b643e5935885af021c045808506050a2610f80fd010e022c43b886f269e1f4c3b9905110b9064e10f80fd05120a540c982d710ee14ac43742d78a5a14cc4da4295919614b4429419393560a2429384f10af2151410f80fd03262174296892c832726ac07e8049010e022c82882fd0ee204543e889a308ee145443b895303261da414a42899356087c07e808701160a2429e84f10af2151416b87d30a22232c49682d105f90b5e14489ab043e03f402480870e4a1dcc16f82d720a2392413e88aa85af021c04282d710b90a26043808b05121c8438e91df23da0b8c4d5821f01fa21dc46589b5023641e414ac27d11f10a2610f80fd010e02141448877119637dc4da4289935603f4043808b04fa0a54429886f10b24d3c3e791df1ece0a2214ac08701160a54171d34f0a2611f44d84295935609f43e791df052a23044778f6705c50a56043808505290b5e0cc82d1822a04ba14acdf711750a26029887c843f0a2410f88ac8513087c024891103460a544d58289043e4d640ed87210e4a1c8c8ef87e90f0a41e42a58387022a0d749e285452d3213549c88920852b01644c84289843e016461689ab043e0a240e288e28513068c10f8049122224849ac811b0e421edc9498926843f03f434f821f00b2214c43c866520a21db43b991df051221bc0a286a705162164a8e8875040e1edc23c84d71b7e51c42bd8597077a0cac43e428ba75626aa144c0fd043e214c17e8115276226aa10fc9ab0512087c02c8b692ad60bf210fc289010e021402c8b69043e3332144c2891356021c042808926b2215c38e925120a20d441ae828b11824d6439287e9278a151446284d72d310a2e4d581c511550a2628189ab01fa0124043808505a2218429888b320a21dc43918df7033255ac4a6421f92c641420d1c0fd10d106860248946825f14f4279854f2d3e377421d857921b23a9a07ec9ab009203f410f86670cf6068cacc81a105124f14b5389eb051604bc21e428b86fa020c06e80870112377c83a80eb01da0c9470e42898342068c10f867b0cce021c044828905160d1483a428b825e56da144c67b13d5068633d821f13d6068c0d083f1278a5a9c0e6830d06fd068e10f867b010e022c04481a313d641da0d1c21f0516068633381a103460a2435a428b8cf6022c042808913d63e9210fc08b010a022414582d7052a087c7d28ea7278a5a9c6ce91f4843f566414a82d70516199c18a8ddf0cf64f1410f95dc862b0a5416b94bd2a450a5616b828b010e02140448295039e07547538f6f297a47ba14ac2d70516577c33d86671d4e484c9e18519005e19742b08085011602247d280db08ca11842c6829513390c360428089068a3e8a14acfbb046e3e7a145c2d70516021c0458089061a420c14a959b20ed0c364c0898b010e022c9a788bb0fa61dcc828891a85bf244482888b28517068c9cf40fd8a7e4e7c024846d09fa03f445988b7110e021402988d3258a26742be85e1051503f627e80fd051258aa07ec92b061a0b7c4908915124e136496280fc861b021c0458899111a41443b887d1269e016444f40fd922a249c0438085133a3bdc1f48fbd03424232024c04901fa13f4ab642e380a626f207ec04905c628049c788050ee603f2181d34f0f9637da07ec0fd127d0b8e02989f681fb414446e4049809203f417189aa85fb4e1482842e3931655b427c84ff068e0b8c1a3956d09fe13e416c87d30ee6414417e42e385b21f3c3e088c5116e0b8c46042fd85b21f3c3e08921124e2454171c547136622244ce42d9810e022c9a7850d136103f60248087011627b44ee956d139611f45b484f9028a144c3e9877320a230b2024c991135622ec07e82d905c614c417182df0cf6483c04380851242046c6fb91f100910b8e42e82dfa0a20bec3b691df2b010b66333835705123fda07ec2890cf6199c041807d01fa0b6442740fda42214c4043808505be066407e872085bf19ec041811b11320b661a38355101103f63db91df2ada135483c830d0c8a129447780fd11310126ab684ff122a2484024892685af14ec9cf42d192a601644aa410382060394840410381ca040c16888cf02890b4630583528207182c19d954b02050b2e1b8837285870de436542bd857a2da215dca6118e2076c67942ada5120ab214ec34919fa0a6e0748bd484cf0c2c5b44233853a2da2105c5430309079e3ba80a4831f063c67e41b1828633f42f48166831b16141fd412ba5060e6a068d17b222e092479840b38cce19ec3f5406980d2454a036cb1d167d017e02f92e280931364a21401b8036007c21e8e04808f189c1cb401580da0054083882b03ce115c02384e101660d04732812b0a7a0344024807308de229a095c12b00c101261aa804905360e5a059c0b3002a01b408381e706aa0e6c14d89088167041c059801500da041c0f3882b09aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc4e089a1015a55e41188025241e074209fc0f306ea12d42598f590599049601f8053022604341e783d50cd21afc36086210ac2074cabc96690b1223440928010822750340e5410d87a2183402986690cae196c0898489095a0eb425585ad039604fc13191a302d205847ac810d0d8102ae1e783a30a7236a4691810f2b1a112a01fc60d138200fc29c8485116a37347ff845c80b7016cabc405da22a1b44774403f8c1a16cc2d586570b12202c25d84f905ba0dd430682e30b66014c12e862112ee11c406b9469039657541bc85ab0cae2704a1c80f30b12202c25d911f1b22131c26a8943040e02ac19b866900ba1aec4d08613007e0adc0728a1314c10b7612e80530d821834171862b0e8609f42d985ab01ce162440542b7831e089c07282dc84bb183432885aa8317005416e403f866e0d7411395c512ee037c1748cfd02ce33841f4825d007e062c7928e6d1d763ccc79782b71d55062e1f482df048a3d14589403fa2720d9489f836d1f563c0489e803f03150ba600a82d885c751fc32886bd0d7e411c04b805301ae47144c9425d988e352c4238b0f04ba43b216fc3e90a8e3ccc89f824522310b76ae282d990463d245b9926884ef0094103827716e5035e06b80db06ee188c1b342d7984e04f451a404982860122168c21d025907760ee86330c7e493214fd1cd26c60c22034c7412c3100060008068852b00043a940bf800202fa145d447046d0a26b3987d68117022c67e4287841a450a132cb79167e2a74331826485074fb473442798b624b1a138c2ff07c109862c5942c84ab07340e793c484a719eca16861d193d065e0cb8100844b5abcadd8270832f101c0cb96032ba1065e2039603261a578414093ab068e0dfa0c6c4752c865272006c00d117d05062f48252820304040a080732ba633aa042c101028201ccae989e51a8a36f467e8d4b0c0e2e2410880850fe61d7c92f8c46828305046478197031a014c11286510cf651fcb608d272a7e34fcac9958b2aca0ef429a8d0e844b47fc675421f8c120bec2ea4197aba627920c6c053031a18340cb90d52ba633f41a480e917e50666b44860d04063c0c174862e832f5a243068f7f029505060a0814f00a6072c234847112ee065c12182db2b862e245878d4b128a311a0cbc661032e014c0c681990af647fc0cfcb8919fa29f46938c471a1e54fc33a811b1d521ecc51941998c1a19a40cf9668832f014c32886830cf659a4b608b891a7e29f45f98d27040e343c17c8224828325b46598b59118622e4657861304c232c456c8189183904060cc8101028200945ac814112da230c657866f040e087a080c199028209e4072818d02024df49c98527004a081c0a795c5032e00545f182550d1d065e30686690d06411c3fe96411d0a098a080c19901ca09e40968337040e053c0cb88cd13c622540804255903e208c3ab8254832f0664238801508d2053c4bb812d040e09e419b80e50506411c3618be30a8a1a3c8ea881f0eae065a141c199028211c400a8469029e25dc096820704f20cdc0c680e50c46220c3158287119215140e993e70d1e207c3ab828328fe196419f8be323aa065a143c62b0ca21a0ca3f89430507109c2148f3684fb11a4238814f12ee1acc1cb414f88d211c485f8922828309e4072814119ca124c4e2810307fe2a5c2d28b0c82830394148849317de530c5c382f9103e20743ab87612b022c2c0a088971a82053c622427980a60eda133c9c5043906665b38c2b04ce0664103802519c9066692f875f105211140cc427785f6039408394ac84cf30ac13380e50d3e2d9c840855112a2081c0968ae91af20514222877884cf03945b39081088a1a2c40f875724be081c096800b15d21a0c3d689711cd25a744174255aa3a166210fc0e50d16207c3ab925f1855083e08d8311088a3f420edc1db04f209fc70c41db9bde09dc6f841a383460914128912083472d348a241a184920944315902c813300040dc80f92d561d4c38492390dd61cb404c82dd03bd065e5b48ba104cd064e8198155224105c62ae855f098d04be0b88b68817733f46008b2f1e362ea205cccfd108e05e42a3808a816f1a0c5ea40af81ca4a8a045c0e917d902268af85bd22a9021e22b8b8a810b178ca77408387ce0fb46464001934a020c00080e5271e200441080488107021c0448085103e1dac041835d016d020e041899d010a207c3ff876b000202e41c0800b015e3bcc04580890175020e042881f0ed6020c461812e8173064c0008947032e124c4828673017206620cbc0010172050c0cb8946832702e4000808303250666072868a832f34d400a94111339064e4618eb3133904be4699051126103f60298542817302e448d40bb8b02180a05cc81f0ed6414445d40b786a2246a057cb6f20a224e2042c00101ca012600a868e800306840248085110e068c0248085000222849ac87210f6e26ac057888b038a2264a26889c815f012404281a3000222849ac872123be26aca8e854b1ece081c44c8f61114500060428049135602bc05d80b70172014c451827d09fa222c96282f9133a3d9c10885e3045219dc2be875b0eaa1fc439e87f70ec253bc3e182550b8e0c74350840d0002132c0d640858346021c042808905c203f410f82870d4a065c391878524ed03f607e820d0346076c5b480fd041a) (ReplayFast.packedGroup 6 0x19a432b805b051a02e40b1803f0026014c00d8037080e1a8c28095d114d20a041a39627022500de00d860d0b66502c2d5911f11a2015c33486570ca2016c146803f0026014c01b820b00d208bc4e6406989ea1b0201bc01b0c1a16cca0585ab223e234402b86690cae194402d803706ae589c0d48f2b132d00de01b860d0b66014ca0585ab0ca2043488f88d100ae19a432b805b051a15ec10380b902c600fc00980bc806f014c00d80d70c1a16cc1c085ab0ca20a34a05911f11a2015c01b86690cae016c05c816308e2365c4bb81b50d7e18ac2b581e51d8a038c97a81de8037043430685b3242e16ac3288fd72816447c46880570cd2195c02d828d0af6081c05c8163007e004c029806900fa006c05680bd08e206f425740bd94d23234300862f0ad6184c09240ad880e1a8c5348501068e0822034c60d0b561944146966f021a16cc90b8fd72816447c4688057006e19a432b805b0af6081c05c8163007e014c0098145018e02b4034847514d2052414091e711723a5c30980bd017e044e089821b11da0fa452e4113843628b45208a09143a050453a40bf83de18342d5865123ce135406f80530b66502c88f88d100ae195c10381872c4a06a4416854502d624f4089895711da049c0918383017e0f9c63e4123856204cc091879c82672c9c1148b82824f31045f58c7f1dd634da091c6650c120a143ba8c2c822718342d9940b0b56447c4688057006e00060dd88ed03ca0f9405f82b100024c3a05fc1bb056a048c39780be817b05146468601192e203c0f2856b1d8a04940d4882d02d623a405e811303760e0c3168b45050e3022092c0271452293c50b8229024319d417c951d0eb61d543fb8761026902f60898121017a2d7c56f8945184104865628b45128a302205ec02702422e5c59980bd156904867758aa5129e2c82089cc231786330c7758c5e817318348d185ab0ca219a42d985ab0cae1a4a01fd3ab024e1a0c30681631e9e00fc055c37d1eb64e7201fc0b902261a0c14687ad01ba03cc30680b9024a004c09092171ef602e40928121040e18343d681751e9e1a0c029863b0e4e004c27181450cd216a43d580ab191a0394338803e824318343d6817500a602e40898683051a18ec00984e3028a16ccb348025077a50d44fa958b00d254fc9fc8120824b044c029863b002619a409f411382c60064060940b01020494b3440b982c6014c341801313d602e40b481130c1a04cc2348fbe822702e4029958b00261a0c4f58169118633f44fa9437028a02940898ac901a6045c0908581043e1dba0bad5190c5d044e05c8053014a562c009868313d605a44fa9437028a044a05cc0530026051407280150092243440f8757004a081c05c416980423d5436a913082c7183457b810d1efd049e086860d04b6014c0098501024e1a0c30681331b72596209fc7ad0d0626fc95b9047068217d419a85a0824f0434306802b28163dfc2d996690856049632c826305110486a1b87d5100e200c40f804915fa33f468f8b7b187616042ff41139b7226243ba410d933e230a063d5d30c1a435408940b9806a00fa034c8c30026183402986690b221c9c9c4850109c602b4034802501ca002c88f8e8503f21a4c8bd917f1e7a1eb441983a513ce03748b980df28f901a6029860d00264e24461872700d21b042a2958b09c650dc0a289f503cd01a605685010172031ca8c862f0d7603ccb12810d0d46393c8e6806919820522086cca3191a31845b08cbb132a294205cd3cf2c7d02b606292292c7d02ae30986a3031d00fe16c86a11ba22d0201ac63906163f6a009c0130d1a502c3308013821a02ac01f860d00a619a4b48963f018202b42429013002e22d41ea826f11a2004c01a40ad821a1834029963f01e618bc30e8613015619a405696690cae013a056c60d021a014cb1f80ef018a02ac01f86691d0a02b41ea85a918ea55e439984ad030902b6306810d0c5e187488f80ad007e081c05580530e861b041ae963f01e603bc06280c1051a5a448df86690b56195c093805b066e05fc05c87450d9206c40908d63014a29e42a38a7c8243014c19b95c5002a49a413b951a8227002c14e410d8156014c146862b01ea1afc35e81d50592264ca068560802f5a4447b8589002d02e66468027192e02d464c4017acd2005c2d540ad80de02ae340803f0d06002c32896c100a61834b4885ad080202ac026c6810cf633f434183492006013400186b7011302e404440ab8ca25b04340860d2d2210042d681b70cf600fc341800b19fa5034809826f006a07cc1a494eb142a013201fc60d138200fc1e883cf0156194c32885ad021a02b429c83a329d6447c225410d8c1a16b402991ab02e902b630680ab0ca216b4340868300a6035c4db89c1007e058c10383d10cf619b41ea80ad0cd2447c4e083370226060c90c95d10e86052408684b509663fec67e8f59263e1b0c30988ed031e0fa4670411381ca062a086c74302be058490c843b070212442588f59263e58fc06f821b037e203c0f28ec50082077c39687290e06048478280f92022403c7af8240815700fc086860d13820f3c02986690226230c09285390746348ca75933b089605ec26380ab0ba23784017810f0c5e16a431186bb067208f473d41258cd2183401f83d5021a014c08988c301ae04941bc8299027e)) (q (ReplayFast.packedGroup 6 0x5a24029866904e6194c250890b1ea620cc0a28fed0ac203dc30e82370156051c00580a900aa02b4018400580a6184414b862f0d760d6422b82a103321acc00b968904e6023c01480cb019a00842b0861d0d6e5034b2b8237000a3e3432b8de5234602cca0481bf1d8a203c2b581e511d20764020862d06be216a059c021067e19fc0aa8f551e6d005e029865b002e1acc22b80b301964522059c0170c2219642d6829700a61acc6f296470c5e1aec1b48359015602cc32d83071c0a1d0a059d6890cb6014c184810f0a461d0a056c90323fa128a055d6890c220a9c11b805b0296574c03ec00b00f9005e05682010156005c3088655051a19642d6810b03a61c2c3cc81ea815b19648d18de4802f196405586110caa16b402980ad0166005c11f80430e8502ce32c8de52742014c0af8161096214041a2829e815b5a2430882a7118608dc02d814b2ba623cc1a4810502bd02ae02d86590caa18441468de5077a16b410381b705ee014c01680cb0ac2503402183d900a6008448695d31eaa24741f980ab0526020e7a480828157237c4e183ef110902a61a4850109c604dc67e40a78c5e1afc2d386bc8133012440e87bd182e30ac2fb8c31138e30a2045cd7901072d1c07f8a1880fb33f48018349053501ee92f82d680f31a0c05540778abe4e72036c08d04bd018e36e8f03003a029c156405b912e01b402d82ef00a619a40eb8611138209f444b806300ee085c0ce40779b6a377413c405b80ee0bbc12190bf00a6035c1bc8d9700b6014c308806480ef19a407e81d680db42fc1bb83791b2e19a40eb82c50086016c031c2ef167206aa02dd2c7245e126202bc683028603fa01ccd790025006e0a181dc801b00fc01c800b02c60434009805300aa016c02b800d06ba014c01c801b077a18347a78163021a00fc009814500da1d5c3da947100ee04c45d78aa900c62f7a03bc22900060d2405995d314c62d54abb8ad480db015c02d8675001a0d7401f80390016006c1de80b90c1a3d3c0b1810d0ec61dfc3d0806d045247cc00183490166574c5318a931a2e2d12036c06d0166574c03b8bab0222460a03bc3851a2e0b6c4998aa480db2acc68b8bb880b7015c006835d007e00e4005805300360ef405c8163021a004c0a28cfd28c2574c26a805b0ec61dfc0368bb51a2e2aba036c1450cf201b45a880ad063101b61c28d171bfe2a7412b8afa80b71d5c3da94710335015e006835d007e00e4086805718fa2fa45818b8305f20eea02bc039007e04340b1800b00ae574ca30860d1e9e02cc1408053001a0d7400d80b90026051402d813117622aac5f5806385c218243c0405b991a17a426a815b0452206c0ac81931fea4294041807700f203e40dc8295055e5934a8c8fa10436026487e40578692022a006c053002600fc08681630072015c00d83bd017218347a7800b00aa140c0a2805b0cf60a04a3080b32ba64f148f789eb02b615142af861300da01ec0068add00fa02fc054806317362a84b278b9c815302a459340bf97d62f0c4ac8bde80c70bec4a7806280fb2e945578c03129e2cb2006d1ef0c26051405f8c95001a01f455f8983167d02fe05f82f9018e298c01380d100fa07a460c40d186be3bac76e909f0fc63fc2063cc8d0bd205043ee9110817f2dbc2c080bf0bd2298c888835f166d02fe5998271152501ee03d80bf168a2d2c5318b50817f02fc5679043190e30444a28ed704a243ba05fc2f9182602fc6078acb031231fa05fca6318be07a462a407b975604445da9431176101b68f78613028a01b403d80ad176a2a8c5ca8189176d02b611482f918ba31f45678c79077e560203dcf23163d01b69e28545028a01ec5b7806d026602a4114835f04c902a65908b2d12b22c9203dd3c50a8a051403d807d01522e6c5d28b9712b22e72054c69b0452260c55f407d98462e9c6208a63189d01ee9e28545028a01ec03e82e1041a59443aa87bd25be2f0c6018beb13662f7a03ecae1160a2c645318ab080f70bec34f894f00c608a4006c35f110200344744063955257d40f48aaa80b7002c1a48cfd123e000c4d3806304522cbc5dc894f1751015626a9461069201540014057807202e40b1805300ae59a432886bf0d82188c8e282f50fad015e01f80390016006c3068f4f021a004c0298669223e485c2d48973009a118c202403981aa006c02d842700b611c4306846900360f4c054966f021a469401f80570172058c029801312ee00e40728cfd00f603442dc85bd22463b9431581a280f7039467e897713aa0154001807b276e01f405688ed098a3382056c2eb0722166c172407b8006045c06980e500f62b2403e80ad11da443c8389671069643b2056c5b9098a0624583407da0623a342dc81a1206900e601c801500aa056488e8fa10006446c51884c520664edc03dc14d023a06a4492405599fa05e41148a6d17d900e64ea80d11e7a44848b4917f1f86068c15f803901c2131c03d81b500a9016e009943700ae02e40b1810d007e183402985f9191a138c28080d100b6009c0728cfd16c22b8c5e285bd0b6e16e4106812080b7006c05c81630026016a02bc0d5021a006c05c81630026014c203850109c6101c02b805ba42a439a02bc0e50bd233f201bc28d01ba220c31782c90d7d006e086860d0b66485c2d586511fae502c88f88d100ae) (q (ReplayFast.packedGroup 6 0x14c0118107025a081c024881f0fda01541478b6a80ab04b41038049103e1d5c0a1807a809b084472a400380061a0c006c0230015000e001867b16e1000e026867b0d06000c006404d809a19ec67c404d809a19ec3408cfd00aa01a423c8cd480d319ec6704055835a1a84135404d8cf602da01dc2c103ed00d632d8969272e550a011c02300b600d2011c119004500c636084650d7d008e034803100460134203810100aa124c25480670075010619e82328077039400a8689025e207c3ab87cd0082288c01d8b3c80d311b4026405584ce04b2026c45106aa183c28282ef2d66116444b88a708e604b46ec94fa807722945c040319a6a0da44ea86250d0204b4228922f06aa183c17790190585008e01880230076013416280550d6e20540964055802a01340728031208e124c2f882c500b2015419e812e80ab00c4823849300760164aa780230062411c24985f10d12209c3f285450ad1013601d80230a8a00c402c8145025a03941038035138a124c2f88cfb23ae04ba020d25f290a2e8a01dc0230abe157401882910076010404b817080830a0c173403b8046005407280310522124c2f88689103e1d5c29d83570aba151402c824307363994453845107be139c08a814523aa0af201ac03108a1008e95b849300620164020803502d608b4026814501ca04b410392a317fe28bc2ca8bdb0782008a01ac041006a00c495b8493149a039402c803b0c9219b400a8069025a553c103805526c101a629d81d68077010401a80e5256e124c01880590d821af41ae803b0c4223c429d835d092600c445380a107be04541fa8ba30ce60be4345881f0eae0b3c187403b81ca04b4aa7803b040e015695183c117fd010695b849300622daa01dca4d0cbe1a9c3b980e50ef6134c5d140358082016401892b7092603945269515006a589404b804d02ee05aca1684a900aa184ca1a845f04da00ec21e86b90ba64e5c6d48bdb028a1dea02ac031256e0104026816b09260394361801506ba1a24617881f0ed6134c1a78b2a809b14ec1a6851e808300c4168403b9a9a2c446a78c2d1652132201ac485028a0812018c05b00190006006805300b6000432891e7000a13fcae893ab0d910006b4486111bca06dc01886b306b2000401a808f0076242cb23851c807709540c04035800200d430885ad00620a5c6f291a3215a0a841ac86b3077a06dcb448273007601349d594610c5e16b410384ef2bb6059426a80530cd20514769821b11da0794348815b092a1974762880f09460bdc184804125e61eec07b86ed0ebe1c0c185811e809b468c31783bd0b5a081c02986690ca6196cac183ad23ce1a544b981452756135407b84ef1206086c76281e5101e128c97980410f761bb43af8703023e497ca8e8a26807704a447a4001800200c201acde5084e5182018d3ab0c22379401895d3036e19a41ec867b1fe500c63088031290601ba018cde509625182016c6751049006e00d8b408023014c02d8025040e002c024881f0eae08cc0728687000a5a2430882a7285a1a0c9ce9321035e0044083803506fa53c46cb80370f3203bc7ee87db0106002c0838098802f000c00296890c2250b4341939d0d7a4c840d78f7f19fa00441ae837d29e2052c01b87990bf203cc07783051fba081c3ed816712663382008c011002d00a606780c108e9005e06780c100a611d2008c011005a033c20296890052006414580530042024c0468091011e000c0028611006256b46f286570cb21944292803b0d7a18ac7ee84b71eaa3e3400b403b880e13541038021117a59641ae891d010a0bec40694ad10c500c60108093011a00a4048808f07a23d543a08427002f44848bd8fc32262423c8c090bb22fe401c0718041057207b40e180fb0a1d0046002942c8007016c002942d00fa016c1a4800b000a5a24029954120be33f411c86570ca2161c00186c10d923f5c0e683c501110016486819900021844002801120be0aac1528651051a1e62008c00500024e8430882a7002202346cb8de8802300140298011002e115c2b0401780024e8400b805b0cd2145c32e86830cf601f2008c6110332000415482f1040e0014b448f7f2742149c153801700b6014c328828d006e15842f3808f005250340218f8d002250249d58f55123a00c4442885505263d22018c1a502aa3a62008c05300523e3404786690fd6151431596430d7e101c1bf8313012a574c7aa80111f023a4c08e806d074a1ce2008c8850526475443d4005ad1218447bf80012742005c02d80cb01b2157c0e781d303aa01e40058005043200c401d858700220a74a30815b050100eeb44805b00a619a46f291a5009a20cc32e9629094201a42a14031a742016c3088de920ca574c4798349131e1b32002c1d3018a5a24308905f0b665a0c2c388672692069c008400180a6184435983590332000482f85b30cae19446ee82a305e218ac00280cb014d00161469149006d00064838611052e115c0188585000a02acb448f7f0cd2005c32895d90b52161c2bd865700a618bc35d83590542081c35982732c861d0c50d80df01e6148c073933b1d2e0cfc05e893d03de06ec407856b03ca00ec3168001146e0d7c51640318c220a5c31780170cd2379401886b70cb900c63088297234642b41de800500b60d6422b862f0542086410380170a8a) (ReplayFast.packedGroup 6 0x1ab43338eb1265e011a00ec009003a007c216807c803f38dc00e8667004a19ac00f8e2f081e00ea00fc01d0cce0094335801f1c5a105401dc5011c65007e00486690cd620ea00ec6690cce19ac23680251c6e0f5c71680e50785002600f803b00aa192c324801d0bb6002400786ab0cd2193c35686670cd611c423681451bc6013400d86bf00de26a44418079072e089c03889a716e233e40f88bd480e30134324866700aa192c00e85db0cd6006c67e8e3b1c1616f471f406f809a002401d846d1bc611c432486bf0636572a026c009007611b46f1847108ae007c00786ab0cd2192435686670cd61aa432681d51b721b2c3ec85610036148ca75803306920704026401f8012073c01d8083011e11c4441401d8cd600ec2368009001e192435686670d52007c00d8de31b7a0ff48c4801d03e60a94919806f15e5007e00786a90c5e0b540fd8009007611c435d82d5001e19a435686670d52007c15280710042050c04387310256374c6e38df11bde37d41c18c1480e33804030c6690cce19ac00d873080ab01c46bf806100aa35aa038c00f0d5218bc0388e2b049e09246f892fb1c0d01c600786a90c5e09440404061801e1aa40b7862e8077018401d807480c301c4030807480e301c40398d7a80e3002401d807100e64bac7214073801215d47db40718cd619a4333807080770094334866b07ae3afc00486670aea1402004c0090cd219ac1eb800900e600ec0128419081a003c354807b0c5e392c040c2450496385497d8e0080f7003c715403b801e388c1288e44801301ec039800f007602042138423080e05540ad808504a21aac35686a91c9639146e08009032902160078e231c4a36cc6cf8009889a13340044083801e1aa4317403b88da199c33580830076394a041c46d001e199c33580830076389a041c25100e5020671482511cad01f63358e330cce00ea03dc073001e38841288e3680e71aac333866b00e635ec03d857909c501ee333866b08da00ea039cd7d00e635840e38075080e108c2138d771aea133422692fd0f3646ecb2f8e731abd01d633586670cd20f5c6ba8071803601c2039cd711afa1aac333866b02aa05346bd8d670af2357c2b287f9199a130424f84e31aee107c6ba401f801e19a435686a903e6007a037c00f03b636346c382751b15018622a802525a201ca02ac00f0492091c6b7403d8b7a33f200fc1c10439003e3158055001e00943348667007a26bc6bf80f11d120204722801f0802392c2048ee31ca500f602a800f0cd2199ca9780611afe039401e821d0e6235a2030c0f11d5d01560378061001e19a4325864925c23bdc22a8033007a18ac2eb82c724da5464228805480df003c01286690cd60f5c03a806f03f901ce20d84171c8901be03787a31aed01be20584131ae9003e0078061811a0064048802b23c259cc04b834100320244015808d23c259cc33493ed00c20132013ccfb1531003e07a806d004e01bc036800f0cd2199c354803d043a1cc46fc807301b201546de86670d5233f486a83dc80e701bc1758d9680df01b4007866718b6009c01e9667262e4a6ca9787fb19f9009e01e802680db19ac00d40558d5a0d0402682ed05960e52007c00f002a03942118e52801f19a432486ad0cce1aa4007803d05e611b410e8b1b0e620a3453f8977014e36f436091c31bea05bc6d68ded062e02ea007c0f500aa316c325864901ba4a6c0078669080a1274333803d0e62009c0b98ded049235a202acc5b01b62042026c6690cce08740a940278cd2199c4b24025804a000403940259932013401281e30cbe009c2c8887f0092207c3d28806804b326402680e5004a324c43f8049103e1fb402a828f16de081c9f081c9125604b202acc99004a4db4649404d809a324c012cc99004a003464c40258092207c3ab8025182e3bec5a9404d993221fc024881f0b22039432f80270f4a201c0a2838912f1006e0268145001a0394024881f0eae1ed402a806d003601bc5b7811b09020fe2037c04d00aa0034024881f028a2a4200dc04d00aa00340a2806f0d36129c00d406f809a00b402a800d0092207c0a2865f100e181c52f406d80aa0034024881f005a01340a2865f00de04245354055805a0154008c00d002200fa02ac00d0092207c016804d028a197c036802d009a000c037807b16d2139402a407b80de039400a813c80df008c072804d00063334631801501fd01b6543869b29ea201a02ac02301ca2da451180ff169d00c651c806724bd006e350801a805b00340168055004a085c1038049103e1d5c00187ad000a06bc9ce932106fa00c448e925f117900c63cc8068805b01340a2803106fa09849ce855f2b8a00b45b58c2f05f6050c6678cf519ee537ca60402d8092207440f865f100e181c7778cd316de337c619857d005900c602a83590a0a1eb4001803103fe032414c403180aa0d64282860f0f5a000c9178069007a1e64379849d1fee1ff4018848f044223ec11540698c1e0d64b0d829880ab197c02681450092207c01f8aff1582040c526404d80aa0034024881f009a1eb44b880032d3a014c29f835903fe2724282803d01ba3f1c0508718809b01a40a187ed00a60164a8a804d0cbe5714403404daa6e582ca9e804d293501a60a1805300b2197c47080692b42201a034d5371caa1cdc5724055801a)))) (q (q (ReplayFast.packedGroup 6 0x400c8025031a57441eb8a69261a03cc0778fdd0546007c4db86c90d460094022804d11d900a6001867b000200646bc84850a72274401d88b10a3e00d46d44027800619ec691926f13d606bc0fa8027278a157c04887990cf639ec8f34027800619ec02889eb035e09a404881f5004e0c0435d93b5105a183c245827b0a421acc29d862b00c5009e33d8d230116229a009c21524be1d6c3aa880324a20bec04d40038032020c024802300ba009c074834900ca012cabb875b0eaa1fc43b090271ada002c1ae80130022000ca108188804f017401180490032020c01c8fc112ba08ec11c8d83005e00cc35f86c300223fb400183a302d6407c1438eeb1af2090c56340198c3a00a41b48019265a09843128d9706ea1a04a168cbd08ae0e6c64f80571122009a00cc61d005227e46c4802d005600641118021019e0304046809100521a0401c8475046a47fc018402d80520da4130821d005a011c6cb82d31dd9011e016802511120204005821d0bde4382016c3690d0250b430e8047005a0d241928c9e808f36e4ae9834880531a0401491ff00ee030c00888c305b60204024804b050a008a014c369285a169c014803980b20024b01804108fa00e4025804900ee014c00580110afe1a74af48fe300b900e602c80092c06019c020847d0a8a011c01c80530016004430394d312b6008a033c04700b2580c01c8049001201fc1ae802302da01bc415806680ff580ca168083008e016403f804900a6002c00886070012534c9ce804100ba11f43b34093807a021c41a408f8bc6020a02ac48900a90196307835500ca011c17796b308e6018a032c14f05de183c032963f1bb2022e0778db48113178c2d1400b801633e2007c00b001d005e0058016810f002c15d408580160292041c00b19f90206005873080ff002c54d407d80163c6203dc00b2ac901e6005956280ef002c4d640758016237a039c00b13b501ae005895e80cf002c66a405d80162f52025c00b15e501260058b708083002c670403d801631c201cc00b14c100c600588a88047002c61a401b8016250200ac00b007900460058cfe801b002c01f8b1a8017006c0068049103e1d5c0058011002a35e4020801b12560056008800d002a012c096401580160034024881f0eae019c119400b8016004600d80390021002e00d805d002a003401180e5001635e40188c6a80bf2cec03b80dc8063002c024881f0eae1a0c07f80311445017602e800d0092207c3ab800b185e084c576405d8026006a005c00b003601740118b471af201ac605400b80160e04072801b00ba30a46bc8671025a041c10391951865002e005805f00d70cec09689490091002e1c080e50036017400a806b00162da4341808a80d7006c02e869f16de2d9430380591af2380c05a405d80ba017e467801a80bb1644168404d8816104c76f82471dfd01160268f091dd20acc4768f2d0aea590c077800101be3b140f2804500d63b4c3eb821d093a09cca758f39088e02740dc81551d35013647680250fae104c206800100be1d1c02e402d8cf622241298369285a18741698325004e01344488461005901c634e847d07b619d48f2406f82360fd2003c007044901b600387c6809f001c0274061800e04ea02bc00710890156003858e80a3001c55c404d800e1732023c007139100ee0038e3c805b001c37e4027800e41ea00fc00723810076003865c801f2da45128b43114a2e12004c197001e33ac32f802d007235e4004801d17de012441080a31a861ec44958d5a803b2d9c00e810119d61794007802d1af24204574401d801e33ac01688cf0012003c675802d1af200e400f8b8719022fbc5858d4100920da440f882906ba1d5c3b58787070a4344622400999d6007c004400f832e33ac52b800f02862d9c00e812d040e083c665401d803a009c19d80490286207c096820716ce1d5c3f685dd0616045432184390a9d009e00e8047003a014c01d8049103e1d5c00e812d040e497c013404780a62e1a00ec197008e0074633404799c630ac0238a1f17120074005810109d2015a023c047040e33ac92f875f10520074024800a808f04b40269563008e396c6a286071a95013609681e1008f550467e8d4b0b02067c01ec017002500ee00e800906762fba013c0531889007600e801f804633aa00ed477001e065c675400f96ce04b410380af17950026189800a800f020c003800f001200740ae81511ca637046dd8e56800f002400e803b0cd2001c324800f02ba1aac2bc83f700da192c333866b084a176c01e8cfd0bc6009a007c009003a1aa4356803b0cd20874028934102ae003c156815101d64fb41fb80070c92193c313833f003d00ee0038009085a00ec003806d001219a4333866b008e015402684211c02391424f92bd16f5013602a804d0ff101567298047801e011c713824d1bf9011e3fc8047009b001c00e800902a204e42368d50808f001c2128008807b384c729864b0c92199c72385db007900ee00e8009001e1aac35686a902ae366c6cf824d0329001e004800f0d5a1aa401d8593000d00ee9468008800f00248c98009003a055c0ae802500da1aac35686670cd606cc01d800700c2374c6c38dfd0322252c3fc4007801e366c6cf827f000d00ee01286670cd62bf42d78da509b22c1a00fc00900fe00740a8815d001e) (ReplayFast.packedGroup 4 0x341ba9047013e020403c94d9011e002a006c003005a0034005801901060054004869d0072020404285290bc602c200ac021003a0054315801e802b000c000803f0086005200fc00300425034341801900aa00ac29c84851a4600e400f89c51af21744702847101e64c9421e83ab004a07bc0e28086803f000c3418021102a5034015801d0c26121400c80f3009d0076010848500061a0ca06802b0f5a006435f80a70c1e183440a801d01e601843eb401d80061a0c010940d014e183430786b10d7e00ac0628539090a348c3d68019151203b4030801f063e0074458958700750086010860d000600a4015802d003200e423880f3004a3bdc1eb85010d4500b69d5800280571a0c69187ad00bd00a6306860f00061a0cade80278022002c018801b002601d2010c0030042000401f8043002d00860018683004e56f4010801b0022002c71c8074804f000c3418d230f5a006401c8029273a157c6cb8027006d00a60018683003200e459d8db9004f03cc0128ef707ae1a8cade8500803f087473140038006007c01c80270e76574c0c6402781aa000a00fc0030cf647fc001867b23ce0064001867b003e348c00080390e6a087434a815d14d21f5a00fc0030cf60064013801f00da1002013d5d30005007e01c80290c1e009c001867b1a46)) (q (ReplayFast.packedGroup 3 0x181ca6980090d3a008c01e8259012500360018683051a005401c8560800b000400a8009000600fc002939d06ba004c00680748027000c01f8005273a0df43d6860d040600043418069002d0036a0284cf003605f403e4001802a0024001868300320b6c0068001007e001402d828d01060044178939d0b020d7459d806b003601d4039838508fa19d4754877c801f012c01180130091003601c800d028a0054004869d003200b404180110016181c02482110111003600680030d0600e46bc8015003256f400480830016534c00880790bc6181c34e88170fa21d64007400d805a002c00a80030d06006401c8011004e) (q (ReplayFast.packedGroup 2 0x40018683000a0044007800a80030124000860f0c5e0014a6980110032020c2c080150012000c01c801306ba4e742a2807b001a031401182fb000e018c03e816d00e20102003c039002a00440008003004601ec002800b0c0e1eb43418d79000e396c103888e8027005401c807b0006271400880050016) (ReplayFast.packedGroup 0 0x186832b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33214 : (runProg 6 (evenMask 217) (s33214,get4 s33214 0) p33214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33214 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,Z7154,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4715 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),Z5497,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2744,(R Z6394 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R Z190 u84 84),Z4104,(R Z7351 u116 116),(R Z190 u84 84)⟩,⟨Z1095,(R Z5038 u117 117),Z1095,Z1095⟩,⟨(R u57 Z2099 57),Z5626,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6744,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4343,(R Z7589 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5279 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2289 u107 107),(R Z5754 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3413,Z6832,Z3413,Z3413⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4515 u38 38) u102 102),(R Z7849 u116 116),(R Z649 u93 93)⟩,⟨Z1606,(R (R Z5384 u90 90) u107 107),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6026,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z6934 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,(R Z7193 u80 80),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4945 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,(R Z5527 u93 93),Z1848,Z1848⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6494 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z287,Z4227,(R Z7416 u80 80),Z287⟩,⟨Z1119,(R Z5208 u93 93),Z1119,Z1119⟩,⟨Z2154,(R Z5668 u117 117),Z2154,Z2154⟩,⟨(R u62 Z3181 62),Z6766,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4383 u93 93),(R Z7628 u116 116),(R Z462 u12 12)⟩,⟨Z1369,(R Z5315 u90 90),Z1369,Z1369⟩,⟨(R Z2345 u125 125),(R Z5790 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,Z6850,Z3454,Z3454⟩⟩,⟨⟨Z686,(R (R (R Z4537 u38 38) u102 102) u117 117),Z686,Z686⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,(R Z6130 u28 28),Z2581,Z2581⟩,⟨Z3653,(R Z6969 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3899,(R Z7246 u116 116),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R Z4982 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2945 57),Z6602,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4275 u90 90),Z7490,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z5696,Z2194,Z2194⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z6791 u80 80) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4416 u93 93),(R Z7716 u116 116),(R u76 Z520 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),Z5823,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R Z6883 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z4582,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z5449,Z1720,Z1720⟩,⟨Z2632,(R Z6226 u116 116),Z2632,Z2632⟩,⟨Z3719,Z7026,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z87,Z4071,(R Z7300 u80 80),Z87⟩,⟨Z1041,(R (R Z5010 u38 38) u102 102),Z1041,Z1041⟩,⟨(R u71 Z2021 71),Z5596,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6716 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4314 u93 93),(R (R Z7529 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u20 Z1193 20),(R Z5254 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2250,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2250,Z2250⟩,⟨Z3352,Z6811,Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4470 u38 38) u102 102),(R (R Z7768 u28 28) u116 116),(R (R u76 Z594 76) u80 80)⟩,⟨Z1555,(R Z5361 u90 90),Z1555,Z1555⟩,⟨(R Z2449 u107 107),Z5962,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩,⟨⟨(R Z780 u12 12),Z4630,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1764 u102 102),Z5471,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2669,(R Z6326 u80 80),Z2669,Z2669⟩,⟨Z3759,(R (R Z7072 u28 28) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7170 u116 116),(R u1 Z9 1)⟩,⟨(R u20 Z866 20),(R Z4928 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1820,(R Z5509 u93 93),Z1820,Z1820⟩,⟨(R u62 Z2781 62),(R Z6410 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4192 u90 90),(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),Z5045,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5648 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),(R Z6749 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4356 u117 117),(R Z7594 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5285,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2308,(R Z5759 u107 107),Z2308,Z2308⟩,⟨Z3424,(R Z6837 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z653,(R (R Z4522 u38 38) u102 102),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5395 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6050,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z6939 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z7203,(R u65 Z28 65)⟩,⟨(R u20 Z926 20),Z4954,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1857 104),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2908 120),Z6522,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4248,(R Z7436 u80 80),(R Z296 u102 102)⟩,⟨Z1126,Z5212,Z1126,Z1126⟩,⟨Z2162,(R Z5675 u107 107),Z2162,Z2162⟩,⟨(R u126 Z3204 126),Z6770,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4388 u93 93) u107 107),(R Z7641 u116 116),(R u76 Z477 76)⟩,⟨Z1375,(R Z5320 u90 90),Z1375,Z1375⟩,⟨(R u62 Z2351 62),(R Z5796 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,Z6859,Z3469,Z3469⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4546 u38 38) u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5429 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6170,Z2596,Z2596⟩,⟨Z3665,(R Z6980 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u107 107),Z7272,(R u1 Z44 1)⟩,⟨(R u20 Z980 20),Z4992,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1992 7),(R Z5566 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6642,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4282 u90 90),(R Z7499 u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5237,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2202,Z2202⟩,⟨Z3319,(R Z6796 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4428 u38 38) u102 102),(R Z7734 u28 28),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5342 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2406,Z5830,Z2406,Z2406⟩,⟨Z3527,Z6887,Z3527,Z3527⟩⟩,⟨⟨Z728,(R Z4594 u107 107),Z728,Z728⟩,⟨(R Z1735 u38 38),(R (R (R Z5455 u38 38) u102 102) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2638,Z6242,Z2638,Z2638⟩,⟨Z3729,Z7054,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4079 u38 38) u102 102),Z7309,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,Z5016,Z1050,Z1050⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5601 u38 38) u102 102),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6722,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4326 u38 38) u102 102),(R Z7566 u116 116),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),(R (R Z5260 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2259,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2259,Z2259⟩,⟨Z3372,(R Z6816 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4480 u107 107),(R Z7792 u116 116),(R (R u76 Z598 76) u80 80)⟩,⟨Z1565,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1565,Z1565⟩,⟨(R (R Z2475 u40 40) u64 64),Z5974,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3589,Z6909,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),Z4656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5476 u107 107),Z1773,Z1773⟩,⟨(R u20 Z2676 20),(R (R Z6342 u80 80) u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3764,(R Z7076 u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7176,(R u1 Z15 1)⟩,⟨(R u20 Z879 20),Z4935,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1827,(R Z5516 u93 93),Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z6426,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4210 u38 38) u102 102),(R Z7398 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5195 u90 90),Z1108,Z1108⟩,⟨Z2136,(R (R Z5656 u38 38) u102 102),Z2136,Z2136⟩,⟨Z3107,Z6753,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z431 65),(R Z4371 u93 93),(R Z7603 u116 116),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5292,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2319,Z5768,Z2319,Z2319⟩,⟨Z3430,(R Z6841 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z663,(R (R Z4527 u38 38) u102 102),Z663,Z663⟩,⟨Z1643,(R Z5403 u90 90),Z1643,Z1643⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,⟨Z3637,Z6955,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7220,(R u65 Z32 65)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨Z1871,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1871,Z1871⟩,⟨(R u57 Z2933 57),(R Z6546 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4262 u90 90),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5218 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z5683 u117 117),Z2173,Z2173⟩,⟨(R u126 Z3208 126),(R Z6779 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4399 u93 93),(R Z7683 u116 116),(R Z491 u90 90)⟩,⟨Z1385,(R (R Z5327 u90 90) u93 93),Z1385,Z1385⟩,⟨(R u62 Z2364 62),(R Z5802 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3473,Z6865,Z3473,Z3473⟩⟩,⟨⟨Z703,(R Z4555 u107 107),Z703,Z703⟩,⟨(R u65 Z1698 65),(R Z5434 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6183,Z2611,Z2611⟩,⟨Z3703,(R Z6997 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u90 90),(R Z7290 u116 116),(R u65 Z64 65)⟩,⟨(R u20 Z989 20),Z5000,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1997 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6666 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4290 u90 90),Z7508,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5245,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R (R Z5712 u38 38) u102 102),Z2212,Z2212⟩,⟨Z3325,Z6802,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z580 76),Z4438,(R (R Z7746 u28 28) u116 116),(R u76 Z580 76)⟩,⟨(R Z1471 u30 30),(R Z5347 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2427 u63 63),Z5841,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3534,(R Z6891 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R Z4602 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R (R Z5459 u38 38) u102 102),Z1752,Z1752⟩,⟨Z2657,(R Z6286 u116 116),Z2657,Z2657⟩,⟨Z3739,Z7059,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,Z7325,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5022 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5606 u38 38) u102 102),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z3021 57),Z6727,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4332,(R Z7578 u28 28),(R u71 Z366 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2280,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2280,Z2280⟩,⟨Z3378,Z6820,Z3378,Z3378⟩⟩,⟨⟨Z621,Z4490,Z7812,Z621⟩,⟨Z1584,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1584,Z1584⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5990 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3595,(R Z6922 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z827 1),Z4676,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R Z5484 u117 117),Z1788,Z1788⟩,⟨(R u20 Z2686 20),Z6358,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3780,Z7098,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7181,(R u65 Z20 65)⟩,⟨Z909,(R (R (R Z4941 u38 38) u90 90) u102 102),Z909,Z909⟩,⟨Z1834,(R Z5522 u93 93),Z1834,Z1834⟩,⟨(R Z2848 u56 56),Z6450,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z268,Z4215,(R Z7411 u80 80),Z268⟩,⟨Z1114,(R Z5201 u90 90),Z1114,Z1114⟩,⟨Z2145,(R (R Z5661 u38 38) u102 102),Z2145,Z2145⟩,⟨(R Z3121 u116 116),Z6761,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z450,(R (R (R Z4378 u38 38) u93 93) u102 102),Z7615,Z450⟩,⟨(R Z1363 u28 28),(R Z5303 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,Z5774,Z2334,Z2334⟩,⟨Z3446,(R (R Z6846 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4532 u38 38) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2570,(R Z6094 u116 116),Z2570,Z2570⟩,⟨Z3645,(R Z6961 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R Z7228 u28 28),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z4973 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,(R Z5545 u93 93),Z1908,Z1908⟩,⟨(R u57 Z2941 57),(R Z6566 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4270 u38 38) u90 90) u102 102),(R (R Z7472 u80 80) u116 116),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5225 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,(R Z5689 u117 117),Z2185,Z2185⟩,⟨(R u127 Z3255 127),(R Z6785 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4407 u93 93) u117 117),Z7705,(R Z514 u12 12)⟩,⟨Z1390,(R (R Z5332 u90 90) u93 93),Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R Z5809 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z6872 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),Z4564,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5441,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6202,Z2619,Z2619⟩,⟨Z3713,Z7015,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R Z7295 u80 80),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5005 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5591,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2962 121),(R Z6710 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4300 u90 90) u117 117),Z7515,(R u71 Z331 71)⟩,⟨Z1177,Z5250,Z1177,Z1177⟩,⟨Z2244,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2244,Z2244⟩,⟨Z3337,Z6807,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z587 76),Z4450,(R Z7753 u28 28),(R u76 Z587 76)⟩,⟨(R u126 Z1546 126),(R Z5355 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2435 127),Z5855,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3566,Z6895,Z3566,Z3566⟩⟩,⟨⟨Z773,(R Z4615 u107 107),Z773,Z773⟩,⟨(R Z1760 u102 102),Z5466,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2662 u116 116),(R (R Z6310 u28 28) u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,Z7064,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4095,(R Z7341 u116 116),(R u20 Z160 20)⟩,⟨Z1082,(R Z5027 u107 107),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z5612,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6735,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4339,Z7584,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),(R (R Z5741 u38 38) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3386,(R Z6827 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z632,(R Z4498 u117 117),Z7827,Z632⟩,⟨(R u127 Z1589 127),(R Z5377 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6006,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),Z4688,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R Z5490 u117 117),Z1794,Z1794⟩,⟨Z2729,Z6374,Z2729,Z2729⟩,⟨Z3792,(R Z7133 u28 28),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z7155,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4716 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z5499 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2745,Z6398,Z2745,Z2745⟩⟩,⟨⟨Z194,Z4114,(R Z7353 u28 28),Z194⟩,⟨(R Z1097 u30 30),Z5040,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2105,Z5633,Z2105,Z2105⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6745,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R Z7590 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5280 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,(R Z5755 u107 107),Z2295,Z2295⟩,⟨Z3415,Z6833,Z3415,Z3415⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4516 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1614,(R (R Z5385 u90 90) u107 107),Z1614,Z1614⟩,⟨(R u57 Z2521 57),Z6030,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3617,(R (R Z6936 u28 28) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7198 u80 80),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z4946 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1849 104),(R (R Z5528 u93 93) u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6502,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z290,Z4231,(R Z7419 u80 80),Z290⟩,⟨Z1123,Z5209,Z1123,Z1123⟩,⟨Z2157,Z5670,Z2157,Z2157⟩,⟨(R u62 Z3182 62),Z6767,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4384 u93 93),Z7629,(R u76 Z467 76)⟩,⟨Z1370,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1370,Z1370⟩,⟨(R Z2346 u125 125),(R Z5791 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3456,(R Z6854 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z687,(R (R (R Z4538 u38 38) u102 102) u117 117),Z687,Z687⟩,⟨(R u1 Z1668 1),(R Z5425 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,Z6138,Z2582,Z2582⟩,⟨Z3656,(R Z6972 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3919 u93 93),(R Z7248 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),Z4985,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1923 u117 117),(R (R Z5557 u93 93) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),Z6614,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4278 u90 90) u107 107),(R Z7491 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5233 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,(R Z5698 u117 117),Z2196,Z2196⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6793,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4422,Z7727,(R u76 Z522 76)⟩,⟨Z1427,(R (R Z5338 u90 90) u93 93),Z1427,Z1427⟩,⟨(R Z2396 u102 102),(R Z5824 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3521,Z6884,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z4584,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5450 u117 117),Z1726,Z1726⟩,⟨Z2634,Z6230,Z2634,Z2634⟩,⟨Z3722,(R Z7032 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4072,(R Z7301 u80 80),Z88⟩,⟨Z1044,(R Z5012 u107 107),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R (R Z5598 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6718,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4315 u93 93),(R Z7544 u116 116),(R u7 Z336 7)⟩,⟨Z1196,Z5256,Z1196,Z1196⟩,⟨Z2253,(R (R Z5725 u38 38) u102 102),Z2253,Z2253⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4472 u38 38) u102 102),Z7769,(R (R u76 Z595 76) u80 80)⟩,⟨Z1558,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1558,Z1558⟩,⟨Z2454,Z5963,Z2454,Z2454⟩,⟨Z3574,Z6903,Z3574,Z3574⟩⟩,⟨⟨(R Z783 u12 12),(R Z4636 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1765,(R Z5473 u107 107),Z1765,Z1765⟩,⟨(R u20 Z2670 20),(R Z6334 u80 80),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3760,(R Z7073 u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R Z7172 u116 116),(R u1 Z12 1)⟩,⟨Z873,Z4929,Z873,Z873⟩,⟨Z1821,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1821,Z1821⟩,⟨(R u62 Z2790 62),Z6414,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4195,Z7366,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),Z5049,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z5653 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6750,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4362,(R (R Z7595 u28 28) u116 116),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5286,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,Z5762,Z2310,Z2310⟩,⟨Z3425,Z6838,Z3425,Z3425⟩⟩,⟨⟨Z654,(R (R Z4523 u38 38) u102 102),Z654,Z654⟩,⟨Z1633,(R Z5397 u90 90),Z1633,Z1633⟩,⟨(R u121 Z2547 121),Z6054,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z6940 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7204,(R u65 Z29 65)⟩,⟨Z932,(R (R Z4955 u38 38) u102 102),Z932,Z932⟩,⟨Z1859,(R (R (R Z5534 u38 38) u93 93) u102 102),Z1859,Z1859⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6526 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4255 u90 90),(R Z7437 u80 80),(R Z297 u102 102)⟩,⟨Z1127,(R Z5213 u107 107),Z1127,Z1127⟩,⟨Z2164,(R (R Z5676 u107 107) u117 117),Z2164,Z2164⟩,⟨(R u126 Z3205 126),Z6772,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4390 u93 93),(R Z7646 u28 28),(R u76 Z479 76)⟩,⟨Z1376,(R Z5321 u90 90),Z1376,Z1376⟩,⟨(R u62 Z2354 62),(R Z5797 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3470,Z6860,Z3470,Z3470⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4547 u38 38) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1692 65),Z5431,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),(R Z6174 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3666,Z6985,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,Z7275,(R u1 Z45 1)⟩,⟨(R u20 Z982 20),Z4995,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),(R Z5570 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z6646 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4283 u90 90),Z7501,(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5238 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R (R Z5709 u38 38) u102 102),Z2204,Z2204⟩,⟨Z3321,Z6797,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z574 76),Z4430,(R (R Z7739 u28 28) u116 116),(R u76 Z574 76)⟩,⟨Z1461,(R (R Z5343 u90 90) u107 107),Z1461,Z1461⟩,⟨Z2408,(R Z5833 u117 117),Z2408,Z2408⟩,⟨Z3530,Z6888,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z742 71),(R Z4595 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R Z5456 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2639,Z6245,Z2639,Z2639⟩,⟨Z3733,Z7055,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4080 u38 38) u102 102),Z7313,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5017 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5602 u38 38) u102 102),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6723,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4328 u38 38) u102 102),(R Z7568 u28 28),(R u71 Z361 71)⟩,⟨(R u120 Z1217 120),(R (R Z5261 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2264 u12 12),(R (R Z5730 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3373,Z6817,Z3373,Z3373⟩⟩,⟨⟨Z599,Z4482,Z7799,Z599⟩,⟨Z1574,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1574,Z1574⟩,⟨(R Z2477 u64 64),Z5978,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3591,Z6918,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),Z4666,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R (R Z5477 u107 107) u117 117),Z1779,Z1779⟩,⟨Z2680,(R Z6346 u80 80),Z2680,Z2680⟩,⟨Z3775,(R Z7078 u80 80),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7177,(R u1 Z16 1)⟩,⟨Z881,(R (R Z4938 u90 90) u93 93),Z881,Z881⟩,⟨Z1828,(R (R Z5517 u93 93) u117 117),Z1828,Z1828⟩,⟨Z2825,Z6434,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4211 u38 38) u102 102),(R Z7399 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R Z5196 u90 90),Z1110,Z1110⟩,⟨Z2140,(R (R Z5657 u38 38) u102 102),Z2140,Z2140⟩,⟨(R (R Z3118 u116 116) u128 128),Z6755,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R Z4374 u93 93),Z7609,Z436⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨Z2320,Z5769,Z2320,Z2320⟩,⟨Z3441,(R Z6842 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z665,(R (R Z4528 u38 38) u102 102),Z665,Z665⟩,⟨(R Z1654 u128 128),(R Z5406 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2563,Z6074,Z2563,Z2563⟩,⟨Z3641,(R Z6957 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7225 u116 116),(R u65 Z33 65)⟩,⟨Z961,(R Z4966 u93 93),Z961,Z961⟩,⟨(R Z1893 u38 38),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2938 57),(R Z6554 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4263 u90 90),(R Z7461 u80 80),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5220,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z5685,Z2177,Z2177⟩,⟨(R u126 Z3209 126),(R Z6780 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,(R Z4402 u93 93),(R Z7693 u28 28),Z493⟩,⟨Z1387,(R (R Z5328 u90 90) u93 93),Z1387,Z1387⟩,⟨(R u62 Z2367 62),(R (R Z5803 u107 107) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3500,Z6866,Z3500,Z3500⟩⟩,⟨⟨(R Z704 u80 80),Z4558,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1700 65),Z5436,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),Z6190,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3707,(R (R Z6999 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4059 u90 90),(R Z7292 u116 116),(R u65 Z65 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5002 u38 38) u102 102),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5587 u38 38) u102 102),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2956 121),(R Z6694 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4291 u90 90),(R Z7510 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2213,Z2213⟩,⟨Z3326,(R Z6804 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z581 76),Z4439,(R Z7750 u28 28),(R u76 Z581 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5352 u38 38) u90 90) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,(R Z5843 u117 117),Z2429,Z2429⟩,⟨Z3550,Z6892,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R Z4604 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1754,Z1754⟩,⟨Z2658,(R Z6294 u80 80),Z2658,Z2658⟩,⟨Z3741,Z7060,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4086 u107 107),Z7332,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5023 u107 107),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5608 u107 107),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3022 57),(R Z6729 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4334 u107 107),Z7579,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 Z1228 120),(R (R Z5266 u38 38) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2281 76),(R (R Z5736 u38 38) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3382,Z6822,Z3382,Z3382⟩⟩,⟨⟨Z625,Z4491,(R Z7813 u116 116),Z625⟩,⟨Z1585,(R (R Z5373 u90 90) u107 107),Z1585,Z1585⟩,⟨(R u104 Z2482 104),Z5994,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3596,Z6923,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z4678 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5486,Z1789,Z1789⟩,⟨(R Z2687 u56 56),(R Z6362 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3783,Z7100,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7184,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4942 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,(R (R Z5523 u93 93) u107 107),Z1838,Z1838⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6454 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4218 u107 107),(R Z7412 u80 80),(R Z269 u38 38)⟩,⟨Z1115,(R Z5202 u90 90),Z1115,Z1115⟩,⟨Z2147,(R Z5663 u107 107),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z459,(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7616 u116 116),Z459⟩,⟨(R Z1364 u28 28),(R Z5308 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z5775 u117 117),Z2336,Z2336⟩,⟨Z3447,(R Z6847 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z683,(R (R Z4534 u38 38) u102 102),Z683,Z683⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5421 u93 93),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2572,Z6114,Z2572,Z2572⟩,⟨Z3647,Z6963,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7240,(R u1 Z37 1)⟩,⟨(R Z968 u84 84),Z4979,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5549 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2942 57),Z6574,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4271 u38 38) u90 90) u102 102),(R (R Z7484 u80 80) u116 116),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R (R Z5226 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z5691,Z2186,Z2186⟩,⟨(R u127 Z3257 127),(R Z6786 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4408 u93 93) u117 117),(R Z7710 u116 116),(R Z515 u12 12)⟩,⟨Z1391,(R (R Z5333 u90 90) u93 93),Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R (R Z5812 u107 107) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3509,Z6878,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),Z4566,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R (R Z5443 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2620,Z6206,Z2620,Z2620⟩,⟨Z3715,Z7016,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R (R Z7297 u28 28) u80 80),(R u65 Z69 65)⟩,⟨Z1025,(R (R Z5006 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u71 Z2016 71),Z5592,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4306 u90 90),Z7518,(R u71 Z332 71)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨Z2245,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2245,Z2245⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z588 76),Z4452,(R Z7755 u28 28),(R u76 Z588 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5356 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u127 Z2437 127),(R Z5858 u117 117),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3568,Z6897,Z3568,Z3568⟩⟩,⟨⟨Z774,(R Z4616 u107 107),Z774,Z774⟩,⟨(R Z1761 u102 102),Z5467,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2663 u116 116),(R Z6314 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7068 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4096,Z7346,(R Z163 u12 12)⟩,⟨Z1083,Z5030,Z1083,Z1083⟩,⟨(R u57 Z2089 57),(R Z5618 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6737,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4340,Z7585,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5272,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2286 76),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3388,(R Z6829 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z638,Z4506,(R Z7828 u116 116),Z638⟩,⟨(R u127 Z1597 127),(R Z5380 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2507,Z6014,Z2507,Z2507⟩,⟨Z3613,Z6928,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R Z4696 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z5492,Z1797,Z1797⟩,⟨Z2735,Z6378,Z2735,Z2735⟩,⟨Z3799,Z7145,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R Z7156 u116 116),(R u1 Z6 1)⟩,⟨Z859,(R Z4921 u90 90),Z859,Z859⟩,⟨(R Z1817 u107 107),Z5501,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2772,Z6402,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,(R Z7355 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),Z5042,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z5636,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z6746 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R Z7591 u28 28),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5281 u107 107) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2300,(R Z5756 u107 107),Z2300,Z2300⟩,⟨Z3417,Z6835,Z3417,Z3417⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6042 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R Z6937 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R (R Z7200 u80 80) u116 116),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),(R Z5530 u93 93),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2869 127),Z6506,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z294,Z4234,(R (R Z7421 u80 80) u116 116),Z294⟩,⟨Z1124,Z5210,Z1124,Z1124⟩,⟨Z2159,(R Z5673 u107 107),Z2159,Z2159⟩,⟨(R u62 Z3191 62),Z6768,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4386 u93 93) u107 107),Z7636,(R u76 Z470 76)⟩,⟨Z1372,(R Z5317 u90 90),Z1372,Z1372⟩,⟨(R Z2347 u125 125),(R (R Z5792 u107 107) u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3458,Z6856,Z3458,Z3458⟩⟩,⟨⟨Z695,(R (R (R Z4539 u38 38) u102 102) u117 117),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5426 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,Z6154,Z2584,Z2584⟩,⟨Z3661,Z6976,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3927,(R Z7250 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z976 20),Z4986,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,(R Z5560 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6622 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4279 u90 90) u107 107),Z7494,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5235,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z5700,Z2198,Z2198⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6794,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4426 u38 38) u102 102),(R Z7728 u116 116),(R u76 Z525 76)⟩,⟨(R u76 Z1430 76),(R Z5340 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z5826,Z2401,Z2401⟩,⟨Z3522,Z6885,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z4590 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,Z5452,Z1732,Z1732⟩,⟨Z2635,(R Z6234 u80 80),Z2635,Z2635⟩,⟨Z3725,(R Z7036 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4076,(R Z7303 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5014,Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6719,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4318,(R Z7550 u116 116),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R (R Z5258 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2254,(R (R Z5726 u38 38) u102 102),Z2254,Z2254⟩,⟨Z3355,Z6814,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z596 76),Z4474,(R Z7774 u116 116),(R u76 Z596 76)⟩,⟨Z1559,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1559,Z1559⟩,⟨Z2461,Z5966,Z2461,Z2461⟩,⟨Z3575,Z6905,Z3575,Z3575⟩⟩,⟨⟨(R Z784 u12 12),Z4644,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1770,(R Z5474 u107 107),Z1770,Z1770⟩,⟨Z2674,(R Z6335 u80 80),Z2674,Z2674⟩,⟨Z3762,(R Z7074 u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R Z7173 u80 80),(R u1 Z13 1)⟩,⟨(R u20 Z875 20),Z4930,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1822,(R Z5511 u93 93),Z1822,Z1822⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6418,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4199 u93 93),Z7379,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5193 u90 90),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6751,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4364,(R Z7596 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5288 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,(R Z5764 u117 117),Z2316,Z2316⟩,⟨Z3427,(R Z6839 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z656,(R (R Z4524 u38 38) u102 102),Z656,Z656⟩,⟨Z1634,(R Z5398 u90 90),Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z6058,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z6942 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7216,(R u65 Z30 65)⟩,⟨Z935,(R Z4957 u107 107),Z935,Z935⟩,⟨(R u104 Z1862 104),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6538 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4259 u90 90) u93 93),(R Z7441 u80 80),(R Z298 u102 102)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨Z2167,(R Z5678 u107 107),Z2167,Z2167⟩,⟨(R u126 Z3206 126),Z6775,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4391 u93 93),(R Z7648 u28 28),(R u76 Z481 76)⟩,⟨Z1377,(R Z5322 u90 90),Z1377,Z1377⟩,⟨(R u62 Z2358 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,(R Z6861 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4548 u38 38) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1694 65),(R (R Z5432 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),Z6178,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3668,Z6988,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R Z7276 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z983 20),Z4996,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1995 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6650,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4284 u90 90),Z7503,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R (R Z5710 u38 38) u102 102),Z2207,Z2207⟩,⟨Z3323,Z6799,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z575 76),Z4431,(R Z7741 u28 28),(R u76 Z575 76)⟩,⟨(R Z1469 u30 30),(R Z5344 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2423,Z5838,Z2423,Z2423⟩,⟨Z3531,Z6889,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z745 71),(R Z4598 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R (R Z5457 u38 38) u102 102),Z1741,Z1741⟩,⟨Z2652,(R Z6254 u28 28),Z2652,Z2652⟩,⟨Z3735,Z7056,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,Z7320,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5019,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5603 u38 38) u102 102),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3018,Z6724,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4330,Z7571,(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5262 u38 38) u102 102),Z1222,Z1222⟩,⟨(R Z2267 u12 12),(R (R Z5732 u38 38) u102 102),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3375,Z6818,Z3375,Z3375⟩⟩,⟨⟨Z609,Z4484,Z7800,Z609⟩,⟨(R Z1577 u63 63),(R (R (R Z5368 u38 38) u90 90) u102 102),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2478 u40 40) u64 64),Z5982,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3593,Z6919,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z823 1),Z4667,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,(R Z5479 u107 107),Z1782,Z1782⟩,⟨(R u20 Z2681 20),Z6350,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3776,Z7096,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7178 u28 28),(R u1 Z18 1)⟩,⟨Z882,(R Z4939 u90 90),Z882,Z882⟩,⟨Z1832,(R Z5519 u93 93),Z1832,Z1832⟩,⟨Z2837,(R Z6442 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z247,(R (R Z4212 u38 38) u102 102),(R Z7400 u80 80),Z247⟩,⟨Z1112,(R (R (R Z5197 u38 38) u90 90) u102 102),Z1112,Z1112⟩,⟨Z2141,(R (R Z5658 u38 38) u102 102),Z2141,Z2141⟩,⟨(R (R Z3119 u116 116) u128 128),Z6756,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4375 u93 93),(R Z7610 u116 116),Z440⟩,⟨Z1355,Z5298,Z1355,Z1355⟩,⟨Z2321,(R Z5770 u117 117),Z2321,Z2321⟩,⟨Z3443,(R Z6844 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4530 u38 38) u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5418 u93 93),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2566,Z6075,Z2566,Z2566⟩,⟨Z3642,Z6959,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7226,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u38 38),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6558 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4266 u90 90),(R (R Z7466 u80 80) u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5223 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z5687,Z2180,Z2180⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6781 u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z509,(R Z4404 u93 93),(R (R Z7695 u28 28) u116 116),Z509⟩,⟨Z1388,(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),Z1388,Z1388⟩,⟨(R Z2370 u38 38),(R Z5805 u107 107),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3501,(R Z6867 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z705,Z4559,Z705,Z705⟩,⟨(R u65 Z1701 65),Z5438,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6194 u28 28),Z2613,Z2613⟩,⟨Z3708,Z7009,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u90 90),(R Z7293 u80 80),(R u65 Z66 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5003 u38 38) u102 102) u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5588,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2957 121),Z6698,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4294 u90 90),(R Z7512 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,(R (R Z5715 u38 38) u102 102),Z2242,Z2242⟩,⟨Z3327,Z6805,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z582 76),Z4443,(R Z7751 u28 28),(R u76 Z582 76)⟩,⟨(R u126 Z1541 126),(R Z5353 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2430 127),Z5845,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4608 u107 107) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R (R Z5462 u38 38) u102 102),Z1758,Z1758⟩,⟨(R Z2660 u116 116),(R Z6298 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3742,Z7061,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z141,(R Z4087 u107 107),(R Z7333 u28 28),Z141⟩,⟨Z1077,(R Z5024 u107 107),Z1077,Z1077⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5610,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 Z3032 57),Z6732,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4336 u107 107),Z7580,(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1229 u84 84),(R Z5268 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2282,(R (R Z5738 u38 38) u102 102),Z2282,Z2282⟩,⟨Z3384,Z6823,Z3384,Z3384⟩⟩,⟨⟨Z626,Z4494,(R Z7815 u116 116),Z626⟩,⟨(R u127 Z1586 127),(R Z5375 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u104 Z2485 104),Z5998,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3608,Z6924,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),Z4686,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5488,Z1790,Z1790⟩,⟨Z2720,Z6366,Z2720,Z2720⟩,⟨Z3786,(R Z7105 u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7186 u116 116),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4943 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1839 u40 40),(R Z5524 u93 93),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6478,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4219 u107 107),(R (R Z7413 u28 28) u80 80),(R Z270 u38 38)⟩,⟨Z1116,(R Z5203 u90 90),Z1116,Z1116⟩,⟨Z2149,Z5665,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6764 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7621 u116 116),Z460⟩,⟨(R Z1365 u28 28),(R (R Z5313 u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),Z5777,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3451,Z6848,Z3451,Z3451⟩⟩,⟨⟨Z684,(R (R Z4535 u38 38) u102 102),Z684,Z684⟩,⟨Z1659,(R (R Z5422 u93 93) u107 107),Z1659,Z1659⟩,⟨Z2576,Z6118,Z2576,Z2576⟩,⟨Z3649,Z6964,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,Z7241,(R u1 Z38 1)⟩,⟨Z969,(R (R Z4980 u38 38) u102 102),Z969,Z969⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5552 u93 93) u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2943 57),Z6586,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4272 u38 38) u90 90) u102 102),(R (R Z7488 u80 80) u116 116),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5229 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z5693,Z2187,Z2187⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6787 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4414 u93 93),Z7712,(R Z518 u12 12)⟩,⟨Z1392,(R (R Z5334 u90 90) u93 93),Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R Z5819 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3512,(R Z6879 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),Z4567,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5445 u107 107),Z1712,Z1712⟩,⟨Z2623,Z6218,Z2623,Z2623⟩,⟨Z3716,Z7018,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4067 u93 93),(R Z7298 u80 80),(R u65 Z70 65)⟩,⟨Z1032,(R (R Z5007 u38 38) u102 102),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5593,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6714,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4307 u90 90),(R Z7520 u116 116),(R u71 Z333 71)⟩,⟨Z1184,Z5252,Z1184,Z1184⟩,⟨Z2247,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2247,Z2247⟩,⟨Z3341,Z6809,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z592 76),Z4462,(R (R Z7764 u28 28) u116 116),(R u76 Z592 76)⟩,⟨Z1553,(R Z5357 u90 90),Z1553,Z1553⟩,⟨(R u127 Z2441 127),Z5954,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3569,Z6898,Z3569,Z3569⟩⟩,⟨⟨Z778,Z4623,Z778,Z778⟩,⟨Z1762,Z5468,Z1762,Z1762⟩,⟨(R Z2664 u116 116),(R Z6318 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3757,(R Z7069 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4099,Z7349,(R u76 Z178 76)⟩,⟨Z1086,Z5034,Z1086,Z1086⟩,⟨(R u57 Z2095 57),(R Z5620 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6740,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4341,(R Z7586 u116 116),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),Z5275,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2287 76),(R (R Z5745 u38 38) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3390,Z6830,Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z4508,(R Z7830 u116 116),(R Z646 u93 93)⟩,⟨(R u127 Z1598 127),(R (R Z5382 u90 90) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2509 57),Z6018,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z6932 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z5494,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2740,Z6386,Z2740,Z2740⟩,⟨Z3801,Z7148,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R Z7168 u116 116),(R u1 Z7 1)⟩,⟨Z864,(R (R Z4926 u38 38) u102 102),Z864,Z864⟩,⟨Z1818,(R Z5504 u117 117),Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z6406,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u90 90),(R Z7358 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5043 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5643 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6748,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z4350,(R Z7593 u28 28),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5283 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2302,(R (R Z5757 u107 107) u117 117),Z2302,Z2302⟩,⟨Z3422,Z6836,Z3422,Z3422⟩⟩,⟨⟨Z652,(R (R (R Z4520 u38 38) u102 102) u107 107),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5391 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6046,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z6938 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z7202,(R u65 Z27 65)⟩,⟨(R u20 Z924 20),(R Z4952 u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 Z1855 104),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6518,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4236,(R (R Z7424 u28 28) u80 80),(R Z295 u102 102)⟩,⟨Z1125,(R (R Z5211 u38 38) u102 102),Z1125,Z1125⟩,⟨Z2161,(R Z5674 u107 107),Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6769 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4387 u93 93) u107 107),Z7639,Z473⟩,⟨Z1373,(R (R Z5318 u90 90) u107 107),Z1373,Z1373⟩,⟨Z2348,(R Z5794 u107 107),Z2348,Z2348⟩,⟨Z3465,Z6857,Z3465,Z3465⟩⟩,⟨⟨Z696,(R (R (R Z4540 u38 38) u102 102) u117 117),Z696,Z696⟩,⟨(R u1 Z1675 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,(R Z6162 u116 116),Z2585,Z2585⟩,⟨Z3663,Z6978,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3931 u38 38) u102 102),(R Z7270 u116 116),(R u1 Z43 1)⟩,⟨(R u20 Z977 20),(R (R Z4991 u38 38) u102 102),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1990 7),(R Z5564 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),Z6638,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4280 u90 90) u107 107),Z7497,(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5236 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,(R Z5703 u117 117),Z2200,Z2200⟩,⟨Z3317,Z6795,Z3317,Z3317⟩⟩,⟨⟨Z531,(R (R Z4427 u38 38) u102 102),(R Z7732 u116 116),Z531⟩,⟨(R u76 Z1439 76),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2402,(R Z5828 u117 117),Z2402,Z2402⟩,⟨Z3524,(R Z6886 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R Z4592 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u38 38),(R (R Z5454 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2637,Z6238,Z2637,Z2637⟩,⟨Z3727,(R Z7051 u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4078 u38 38) u102 102),Z7308,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z5015,Z1047,Z1047⟩,⟨(R u104 Z2061 104),(R (R Z5600 u38 38) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6720,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4322,(R Z7562 u116 116),(R u7 Z339 7)⟩,⟨Z1210,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1210,Z1210⟩,⟨Z2256,(R (R Z5727 u38 38) u102 102),Z2256,Z2256⟩,⟨Z3359,Z6815,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4478 u107 107),(R Z7780 u116 116),(R (R u76 Z597 76) u80 80)⟩,⟨Z1564,(R (R (R Z5365 u38 38) u90 90) u102 102),Z1564,Z1564⟩,⟨Z2467,(R Z5970 u80 80),Z2467,Z2467⟩,⟨Z3579,Z6906,Z3579,Z3579⟩⟩,⟨⟨Z811,Z4654,Z811,Z811⟩,⟨Z1771,(R Z5475 u107 107),Z1771,Z1771⟩,⟨(R u20 Z2675 20),(R Z6338 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3763,(R Z7075 u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,Z7175,(R u1 Z14 1)⟩,⟨(R u20 Z877 20),Z4931,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1826,(R (R Z5512 u93 93) u107 107),Z1826,Z1826⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6422,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4206,(R Z7393 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5194 u90 90) u93 93),Z1105,Z1105⟩,⟨(R Z2131 u107 107),(R (R Z5655 u38 38) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6752,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4370 u93 93),Z7598,(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),Z5290,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2318,Z5766,Z2318,Z2318⟩,⟨Z3428,(R Z6840 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z657,(R (R Z4526 u38 38) u102 102),Z657,Z657⟩,⟨Z1637,(R Z5401 u90 90),Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R Z6062 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3635,Z6947,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7217 u28 28),(R u65 Z31 65)⟩,⟨Z943,Z4960,Z943,Z943⟩,⟨(R Z1868 u116 116),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6542 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4260 u90 90) u93 93),(R (R Z7442 u80 80) u116 116),(R u7 Z302 7)⟩,⟨Z1129,Z5217,Z1129,Z1129⟩,⟨Z2171,Z5682,Z2171,Z2171⟩,⟨(R u126 Z3207 126),(R Z6777 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,(R Z4398 u93 93),(R (R Z7650 u28 28) u116 116),Z484⟩,⟨Z1384,(R Z5325 u90 90),Z1384,Z1384⟩,⟨(R u62 Z2360 62),(R Z5800 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z6863,Z3472,Z3472⟩⟩,⟨⟨(R Z702 u80 80),(R Z4554 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1695 65),Z5433,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z6182,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3670,(R Z6990 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,Z7280,(R u65 Z63 65)⟩,⟨(R u20 Z986 20),Z4997,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1996 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6658,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4288 u90 90),Z7504,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5242,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,(R (R Z5711 u38 38) u102 102),Z2210,Z2210⟩,⟨Z3324,Z6800,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z576 76),(R Z4434 u107 107),(R Z7745 u28 28),(R u76 Z576 76)⟩,⟨(R Z1470 u30 30),(R Z5346 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2425 u63 63),(R Z5839 u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3533,Z6890,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z746 71),(R Z4600 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R Z5458 u38 38) u102 102),Z1746,Z1746⟩,⟨Z2655,Z6278,Z2655,Z2655⟩,⟨Z3737,(R Z7058 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R Z7322 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5021 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z2074 104),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4331,(R Z7576 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u120 Z1223 120),(R (R Z5263 u38 38) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2279,(R (R Z5733 u38 38) u102 102),Z2279,Z2279⟩,⟨Z3376,(R Z6819 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z620,Z4486,(R Z7801 u116 116),Z620⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5986,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3594,Z6920,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z825 1),Z4674,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z5482,Z1787,Z1787⟩,⟨(R u20 Z2682 20),Z6354,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3778,(R Z7097 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,Z7179,(R u65 Z19 65)⟩,⟨Z897,(R Z4940 u90 90),Z897,Z897⟩,⟨Z1833,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1833,Z1833⟩,⟨Z2838,Z6446,Z2838,Z2838⟩⟩,⟨⟨Z261,Z4214,(R Z7407 u80 80),Z261⟩,⟨Z1113,(R Z5200 u90 90),Z1113,Z1113⟩,⟨Z2143,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2143,Z2143⟩,⟨(R Z3120 u128 128),Z6757,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z446,(R Z4376 u93 93),Z7614,Z446⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨Z2322,Z5772,Z2322,Z2322⟩,⟨Z3445,(R Z6845 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4531 u38 38) u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5419 u93 93),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2567,Z6086,Z2567,Z2567⟩,⟨Z3644,Z6960,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7227,Z35⟩,⟨(R Z966 u84 84),(R (R Z4970 u93 93) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R (R Z5542 u93 93) u107 107),Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4267 u90 90),(R Z7470 u80 80),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,Z5688,Z2183,Z2183⟩,⟨(R u127 Z3254 127),(R Z6782 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R (R Z4406 u93 93) u117 117),(R Z7703 u116 116),Z512⟩,⟨Z1389,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1389,Z1389⟩,⟨(R u126 Z2377 126),(R (R Z5807 u107 107) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,Z6868,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5439 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2616,Z6198,Z2616,Z2616⟩,⟨Z3710,(R Z7014 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R Z7294 u80 80),(R u65 Z67 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5004 u38 38) u102 102),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5589 u107 107),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2961 121),(R Z6702 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4296 u90 90),Z7513,(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5249 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2243,Z2243⟩,⟨Z3333,Z6806,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z586 76),Z4446,(R (R Z7752 u28 28) u116 116),(R u76 Z586 76)⟩,⟨(R u126 Z1542 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2431,(R Z5848 u117 117),Z2431,Z2431⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩,⟨⟨Z768,(R Z4614 u107 107),Z768,Z768⟩,⟨(R Z1759 u102 102),(R Z5464 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2661 u116 116),(R Z6302 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3753,Z7062,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4091,Z7337,(R u20 Z157 20)⟩,⟨Z1079,(R (R Z5025 u107 107) u117 117),Z1079,Z1079⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6733 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4338,Z7581,Z387⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R u76 Z2283 76),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3385,Z6825,Z3385,Z3385⟩⟩,⟨⟨Z629,Z4496,Z7816,Z629⟩,⟨(R u127 Z1588 127),(R Z5376 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u104 Z2491 104),Z6002,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),Z4687,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5489,Z1791,Z1791⟩,⟨Z2726,Z6370,Z2726,Z2726⟩,⟨Z3789,(R Z7126 u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7191 u80 80),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z4944 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1845 104),(R Z5525 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 Z2857 120),(R Z6486 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z271 u38 38),Z4223,(R Z7414 u80 80),(R Z271 u38 38)⟩,⟨Z1118,(R Z5206 u90 90),Z1118,Z1118⟩,⟨Z2151,Z5666,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6765,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4382 u93 93),Z7627,(R Z461 u12 12)⟩,⟨Z1368,(R Z5314 u90 90),Z1368,Z1368⟩,⟨(R Z2344 u125 125),(R Z5784 u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,Z6849,Z3452,Z3452⟩⟩,⟨⟨Z685,(R (R Z4536 u38 38) u102 102),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z5423 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,Z6126,Z2579,Z2579⟩,⟨Z3651,Z6965,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3898,Z7244,(R u1 Z39 1)⟩,⟨(R u20 Z971 20),Z4981,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5553 u93 93) u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2944 57),(R Z6594 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4274 u90 90),Z7489,(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5230 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,(R Z5694 u117 117),Z2188,Z2188⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6789 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z519,(R Z4415 u93 93),Z7715,Z519⟩,⟨Z1393,(R (R Z5335 u90 90) u93 93),Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z5821,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,(R Z6881 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z4570,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,Z5447,Z1714,Z1714⟩,⟨Z2629,Z6222,Z2629,Z2629⟩,⟨Z3718,(R Z7020 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u93 93),(R Z7299 u80 80),(R u65 Z71 65)⟩,⟨Z1038,(R (R (R Z5008 u38 38) u102 102) u117 117),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5594 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6715,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4308 u90 90),Z7521,Z334⟩,⟨(R u20 Z1187 20),Z5253,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2248,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2248,Z2248⟩,⟨Z3351,Z6810,Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4464,(R (R Z7766 u28 28) u116 116),(R (R u76 Z593 76) u80 80)⟩,⟨Z1554,(R Z5358 u90 90),Z1554,Z1554⟩,⟨(R u127 Z2443 127),Z5958,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3570,(R Z6899 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z779 u12 12),Z4626,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1763 u102 102),(R Z5469 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2668,(R Z6322 u80 80),Z2668,Z2668⟩,⟨Z3758,(R Z7070 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4102,Z7350,(R u76 Z185 76)⟩,⟨Z1088,Z5036,Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R (R Z5621 u107 107) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6741,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R Z7588 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5278 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2288 76),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3412,Z6831,Z3412,Z3412⟩⟩,⟨⟨Z647,(R (R Z4514 u38 38) u102 102),(R Z7838 u116 116),Z647⟩,⟨(R Z1600 u93 93),(R (R Z5383 u90 90) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2512 57),(R Z6022 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z6933 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z5495 u117 117),Z1814,Z1814⟩,⟨Z2741,Z6390,Z2741,Z2741⟩,⟨Z3803,(R Z7150 u116 116),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33214 ok33214)
