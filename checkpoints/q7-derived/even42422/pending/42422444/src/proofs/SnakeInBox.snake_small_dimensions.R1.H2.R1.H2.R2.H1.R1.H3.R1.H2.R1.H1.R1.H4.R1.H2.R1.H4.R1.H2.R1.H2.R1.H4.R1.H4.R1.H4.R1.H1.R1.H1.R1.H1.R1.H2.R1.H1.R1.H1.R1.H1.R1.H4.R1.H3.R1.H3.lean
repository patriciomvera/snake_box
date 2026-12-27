import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064104) (lf 57349) (lf 57349)) (node (lf 12953297049) (lf 1116998268757737526) (lf 12953297049) (lf 12953297049)) (node (lf 12027736546106338197510) (lf 936825694213242892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1957999)) (node (node (lf 79791760605864921497911300) (lf 702645110793535512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 105561572720704) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551661581) (lf 999881586957287446) (lf 59928551661581) (lf 59928551661581)) (lf 3260675)) (node (node (lf 5436219409) (lf 7379535384781250838556) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 7231754255613330292744) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972369429) (lf 828759099868315690) (lf 48933972369429) (lf 48933972369429)) (lf 3178801)) (node (node (lf 84122774184073) (lf 1008918473160097832) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251527134608856825886) (lf 7453367386077380771848) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321375) (lf 1044946171204403274) (lf 15101321375) (lf 15101321375)) (lf 3318163))) (node (node (node (lf 1204357) (lf 9060728886) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 8456454198) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 828753600833699860) (lf 48933166964745) (lf 48933166964745)) (lf 811059)) (node (node (lf 1663115) (lf 918817891968008216) (lf 1663115) (lf 1663115)) (node (lf 59926672416805) (lf 136352864600136) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989323) (lf 999883785980543002) (lf 6375989323) (lf 6375989323)) (lf 3244301)) (node (node (lf 10403094675) (lf 7822320292945868685340) (lf 10403094675) (lf 10403094675)) (node (lf 20669939732) (lf 8191020976244990836744) (lf 20669939732) (lf 20669939732)) (node (lf 14966907031) (lf 7674737344151785357360) (lf 14966907031) (lf 14966907031)) (lf 3391803)) (node (node (lf 85232590957989897410068490) (lf 94564040228908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575601) (lf 5534689831825006821388) (lf 12953575601) (lf 12953575601)) (lf 1594330349826490402) (lf 3342703))) (node (node (node (lf 1409359877) (lf 12886040640) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 864793391492759610) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035271) (lf 7674728321559367811092) (lf 128107132035271) (lf 128107132035271)) (lf 2023655)) (node (node (lf 7527046280383705464964) (lf 116558433779736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580123788) (lf 116556688998484) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412365) (lf 7674737337554715590692) (lf 53331750412365) (lf 53331750412365)) (lf 3277079)) (node (node (lf 5704425477) (lf 9150593952646429409308) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909018) (lf 7305649318299359805448) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769369) (lf 936857586492899398) (lf 66526963769369) (lf 66526963769369)) (lf 3227973)) (node (node (lf 1279072873654419468) (lf 8265060173910305767468) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13624713411) (lf 7305586270103599759372) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118569510) (lf 3391869))) (node (node (node (lf 11074183301) (lf 15033491552) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 1008908579568877626) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 828753600967917590) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105533)) (node (node (lf 1302667) (lf 85767947091996) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 101166210547750) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3309861)) (node (node (lf 30238650327059) (lf 900822184887795752) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559213) (lf 7674638242969750470664) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 936853182003937342) (lf 6510321749) (lf 6510321749)) (lf 3342673)) (node (node (lf 1302683) (lf 11543756844) (lf 1302683) (lf 1302683)) (node (lf 14295802051) (lf 828759097855049740) (lf 14295802051) (lf 14295802051)) (lf 66527500754985) (lf 954846692946640920)))) (node (node (node (node (lf 548869) (lf 1105960) (lf 548869) (lf 548869)) (node (lf 15101075613) (lf 13422362678) (lf 15101075613) (lf 15101075613)) (node (lf 15503794375) (lf 1071933684510818316) (lf 15503794375) (lf 15503794375)) (lf 13503584176538181550126)) (node (node (lf 7379382255801213173892) (lf 837753097467265048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550774955) (lf 1035933475868033088) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 765696604954247194) (lf 114912724033677) (lf 114912724033677)) (lf 3449251)) (node (node (lf 14026940557) (lf 102265050841116) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 630578720528236552) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544200349672429731860) (lf 909820589123387434) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3375413)) (node (node (lf 101715094462601) (lf 1035944469373550632) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935583406) (lf 7453376393276635529224) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332555800657) (lf 1071971067906162768) (lf 53332555800657) (lf 53332555800657)) (lf 3490145))) (node (node (node (lf 1204359) (lf 900822184887795723) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 15435874358) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 747678907909849108) (lf 44535120437257) (lf 44535120437257)) (lf 2023603)) (node (node (lf 81000833945388945089052676) (lf 83571339870232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 13690945612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 747687704002871332) (lf 7449862223) (lf 7449862223)) (lf 3211535)) (node (node (lf 12013723795) (lf 900805695837372444) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 828744803935240200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122059885166742) (lf 936845485422542896) (lf 122059885166742) (lf 122059885166742)) (lf 3162431)) (node (node (lf 711654513434574986) (lf 7084387488397454164012) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559225) (lf 6272559594774731063308) (lf 12953559225) (lf 12953559225)) (lf 15570862244) (lf 3424627))) (node (node (node (lf 2483134469) (lf 1117002667811340360) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 900822188511789114) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 8191246162823429537812) (lf 114912455598217) (lf 114912455598217)) (lf 206716307161176)) (node (node (lf 253969) (lf 1035911484024766488) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 126458065109076) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 999889283538681892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162395)) (node (node (lf 117108525670547) (lf 10470015004) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399583387) (lf 7010510420318724866056) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601361141784) (lf 111063023157322) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227975)) (node (node (lf 86322065875085) (lf 8265096202707324796972) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 7010456379322219577356) (lf 14161633475) (lf 14161633475)) (lf 135805324288199) (lf 3506557))) (node (node (node (lf 73735) (lf 126452897923174) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 12483280954) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 7305703369191469744150) (lf 927853687049044106) (lf 927853687049044106)) (lf 14093884496544902529086)) (node (node (lf 1433735) (lf 8264916049926136627228) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 15436071014) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 8560145025396877279270) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260711)) (node (node (lf 10256632915856673923078) (lf 12482723880) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 855785093397463048) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 8560181070686570725444) (lf 6241820701) (lf 6241820701)) (lf 3539285)) (node (node (lf 10671579287) (lf 954865381221548086) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 855785093665898508) (lf 117111478853765) (lf 117111478853765)) (lf 16712016103) (lf 10200743947)))) (node (node (node (node (lf 286731) (lf 11543085067) (lf 286731) (lf 286731)) (node (lf 864778000343957648) (lf 13690830902) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1646665) (lf 675621313871790100) (lf 1646665) (lf 1646665)) (lf 131407076245678)) (node (node (lf 1138699) (lf 7084324427007554584600) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 918844281186779208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 101165405241370) (lf 112713499443340) (lf 112713499443340)) (lf 3178761)) (node (node (lf 1450129) (lf 7822284264148849655836) (lf 1450129) (lf 1450129)) (node (lf 450611) (lf 6493920521460625080328) (lf 450611) (lf 450611)) (node (lf 14295908548) (lf 101166881636400) (lf 14295908548) (lf 14295908548)) (lf 3506485)) (node (node (lf 828746454143238280) (lf 8456454184) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015844126878) (lf 8560181037701221892104) (lf 105015844126878) (lf 105015844126878)) (lf 1585320401323098192) (lf 3424615))) (node (node (node (lf 1335435) (lf 12482723847) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 136347898544182) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 8560081965106489327636) (lf 57730333810761) (lf 57730333810761)) (lf 8523817079)) (node (node (lf 112710479126669) (lf 7822284261949826400280) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 9150593979034708475980) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 7305703376888051138596) (lf 16040730831) (lf 16040730831)) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417560) (lf 675614716802023432) (lf 12886417560) (lf 12886417560)) (node (lf 1108007568218308758) (lf 882809992917844030) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3408193)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 7231790286609372577804) (lf 17248559289) (lf 17248559289)) (lf 61029942616163) (lf 3424633))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 116560715481146) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936859236700815496) (lf 999880487445659668) (lf 936859236700815496) (lf 936859236700815496)) (lf 140754200477880)) (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1117009264277127252) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 7010555472807673069606) (lf 114912858317001) (lf 114912858317001)) (lf 3326235)) (node (node (lf 702645114753925252) (lf 11543085096) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855787295844221098) (lf 747672310840082440) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961290) (lf 122058139484248) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424585)) (node (node (lf 846763051944411276) (lf 954857687458938924) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953832472922519257092) (lf 8191048000041778364428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 135805189808295) (lf 3408255))) (node (node (node (lf 1122439) (lf 1106046) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 112163071557696) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 101165136805910) (lf 44535388921869) (lf 44535388921869)) (lf 17249018049)) (node (node (lf 1695919) (lf 900805692213346332) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 101164466003980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 7674737338654227218470) (lf 6107586627) (lf 6107586627)) (lf 3457321)) (node (node (lf 711652314142883974) (lf 105561572507688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823350956087) (lf 101164197281800) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 909835982286176326) (lf 69825498701915) (lf 69825498701915)) (lf 3342681)) (node (node (lf 14966579351) (lf 12482723894) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 7453376395475658784780) (lf 14295801989) (lf 14295801989)) (lf 136355080093896) (lf 85770967105564)))) (node (node (node (node (lf 548899) (lf 9060433974) (lf 548899) (lf 548899)) (node (lf 1008911880251703440) (lf 14227767350) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 48933703852103) (lf 6125057704176870785044) (lf 48933703852103) (lf 48933703852103)) (lf 974899)) (node (node (lf 614411) (lf 94568200896536) (lf 614411) (lf 614411)) (node (lf 59926672416811) (lf 9150539933640156676168) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465223) (lf 8191210137324945391642) (lf 5436465223) (lf 5436465223)) (lf 3293449)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 7305577260705321746440) (lf 12550824099) (lf 12550824099)) (node (lf 14967005383) (lf 8560145030894435418160) (lf 14967005383) (lf 14967005383)) (lf 3424567)) (node (node (lf 50031738724379) (lf 1032232) (lf 50031738724379) (lf 50031738724379)) (node (lf 21475369008) (lf 8560226073697495678984) (lf 21475369008) (lf 21475369008)) (lf 17248821457) (lf 3244399))) (node (node (node (lf 1597603) (lf 954868683179196480) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 864793389076840506) (lf 3020234789) (lf 3020234789)) (node (lf 99135754527527676485877768) (lf 7674701299961603538964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523800631)) (node (node (lf 112711552835717) (lf 8265042148516679974936) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 1117004866230616140) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 101166076330020) (lf 14966972615) (lf 14966972615)) (lf 3326229)) (node (node (lf 46731190542357) (lf 10469720092) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261784) (lf 7674539163777948139528) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426865737) (lf 1044939579503476798) (lf 66526426865737) (lf 66526426865737)) (lf 3522881)) (node (node (lf 1279038238836817932) (lf 8265042159511796252716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 666609716570521612) (lf 5033730115) (lf 5033730115)) (lf 65427989127239) (lf 3539321))) (node (node (node (lf 13221568645) (lf 737291) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 1116994970223067194) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 693636811892932630) (lf 1663051) (lf 1663051)) (lf 1007675)) (node (node (lf 1187975) (lf 864776894657396764) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 16643981402) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 882806693175001126) (lf 114912724066449) (lf 114912724066449)) (lf 3490077)) (node (node (lf 954848892909928580) (lf 126450682740776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 828759097586614280) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321755) (lf 7674737351848366751806) (lf 6510321755) (lf 6510321755)) (lf 3342667)) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 7305658327697637818380) (lf 117111478853827) (lf 117111478853827)) (lf 1108013067185733798) (lf 9060024331))) (node (node (node (lf 1122313) (lf 702645107438092312) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 954868682575216704) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 891795195497594902) (lf 59928820162629) (lf 59928820162629)) (lf 3187075)) (node (node (lf 3288473613) (lf 10469425180) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 101166881923120) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 936839987864404006) (lf 14295916691) (lf 14295916691)) (lf 3260715)) (node (node (lf 48929945346057) (lf 13422362664) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148511) (lf 855758701897170952) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913288357932669026334) (lf 999907975236354118) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3490139)) (node (node (lf 15100797085) (lf 954868679756480566) (lf 15100797085) (lf 15100797085)) (node (lf 12027628456416746422278) (lf 8560181039900245147660) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1654954) (lf 10469212171))))) (node (node (node (node (node (lf 90117) (lf 123154362794024) (lf 90117) (lf 90117)) (node (lf 15100780697) (lf 105561572507702) (lf 15100780697) (lf 15100780697)) (node (lf 13490512067) (lf 8781587004781436207116) (lf 13490512067) (lf 13490512067)) (lf 69826438291535)) (node (node (lf 79791760605869319544422404) (lf 85772107743256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 1044917583902081046) (lf 114912724082885) (lf 114912724082885)) (lf 3293443)) (node (node (lf 9731940489) (lf 7822257242551085383708) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 7305541231908302716936) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133264076821) (lf 7305703380186586021930) (lf 51133264076821) (lf 51133264076821)) (lf 3211569)) (node (node (lf 101715094462613) (lf 13690830888) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405487) (lf 7674728314962298044424) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269275294) (lf 1071967769371279434) (lf 123160269275294) (lf 123160269275294)) (lf 3342687))) (node (node (node (lf 1335429) (lf 8456159243) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 15033172022) (lf 2886000675) (lf 2886000675)) (node (lf 57729259986953) (lf 7231871355800711905300) (lf 57729259986953) (lf 57729259986953)) (lf 679987)) (node (node (lf 1155085) (lf 954846689523843096) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 13422805064) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731147) (lf 1071941381092212762) (lf 7449731147) (lf 7449731147)) (lf 3260685)) (node (node (lf 12013707411) (lf 900805693421453340) (lf 12013707411) (lf 12013707411)) (node (lf 169328146415636) (lf 8559955857719852957704) (lf 169328146415636) (lf 169328146415636)) (node (lf 16577716375) (lf 891809489148756016) (lf 16577716375) (lf 16577716375)) (lf 3440955)) (node (node (lf 102815008792731) (lf 1008900880973873196) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744817) (lf 5682263784414951669772) (lf 141300197744817) (lf 141300197744817)) (lf 15637979301) (lf 3482023))) (node (node (node (lf 2483101701) (lf 105561572507659) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 7822320309438543102010) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614601) (lf 882786896731209748) (lf 114912455614601) (lf 114912455614601)) (lf 2039929)) (node (node (lf 7527046286980775231620) (lf 9150539907251877609496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 8486511196778003169364) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 891802892078989348) (lf 53331750412361) (lf 53331750412361)) (lf 3293463)) (node (node (lf 83418980732527781374738436) (lf 1008892086894460956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 7674584199774221926408) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426767385) (lf 108863999901766) (lf 66526426767385) (lf 66526426767385)) (lf 3342661)) (node (node (lf 10537361557) (lf 112161729380396) (lf 10537361557) (lf 10537361557)) (node (lf 14161584323) (lf 675616915825278988) (lf 14161584323) (lf 14161584323)) (lf 135805726957799) (lf 3416479))) (node (node (node (lf 13221666949) (lf 15033171979) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 126456320278586) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 7305658333195195957270) (lf 13893214411) (lf 13893214411)) (lf 2097340)) (node (node (lf 1433739) (lf 1008892084880736284) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 15033417824) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 999900283486847014) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 954865381221548072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559197) (lf 792708307113869320) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 999903577189843006) (lf 6510321741) (lf 6510321741)) (lf 3391829)) (node (node (lf 1302679) (lf 1116987274044571692) (lf 1302679) (lf 1302679)) (node (lf 117111747322053) (lf 7305703363693911605260) (lf 117111747322053) (lf 117111747322053)) (lf 57731273269289) (lf 83568923705351)))) (node (node (node (node (lf 155655) (lf 1138728) (lf 155655) (lf 155655)) (node (lf 12953264273) (lf 109959619084342) (lf 12953264273) (lf 12953264273)) (node (lf 15503777987) (lf 6493929535256949604372) (lf 15503777987) (lf 15503777987)) (lf 13503584176538181550126)) (node (node (lf 900799099506311300) (lf 918817891967893528) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649251) (lf 136352327729216) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260804) (lf 7305703371390492999706) (lf 114362968260804) (lf 114362968260804)) (lf 3514795)) (node (node (lf 1187977) (lf 9150422815860589019164) (lf 1187977) (lf 1187977)) (node (lf 105564995960976) (lf 5534689829625983565832) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544200348022960848916) (lf 999892582073565226) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3391797)) (node (node (lf 10268876937) (lf 14227767336) (lf 10268876937) (lf 10268876937)) (node (lf 105565935583390) (lf 7674737322161552801800) (lf 105565935583390) (lf 105565935583390)) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 1335431) (lf 918836587893719098) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 126452293746742) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 8560036929110215540756) (lf 57730333745221) (lf 57730333745221)) (lf 1728691)) (node (node (lf 81000834017446539126980612) (lf 7084387477402337886232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1117004865827717196) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 828755800930730020) (lf 14027448523) (lf 14027448523)) (lf 3244303)) (node (node (lf 14161207443) (lf 112160655638556) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 7010438362724686807048) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104726) (lf 8560226095687728234544) (lf 135254830104726) (lf 135254830104726)) (lf 3244351)) (node (node (lf 837756402579759242) (lf 7527109346167288709164) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953559217) (lf 6493920523659648335884) (lf 12953559217) (lf 12953559217)) (lf 1605796) (lf 3252619))) (node (node (node (lf 4630618117) (lf 109960223506504) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 112162668904506) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 7674755343157132083220) (lf 128106595131529) (lf 128106595131529)) (lf 206716307046488)) (node (node (lf 385041) (lf 10201284632) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1035944470984310868) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1044925280483475492) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195163)) (node (node (lf 117108525703317) (lf 1116978477951549468) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276699) (lf 7231871349203642138632) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987383320) (lf 114361558040656) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260743)) (node (node (lf 10537312397) (lf 8486457131592242069548) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 7305604284502109274124) (lf 1613893) (lf 1613893)) (lf 128108608413863) (lf 3539325))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 1116994970625966138) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 792716003695263766) (lf 1679437) (lf 1679437)) (lf 14093884496544902398014)) (node (node (lf 1695879) (lf 94568469331996) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 16644030584) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 7305793449980110340134) (lf 1728595) (lf 1728595)) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 1116994970222805032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 882806691161735176) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755165) (lf 936856480538820676) (lf 6241755165) (lf 6241755165)) (lf 3178841)) (node (node (lf 12819095707) (lf 102260621656118) (lf 12819095707) (lf 12819095707)) (node (lf 13490495621) (lf 936849886958714892) (lf 13490495621) (lf 13490495621)) (lf 15638257865) (lf 1116976279532273688)))) (node (node (node (node (lf 548875) (lf 102263641554998) (lf 548875) (lf 548875)) (node (lf 1008893188419813520) (lf 116554273030198) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 44535120453701) (lf 828747003763834900) (lf 44535120453701) (lf 44535120453701)) (lf 1007735)) (node (node (lf 106507) (lf 7822194189957278826520) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8265060189303468556360) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 7231979445490303877146) (lf 114362968211596) (lf 114362968211596)) (lf 3211529)) (node (node (lf 1712273) (lf 864776896402423836) (lf 1712273) (lf 1712273)) (node (lf 483379) (lf 828743704423596040) (lf 483379) (lf 483379)) (node (lf 14295908500) (lf 1044936280431722544) (lf 14295908500) (lf 14295908500)) (lf 3522869)) (node (node (lf 1269787) (lf 15033172008) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7674755336560062316552) (lf 1581121) (lf 1581121)) (lf 141302345490641) (lf 3457383))) (node (node (node (lf 1597579) (lf 102263037575175) (lf 1597579) (lf 1597579)) (node (lf 801734203301724323) (lf 7379562422871689527354) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 48933703852041) (lf 855785094202769428) (lf 48933703852041) (lf 48933703852041)) (lf 8121147495)) (node (node (lf 112711552868493) (lf 105563317338136) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 126457528238156) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 792723700276658212) (lf 13893198023) (lf 13893198023)) (lf 3178773)) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 8559964864919107715080) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 891817192172601406) (lf 53332287332425) (lf 53332287332425)) (lf 3440961)) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559281) (lf 7305577262904345001996) (lf 17248559281) (lf 17248559281)) (lf 57731273482311) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1117009264881107028) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 954865384040333370) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044945627757707400) (lf 1044916484390453268) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905708339384)) (node (node (lf 647215) (lf 10201579544) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 15033172058) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 7305703377987562766374) (lf 123709085573325) (lf 123709085573325)) (lf 3375389)) (node (node (lf 7822122132367603810436) (lf 102258474139688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855787295844221082) (lf 6494019600652427411464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357961242) (lf 127555697705048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162443)) (node (node (lf 1302559) (lf 1008900880974168108) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 8781343810401557757964) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1108016365787996358) (lf 3441023))) (node (node (node (lf 1237127) (lf 1032203) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331929636) (lf 954868680159297600) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928551710789) (lf 855766398478565398) (lf 59928551710789) (lf 59928551710789)) (lf 17248821441)) (node (node (lf 7600842271574581133446) (lf 918820090991263772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1044912087619141644) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 891803991590617126) (lf 6107586579) (lf 6107586579)) (lf 3162411)) (node (node (lf 1253401) (lf 918844280247222312) (lf 1253401) (lf 1253401)) (node (lf 69823350956079) (lf 1044936277747367944) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701903) (lf 8560199086184591867974) (lf 69825498701903) (lf 69825498701903)) (lf 3359067)) (node (node (lf 14966841503) (lf 1116994970222805046) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 7674737324360576057356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040681643) (lf 864776894657298439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880117485712) (lf 116556688949302) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 57729796874311) (lf 6493992585651732906004) (lf 57729796874311) (lf 57729796874311)) (lf 1007699)) (node (node (lf 1155211) (lf 9150359763266782461976) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 13422510152) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 891797394520850458) (lf 6376005711) (lf 6376005711)) (lf 3326217)) (node (node (lf 1812111379) (lf 9150449837458353291292) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 7453151213295266594824) (lf 12550824083) (lf 12550824083)) (node (lf 14967005335) (lf 7305793455477668479024) (lf 14967005335) (lf 14967005335)) (lf 3473719)) (node (node (lf 50031738740763) (lf 837764092583657516) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575613) (lf 8781587002582412951560) (lf 12953575613) (lf 12953575613)) (lf 140752589668560) (lf 3260783))) (node (node (node (lf 7158066364012550996100) (lf 105559156588555) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766533) (lf 8486367067296275890234) (lf 2751766533) (lf 2751766533)) (node (lf 114912455614661) (lf 855765298966937620) (lf 114912455614661) (lf 114912455614661)) (lf 7986798647)) (node (node (lf 112711552966797) (lf 109961363914776) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 1008922871206723668) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1044936279626416164) (lf 16040714439) (lf 16040714439)) (lf 3162391)) (node (node (lf 5704458261) (lf 1116978477548650524) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 693629115311538184) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 891820490707484740) (lf 48933972287513) (lf 48933972287513)) (lf 3547567)) (node (node (lf 1279072873654468628) (lf 109962706092076) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5033746499) (lf 8191020978444014092300) (lf 5033746499) (lf 5033746499)) (lf 57731273252903) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1138778) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504774) (lf 102263037837370) (lf 126455515504774) (lf 126455515504774)) (node (lf 99739700883462732043010058) (lf 8191048005539336503318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007725)) (node (node (lf 1302673) (lf 900805692213231644) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1032282) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 891813892429758502) (lf 123709085556881) (lf 123709085556881)) (lf 3522845)) (node (node (lf 954848893111279748) (lf 442408) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953559227) (lf 7010555456314998652936) (lf 12953559227) (lf 12953559227)) (node (lf 6241869909) (lf 891817185730150462) (lf 6241869909) (lf 6241869909)) (lf 3178833)) (node (node (lf 4228112407) (lf 1008900882987483180) (lf 4228112407) (lf 4228112407)) (node (lf 13490495683) (lf 7674593209172499939340) (lf 13490495683) (lf 13490495683)) (lf 1108016365720617126) (lf 9060139019))) (node (node (node (lf 40134926082057) (lf 702645108377616408) (lf 40134926082057) (lf 40134926082057)) (node (lf 90067113590792198824411146) (lf 1008911876090445888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8560181045397803286550) (lf 44535388872717) (lf 44535388872717)) (lf 3195139)) (node (node (lf 5435957261) (lf 1116978477548355612) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 114361558327376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 8560226090190170095654) (lf 1728707) (lf 1728707)) (lf 3309867)) (node (node (lf 48929945329673) (lf 1117002666804314152) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705591) (lf 8560145008904202862600) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932668928030) (lf 1044943972181147718) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211615)) (node (node (lf 12953313433) (lf 105559156588598) (lf 12953313433) (lf 12953313433)) (node (lf 98531217785703672605851654) (lf 7674755338759085572108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15973564586) (lf 1116978478555529244))))) (node (node (node (node (node (lf 155653) (lf 126452897726504) (lf 155653) (lf 155653)) (node (lf 12953297041) (lf 918844280247222326) (lf 12953297041) (lf 12953297041)) (node (lf 13893181639) (lf 999876089399148556) (lf 13893181639) (lf 13893181639)) (lf 1648378493358686254)) (node (node (lf 79791760605869320014209030) (lf 9150287705672744402968) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102815948431523) (lf 1008911878103760960) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 7305649328194964455450) (lf 114912724082829) (lf 114912724082829)) (lf 3318163)) (node (node (lf 1187981) (lf 837755298638151708) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 7453115184498247565320) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 101166478983210) (lf 48933972254741) (lf 48933972254741)) (lf 3244337)) (node (node (lf 10268893321) (lf 112158642372648) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405471) (lf 882780299661443080) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 999913472794493008) (lf 1843297) (lf 1843297)) (lf 3408225))) (node (node (node (lf 1597573) (lf 864793392096739386) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 1117015860944044086) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 7305658332095684329492) (lf 48933703852101) (lf 48933703852101)) (lf 13651140118577370775602)) (node (node (lf 42334217805837) (lf 1008889885857595416) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 116561923440716) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 828753601907441700) (lf 6375989319) (lf 6375989319)) (lf 3326221)) (node (node (lf 14161191059) (lf 8265042150715703230492) (lf 14161191059) (lf 14161191059)) (node (lf 20669825044) (lf 6124994647185017716744) (lf 20669825044) (lf 20669825044)) (node (lf 16577519767) (lf 8560181059691454447664) (lf 16577519767) (lf 16577519767)) (lf 3506491)) (node (node (lf 102814874558611) (lf 11543167020) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559295) (lf 6051198665889813790732) (lf 17248559295) (lf 17248559295)) (lf 1900740) (lf 3359091))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8265042167208377647162) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 7674737328758622568468) (lf 128106595147913) (lf 128106595147913)) (lf 1693419988264484952)) (node (node (lf 139275) (lf 954846692342661144) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 123159530176596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 909817290588504100) (lf 53331750395977) (lf 53331750395977)) (lf 3326231)) (node (node (lf 86321931657363) (lf 126454307012636) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104749883086422042) (lf 738665111585325064) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691792317210304249880) (lf 999907981276201030) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162439)) (node (node (lf 10537361549) (lf 918828890439909420) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 6125012663782550487052) (lf 13624729795) (lf 13624729795)) (lf 131407277777095) (lf 3441021))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1035930177333149754) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980291) (lf 747680007421476886) (lf 13758980291) (lf 13758980291)) (lf 69826438225983)) (node (node (lf 1695883) (lf 10469310492) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1117015861346893920) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 1044936279760633894) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211559)) (node (node (lf 10256524826167014998022) (lf 102260621656104) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12684992669) (lf 8560081958509419560968) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 7674737355146901635140) (lf 6510321693) (lf 6510321693)) (lf 3424597)) (node (node (lf 1564831) (lf 864793387331960886) (lf 1564831) (lf 1564831)) (node (lf 13758963909) (lf 7674638245168773726220) (lf 13758963909) (lf 13758963909)) (lf 66527500509225) (lf 1035911486239457304)))) (node (node (node (node (lf 286727) (lf 8456044555) (lf 286727) (lf 286727)) (node (lf 15100747921) (lf 954875276826345526) (lf 15100747921) (lf 15100747921)) (node (lf 15503843527) (lf 828744804740546580) (lf 15503843527) (lf 15503843527)) (lf 16040911055)) (node (node (lf 900803497552822404) (lf 10200875032) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550791339) (lf 12885934144) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 792718202718519322) (lf 936861435992506508) (lf 936861435992506508)) (lf 3547567)) (node (node (lf 11879456905) (lf 837755301054070812) (lf 11879456905) (lf 11879456905)) (node (lf 105564995944592) (lf 6051198663690790535176) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544200349672429617172) (lf 855785096081817648) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3424565)) (node (node (lf 12416393365) (lf 116556688949288) (lf 12416393365) (lf 12416393365)) (node (lf 864796144299262110) (lf 891787498916200456) (lf 864796144299262110) (lf 864796144299262110)) (lf 1585320401457348696) (lf 3309923))) (node (node (node (lf 1597575) (lf 954865381221548043) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 16643981366) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 765693306419363860) (lf 48933166948361) (lf 48933166948361)) (lf 16510501042)) (node (node (lf 81000834017453136196747268) (lf 7822257240352062128152) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915728511147) (lf 112158642487372) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 7305676355290286866468) (lf 14027448519) (lf 14027448519)) (lf 3260687)) (node (node (lf 12013756563) (lf 954848888949997596) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 7305586267904576503816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254024700054) (lf 999895880608448560) (lf 135254024700054) (lf 135254024700054)) (lf 3350935)) (node (node (lf 837755303000948874) (lf 102266124582956) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953526449) (lf 828743704692031500) (lf 12953526449) (lf 12953526449)) (lf 15570862244) (lf 3375481))) (node (node (node (lf 2483200005) (lf 13690830859) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 954865381624414266) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 909808494495481876) (lf 128107132035209) (lf 128107132035209)) (lf 141303956185273)) (node (node (lf 647185) (lf 83571340165144) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 828755801064947750) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3244315)) (node (node (lf 117108257235077) (lf 837764092583575592) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 7305658325498614562824) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1044949475108126800) (lf 52232909905947) (lf 52232909905947)) (lf 3293511)) (node (node (lf 12684861589) (lf 116559775957036) (lf 12684861589) (lf 12684861589)) (node (lf 46734412161093) (lf 7453178237092054122508) (lf 46734412161093) (lf 46734412161093)) (lf 135805726941383) (lf 3359103))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 109964048269376) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 855785094336987158) (lf 44535388921925) (lf 44535388921925)) (lf 14093884496544365527102)) (node (node (lf 1433759) (lf 837755296490635292) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 101164197568520) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 7674728331454972461094) (lf 6107603027) (lf 6107603027)) (lf 3326247)) (node (node (lf 10268893331) (lf 102263037575208) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 891813890416492552) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 8560226106682844512324) (lf 1826911) (lf 1826911)) (lf 3227993)) (node (node (lf 14966579355) (lf 1008908577555300406) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 101164465717260) (lf 14295867589) (lf 14295867589)) (lf 136904835915977) (lf 83571944439832)))) (node (node (node (node (lf 286739) (lf 109960223064118) (lf 286739) (lf 286739)) (node (lf 1008911880251736216) (lf 1008922871206674486) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 48933166964805) (lf 7010456383720266088468) (lf 48933166964805) (lf 48933166964805)) (lf 974947)) (node (node (lf 221195) (lf 774702704831594520) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 112163608428616) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 7674701303260138422298) (lf 1695823) (lf 1695823)) (lf 3227913)) (node (node (lf 14027202705) (lf 8265006121918684200988) (lf 14027202705) (lf 14027202705)) (node (lf 417827) (lf 7010429355525432049672) (lf 417827) (lf 417827)) (node (lf 117112082825364) (lf 7305766433879904206896) (lf 117112082825364) (lf 117112082825364)) (lf 3359031)) (node (node (lf 50029859676187) (lf 15435874344) (lf 50029859676187) (lf 50029859676187)) (node (lf 175926223028272) (lf 909801897425715208) (lf 175926223028272) (lf 175926223028272)) (lf 15101321425) (lf 3342697))) (node (node (node (lf 1335443) (lf 102263642112058) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 7527136375461634375738) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 891813891221798932) (lf 57729796874249) (lf 57729796874249)) (lf 8121147447)) (node (node (lf 95118293049477) (lf 864774699795087384) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 136353133035596) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 855785095276511268) (lf 14966972619) (lf 14966972619)) (lf 3195157)) (node (node (lf 5704425491) (lf 954848891365916700) (lf 5704425491) (lf 5704425491)) (node (lf 136352328261784) (lf 7010456377123196321800) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526963769429) (lf 936853188446388286) (lf 66526963769429) (lf 66526963769429)) (lf 3473729)) (node (node (lf 51129237069845) (lf 864785694911365164) (lf 51129237069845) (lf 51129237069845)) (node (lf 1597507) (lf 7453151215494289850380) (lf 1597507) (lf 1597507)) (lf 61029942616135) (lf 3473785))) (node (node (node (lf 10000343173) (lf 116557293273172) (lf 10000343173) (lf 10000343173)) (node (lf 95668720124038) (lf 1008908577555562554) (lf 95668720124038) (lf 95668720124038)) (node (lf 1044949476249747592) (lf 1071938082557329428) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1040507)) (node (node (lf 81605370723245044590002182) (lf 85765531172892) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1117015860944044122) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 792724799788285990) (lf 123709085573321) (lf 123709085573321)) (lf 3391773)) (node (node (lf 954848893111279762) (lf 105557411676200) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 855787295844155546) (lf 7305676339897124077576) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357895706) (lf 130854232637528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195211)) (node (node (lf 2080595991) (lf 11543461932) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 828752500785184780) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1108016365787996326) (lf 3506559))) (node (node (node (lf 1368199) (lf 1138814) (lf 1368199) (lf 1368199)) (node (lf 10920940888539839889416) (lf 116561118134336) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 42336231399437) (lf 8191210135125922136086) (lf 42336231399437) (lf 42336231399437)) (lf 141303889002688)) (node (node (lf 1187857) (lf 954848888547098652) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 101166076616740) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745107) (lf 8560181054193896308774) (lf 1745107) (lf 1745107)) (lf 3195179)) (node (node (lf 13745439023113) (lf 954873077803057192) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 7305766411889671651336) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 936857580050448454) (lf 69825498701855) (lf 69825498701855)) (lf 3391835)) (node (node (lf 10671595673) (lf 102263037575222) (lf 10671595673) (lf 10671595673)) (node (lf 1630279) (lf 891789697939456012) (lf 1630279) (lf 1630279)) (lf 1949898) (lf 864776894657298443)))) (node (node (node (node (lf 1106053) (lf 442379) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 737334) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 7674584206371291693076) (lf 44535120453641) (lf 44535120453641)) (lf 1007667)) (node (node (lf 1269899) (lf 837753097467379736) (lf 1269899) (lf 1269899)) (node (lf 59926403964965) (lf 123158724870216) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449747535) (lf 909811793030365210) (lf 7449747535) (lf 7449747535)) (lf 3178765)) (node (node (lf 1812127763) (lf 864776898818342940) (lf 1812127763) (lf 1812127763)) (node (lf 102266595197074) (lf 7674512142180183867400) (lf 102266595197074) (lf 102266595197074)) (node (lf 14161600663) (lf 7674728336952530599984) (lf 14161600663) (lf 14161600663)) (lf 3522871)) (node (node (lf 85231410240267290920763402) (lf 864785690750533676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 999873890375893000) (lf 106115691389105) (lf 106115691389105)) (lf 6913024067) (lf 3285391))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 10773096719422698307588) (lf 105565599039546) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595147973) (lf 7305793440084505690132) (lf 128106595147973) (lf 128106595147973)) (lf 16712130791)) (node (node (lf 6346382602072256233604) (lf 8486421091800106762264) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580123812) (lf 14227816532) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 7305766427282834440228) (lf 16040845519) (lf 16040845519)) (lf 3211543)) (node (node (lf 1946329093) (lf 85770363420700) (lf 1946329093) (lf 1946329093)) (node (lf 34638576050203) (lf 6125057697579801018376) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 936856486981271620) (lf 66526426865689) (lf 66526426865689)) (lf 3178821)) (node (node (lf 1279072873654468620) (lf 9150485875051465343020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 6644392003) (lf 8559955859918876213260) (lf 6644392003) (lf 6644392003)) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 11074117765) (lf 9060728922) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175202411205714526218) (lf 7305649325995941199894) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 893021)) (node (node (lf 1433745) (lf 918820090991149084) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 136347898544218) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 909828290939273254) (lf 123709085524113) (lf 123709085524113)) (lf 3195173)) (node (node (lf 1237015) (lf 8456159272) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 7231916385199915925512) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 8560181067388035842110) (lf 6241869901) (lf 6241869901)) (lf 3211601)) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 747674509863337996) (lf 117111747289283) (lf 117111747289283)) (lf 1908841) (lf 83571943735320))) (node (node (node (lf 79790579942186610048679940) (lf 6862891440528599253016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994466657705893576714) (lf 12885639232) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132727140365) (lf 909809594007109654) (lf 51132727140365) (lf 51132727140365)) (lf 3227907)) (node (node (lf 3288473609) (lf 85770363125788) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 114357464399952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 999890383050309670) (lf 1728659) (lf 1728659)) (lf 3326251)) (node (node (lf 1261056275853262868) (lf 109959619084328) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823216672799) (lf 8781505937789120135176) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913288357382577569822) (lf 8560289158177139441734) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244383)) (node (node (lf 15100797081) (lf 1035933474257109046) (lf 15100797081) (lf 15100797081)) (node (lf 12027736542807803314182) (lf 909804096448970764) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7315497005) (lf 85770967695388))))) (node (node (node (node (node (lf 286725) (lf 126453166161960) (lf 286725) (lf 286725)) (node (lf 15100780689) (lf 109957203165238) (lf 15100780689) (lf 15100780689)) (node (lf 127007486189767) (lf 1044912086343942156) (lf 127007486189767) (lf 127007486189767)) (lf 1648386740299874350)) (node (node (lf 684626317392527492) (lf 702645113209454616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234467) (lf 126456722931776) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 828753601236353050) (lf 112713566560397) (lf 112713566560397)) (lf 3350935)) (node (node (lf 11879456909) (lf 8264979100320919928860) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 7674476113383164837896) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544200349672429731908) (lf 855777393594843178) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3309873)) (node (node (lf 12416393367) (lf 1008922871206674472) (lf 12416393367) (lf 12416393367)) (node (lf 864796144299262110) (lf 8560172030501967134728) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 1044949469739286608) (lf 53332690018385) (lf 53332690018385)) (lf 3440993))) (node (node (node (lf 1138823) (lf 864793392365174842) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 123153758814262) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 7674593213570546450452) (lf 57729796874309) (lf 57729796874309)) (lf 2023635)) (node (node (lf 80999653353768227677749252) (lf 10200989720) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 9150539935839179931724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 7305658340891777351716) (lf 7449731143) (lf 7449731143)) (lf 3162383)) (node (node (lf 10403111059) (lf 109961632350236) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 6493929528659879837704) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104774) (lf 909823887658270768) (lf 135254830104774) (lf 135254830104774)) (lf 3522875)) (node (node (lf 6862900449933387776138) (lf 94566456148012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557171377) (lf 6124985642184786214924) (lf 106115557171377) (lf 106115557171377)) (lf 1900708) (lf 3391859))) (node (node (node (lf 1409392645) (lf 13422911560) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 891794095985967124) (lf 128107132035269) (lf 128107132035269)) (lf 206716307161192)) (node (node (lf 139271) (lf 1008889885857890328) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 936838888352776228) (lf 53331750363153) (lf 53331750363153)) (lf 3522841)) (node (node (lf 117108257235091) (lf 136349911810076) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559963) (lf 828753600028393480) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900407449987481624) (lf 1071965575314260038) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3211591)) (node (node (lf 12684861595) (lf 954857685043019820) (lf 12684861595) (lf 12684861595)) (node (lf 14161600707) (lf 6272586616372495335436) (lf 14161600707) (lf 14161600707)) (lf 131407277777063) (lf 3473789))) (node (node (node (lf 1105927) (lf 15435874315) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 136351925076026) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198019) (lf 765694405930991638) (lf 13893198019) (lf 13893198019)) (lf 14093884496544902529118)) (node (node (lf 1302663) (lf 85770363011100) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 1071957877524906022) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227943)) (node (node (lf 10256632912558071889926) (lf 1008908577555300392) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864795044787617948) (lf 8781442887394336833544) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6241820749) (lf 891820484265033796) (lf 6241820749) (lf 6241820749)) (lf 3490133)) (node (node (lf 1826975) (lf 900822184887795766) (lf 1826975) (lf 1826975)) (node (lf 14295834821) (lf 792710506137124876) (lf 14295834821) (lf 14295834821)) (lf 1621353597059530792) (lf 10201653272)))) (node (node (node (node (lf 155659) (lf 954857684640038923) (lf 155659) (lf 155659)) (node (lf 15101075609) (lf 1008918473160097846) (lf 15101075609) (lf 15101075609)) (node (lf 8486430125394151096454) (lf 7010438369321756573716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911023)) (node (node (lf 900803498022609030) (lf 83571339755544) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12550758563) (lf 1116998269160849472) (lf 12550758563) (lf 12550758563)) (node (lf 114362968260748) (lf 855785094605422618) (lf 114362968260748) (lf 114362968260748)) (lf 3383707)) (node (node (lf 14026940553) (lf 7379562406379015110684) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 6124985639985762959368) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 936849889374634032) (lf 117112149942421) (lf 117112149942421)) (lf 3473717)) (node (node (lf 12416393353) (lf 737320) (lf 12416393353) (lf 12416393353)) (node (lf 105565935485086) (lf 8191246156226359771144) (lf 105565935485086) (lf 105565935485086)) (lf 1585320401457348688) (lf 3359079))) (node (node (node (lf 1204363) (lf 102260621656075) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 1032246) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 792714904183635988) (lf 57729259970569) (lf 57729259970569)) (lf 2023543)) (node (node (lf 95118293082253) (lf 837753102030815256) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 123158993305676) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 828759099465662500) (lf 14966989007) (lf 14966989007)) (lf 3293455)) (node (node (lf 14161240211) (lf 8265096193911231774748) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184537) (lf 7674521149379438624776) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830006422) (lf 1044931877553242160) (lf 135254830006422) (lf 135254830006422)) (lf 3375425)) (node (node (lf 837756402512576650) (lf 837764097147093036) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197695665) (lf 7010429357724455305228) (lf 141300197695665) (lf 141300197695665)) (lf 1892455) (lf 3408249))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 8265096210403906191418) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747652) (lf 936830092259754004) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 140754200477928)) (node (node (lf 647175) (lf 123155503644696) (lf 647175) (lf 647175)) (node (lf 7449485359) (lf 14228111444) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 828759099599880230) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277083)) (node (node (lf 117108525670533) (lf 954857684640038952) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 7674593206973476683784) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 1071971072872398928) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 12684861581) (lf 9150539918246993887276) (lf 12684861581) (lf 12684861581)) (node (lf 97926090784102505085681668) (lf 693631314334793740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407143297191) (lf 3383707))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 900825487046672448) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 936849887629803542) (lf 59928820162635) (lf 59928820162635)) (lf 17249018081)) (node (node (lf 1695903) (lf 864776894657511452) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 666609718919331852) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 882796792335859750) (lf 5704933443) (lf 5704933443)) (lf 3424553)) (node (node (lf 10671562903) (lf 12885426216) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 936849886690279432) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034767) (lf 1044942872669519940) (lf 53332690034767) (lf 53332690034767)) (lf 3277145)) (node (node (lf 12819095703) (lf 1035930175722176566) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 855760900920426508) (lf 13758931077) (lf 13758931077)) (lf 16712016073) (lf 83571339624459)))) (node (node (node (node (lf 548883) (lf 116557292929078) (lf 548883) (lf 548883)) (node (lf 1008911880251736208) (lf 1035944469373550646) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 40136939708425) (lf 693635712381304852) (lf 40136939708425) (lf 40136939708425)) (lf 974931)) (node (node (lf 352267) (lf 8264916047727113371672) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 855768597501820954) (lf 5436465227) (lf 5436465227)) (lf 3260681)) (node (node (lf 1204243) (lf 8486367050803601473564) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 7231790284410349322248) (lf 3959873587) (lf 3959873587)) (node (lf 14295793812) (lf 855780692129726512) (lf 14295793812) (lf 14295793812)) (lf 3408183)) (node (node (lf 50029725442067) (lf 16643981352) (lf 50029725442067) (lf 50029725442067)) (node (lf 21475369022) (lf 936823495189987336) (lf 21475369022) (lf 21475369022)) (lf 17248821471) (lf 3178861))) (node (node (node (lf 1597587) (lf 102263037575179) (lf 1597587) (lf 1597587)) (node (lf 2751766563) (lf 7822284280641524072506) (lf 2751766563) (lf 2751766563)) (node (lf 57730333745161) (lf 101165002588180) (lf 57730333745161) (lf 57730333745161)) (lf 8523800679)) (node (node (lf 112710479093893) (lf 7822320290746845429784) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 13691240524) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 936849888569327652) (lf 16040714443) (lf 16040714443)) (lf 3227925)) (node (node (lf 1946361877) (lf 1008892084881145884) (lf 1946361877) (lf 1946361877)) (node (lf 16644513944) (lf 7305604282303086018568) (lf 16644513944) (lf 16644513944)) (node (lf 53332287332377) (lf 104465953390654) (lf 53332287332377) (lf 53332287332377)) (lf 3506497)) (node (node (lf 51129237069837) (lf 7822320301741961707564) (lf 51129237069837) (lf 51129237069837)) (node (lf 4765294659) (lf 7674512144379207122956) (lf 4765294659) (lf 4765294659)) (lf 61029942616103) (lf 3506553))) (node (node (node (lf 11074084997) (lf 116556688949259) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 12482986042) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 7010456384819777716246) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1007707)) (node (node (lf 1187979) (lf 837755296490520604) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 15435874394) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 855785095410728998) (lf 123709085556937) (lf 123709085556937)) (lf 3440925)) (node (node (lf 954846693886673028) (lf 6040240168) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 846779546229620890) (lf 765686709349597192) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584816600607743361050) (lf 882809986475393086) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244363)) (node (node (lf 4228112411) (lf 123156845821996) (lf 4228112411) (lf 4228112411)) (node (lf 11953868503918762827780) (lf 828753600296828940) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1071984270166769830) (lf 3539327))) (node (node (node (lf 1630343) (lf 136348502573176) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331913224) (lf 9150539929242110165056) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 51132727140421) (lf 7674737329858134196246) (lf 51132727140421) (lf 51132727140421)) (lf 3162371)) (node (node (lf 1140957193) (lf 1008892084880850972) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 101166210834470) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 909818390100131878) (lf 14295916739) (lf 14295916739)) (lf 3244331)) (node (node (lf 48929945346069) (lf 1008916274136809512) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576148527) (lf 7674701293364533772296) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 8560226107782356140102) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440987)) (node (node (lf 12953313437) (lf 900825483422728246) (lf 12953313437) (lf 12953313437)) (node (lf 56630151028807) (lf 8191246158425383026700) (lf 56630151028807) (lf 56630151028807)) (lf 1949866) (lf 10470088732)))) (node (node (node (node (lf 1138821) (lf 136348502523958) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 136347495645238) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745223) (lf 6494001592850987663380) (lf 57730333745223) (lf 57730333745223)) (lf 811091)) (node (node (lf 1400971) (lf 864774695634255896) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 126457259802696) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 936833390794637338) (lf 5302214727) (lf 5302214727)) (lf 3195149)) (node (node (lf 10134659219) (lf 7527172387765978988572) (lf 10134659219) (lf 10134659219)) (node (lf 20669939748) (lf 666607517547266056) (lf 20669939748) (lf 20669939748)) (node (lf 16577716423) (lf 882802289893998640) (lf 16577716423) (lf 16577716423)) (lf 3359035)) (node (node (lf 85232590831888008332066826) (lf 900814488306368556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575609) (lf 1044909887320686600) (lf 12953575609) (lf 12953575609)) (lf 6913024035) (lf 3309935))) (node (node (node (lf 872488965) (lf 12885426187) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 9150449853951027707962) (lf 11611185315) (lf 11611185315)) (node (lf 110514274869385) (lf 7453367392674450538516) (lf 110514274869385) (lf 110514274869385)) (lf 2040055)) (node (node (lf 7526974222789667537028) (lf 954846689926742040) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 1117009263874228308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 855774095059959844) (lf 1712209) (lf 1712209)) (lf 3227927)) (node (node (lf 5704491029) (lf 123155772080156) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957909034) (lf 828752500516749320) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769417) (lf 107764488273988) (lf 66526963769417) (lf 66526963769417)) (lf 3195205)) (node (node (lf 10478164980977407000588) (lf 7822338316140471222316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13356277955) (lf 8781316788803793485836) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3375485))) (node (node (node (lf 13221601413) (lf 8456454155) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 9150593969139103825978) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500821782538) (lf 738672808166719510) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 208915397443676)) (node (node (lf 1695889) (lf 954848888546983964) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 936849888703545382) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227941)) (node (node (lf 30238650343447) (lf 864793387331960872) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 7305703361494888349704) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 909831584239665214) (lf 6241869853) (lf 6241869853)) (lf 3244369)) (node (node (lf 6375858207) (lf 136350985551916) (lf 6375858207) (lf 6375858207)) (node (lf 13758931139) (lf 828755799320117260) (lf 13758931139) (lf 13758931139)) (lf 66527500755017) (lf 900803497418096664))) (node (node (node (lf 79791760533807327459983364) (lf 7822122132363240767512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 1116998268757950528) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162573) (lf 936831191771381782) (lf 59928820162573) (lf 59928820162573)) (lf 3252619)) (node (node (lf 5435957257) (lf 7084387479601361141788) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 5460866824533992112136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1044926379995103270) (lf 1744981) (lf 1744981)) (lf 3457325)) (node (node (lf 10268893333) (lf 954875276826345512) (lf 10268893333) (lf 10268893333)) (node (lf 96111964126363120197550110) (lf 7305793433487435923464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 936859779073704010) (lf 15101321423) (lf 15101321423)) (lf 3277151)) (node (node (lf 10537345169) (lf 12885426230) (lf 10537345169) (lf 10537345169)) (node (lf 12027736546106405347334) (lf 8781559983183671934988) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 200118431744044) (lf 3624206347))))))
set_option maxRecDepth 524288 in
private def p29238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2746cea30e0939960348045085e01fa375c0691d1a1e04375824d002a001c7324e8d80d21a643618e8c9d0f3a1c1284eed81b603b41854eeb8d7e1b32736c01b01aa39b433d46fb8f021bea774c0f109cd1d063d587409dcf08a41604ee5823e3a923a7c72d0e9d3b8e1ce830a8dc71b8c06a4ee180ba0ac476fc22904851aa635480d49cdf0cf406a8e6f0339370606a84cf1b821a9a76ecec707313b6e03480f7014e01fc76ccea30d413b5e08e816284f70cf413d4e4b80ea392a76ac09704f53b4e13986f10f693b4617c83989d9f0db41ca47218f861c8237cc79d0df13b0e0838ec29d9b04441854ecb8ec21cb43524ec985be0c2a74ec09b020e0adc74e4ec78f621cca342c6850ec13b162c184b90a593b0e15b830884ab0b7c12a4ec18c8e3afe32f87af0f861f0275ec70f0de31e8c378468b8d161d9a725c2df1c953aee31886469d731f443bac7c30ee93ade709825f063d3ad631a86470652099c1ca4e338ada14aa38fce330e3d1ec63d987b09d671abc06a47638f861d8a758c313064138d671a871e9d5f0c4c18f4ead862e0dec1a04e51820a39423e6c7cf0f9a38f235ac6b50f7a1a4a755c10b030a021a754c4b101e53a9e0f583908d0f040c3434ea580e607bc0b846f38f761bca373c7ab0dcd3a8e3d586949d3f01b41328e9e82cb01ac0b24e8380d63a0a750c7cf0e3d1c0e71d86468deb1bd438182fc9beb01546fa4e9f808201f234fc7bd0d3d367672a82fc8f4b189432f8d9d0f491a3e34787cd1c513a7602e80bc9d23025c03682231d2209f43728e9b8f7a1bd2743ce870dcd3a060368e908dc71a9c3dd869c8d0f026c02980bc8d0b035434386b08cf31b8c37586790d0a1a443a68e808e931aac06a467f81aa1a9c35586790cfe1a443a48e819d02020274cc7ab0e913a5e2c185269d2b1bac3c0874c9d271c1c17e4e918446093a747c3bb08013a3603e800502c5374602b8dd08e071ef43814e8b81423a2625580f29d0b3a1406a46bf8f561afa743c7ab0d553a163568df102c53a0e06a86ab0cfe1afc0b542ff81aa1abc17f87078d0a1c1a740c00907f539fe113805d0485394604d81cb1ca11aee3dd86ba9cd701ac7354e7d82e6021a729c07d01aa394c3484e7b80ea095273cc2e70721398673086e29cef1eec3714e7580e2021a365c7bd0d9539ce3dd87449ce30354355867f0e920fe2737c6cb1cdb1ef435441ab813a06aa735c11d1cd30354355867f0d7e0592733c11f02e11b06360879d0dd139960b1807d1cc71aec730c7bb0d21397e3de86b49cbb1a143754e5b8dd6035434286ae9cb3088c1264e5785f6395606a87011ca71eec3534e5180b602f2727c0db01ba0e42726c07505d6392e1138254811b01c40464e499b2a19126d8c0250072090a6cbc0591b611efe3df865e835f02740d7438b8c62365a1c4c38b01da0e2238ec3e30a211a36346871c9c4b389438f4e47845e18b2722c5ed0c9d390e3b386490d171a2c3db4e418aca1632058c0b1092538fe0cc81ba9c7b18c47144e3b8f5e1c2e3e1870a8d131ec43448733072938e63c4868b0e6e0e5a71bcde9007538d6347872e8cd718e43354e338d1e38c639783969c5f0e5c1958e2d8e5e1c563e787148f0b1d8c3e187849c5713d40a585129c531954335470d8e1a0e5c34487329c4f1f34712c7cf0e11388e1908deb8cbe37ac3864e218622092419447a98f52189270fc6d70ecb1ecc3b247738ee61f3c3694e1d8ef21e2c3924e1b8f9e1dca70cc6890e320caa70bc6d71c2b1ecc386467785ce0a42279c4ed09e60f3c00d873d0f7619da3c3c58b09d31ec43d9878689bf137c06f84e89c2718e41b883289c23008401b83f29c1f08ac11483569c1b148428c81309c1701c408680869c13048c0a8452f878a14ba703ca630bc225a2702ce05172e106c5c64e059bf22e6420f8b8a9c070bf4700c6e30f761c026ffc35d06ad37f606d80df0b05194e31f86528e531eec3944dfb86c2198a6fcc43108322e426fbc0770c82103a6fac0710216062c044400180120014000849908320fe40b28df38e9637c63ce86c09bdf103c2e4862c9bdb079c2c14deb8f661f126f4c22b0c59379e31f864e9bcb277c6f1c35d14cd378608581e3030a08426efc4bd01e5377631e86529bb715c42c74dd98216078c0c282129baf042c038818f010d37560c6815a9ba705fc08f8152843703640738216842b086c06d8214936726cc1ae8a3e9ba301c4226808a9b9f165425784e69b9b0c2c6e5c0ed042d3726038810d0115371e038844b0115371608883ad0615370e26487451b831eec3ad4dbf85c61842297c0a1096611a2294c52f0c4e14a26dec5990cc536ee2c986629b73079c10882131b6f19cc3314db58a5614a43208db29b5302841e08da89b6712b403b843b077e103a6d3c4ad1b4d36c6038810f0892022a6d7c1e70b2a12bc2c14dad80e212b4221840e9b5701c40878449011136a624184ab08d1369e22184e69b4b197c1ca87c10f861cc26d1c6350a8219226d0c3650cc5367e1b186629b3b1f3c3df47c7845a0a42154c2a90cbe1bfc3d187c69b37173c12e4d998ab2154a26ec4d509ba03ca6cbc6470cd236563d68d938f9e1f326c8c12f0351363e2f2853f0c95363631a864889f313dc27c803a9b17196418b836b067d097611682e504b9) (ReplayFast.packedGroup 6 0x39841264fb5822a0c2a7d9c43d081d2ffe24e8bfe9f6301cc0f780f2874f0e9c3314faf807e10a423d8fad80fe3eae76c80a88307047c0c1815083e307c40b84f6985a2088c04b806d1d661bec7b44fa982fe0842798c0731e613e9e23580a89f4b0e847d1c2e11d993e8616a87489f3f165410b4f9d8572198a364c33d05a61b243798f9d002a09fa7cec33d03ae06727cdc39d05c20c2a7ccc38501e53e5e17081f31e45377e0f98dde8e3b13d438e4f95876e0fe27a2c1ef00e63d127c9c5670cbd3e4625e8f749f1f0b2c2db86049bbf0bbc6ef4f8d86260cfa7c5c47b01513e263488f878d763d627c2c31f0e161cc41ca4f8382ca37c43404f81895a13826f7c1051bdd3dfe15d86629efb0efc1f94f798ea61ac4348874f1ef13dee21980849ef3020400483f89eef093c376874f07f93bee3a98efa9eeb0bbc3084f738a0a050a7b8ce0f04853dbe0c683309edb075408e8dd49ed7088c3798f6984fe0cec1c34f679db602127b2cea301013d8e25d8f61877e103a780c0fd08663c027afc0571ce937e66fc86f69ebb0edc1fd4f5b823e05c27acc1d5023a05927abc2ef1eab12ec0794f5386760e4c1c34f51821212240604f4f8d7e05927a6c39f06611bd616482210dea09f2794c65f0e720e5a1e1c3c30c593c9e0ec87529e1319341994f01893a132a779c2ef071d3b6e3488ead8d76059274ac3291d231c543844e8f82163a1e0c580551ce9396e2228f2e9c0b1ba46f8816a9bf31b9c72c4def9b7a139a6eac6bf02d5373674a83fa9b3304740b546e381261b8a3d3c06d0f4d13ce0368e8689e313c427947cf80ee37ba3e5c0991de519e6037867884f7025c13d47c981fe3c222bec4a90af91f162508e8e8f87024c76d438b8caa0e2a3e0c5dd1c091ef60888dcc8f7701dc79447b380ee3c9a3d5c0931e011ea61688e908f471964756466b8caa19aa3d0c4331bf11e7e0308dd4810301a4040407d80d201f2041c069010501fe034807e810b01a404245558cae15522a8c6570aa1067604a819c849b01b412640ab812602aa056c093015909f604b827c833f02540cf41a1812a06821fec06f07f90fee03783fa814f024c053445d813211721fcc06f07f11006037840087ff01bc1ff425380da094a127c06d049d0946036825082d701ac0b5416780d6059a0b4c06b02d1058e035816288b7026422d445f8132117a054c093015109fe04b827e88c3026423046678caa199a19fc659067d155e32b85568aa7195c2a947958cae36621a2c65906890d0e32c8342868319641a046698caa19a2336c6550cd9021e03980868f231ecc3d4478d8f661e423a8c7b30ea11c663d987188ddf1ecc377478b8f861e3236ac7c30da919f63d5867c8edb1eac3b646df8f561b7a35bc7ab0d6d1d4e3dd8e5a8e771eec3a947398e761ce2393c73b0e4d1c4e39d87128db71cec36d46c78e761b1a3c4c78b0f111de63c587788ecf1e2c3b346d98f161b623c9c7a30f251e3e3e7878e8e5b1cb43d047838e5a1e523c0c72d0f051dc639687708ec31cb43b047438e5a1d0a2d0c7810b411e763c0879e8dc31e04370477f8f3a1dfa3b7c79d0edd19ee3de867a8e7f1ef439f46dd8f7a1b7232fc7cb0cbd1e5e3e4865e8f1b1f0432f46838f8a197a2ffc7970bfd16863c685a080371a0c00d46818d02006a33ec67d003519ee33d801a9cb301b472c4f4b8206014c73a425580ea0952755c0711d553d2631e8e449e8f18fc3284677813e19da704c0611c11369e0878da69b9f044c6e74469814211a2061c09b0185030604d80c09b3701d46cd425980ea096212bc07504ad096e03a825a8523027c14847c7813e1f1a207c077081d05c60398170811301c4044408f80e2023a05fc09b017d02f604d80bc811701c40454d91813a36420d4c09d0351069e04e81a6835b02740d64dc980ae37226e8c10f1ba1097603a825c9e8b0bbc7544f4380e6014c7554f4180e6078c0c381709ccf078c039817f1ccd3cfe33a86628d2b1a543d5870506011bfe3d186fe9d3f03f474f4f3d84263cec1084f2580e6078c7924f1d80e6078c0c28f1c9e7719cc6fd4f3984be0bf276bc2931ca139f6029810300e239f237cc1d700da0c9c76b46cf8df21b3a79bc11309c51d6639687589c17015c705408780aa021a364c7bb0d913cd61138f3385da39ea798c1e301e51ab60b7852c81ab0354356879d0efe15da6d5c0591b553cbe038805701153cb635680d49e57015c6eb4f29888a022a793c115095a03ca792c18502e13c8e08a8f21895e03ca371c6e301553c7e476837111fd3c760b880211d55021e0c080869e370b8c18547458e8a1eec39e83d09e33025c7414f179ce61a4278ac46b09c53c4e31887029e2312f42984e879d0e035272cc2d11cb11d563de87549e1f027c16e80f28d4f01a406a86a70f761a4404080070f4d3c363ad84ce9e1701d416f80f29e1310a42644f0781be03c41844f05820a03ca781c11101e51bae19386ea9e0300fc05546af81aa1abc3c0879f0c113bfe06f830a9de703f424f8ef29dfb125c03483bb083a0fea355c6ab01a93bee3ad84ca8d571aac75180808d631ac406a457d8cca15f277cc0db1def03b41844ef59d461d7a779c271084619fe034867e9cb71a9c06a47a79cb6093a312c7c30f4e1892778c36d12a53bbe03482610086)) (q (ReplayFast.packedGroup 6 0x11403f913d87a244ee39f8692987b10742148c3ca2732c642098b16a26f1a4473983f89fbb3f74054424b9dde1a4412587529f0b0c447c2513580ee01d40388b4d2267329c1358cd2a26301dc03a8071083210cc5a6512f84be09845b1512d9d1a0bf2895c0e700ee01cc63f8d75064e16f46b08ef31b1144a659381771621449e31f912580ee01cc891c4f50a5920162de825f1009448639f83cea23f300c07580e70b0538167028252a23b00a400e8156a23708641b18212a2330dc43359117872a445639c87d6a2271c2c190511181d203641854c3198622c441348c1ea21f425c758510d84ca0984657510b80321002884c2650fb9441e02284170f85441603b80750bb1440e07580d909cd440673a90ff804639ea87ec6970e9610741fc800900fd19e633c824e9c5f07540eb8e2ea1f70d741a950f9876e10541fc50f7843e43d616c824ea1e714440ab50f189923d967b2875ea1df014c0818088a1db1d043ab50eb8976103a874c5cb20e5439e24390e5878211a2871c35f0cc543862a781a09b3307546cc50df80d6077475950dd820a071405e50db85a2094a86cc1db02d5435e081808aa1ab09f437e872d0c09434e1f880610b551dce03a8257006203ca0dec773037943461ad8662a19f0154046509b8c2e186484d50cd83ca40ea807c5a70b4a019480750cb850617da864c463091d431e01d84f90a2605240a38210a18b15642b88550a1870d9405d82c0a1830f6c1f5803aa17f0dc41cb50bd80be030a85dcb4719b2105c66d50b988121762730ce61010142de2f585a497bf0a7c5ef50b58c0219a2859c7af0e163ac2858c321215f1c4c3dc8648a15b0c4409b8320a1570c4419046af89461aba1c5c37b071542a61078336a14f1ebc3858eaea14b0d8c80e50a38a6e42862768508a13f0544804509da13a05e41938c28a13b2c540bc8c3aa137142484cc321212f1c4c3b45095803e00c412150938582038c06b830aa123422c32345a18cb21e2a00dc5a10035423e61d81b317dd423639087169c3338643e9508b8d1a1ee2844c4e7091d421e1898e22a10b15c42a95083807e01fc76c87aaa10318d418b836b1c5d41fe050809f0bf13ff67fe86828f2f1e5c283507d8c7e19c4328507b986e32440d98beca0f3017c06050778e161e2c1528324846308c43165075812e0b247595073844e095a809d01306ca02fa7d9c3bf1f650c1608883ad060941c625183bb0b7a1002837c5bd07fd41b604c84a10ea541ae1388ce4a0d30b5c0ef8748a0cf05e40b4457b8b0e15ea832c1eb069a069a831c6370cd14186088905f83ca03ca82ec11120b7079c07950599a7e10a46a5505785ba0c2282ac4ad09c5414e16e82ab20a308a4148504f82163d7a3e6c7cd0f59300e0398c02a09b11c42368bb0a0972ee40bc8ba0a09305d40bd8c6aa08f19bc31f83310ca1300e03b852897ff044c0828bb696fb2df41ff4bfb97fe300c2518bfaa08b153c22d4bff892e2ffa821c06102ad41062e78256833b075408e819ca07f3bd426540a79db2029a7d3c0f7007e3e7c2ca84e103623e9a81ec0ff092e39a27b9c04f1ee540ee04f82e701e540e607f843300fd40de21690358a0a151235ac42d0a0a1ad403f5033823204745d146b58d6a050a818c1e5071d40be3988396a05b079406e838e9cd301ac7344f4f823206cc0ea8f4f0d9a0672815c065007502ce181836101660b02814c2c904420a5413e5027894e16d41fd5015896640527fbc1eb069a3fda33bc34d0ced40961b4827906a10c3608380c0860f0c3406e8306a0473854399502186f636346ca8e28a03f092466b501d8ce2198a0adc121034d05560ad802102a9406e2f78de6a0330f2c283501785ce0e3a80ac3c5081d404e08480c0a023017c243900f87820fca3cbc7670f2d3ade18883711d6e0e522c6c5710ab216321a1c36d068540361f68514a01719cc2cd432b86220dc4195500989ea144a803c3ed0b5540163918e151d61400e2b88554a003025404c8fe109da3ffe3bb8ffd8eca14221a2c62306893fee31886489ff30f942494ff785ce0e327facff506413f8e2b28fe29feb18643244ff386ba198a7f0c55b1fc13b1e763839683f3081c0fc80f29fe304fc0df4fef9d421b4a7f6c2890bed3fae32f86130c913fa614483509fcf0c4c1a24fe59d7e19227f1c095012606f27f0c4ed0aad3a9e173834d1d4d3f7e036874d1d3239743a48011049d3c1604c84a30ea5326604d8f0498eb00841214c5b80be02fa62bcc5703aa31d262bcc5b18ae077464c4c5b83b6075c0ef8c5a9f3f044c7cf4c7583b2075c63a4fdd8d3e1d1a7edc3fb16fb3c5c0404b6796fa2d6c16d8b669e43079c0898f208f8b01ac3e28df302d53f6602280fd04e210bc0404b7d859e0b345be4fd780a602fa7eac1271e493f4e0f48127034d3f460868dc780b2371a0b1c1db064e058a7e7c12103c2070c0d34fcd81f6012c23d80aa8deb0a5437a4df985a2088c19e83271bf13f2e08a83089f9317343164fc785c20e3a7e2c1e302e10f1e1e3862c9cdf025c1698e6e9cc3398412746f9864e1be4360824c9f870b841ce8fb49f833f041d5c3b30756198a7e0c1cf1b7a0c2c18680f1017613927dfc4ad081d3ef627a85109f53072c7d44df99bf209fa7ddc2e102220e841824fb989da15427dbc21f1dde) (ReplayFast.packedGroup 6 0x12641a48b7900ce03a41c7434980e201d41a48b5080cf01d40388b5100ce0eb41cf8b6316f20b2c080832703b61f6c74241cf80e205cc03a8b510dba039c06c81cf04320e7c5bc8349864e206a0e7c6dd039e0ec41d48662839f104405680710b2605cc33b8b9701ce036410881cf0692198a0e7c1b1093201c408c80e901ce019c01581cf038e0d941af8b0916760a4407d81d516ae39bc1c38b788dbb35a48ae467b82320592270c1dd02c902b6056807709c210448af8677a2b2440a270c0ad0b2604cc208807700e600b400e83a716aa13848248d23086610dc6908d2517b201dc6c28be301ee01d4669846b0cee1a4c77785a3196119de07b807700e631a403a8cd3008200a434f80a90156168c0d881b30cf632c4645829b1606340c7db9065064e3452270c41116aa164c056804100ee036400e8bc102ea19dc2708d85183a099474f86930dba168c590821f047a0a4c05e81cf0cc62cde1d88f0889c301dc20880eb01b2007459b8b1909c2404c6de4677978204640ba80fd082203ac07380d900ee01d4033867716322fc46d48b8f086e33d46b982cb1d3e1a4434986bb0d3e058c6ae839f1f4e31746be4b8f82ea03f407580e701b201dc03a806719e62e3c6b882cb1d3e0e7c34886930d3e3e9c62e8d7897e32fe421b8bf48cef2f040ba83a70082104403b8677183a099474f86930dba168c5908bf117e610cc5fa4bf1843e0a7c11e4677826600b400e867717b340241f946778cee168c33d4677890611ac0ba80fd008201f434886930d761a7c2d18bd9059619dc6e78bf08cef01dc01580a9015606cc8ba8293052e32f4642867719592fc603b806717ee2fc462ec1dd20d92f0607e804100ee104403a807318c631e4132843302f610dc63b807d18f61a4c34f8d851782329c23580ab053e168c62e4d8581d6036400e8def0912404a65ec07700e6317465e811902c52d56056807716aa35a68ac914a971f03f403b807500e631e46798d5b17130994165916696ab2d54219842d1ac92d566b384291ae92d4e0ed9150966f2c642448d68965b073c3314b0380ee00a416582d705a234548328d028cf7361403b9135060b098465840ad80ee01c42c98b6d015a2e3210dc097044619ea056c07100ee01cc596841102ee460427f850516fe0c1405686630762086c1a4c597180502b6038807700e62cb408c8075169a039c01483a922fa059435e8e9b015a2cdc0d3917b06760d245ba8b5505ae088c13f40ad80e201dc0398b2d0232059435e869f005a00741f9846b00ea2d3406c8095015a2c0c8088489017a2e245c582b30572125c5af8b53020239aa056c0471e9e06cc056833b05260d9a182c411230213fc016801d00ee01c42828b7f07e611ac0398b2d02ee046409980e9036243745818047171e2cdc0e881d506ca059435e869f015203e41824b8f838e198c8b4807700e22e3c2cb911ea1bb1044016801d07e601d403b8071169a01cc5969011091202ec5c48b8b0132125c1d38b5f0596040473481d521ba2cda8c0c1332012213a182c30516bd45fe02381b3028545ee073802922f545f6038807700e62cb4073802903b607545ba8b3722f7071c1a381a6a2f301dc03a91778c8217625a9c2cb05a22d4a298c6410a6145d614f80aaa2e715dc1d7c7810d890e9e88883af074d1a1634284cc8d171a2c325517181ce00a40d7835f035145be3898324a2db18ac3148530a2d745ac5b6842d1a7545ae210841516d5164e2c991698ada300a8b2c6471c760c828b0c0fd04ca0b2c3a98e690d22001403e515d80ee45748afd15f084210746a5515f9a8635ee2198d409a8b01dc03888030f82351420c8b989ad335ec6b384371ad135ee216842f1af5200e21088029a8b01dc03887c1173d200e20e84231b0d1f76014801d06ca05422c9d1650fba108420e8803223e164c8ad915f1a95330611187a68b27164c33147dd9006447c8b2859300ee01cc6a28b19183a458421684331aca350463b85a302f233040c687dca2c301dc8b08d429a8b200c88f91650b2a3512740c2d11d01329e07580d909c52f666c280fd00ee01d46538bd900860a7c3d58ed900f936161798265226935162c9807722c235122c9c593083a10842cb85991b09164e03b91691a86351421985931a8145a633786730665459e0ed86eaa2cb447c401915b22ba300c2cb9160a2c71f3475d51618cc6457e0c68029003a07340a8515d80ee01c45b68b7108322dba8add11f22b316546015155853e3672898c6e7049d2e4e38190aa960f2e4c23a8b06a143156c85050afa15e3ac26bbc619064133c63d78c498e1642aa60ec07700ea33cc8988cf09643330c2198cc096332c6421984351af52c666ba84371aed200e401807700e22c645908c450866311a590c077100631242ca914a90072c84211842118a62c848aa841122b2440c20b841d1882200c2d18c1c900701d46138261100545665908421083a31442ca8c4e964301c4590915b0822440c8ac515b80e216548accb1f08322c728abc74b1d3237c43a4800f02c945562c2911ea2a71c3c3788274a2a30b5c375512ba256093a8a7c641224945363858324a2971044881500d89ea40328a4c6310ccd1f7613087dca28f02ec249514586da38f28a1c1d51cd545063d7870b063d42ce859864a9fb700640038fdaa27f))) (q (q (ReplayFast.packedGroup 6 0x156455e4c698c7e31a2799cf33107147d62048454a3e70c447114fe58c2e3f928d8c53d236147c620488389c8718d472183488f0f1e1c324479589da1e52842c1d1020a03027f5c02300720fca30ecfeb0e26187418f4fd789da421205bc0b71fad47be1888635065147b67338db4a3d70be41ca50898136028406b80e521111f7e03387de804f027401391e2a147158485151e9a3ba0d42015c02b04660a2c07940b1822602c28f3c63123cb18d43198a2aa3c70d4c1aa809f23b9478604e809f06a9477e06b80e10431477618c831b007540f604c903c9fd71ee47f5461d8c3a18647f251db8922042427351d98c6242c28ebc71d09cd47562628a9a8c47188c2a951d3898a26ea88bd1170cd1474611c831ea39f08e48d351cd8e620e628e0d1c10381472e01d83190c59472614f8324a1eb0fb4288500189ea43d2309d0010c26187485851c787da3ef28e2c05b0179470e878864aa3831b5c36d8e150cbe46fe30e8320a37b15940dd51bb826e4672558d1bb0aba156455851bb95aa158c5554941a3762b542af8940a37715642b2893aa373244c2ac8914a36f04cc85550019fca1a0c30c900095770e5c88a866a91c715ac471492f957615642af892e95772aec2b2892c8d131a2432351b586e23e128d9c3c90a4d24de2b4855b0ac224da8d8c13b226546be08280bc9c7f043471f51ada13214328d5c0ed042145068a08d8c8d8f195432f417d8ed21b1c0be51a98c82102429340c380ba030a8d3c311063d45be8b7865ea34b12dc07951a380ba02fa8d0c2f30579467e29a9133a13644ca8cec371220538ee71d86448c371c4438987670cbe186c285519b8c46142a8cccdff232f0d440f581a8a2830c448a051958c8218b28c9ce670a5146468788648a2130c3c884518f81de0e3a8c6c6171c51462e1b0901c9093019c424518986e241828c3c1eb07194616087808aa3070c4419144d989b203ca8c0c13b064145fe3378662a2fb13ec01d517b85e60e6276ecedd0c9145d631c83710cd145a60fa80f28bb719042ed51679c4a3e328afc659210d3c4e7898eb0a2bb08a42d35013a0261f4a8adc5350a722a728acce270cd145361f290b6a2970f2c2d2513583d2049c0d451338c923d3e3d7870b0ec63d3a895c11309cd44268a0864aa2071c348554fb78caa3eda6bbc78b0d061ebc70a8d770c8d44062f485d2a1fb17a42d250f58c7e149a2e9c63d0ba5221e09f813b110d43c68a687aea18b13b486250e180760c6c3e0c4fd0c591e863e087a0a1bb42ac81183989df7040477d50dba0b22dc286bce150eed428e29a850ca11f3f9c7128eae8f9b1f34324506f89ae166a834c3e50b5533c66788d8ca0c33b1c6c6504987de408612085aaa0271ec475d5003928e04fc56650019c2a0c827edc1e101e53f5e1f784929f6f1e2c3d78eba9f5f18fc3164fa985ba0c2a7d3ce1706493e7e09081589f17078410b4f4f8a12188e31183209d7f3afc3254f0981fe43c2777c63920413a9607f90fc9cdf04041804e6d80da41a22bdc49b0af51f160ee87c49cd7046c8bf4e49809245d210dc06d043538fe16f91009bdf156c8514ddb83b243826e0c4a720dd365607d8f8a9b0b045482a4d7d85c241826bcc559200535ce07d8fae84f70b4c13d457d83be15f23e1c03f0f8535c62ac8dda88b7125c22d4b2183da2c826b4c1ed035135761718dc49a8b0bb48204d2186e219aa68ac1f31de5340e2ad9000997b079c7cf4cb1821a1eea3d5c0f70f5532b63378f46994f014c86b4c8b865e41f23e3c2e50f8d32162de867898f7025404b8fe698f312f463bc2e901e531a62f4864e98c7089c73d4c5d85be096a60ec22704b12fe623485f897ef03f433ccfdb0cf12fd611190da97e701840ac4803a11e325a3e0c8030f812c66086830a8f43200c5cc87a1173d200e4018b18814f00fc0534bf18d8205a25f1c21f05ae0932081c1031fad056e0f6815a978303ec24e86e29737157c71f4b8f8c623924333445b877211b422d4b5587220e3c1ad83569673171487540a781ee029c03e4305a26609941824b2f83c604147d44b21896a160a581c1271d49214e23285f4907319042e9480585120af23fdc2cd020237023f5c42508f6012c07d8499076e43e43a38e990e7e1d7c1e7853709911f6e04a811d03aa39b237cc3b709323f3435086dd9d320fe233bc05908960222056c5bd21e9019e0398411015a019c33b8421083a31fc881807300ce02b433b8421083a31fc8b48595190119de0398071166210648ad8b2e8b271a8436f823c874f071405f4373838a06a21a4c55b09da141a0e7c6671b2a1922075c1332011019e2c980ad00ea019c2108417083a05d488f915b1a8a33e46b580eb041e444469480fd1d3e099416586911cee168c6638fb7043e44aa075c0ad00ce1074210915b0b261b7407583a71a5103ae03a8cf902ea4422033d11f015a019c20a841900e2456c5c18d450b2605dc36e81cf069201d40388b4f01d603a42d18b430bd237143088b61100a2e6a1a4c1330fd6080c80487fb027e214a0e7c0ad00ce105420c807122b62e0c03a8b4f1a8a164c0bb841f0266039c03b8073005214e429490090ada1f842d18855041e080c5a191631d7620e40d4821f06e61ee459c86f90e72097c1cc406781ce01c42c986dd0232073c0568d69172e) (ReplayFast.packedGroup 6 0x2fc95ac02508d14a8e9518730a56733841938d36a56303f404052af8d2e01fa956c74107a14aae2b0919e989331243e84abb86e22aea713ce271d614456690911524694aa61b5929ea54f0d7c1a952a5894e087c6e652a38e424a7a950c13f21554a7e1898340a53b0c5c194529b827e143294cc5690a194a5e8ba92311c254a5618b836b06513fa61ae8fe8a52705cc19b4ea589323a92737c2cf1cdd24de05d8490925f24dc497480586ba2012724c0f91c9136162208d84a39b1954680424b80da092a357c0990d5d3a160358e84a13b05d484e4fc182123f027b5c2d11ed5455e0359156a393013420f83b70a0a0f4a6e6c5bd1b9a02b28a1c429008a01fa83bc6e90d2e01f4003824e8f1702548a1465b8f160a8e32d82a320ee47323c5c78b0d061cc470a91c907314a462ae8682a51f04fc758528d80c60fca945c1131d514a265cd92879c2e3ac2763cec70c8d4a1609b90b09c3f157c27681390a12387c5cd528385c64172903d207246930de61b8b7102ea31c2940c5710cd549fe02c808ca4fb498c184527b81360284248526f8a5a493c2954f6d86260db492c46278c4e18a40984ec58c523b12366cf6d0d99009e1af80e101c60e3c0134145a3ba00ec0a281a509fa49ba93cc3e10b4922761b6889ca4ef08fc2d3527583c206ba91dd23b151d49ce66b826116d149c601d81a523c549be0b68130a47f2dc465c923f04c233828fdd1fb218945661b691591d5d49b61899266a4d70fb4249423b84763aba680c6570cb2296a3e0c6410f8132ae04e809f06ad2f7e6808bdf195534166828d11052e2fb2522c0a1148949a60f9835293370dc41b6899aa4cf0db41a052658266470a931c2dd05c617da930c0dd052134662d38d1924bf01942d24d9580963652901c22b240507a60f4925d824e05c263ac03518e9293e67b8b9504ca349a522c3c10075290e5218a450a72293a521c5351485496e1e48468a4b31c3418f525796e234441328ce08a9b1c84312854d0681493e25c840e865718e4195523b94d60dac518523586da0e5a886d23b187528fe91a8a3e9de30db44f34971808201fa4b6c95d12da0dac4b84955a49e3bc44aa4b5996b22cfc8868ca484e708e41394a438a7e290a92ac2391d5d494e0a28190a4a307cc2945249931a0d244c84f519a2232e414a8d04936f26e429a89b69a3317e476f85a699d3017c7a849bd937a276429989ce96b349245ac40af815e17da5bdcd1916f60994674524f86e20dec4af480180ce20020e7c631039d45860369160a49b158c9264a3f947e0dec500524d898a1642925cce1197209845b8524984d6097c5a3524796e6344c1328ce4a48b13e401d81490a25490e0e881f5035d490605d848ea47f2dc40538beca47748ec639523d86d622ba91dc17516f12d66667910d16b148e618e83c2a46f28dc1bd89f8a46b0dc41b689f2a4672a8c2628ab6a4631c643e9522f82460494316522d81be03bc10c516983fe45a2915c3a3199e09a45ac522992f22a7c2f08aa0a44f3abc1b69166a44b429c75d43038492384a057c0af0b4a0c0c2fc51058e1a3aba75cc36d13e136fe517836b14d10c0e1e084b71b7e11a2057c0af0606168c75c90fd06ca3cfa75cc5f9096e184418185f9096e0b8c75c4f998c5a04a42964eb986ca0b0486185f9005a11a401b83c9047e0c74316863f0cea3dfa181c0af0606430c1718e97840e0c2a057c36505860af40578f1a860700b41b2866322fe17e425b823f04820c0c87285a489b70dac7c243a384ce09c45a343038b4612dc2978469006e0f2418e862d0b8618442f880dd0b3211441018e74805b00b418182890bee17e425b922508d20f241e0852f06ca198c88286750c5243f430880ed1d2d00b6181922507460a242fc85f7096e11a41e083c906ca45fc8828629005a14bc05084590c0214447cc84db06aa064c56c8aeb145a18e4293856d0cce3ae42aa522586060a242fb8dbfa1860b8c76643a3851217dc2fc84b7014211a401683a31b7e0b8c0fc5013a02645226dfc2890bee17e425b846906ca0e8c01680a11b7e0b02882c3651bfe0d440d18ef29f330bbc0fc4dbf9b7e183c0fc4dbf9eea07141aa43a38c860c0c33a8ff2860736fc79d82890bf217dc25b8303074618a43158365014214bc234802d07060d5459085269b7f3cec14485f90bee12dc18183a30c5202841b280bb2092430c23282c323ba36fc88285eb0b46139c249438387063e621d1c0a106ca37fc1a881a3070603cc016846921c60e8c861430386ca02bc18182c0a44719042ea52218a5a07c4293521f8c6218d4517521d853e029a90dc1c3201148668f386449c8b18c456d4aa5957a157455244cd9d961332555d1150cd12a9e31e866f1c89136e26d855b0aba2a9a26dcabf0ace2aaa269c4db09a603ca90bc3dd0a291f3631887cc8f230c4431c8790a42b040426552138a8223026cec101059e3672908d0970a15483e10280f2a3030c448c0520d82ea31aa905cd211c4e469a8fbc56123ed48261cb9207a0460c8226cc2490b7d134626884d89eab01dc7aa52058216023a762cec50a55480e2d2806504854806089821901de13928ffc067108947f672f8746a3f71ddc3b28348a10b421484cc05f03a137be09d90991bdd47e686085a4a02f0d5c80b8352a0630d5c1739030a3ef)) (q (ReplayFast.packedGroup 6 0x382c5d28fa305be4e227d1cba705b216f410f8253175a0c9c1d68fa3175d4e2e0858e75021619dc5d884a700e2015c5d2938b174e023c5dc8411089a43e45db87471d32040474d875f0996133c62585871776079c25a92c120522ea29c5c25f199616f43a68e5d21ed4e267669387875a2eb29bfc0ff0101113e2ee810b07ea12fc9bf844f270b023c9c1c18f17594e063b8854aa6ff01649becdd717594dee08084cea6f310645dc4f39852a3ce29bbcba11faa2e8a9bac41d094e0ffa9b9c08304d209bc5d3937198c62e9286ac2d521a94dbe21f93389983025c660536d97524dae7fb8ba2a6d3099c12f8265177a2e9457f93671ba22eda9b3d36315fe3cac5d653658b7a129c74c86e707f60064056536382020b64132841d19091ea612f82950f514cbe165806d0c0a3aca730c5b71cc24cba9b0cba126bf14845dd4e6180060044730535d8132125c35346eb9742412c375535b97424d668f58baca6af09ac5d25355975a3cac5d2441b859e16d420d849907fe1d34302c79d0c094d4e74c83fea6a32bfc91ec421177147ae7a08187024e2e8c0eb8f4d175d3bae16d849d081e14842d78bbb177219940ef86090af61dfc3cd4e1f83122eb2665c5bd076e129c2004a6584420a5476a9005253d06766cc8eeb033928ae2e1862c93fb10f459c49efa3d6408c8e849b5936a2e1420e8d6a936b104c20b8b96935f29e45208a811c3e24724d4c27104d6332a4d3c9fd14ca0dac515499d93fa0dc41b689ee9337266c4ce89a906f626d24cdc99b134e0dac4d74e478a32147c72348a9913a48f445a489d913a22a291dca3f2475245629a813f1229224e53b813f123514de4498536918b221c462534f8a4a18b299fc16f032141368268c4098974cfc6258475176d4cfe23d846d17693d9607f8f65267d4d36012840ea6971af474d827aa693072c9a3508381ee420a9a3c05b02b14d163ae93438eaa11729a0c06302b14cfe23689d8a65f0b6413486a6a48f03fc21984cf1dea01fa7ffcecb099532ee73491571863005c1fc4b3f967e32ec672826116e52cfe618826904c62cfa618cca504de2d1a44fd22b248d227644e889e985713b47ff855093db0db41b889ec964730c49978b2304ca30aa0d3c12d034d4cbe9978267161d4cf62828415116d3bc61b88ef0a677286c529836b14f14ce602c808aa66f0434047533589ea4652999c43b0b4949ee1f6927aa6630f9c7de532f84d209c460f52078626481a996ce99257d422684483e524f54cae2d78400a373027c04e835b06a9454e8a9832294ab40547df848e949b29342af855b1205293648285691499241e4838a550aca2412483c55f0ab2241a53dd1b90aca157c53d5329806e0a247f693278bf212dc234502187e24082402c28906ba2014992c2c3020e02fa991c23f200d2aae1b68aab24694c861b692a324694c7e17785f6a63b12dc7ba531b873e345298ccf0b0ba9089610f8225063d1c0e31a8703234d4bae975807ea62f39cc3b553159e2e4afa989c485021212ac27153118596093a987c4991b87370c95f530d8912316a7eec0fb257e11c47ee530b83b619ea95cc0ff22853b1e31a8ec6a34304ec4994ebd8a6a14f44674e55809e4ae23c7c1011ca9136631d84d884e73af413945bf862218ec12491d10b7e1e3c3844dff86d6362c1ca827923410a161428dfea613042c10953078852347a941c4bd25054c161bd86350bc24a748458ebaa4d307b4934529d84924a7218ac31506414a2e07e827125c9452603480fd05923cb217dd2ed04d60bea876c57122910f461dc845d21da0f420c1c4f52012144403181829c8714d47214e6fa012018c288447986f60c5c19f447780c605421b7c00901fe020434d87610d321c1c009849d1cde4854355836f08f211dc7944e03853e03e47014a89813e0ba49454a3b9a6616ec66b425185ae09424feca8914760dec4fe4c85894e321289ec045077211d489e930381ee020294ac63b04924a52689d3031976344c12f8ce4a6074c0c1368263199d4c0e657826719494c06089859a8b27012414f85931c914bb602192eca5ff09c404252fd808601fa97dcc7502a14be61329076a5ef00d40a852f58aba24e2979d22f02a14bc608e819ea5df08c41484e8d896a439217dce8d05f54bb6135807ca5d71a5c3b78544a5d300fc03f4341862e0d02973c097012a2f1a72ac2cf1caa39ba6fccbaf17422e8c5d38df9175148e601c803724714b961648300a5c71d0c35252e186ca45fa96fc10f089a139c65384df0956124296ec5e90b4d1e0e11682e51cf5179e2db90f70dda1e0c2f352db802600643d3458b895212742c552d980d601b419652d785da096a96ac13f0ad244ca896c0fd225a02024ecc4970995273e3378de6913712d423448978c5618a42954893a5aa225c29a88928a6f273c4ec853711354b562a0853d13911dee2bb819f0d961dea969c4f90a214b4627e852ca59f15ac7db52cd80ca291270ece1d0aa52fde1658bf69c3318e470c866a9d13078404e81131d111a061dc80510d014b2e0e481a88d5701a435552c98b963eca963c1dd0cf54b1625290f8a587126487c52c1813e0b9407952bf893e0eec1fc4fad885a11d47d652bd824e35a235ac0410d690e6e1d2839b0cc54aee0ee816aa5730edc20a8505079d4ade08484ab090a) (ReplayFast.packedGroup 6 0x12dc5d98bbb273e2ed2268c6d1174e01b40938ba3012a0e440eb84d10afa370424a84bb097a12dc3588bb317762ed43ac939f8a9e0eec2304dc1825604a48ca8dc0a72b1b947bbce9b04fd3cb6070826704d22eac9ca8afe9b831844268457d805200bc07080f522a203cc2588bb689a3049c5d186d1174e00a401780e1177e134407a915101e62edc25684af09562ecc5dd8bb50a9e41c47bb857c89a32efc0938ba303ae1b445d3806d012a0e449cf8ddb1e5a1d243bf8e9902da13445d98ccb1b822ec4208927f26a113460938ba303ae00dc014802f01c214845dd8bb90cca15f42bd854f176e2ed47df84d10a5d4e7e320812b025218b26edc129024e12a42538bbb1c1a2eca2e8c5d10c590e461c882c70da300d473d4391974e0b5c5d782cb175600bc1c880291af90e465d382d7175e0b1c070839105b22efc25b8bb509762ecc1dd84bd17760b445d482d7175e034c08b833b069a2e8c2a78ddb0da21d642304f4d82e63d345d6539d8822161c24d876126f54e1677a937a960707740ec81df17422e8c5d7938502e62c0a9c2c045248f161c24d9246a06701a42c3849b22a21d4c3ad87c920664e0e235852ea68b08b42fb52ed893a12fc5da8c4b20660ee49a24e3f8b6e0b64134824f0dda1d843968e3ea563127425384a3176e2ecc5da80a10f650b6e24e82db0e9145ee0368ba9012e1a443a98bad22d32ebc0ed91eb17413f2e16e8fcaa2af09949585033a2a212fc5da8c4b092e1322754c2e31d5137163008bad1b8a0b742fb4f5785aa09f2742cc5d174d2fc68ab83f884a30c9c5f8825092bf39745fa426388662ee20b4d143176103860b48bb701c2126c4af40e182d22edc8a880e1174e074c13181e303c2079457f8ba1174640cc5d7809505ae0c9c7ab8e84a2a303fc11750ff808a2ec25f1c4131f2905a6117916921fe3d5c0708ba7064e074c0b480e1174e03b43618e5d17c609949c48baa97c703845d3832703a603b48a88be31cb203f45d28ba917563f2e1558fcaa2d307945d750cd84d20b6473049678906138a4afc1e71775253607e822e91af0b3c180488981fa4bb2117c44f15fd03862278aff1eae03b473d81e5175e07845d190cd01de03b407380e115de08bc113822d174a2ea41ac833d111207f48b481fb12ce235c4af856503821b6c36c865f0e6e0a744a6917b057d387e70f8e74a19b113c8665251894e2efa87fc1e31741433657f80db01da39ec1138ba504d62eac1858aff175a09ac1d68baa9f4707bc9284f8f9cf62e9a7bbc77f0e953d5e0f1904a9e731e0c04b8ba89e3b0aac1844eeb80ee41fc079903b058e0bac1708ba9174e2eac1118eeb049e1bb43968f8e9c7f0b641348495097212b4259860917762edc5da843501fe4d742ba84ce9c1704445d54dd7a6fe09bc532ce4b17491f6e0888f308f37125c1dc845c8b5312643af8e9921f1113e5d687db177a1e6c5d9844f176e365c79585a88f37098c3ed8bbd0f362eb40c78f2b174a09b471f8baa8f373c745d6826300e2042c3cd8bbb03ce41fc25c8f0b17564b045d48f2b1eed1e6e6eb879b0b5e098c53282589baf098c5328d448f372efc1318dd7175e2e840ed8bb90952098c6eb8baf0cca0b6c3ed810b0c121e6c3bf857b176e110c6cb85e79e5e16b2131cba70fb62ef40858f39177e3d5c5d593831c16023c5d2841104c6179a7abd3830fb62ef4133810b011e413c20885e717493ce65d387db177a3ce45d582671eae2ecc8668ba92706413c7bbcba5057e0a544a84f57a7061f6c5de82671772113c5db8d9717620edc20f85bb0596413c5d2821f1eed3ce6171810b270e0c2a3edcf3917663e8c5df8f570fb63c745d04dd7975a0bac87f8dd69e73111479c5355882210bc20783bf1761433625d810b00e2027c86682e9175e03cc79882d703c22e845d183271b321b0c72e9355043e093412f8f57975a35745d54f3982164e12775d07f0b7616dc5d98f57177d18165df849d020216bc16380f108123bac5d0806b03b638145d382e51752181483a4e0583b601ac193800f0e923a0c373801504a5003e00780111c09380608082c705d60b9c5d38ba926ce4da45d28e811c023ce2775c40b1dd54e6e111832704a61b046cc4f5382e22e8217dc2c9052a0bec7a98ed49fab07740ec8ba117463f549c6d38d15fd39e67398d9b04ba2ecc2d785c707fe108c5de41f3869a07cc73c53999c9a2e929cbc01700320594360824e97b301645ec474d8e961d346f88e5d02ca0054127539580e204340795393812e0b4c3a45391830e2eb2815c3c320554dde1658101097a12dc5dd8bb5013212640379379257e3a643a481dd03b24dda9c6d37917560404135804301021a44739938d174e4d8c9c8538da6f22eac080826b0086020434c87070d2239cc9c685af271e4e465df84b7257e2ed29c7cbab04d60404167825d05fa0a545d4538d9dfa2ed425b9375177d4e2e0858bff15fe4de4135804326fd4df61ce8bac94cb089c08580230116111421f85a88fb74df45d382cb021601bc6e38bb917620edc5d6818f1e56375c0478ba5007a113410f825f176e126408092c30fb61d1c3a68ba31d3639741268327175e29941cf8ff717514df67d18bbf05da171c12b802326f93e8e78e8ba11f462eac9c1938a9f474e0c7e88bb1094e2ee487c874d1cba)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c5df832704ca12745d78bab1b822eda129c0e11cf62e9c1348265177a2eac2e292b1177d07ce0f980cd01a2000c2d780ad17420e4408b808502ca37c483b8ba70b9638320f9c0d1015a2e8408b8eda82d32ebc81d8ba882cf02b45d08029005e03841294003815a2e8408b803702ce103c0b48bb708862bfc825800301a203340b28e630da1000e01b8167081e05a45db844315fe10ec5d88045015a412c2208bbd08222e8408b8029005e03840f98bbb03ba05940018df101ea03f434b80f31756020c16f8269174d07ce0b48bb702ce058c0568ba1005200bc07081f31756094e7cb8115175e3c2c1938ba683e700dc0b3840f02d22edc2218aff08822ef40568ba1005200bc070894d04e2000c0ed8baf17fe377c7758bbe82d300dc0b3840f082202b45d08391005200bc25f915102d22eec2278aff2096094c06881db03aa2ebc5d18d7d175607cc5d484d1087a2ec48a1869b0ec2132c235852f1895162602291511eca132c9c18bb489a32bfc5dc915108222bbc5de92ff04e21a6434d87070ec24a2c17e84cf099617f42c48f2884a700dc0b380ad089e2bfc8259151081e10445d0811702ca000c6f8849d0d2e2efc2689143010a2e9c5d8826913fa2ef20b4d151015a2e840ee849b045e000e01b8167081e10440568ba10722045c0b481651cd237c400192ae82d302b48254167815a2e841c88117092a12e425984ad17762ed45db81dd01324544734844f20962bfa0b1c0ad17420e4408b8163092a12e425984ad17762ed45db81dd013245447414163804205a40b18bb702ce461457f416784a62eac4a6803702d2103c2d780ad07222ee482581671be21a5c97c8ba70b962ef421b92fe84a7058c5db8029005e038408a8ea91e1e17da0b1c03702d2103c2d780ad072245445dc844f15fe17440b3904b08662eac3618df102c6397434b8ba700fe001c12945d1977202b41c881670d8637c48258e5d08661a5c3dd872b174d05a605684110ba237c434b844f15fe05a45d38163175625343688bb720961eee4a6914325fe2ec4374d2c917791b46220843b20962ef47328bb089a300d424e84d082c700d4070816305be1ba20b4c44f15fe17446f886970d86397420883910e5605a45d580cd02c505a620880ad07221b441348bbd088210f48258169176d1b4636880808e5709948ab86d1800e09322e8c44f15fe059e0568ba1022e412c0b34163815a2e840358391022e00dc2e882e305be0b8416e8bbf174e2ebc5d481db012e37543a49151176e1b442208bbd0b6e2fd472e84430d862bfc82581628da3103c2d790d90d831b045fa45d1805200bc0708f0286ff0dfc5d585d10da22e9a374d2b120822efa368c2df0da117460568ba1064e088c0ed8391022e375437b827e89a335145df437f89a22e8c097812d06fe2e9c2e8875886ff02b45d081db0722045c11183271baa1bdc3958ed506fe0be472c86e91be24362268c0ad06d209e401b819309a22e9c6fc826504ce17dc57f8bbd088a2ce2268c27909a11d6601a825889a300d41fbcd450bed04ae17685f6815b04a409580ad269e2eca056c02109a203740568bbf05da2e9c1718bab1b8a0ba45d48b55175a088c1c8824f1c3e2bfc036894d0eb2049c5d180950f761a4c354849f09320fdc5da8bb722ae36a487f47bb89a202b45df82ef024e0ba45d18baf17520cf417687ba9c3f062473a4dc584ca387c57f4b5589a202b45df82ed174e049c5d182ef175e0ba45d4833d04460e449ca40ad815a37123ddcba704460e447bb40ad815a2e9c094812b006a465412c40ad89a2037401080ad04ca4da41338aff17661eec5de40ad929a2d545dd84a9045e1d640368127174602541c887491d323acc72e9359176616f488580aca6b31d640938ba3012a0e4426880f1025604a401b86a7219b10443e78e0d977a376e21b8bb88d4f1a9c35590cd0b5e01145de8fb317612d566ed894d045e1d640368127174602541c887490a422ecc91e93648eb3134407880dd024e2e8c1c88029005e03240ec81d717762ebc6ef844f1afa0bac5df8aff17562e9c1328521176648f464244d1824e2e8c5aa8bb309a207649af44d1805e00a4070875901e62ffc2688bbf0fb62eac24e80f50da22e9c0938ba3012a4cbc5aa8bb309a22efc3ac86d1174e049c5d1809502520e4401b85af0b6e103c5de8e0d08223ecc220844517722eec5d88bb720662bfa5aac4d1177e4d64017802901c21d6407986d1174e0e4407a844f17fe4de46428afe89a31d6430880e1024e04a409584d1175e2d545da85af1f924df45d94b558be62d529bed359005e00a4070875901e603d43688ba70722127c2278bff26f219e457f5359805e00a4070875901e613445d786d1174e04ac09480371e5a2ef49ac8bb30f9e111457f826526f94d66017802901c21d6407984d1175e1b445d39359177e4da49becbab175a0e748165359805e1b445d387591e5a2ef40958129145618427e1c4b3097617d23acc7590afa2efc2278aff01fa37166e28baa9b833f0c5d64759a6b2125406f84d1175e1b445d3806d024e2e8c04a83911d661d243588e5d1d321d646e08bbf273e12cc2558bb3176e16f49d08019015a4da45d5937d06154e8624a937907f54e7e0938ba3012a0e4424a86d1174e01b435887590bea370624a84bb097a) (ReplayFast.packedGroup 6 0x1b4478780f3175207cc7408e770d221bd45d984a70dd51bd62278aff26aa113c57f8251810a05cc128904a8da30b6483f844f15fe038407884950da21bac5d987b3097212cc5db8bbb176a10d49ae8e3f03b2077c1118ba3175e2ea41a69053043e2e92375c4230cf11b462278aff04a600121d0d07f01c20b8c07980e120fe003c5db844f15fe12dc5da84bb17663bf43a7869b1d32026425e8bbb092a10d48a882e307422e9c6eb844f15fe010c53243a181c239b45d783a1071d1b0602c8e748c4f2eac5d285cd85ba3c722bec30905263d5a268c49908263d72117cbb3174e15f45d284d1177e4d8c117457d859601bc8a8849526ce2efc25b84bd176a2eec04c83bb26f239c400180e103ba2e842278aff257e1d3c34d80850a6305cc0b844d185e64ddc9c6422d85e62efc25b8bb5097a2eec9bc83bb013201bc8a88495044e08b45d28ba905923f5473844579756253412b8227045a2e945d4826d0de90e767238258872310b45dc436f84ca253400180e11d4602140b981712095086e4a684ce82c32ec40228433097e099403c8f65176a058422b901482c31a6c34c870704ca0b2c4a680e1096640547d98bb1273a2eec2908ba106fe2ebc1808393071e01143488e770d2610cc13282cb129a01a457782e705de2ea45df80971cb212743a9836f02c2086a1bfcba103b61baa175c421085a2ecc5d884ad1f65032e5de8bad01962eac25880e1089e044c57f82eb04ca2e9c17685c70ee50bae5dc8113129a12c41bf839d17521a443798391174e0bb4175439d889e2bfc2588003073a02147a0904a873b10b42108bb1176617147d943918006038473b8e591e822e841938baf05de0e7c7b5437f889e2bfc08984b101c2027c1748a891e6201dc0338bb32096021478b92bf09a10bae07080750b8e4b048398ba920522e920d2c3bf13f9032e6ae8bac800b412c5d0907f129a2eac8a88bb701c201e40f987b31766108c06680c9019600145dd8f23095e01d45d38f2d0b764e5c3a683fa800b412c5d0907f129a2eac8a88bb701c201e40f987b31766108c0668005034a0ffc03a85bb174d0016211874b0e9e37c434d84e1000a4dca0f9caff03e6094e9c88251800603840b841f39742412c4a68bab05be2e9c1708baf04d20b8c5df85b7019209420d2c0e101ea45445db907f129a2eac7548bbf0f6603cc5d984ab02ce0eec5da41638c020bac0b18ba9034a2ecc0d7c5cb268a095a0b1c4a304ba39cc2d785cb02c62eca0d2c2eb077639cc37984a3034a40a45d2932b20e5069625183bb1ce62eac9958c5c82d706bc5d141678846409a007c1151d51000e0018bb3001e02b62528499177636bc5db400f805200bc070800f1776059c0b58bbf097a03cc5ff8003176607cc5d39379005e00a40b58bbf001e2eec9418bab04a6113c57f8bf70b5e02b45d0839100d6059c0d285cd1ef2076c7c88bae84a705ac5df81f3174e003c5dd8029005e113c9418aff04ca2eaa0b5c167001e2eec0b58bab015a2e840f98ba7034a0e440018bb30b7a15f20b5c003176607cc5d3800f1776059c014802f089e3c8457f9363176d059e0f98ba700062ecc0568ba10722059c1298bbf0b7a38145d782e105ce2eac5d493691c023a045db86ed0e9e41c46658bb51b522ec20b3c0f103e62e9c0078bbb00062ecc0568ba1022e03248a8894d176e2eac0b382e305ba05ac5df8ba90d8616f44af425383e62e9c0568ba10722045c17782e9175e2ea40ed83271e3107ce3ac8253174604bc0969194834b00a401780e101ea454407984af176d003e0078ba7015a000c2b68253174604bc01a853104b1003e0568ba1001e0c9c1ce8bae801f0dfc5d58003176606945df85bd0c4e02b45d081dd0722045c0f9800f1d050e761bf8bab00062ecc0d28bbf0b7a0e74313c0ad1742045c16e82e117522ebc19386c1257515f67028baf073b2eb41ce8ecc834b0dfc5d580ad174207741298ba30722045c07082e30afa17347348e8302e60c9c5d783a102220e1c0d2821086ff0dfc11745d18b7a4da412a437f929a02b45d081dd00062ecc1c8826504aa16f45df837f0b9b025c04c8ba909a317cc5da437f815a2e841c881dd022e412c73442559fbe4b6c2004253815a064c313800325a107ce0018bb3015a2e8408b8029005e038407a915101e62edc25784ab17761f145da416387761002001c44f15fe000c2d78163015a2e841c88037005200bc1298ba7064e2ebc5d681f3019207740ea815f17762e8c25c839f025a04bc7fb8d7d17522eac1118265049e39dc34890cd010907ce0568ba102c6094c5d38bad064e2ebc2278aff03e6000c2d7839101c209541bf8bab073a0e3a1bfc0ad1742058c5d68327175e0e7c001837f0b9a0e440f985af089e2bfc0568ba102c60c9c5d78255006e0084014802f006a0384268437f872225340f980030b5e113c57f826519822ea40568ba102c60c9c5d78bbf265e0dfc04a839326d50dfe4a6932f06020044898870484ab0b841738bab175225341328cc084a7113c57f81f30006058c0568ba100d600d42e582550f0639ec5de8bab17520bac4a68271175e076c1bf907506d61c1c97241f3845e02b4129904b03e51346870838684a712540018163015a2e84017803501c2094c06e84d1177a09c41348bab1e162e9a268c5cb0b8a)) (q (ReplayFast.packedGroup 6 0x140958ba7059625342278aff04ca094c1bf8baf207617da116c22d177600140958ba7059625342278aff04ca094c1bf8baf02ce2ecc03b907f1bbd08b6002812b174e0b2c4a6844f15fe0994129837f175e059c5d9807701c2126c25484a1176e2efc5da82ef1d15059e0b380d10459059e0958ba702ce2edc11780050596113c57f8265129a48f433c415f800603840b9815f1ea5095625586e0845f16f416c422d845a01cc12a849f045e2ed212ac167176e00140958ba70596113c57f8265129a09542e882d98b76032c5df422f82ce2edc2278aff01c23a2c91e8167176e00140958ba70596113c57f8265129a32145df80cb05d216ec5d48e810dda39dc3a7869107fa00248ab422d800a04ac5d382cb129a08b45df84a70ba108b60b38bb7000a04ac5d382cb089e2bfc132894d019616ec21187cb176a17cc5d48e811cee1a44825808482cf0fd4002812b174e0b2c2278aff04ca25340709363045e107424c8bbf0cf216bc0b38ba9013e0ba4079807317420b643ec822c85b3076c1728bae82cf04ac5d3844f15fe001413282cb0932253420e86790b5e4d8c5df83f5045e088c0b38baf05de0b641728ba11f6202740508ba3176a0eec1b786f70eae09fc0cd846085cb07747c88bba85b304ac5d380970932113c57f841d000a0b2c132894d045b01a47bc416782562e9c04b8499089e2bfc20e8005059609944a680691ef2058e0ed935a8257058c172812a82c701d4002844f15fe03840b38bb71d162ed41168bb30802058a116c167176e01d407084ad05b1058e0b38bb700ea03840b18bbb095e0b620b1c44f15fe48f424f809902ce2edc03a8005129a113c57f822d177a032c5df82cf02c619fc35585af008641cc5d24163889e2bfc00180e103be07745d78ba102c605c43488173010908b6002844f15fe038483f80f309622efc2da82cf0f9606be2be8bac82cf01d400282f301c2059c5de907f01e6115c2278aff177a10d40028271035e2ecc2038978835f001420d860d177d059e002844f15fe059c5d981af0b5e171c5df822d0742100613593708743113c57f8251008a010c5d885a3174908b62278aff0d2239cc9ba41af82ce2ecc00282f3089e2bfc0709073174a010c13582510d321c1c9c78257045a1dca0b3c1af0b96038425d8772800b2eac0028bbd0742059c5d385cb18b9059e2008bb717560e8403b80e10b9a059c24e8497177e2ed417180a101e5059e2e68bab074201dc0708167177e0b8c16cd07f01e5059e5d5816705b22ea41688401176e45442278aff00d217ec04b87490dce2fd475986fb0d621cb4111840d05c2182c13f837b175d17ee5d68bab1f3645a22e6c2d91752088c168844f15fe2eb42008bb722a22eac1d0806901e2125425c84bb17762efc206857da3d607745d0440d812e3acc37d857c85b3113c57f82d904c2189a16cc401176e45445d583a100ee059c0708bad0b9a3c3c2068495097212cc25d8ba517762ed45df821f013243dc16c8e5d0da21e9a2e6cbad08022edc8a88bab074201dc0b38005177a113c57f806901c22ea404b82d11d021b9c72e85fb0b9a03cc24a84b91d662eec368d1eb21be2e822e6c0a10b9a201a2fdcba9012e45442278aff00d20b8c1708bbf175e45a416d45cd8b8a17ea206c5cd175510065d580e1000a0e8425680771e1e032c2fb43a1a70e0e821fdcf3b09cd0e863688005177a10341d08bb3089e2bfc1fd8bb50dc22ec420b8bb3000a2ef41d0840d07f62ed43708bb1076e032c5df84010dd51b86223896688032ecc002840d01962efc2538bbd0742059c2278aff01c209846e08307174a2eb45d782b51b7a139c10c8447030e2ee45d88ba1076e0c9c0ed84011be6419a1fdcbb3000a10340658bbf094e059c1dd86e107f61d1c74d830b060e0b741498ba904463d5a375c4a71b9a4a941118ba51f962ea2370c44f26a11b467648ba6881b2ecc5db8499089e2bfc20e91510742059c0349387081a2ea41858bad05c22ebc8b493532725103607091111e1d0e86078938884a310749bf416782ce2e9c2d78005177a4e1c78d8bbf0b7a2ecc128901507422edc6c28db309210e860028bbd270e3c6c5df8167174e16f45d985af04a240545da844f15fe0e845d88fb301e20c2a1d0c4bf094601142148c4b07a109462088167174e00145de93871e362efc16c80e100ee110421e8bb717620e84787840d17522eec04b8250881b038403b8f0f089e2bfc0228bb722a2059c5d3849d081a0284079852105c2412c8bd807e881b2edc24e9151089e2bfc0708bb518964bb41dc858508ba1d5c10c8ea302e6450a1d0c4b909662eec5da809904a310f45d88bb90822113c57f8b03206507ce130821f00864dfc11e86e10d31059e2d78c5c800b00142d78e85000a41fc07085b70b762efc5d982e31ea900165d68167000a03a47714005889e2bfc03a8ba704d201cc0028baf05ae0dfa0b3c44f15fe059c134826f14ca2e9a0b3c3a1177e41fc2278aff01c2059c5d386d11e1e03cc5d481f31d0239dc3488251089e376c57f41678dd60e845df907f089e2bfc00180e11e1610345d984230e562edc2558bb50776059c3a7869b1c962e9402186f5010614c4002472ba2a21bd453246eb8dd63a1237ac44f15fe108c021849516f91bae1d08bbf20fe113c57f80e105b2) (ReplayFast.packedGroup 6 0x4400a8ba7000600142278aff1c9a2e941358e0a800700447a68005007a05a434886f304a62e840ea8ba3002200545d38163175603d406e844f15fe000c07081611752057c9cc4161a0ca08147fb415f84420bea01ec011002a2e9c01e800501ea113c57f806902c2394a01ec00501ba038404b809517522e8c1a6839b070d00560088bad073e113c57f80e102ce2e9410f800501ea0374008803d02d61a4473b824d02be1bcc0b18bab05f62ea41278253174200547fb824b03aa2e8a0afc167174a087c01e816b0d2239dc1268bad0022001407a844f15fe01a40af8753073e00520b5c167174a113c57f8043007a094c00280f5209601f20b3c253089e2bfc825803d000a03d40b18bab02ce0e4c34a803d02d1059e0b18bab007a00441298ba1000a113c57f801502ce07745dd8bff02d21a6c3b0816b17664d8c68a8bbe82d700141298ba117fe07745dd803d01b2035c2278aff000614640b581af0b122ec20d7c065077e00ec28f8de882d700145ff844f04c62bfa0b4c00517fe03d42278aff04c602120b3c1631756094c5d0844f22c22bfa0b1c111000900f6002844f15fe09947054015812e02549b64011800a382c2278aff002209ac1328163174a089c5d34011800a03d42278aff00d2094c5d08baf03b600443a486e70d7e00f45d3832702ce005486c403d889e2bfc01e816180862e9411380050257037473d403d84a62e845d781db089e2bfc034800501ea00443a98691007a2ec406e8bff18c604ac5d24011975e094c5d0800501ba03640018097013200445d48bb502c22e9411492cd1762058c01e86911cee059c6318ba682cf0c9c1264163800a03742278aff04ca3e3a01ec005089e2bfc01e8bfe82c3094c5d08baf089e2bfc1358f39174e0c9c3ff412b889e2bfc135800501ea037c040938b176610d437440cb844e40aa003c2ab060d00160b38bb30196001425c81af177500160038bb702ce2ecc03b844f15fe00140958ba704ca25340708163175e40ec5d481610b5e3a0473b869117723d347bd416182c62ebc0658007176e08b40b38bb300ee113c57f800502562e9c132894d01c205a45d081d503ba2e8c5dd809d1bbe2ee48258bbf08663bac0428bbd1f6605820b4c007176e08b40b38bb302562e9c002844f15fe14845dc8bbb0866161c1b7875f0435058e0b180cb800e2edc1168167176601dc002812b174e0b2c2278aff04ca253400180e102d22ea40658bb1008a10a401e86ab0d2202640088e77176a0934259903b175e0c9c5d68f411741032e0b48ba9013e001c5db822d02ce2ecc03b800502562e9c165844f15fe253403480e1077e032c3a48099176a12cc81d80f3175e0ba45df860502ce2ecc04c8bb5096604ac5d38fb310ce16dc5de40cb82d22ea404f8007176e059c5d98077000a0384065816b081e40ec0798baf05d218120b5c44f15fe01a4002894d02562e9c1658167176612cc5da826509722eec836870106020e4c07880e102d60e3c5d7416b800a04ac5d382cb129a113c57f8069045a059c5d984b3176a0264358878109722eec0038bb709762efc332857b177105a60038bb7045a059c5d9800502562e9c165844f15fe09944a6806901c2025c1118cc120ea1d242d786fb0f3a3a8c01e8bb1077e032c875840f177e03c43c7827f0c0e0e4c1b68f69175d032e2278aff000a04ac5d3841106dd00f6022842926fd001e1168167176601dc002812b174e0b2c2278aff04ca253403480e1095a001c065907f01e60ba45d48097007a1d246608ea30b5e3f646d98bb0807b001c0b38bb300ee12b4070907f01e60bbc118400782ce2ecc2568077089e2bfc002812b174e09944a680e1000e08c481d8ba902d216bc6d98bb1008a00f43ab8ea30dce01f40af8e58807b08bc0b38bb3095a05a42d7840f076a00f45da822d1e2a11720b4c03d176a059c5d984ad01c201dc1178007046240ec5d4812b174e088c11680050596113c57f826500063a043728e9b0eaa09fc19d84e308d6117c0cd816a800f00f45da809902ce2ecc256822d00ee00140958ba70596113c57f8265129a038416c8cc1000e05a216cc00502562e9c165894d007a2ed404c844f15fe08b45df8167176612b413286a705b22ef42d782eb1771001e116800502562e9c165844f15fe09944a68069000603843d384f3000e0c9c729853117410b6601e8bb501322efc0b38bb3095a08b4002812b174e0b2c2278aff04ca253403480e10b6e3bac5d782310d5e3c1427983710e02235a118cbaf03b6077c9b0422f807a2ed404c8bbf02ce2ecc256822d000a04ac5d382cb089e2bfc132894d01c21044220836f0d4e2ef438287990b6e3bac46b860906ea2eba01ecbbf045a059c5d9800502562e9c165844f15fe09944a6822f175e00f480a841108822ef41bf8e610a42077c5dd403d82ce2ecc2d78409025603840b38bb300ee3a2c00282f3177e08bc1788baf078a0284256822d174e0b2c4a680031bee38145d0851d046200ec01e822f175e059c5d9822d000a25340958ba7059638145d08521177619940ef844f15fe099403482d9101a394a16cc00301c214c2117c167176612b41168077089e2bfc002812b174e0994070903b1dd62ea45de8441202a16bc3708e81176239dc02286910722455a116c0e102ce2ecc03b822d092a))) (q (q (ReplayFast.packedGroup 6 0x6766288c110cca153c62a8c4d0be614bc23292b7185a135c52a82d30b5e173c9cd8c28827305f42c2836506ba0d8433081391186166c0cd81d303c607940ce8137126605544d78c171876304462883af14b6294c85087690e2610e21d7c36b033236641d78578833b233445781991152325a09cc35d239a0d942c081ab0ada05f41b082930846165479e838d01ea042c0828111033a20cc4578a5b026e06dc0ca84612012313c58f8803000630bc529803f059a13b409c89fd08fe142624b86e288c305f41ae836106ca160479e8105033a22bc09b815509ea1eec0a8812308c21c4c3dc89f51b1a3ebc535446186ba10e685589f4836f157c0dd86d70da6385470d8622833b1604211838d0b2a47340d5819d150222d42af8199026e06be94381ba833b0c4c0ce8155118a313c0018c17251206dc5608e23035e11fc1e584931559067627a87bb201205440998123033a325c0cc8ba51f5e2b720ced00902660dac9448a2083374c04108417d86ba0d841c4835d06ca10e42c081ab0ada0d8448588830526165479e810b02221d440aa817d08c20c4c91a836d2642481c39792591ac22de468b809504c6364c135806903361e9c336417d920a2934481887d033a13b4284815d02f91d4633084f50f7640240998151024622142968751066a23b447f83711a6d221627a851f0c591d46189920723b2246a21cc66106c20d741b2890b1106230c2cd93011e7a078c0f28529126605540ce843908c3244c4888461174510e61fa84bf0afa48d41b69207110a1ccc639813b139e1d440ba85dd088210e4490419d91fe21f46088c3b182e0dc40ce490b927a2434189890b126a13d43dd90090266054419081230e261ee4316862f0c7e19244a5493389ea36d4288490b910e2e8a442c93b110a24cc5d1890a974b0e5c39887330e161ec47fa4ba3a21e4282461c3650cc24c040f08f3c910b221409b91a0910b230c09f8884836b06d499048c5826e2312513c36b144d2e862b68aba915b0db44564b8d8ac615ac49f4b8b86da0dac47e4b818ad204fc8434b7f89521e325bed2870d692d5609f88b0915b0dc44f8487d915a240c09d887c915b04fc09b88ac9653294409f890896071ce485f4aff86220dac90446c39d261b0a296c63f1e8e060c29642d785ae0b4c66649ed93da2a0a577c36106652a26314852c94df389c8a24a6586da1f32518c147029a00ea4fec55b185526d604b914892cf03f497f495f893a48523c8c6550f2125362b48ff091af0994835489d88da1e6a406c49917c5201e07b92e88fff00fc98147d982ee4b1a3e5c0752581009e019802686eb072c1ba437f83860dfa3e2c09325cd1eee27a8e6e82130424986454d8cb21532015c31900551be620986f88f670d7c93847a7893a36723cec3c523651e6603c909c804f007c013478f8ab63f5a3c6d1730cf512ee2fa85f9097631da3b9c10518b51d6621d8f80874f04141d3474d80c238da395d223081d1c1625589668e0303e48aa422f845e26d42108419082a2e0a117c22f0e0210b42128b8a8e0335942198b7e845f08bc6b346f59ba2352a376c71906511bae31d929c8bb318f488085d90dd33cd42d346e78c02404a372c3e90a291b8680484f50c2a1442117c22f1ae91b4698084e30b351b3e09f92988d6b04fc2b481ba8d6304fc8ce46af95b606644a446a795ba06644a5469584be380a33fc6410a5919e60c7808e8c4f29e409f891c85d317e42fa82e90c2118568f6859a8c17044410c46098a5a047c9104605851e08ca2fdc3130645174671683288b9b18d476044d98f1a1362265c4990995171e02583cf25c602a22c4c615216a17da2becffb0a1a1ee22bdc5411ff5143639c923489e7429c7fd44a78a7e3fea230c1370276244222fc5c725ad115e5c184711701113e051829717bd108e06e91aa883719cc868440d8e8e1a4c1fc80cd00fd1006297840108a1101e1b5837b14dd09be137808322760f4a200c4ab08d10ff608d86b487431284822439d80c201740e84391824a45f21c3c35d05124ca4016919886ff04840f081a886eb04141b7c05b017d0c0651f8a3085f717e416184b721cd0a4601c829105d2214a178c05701190bae144835d0585032e2f585d90b4e032c2d241398ad204e47fe42e5806e00940a842d9827604dc4984263827604dc4964253814201d417691a4849f028425a905a849b135c249424b83c24c22118cc37046230340bd8b28846305e40bb8b12845f26d42148b8c845b01d4065421b86224a120d7c569027e443c286416b8c0217da0b4cdeb239d059e23c87a304fa1b3c0cf4163851217e20b0c49b03be1d4a0afc2ef20bd038609092ca815b2274454837106f622aa01ec05f1489004630884b70bf1001623185f48007000c002811117560b245d482cf177e0b2c5d380d3089e2bfc0088e790d2100460028111175600445d98003059a2ebc1658ba727164e62008c00305922ea41678bbf0596366c5d3400384a6001407a844f15fe000c0088bff0936127401e8bbb177e2e9c1bf8bad26362eba008c1631756113c57f8265174e058c5d58003089e2bfc0089356807b02b45d9849b093a2eec5df80158b9e0e72008c227000a03742278aff04ae00445d58271177a43a42e392511765004600280dd01c204549588bb7177e12642e78bb28007) (ReplayFast.packedGroup 6 0x28820cac1ab032a09ec0cb88ef13f627e409f8ba2832f0dec64b8d6116f20dec31c83171c3238a47ac87d11be21c8434b8ea5067e4ae46ad82791aae06942fb4195835628dc47f8825104e28e409f80f3182e2c7c6088c4f13fa0b1c0cb81952079074e33081fd0712166c2b681ab03a60acc47f89e5136629041888635055a1f32159c9f1157629ac486831120c218d485881330569074e0e982b306d6418464b91150d4d0ace0e982b3144223f40cc8c97192206dc0c682b5827e402499d42b394ca0db447d8a1f0332325a0e9c1d31406280447786310f9a0c4c156d0b1026604fc804923683a7074c0c6900904f60dec7778893187509ee5408a790c4e2e8a0e9cc911a6e04e41bd81991501067609c8f1e81ab0d741b2801503fa06ac06a8c9106ba0d841c480d5002a0d741b281fd0356074c1568c89192e0b4c15c87c5179e04540b98361197a06340c3818f1806328460b8c590a52315c59d930b00d6095c07b86bf033a3272129c1590321074e00a835d06ca07f40d580d5191a05cc1b08389192e0b34648820d197a06340c3818f180632842948c57182e316459d82570cf601ac07e8c9d0d7e02640cec4a10e91035600a80d5033a061c6888015033a061c0c28e67032605cc1b08fb5056a0ae414982df20f648fa0cec2b301aa0054330859503fa300c98081730b0a0d841498529095a095c0ce82ad05720ad418582c704a6074c2218d9709221b42129c38d1abd074e0c98c5704a6128c110827b1eb232045e18b3101ee074a13dc6bd0d8a3a6c3c0827b057e358a159c35d06c20e220cecd2d1a4e067463540d586ba0d841c480d484a7342c633819d83b20fda06ac0150b2a05cc2c2836506c20a4c0ce92b705660aec12981d701aa0e3425183af1a160fdc63344a39992317c1fbc54f094245cc7ac43af82e6088413d86f71d461afc4448f591662063c638438d9a12331463e822126963d6206ac187030a352416681d716e201a407e8d51012a153c25080d484a7358c6af8d0703b2153c25085770efa1dfc35f89b51eb22de46f08c72833b0054330859503fa300c98081730b0a06746b181d904a631cc2948f5904ae1b146af8781057f153c250857684a7061c69b419d802a19842ca81fd2602064c0b9836506ba0d840ce80f904a60afc1c68c711cce354483d854f027224121c6c2cd0f1612846a842bf802a094c0c9817305260e3473381851a9236a415f8b711a7e41ec8838d42857f00542ca8c030cc207f498082be871b198400a859503fa300c9808529057f352412bc6610719094e07c82cd03ae0bcc00a86610b2a07f4601930102e616140c3818f0a5212b4129825703a60afc1c6ce8b078a14bc83782830bee183c7df42bf949e31f45ca8b5319ed095e6408b9d171233f2129c2f30f960afc11383f683a702542a784a101aa1e2c0348b30833b0b340b98c0517da06340c3818f00062f0c5848f5901fa37c43c58697094212a474f8bfd1812094c5ee4139971604e448e417d9c224d0209cc37b11dd00561b2835d06c2198414980150f7640240a887dd05ca00d4017811f0246048409c8c5902fa01ac7de87bb09ea166c64f85810afe108c8638c99071a417407a810b179e325c6468b3b059a076c01f81a1193a4394235871d0dc62f0424c8ca319363f242074139802a40241b287bb02a2048c08f802f006a0b943ee8fbd09ea04e41ae83610cc2108c0be859b0ada16042bf905d218e0e34085819d0bba4cd47d981d30a5a18045c78335147e34da0e9c59b0afe40243dd8151006a3ef427a8fb30a5a0cd412b8d4b16e2350c6aa8ce126c634420cec36106ca0a4c00a90090fba108c33081390f76054408f817d0b3615fc2c08c9906ba0e34230803505ca00bc863810b20ba02540918fbd09ea16140ce83af03a6471c87243af8c220ebc33f419d81ea067499a8610833b11642308095033a30045e18b09180e2f9c5f78bfb00d610d43fd419d833a034c5b384a308e213343d544a39ac20b3469441d39a4e2e546c18d7f1b0209c403487a6833b11840e98497033911860eb81d518e5067663f8b971b120754251819c875f3f2430841d3812a06745cb8b3108e201ac342419d812a01a401f874903421afc63f8d611a52361c6cc827106e2395a0becdaf1265005609c817d06ca05540ce85810afe00540398521075e311c037835d06ca06ac60b807306c20a4c21185951e7a378464c838d189e03d40888b1f1006000c24c8c2f007e075c16681a10dc6074c62643af86ba0d940d5815506c2108c64c83af071a200a21cc263027e22fa00ac35d06c20e241ae8365033a16040d5857f02aa04e40be8361052636bc79e80f5021604140888803075e305c6088c2f163e00541668c29064e09943618d98875f21f41b6813716a9005660b8c11185e313c58f800303ae01ac166803f034231340e98bc10dc6315424c8015188d074e235847b21ca310a0d0c4710a1106761b28155027205f41ae83610cc2230c2cd819b03c607940ce81a1012a074c639880300d604747ac92b705660aec0848df11abe341c65f8d5704421a020e9c36106ba04e4461836502fa067405641a1815a325a0cec155033a04dc60b419d8cc2066c0f1852903ca074c2cd8155033a06641318c3b06da0dec4fd419d826e30ec608819d023a28e40d083710d99)) (q (ReplayFast.packedGroup 6 0xca474d82d1044609f200dc36b205d00561b2835d06c20a4c2c280150036032c0d7813d062e0dac12b8133201209ec31a819b205e1c2c39091a71b160d04110811b1c5e098c0e991150ef6034c0b341d386d640bc390870b234e362c1108635062e2aec2a6863506d62aac7638abb095216c486a419b8cc204cc804827b06d60e240e9893d04a624d4443850309da14140fe81ab0d5e0b4c6478c930ada066c21d859a83a704cc804836b062e074c09f87170e621ebc75a898c85671c7c1a04263862e18d4717819904c62aac55d8b7f210109ee099900904f62b4409f894a84f70dac18b8639246a4c8455d87310e5e0e343908d931276362c2a682790b11095e0d7801b15fe04f60d7835d0cc2006c0da813d201213d47de86150ada0aca09ec01b035e19841ae836501960d840da8335027a0aec13d815503fa0b7c2b6859b2602399c294907f04ae12ea16fc01b035e06d416f4335a33a29aa13dc1b5003606bc13d856d05bf0d74159ca691892348213dc36101960d743308389036a30cc19a81fd04f618041b2813d0b364c040cd82570be909ee065836506ba06d400d8361035e0acc13d82bb8c6a29341b8933b14b60c4427690ab22ca1c442ee87672296142a159ca6b189245d213dc0cb06ba06d41b08389066630ca0dac35d06ca04cc8048b28835f006c1b281af06ba27c20d7c1af240e04cc80488f9027e284c0cc932081970d941ae80cb036a27d40d7ca2111fa157c0cc81af0266402413d41b58196006c1b281b5062e0acc473899103324aa43918e1506424a3c099900913190ace4a4836b062e273c0e98717252a2b6c0cc92a90e463854190928f026640242f48aca83a70c5c385872106420d04099819920120b7a0dac0cb06ba29a2065ccad139e18fc1b283610cc206d42b6859b0336032c15d41b586c232b40da8f6f201106d600d8abb00360d7475c835d00360d940e982b306260ef447a8a13036a066493387250e4e1de43eb918d0aa50ef609f88f883a70d7400d836503a627ac4f48a4d09da38c46c98e1b0cda154430084590be9074e903801a827b006c1b2835d06c20074014917118060e242b683bd224e056409e83c70fe2204c40c881706da074a1e3cba1180504f641a882110aa1ff442e836b02790ef61de8c030ada0d841ae838900ee01d4014801d00360d9457783f7026605641e39125106a208443488770c5e0c5c1b58a3b22c90fde57780e701b201cc038836503223cf21e3c35d02662aec4098a6f103d0ef6601856d00e601c4014801d00360d941b08661229e05641de8191078e3d2419943c780ce205455d884a877b0d9407380d91e790ebe58a8179181d0e360cc813f157d0b7e09f8ac084a724d429c89288337032c2944197878a2ce42fb4195803a00a403882528037006c1b0835d06ca40240998a3d1d621c440ca8918828339148b240cb830e078c0cd401b86c229d400a801b0cc2166c1b2835d06c20a4c53e80cb02aa230c0cd81e30a52065c82381b70282066409f83351825065e455853d0a7626cc0cb8a328197006c330859b019618fc4e78cad030e14a415dc89708820f1c2f48fbe81970d841ae8365002a29f414980cb02820aec4d9889317361b5c70a928e857714e451982b5833204fc5be41d3833204fc60a40cb86c20d9400d866118060a4c83781d302da41fc0c282bb056a19048d484090c56032a15fc60f0be90ad6330859b06c213541ae836514fa0ba422c8da924b614bc22985270bba18bc15a864685770aec54742b589da156c3d7870b0eea155c48c819905690ab693b91f883a719842cd8529036f110499941978882273a00dc36506ba0d842b6801b14fa065c51b89111162066409b81b6832f24640e98a3c8283246c29c890e8037165400d413d8ad2066427682d2803715b41b2835d06c20ab41b0835d02e615b41b28293032e0aec656818d030e063c00d88ff1472293451b82b5027e13b438487111c361b643b385510382142c22c80a308ea123c51a401b85260d841b2801505760d742c08389035615b42c2813d0272244c3fa88ef0fe6244446c82bf09da156c31c81350282006c23c82db0aa21ddc70a87191d5e4a7411a92dd122d0b6e22c82790bf1006e31c87230e4a385438c87910ef23abc94e8551046e0ef400d42d39c3a0d0209ec2d3246e29cc2a382bf03321dbc09e8c95166a1a5c81c42d385a627ec0e9c13f03a50b4e1bd813f057f305461c8c0f162a3d6421993810d890aee4d9891b14fe29dc50081990d6a3fbc3d142b5a54227920cbc36106ba0d942b68a3d12320ad40cb92368573190c19942b59c7a1f44390929f032e066453942ad923a2904540862703a706640db4197827e3ac438881958db22e6c53e40d586ca0d745944015802a198406a820d0b3615fc2b6835d06ca07f40d5817306c20a4c1c481d3139e32b40c68187031e40240ca8197055a305c58f8c3b1822313c04a81d700d203fc7ac86bf1be20b6c34b8ea518aa4ae462385c51f66310a156c2ad15760ace476813f13d10ab6486813f14a5065e2b68197055a09ec1b58c971ac231cc5bc8f591be21a5c75292b91ab6355c2f48fb2855b0db491a8c971ac231cc5bc87310e5e025408d846101fe1c846c9866d1c52127430c8e6905aa0cfa13dc8fd027e286a0cbcc17187604e41b6836b0332) (ReplayFast.packedGroup 6 0x1d1426840139976004c5f8452d812602645e6450b93c20be45464509892e11c42648ecb0155140e27c8514899b0dec51e44a3894617ac60e44a9946214521e9c505009e0f4a253c5351315128e2d2844b1e6a307421f88388923127426744819f6a03c406744738bde0122230c1e70b350afe15f82e887ef2fcc9a085aa878f058c25b8fec877b158c471438d850e17da19ac1791ecd0c56332887286030d7414482c085ef15a409f916e85bf17bc32942db971a24ac2b28aae85a7027c63c41a7812a3c9a0cec1eb0696069a09cc19d02722432159c5390a6a26e2095c12b0115098e16c813f110508ee24e8efa842b37cc7ac4183812e0b243a440cf822a139a065c4b721c901460c980ca8037169c00ac3e50be1003600683650036251c00a800d00360e341ae805114be033c16f813305a5033e56a8199027e0b6a028c00d00362b640288199001a006c6f14051819e04fc00a800d06ca006c4a0835d0d6a1b5c36986db1c2a1d9470d90ab0306195c32f89f300a217ea0c1d28f14b1033e0678183201204cc1ae801b001a0c541c641838036003456c838d0332003400d835d06c20acc18080ca819f0034566801b871a006c00a836506ba0d843308293030624bc1de8263019e085411d8a5085a317441cb423b8cc20d841ae8365002a006c1c68183077a098c0678293125e08540cc82d0842b0ad409f84ed0476195c17b87110e261c2c36c87670cbe1cc40e086b52142142c1cc80f90a66012c2408f470156420c35086bf1eb208540c68335031e2c2a17bc13f215627c211dc1730429033e131838d077a0d94330835d0036060c6f385dd126223e4472894512120dac27683110cae18ec94a82490e2e1c6c34687190e161c8431287930fae1ccc8d38321047631ec6c5859f0b3a4a041ca813520520bdc37b86fd0cfa1cb4067806f0c0e1702131c365127219841ae83650036060c55e838d06ba295c947870b0e62098c1cb43bd802a0d941ae801b071a2b4c330818314ba24fc0cc82b5158628549548723130e1c6494a438d871a0d8453e438d801a0e341b08a8a871b19841b0835d06ca006c1c6818314e90e361b0836506ba28f415a89188683425c85041839bce18fc27a8fbd0a5a060c91c843d249d060e31f8182866b061c10a422383da06aa00dc361001a006c1118a8a862b0cd44f942df95aa066416dca2521563894954405189da42843ca8fe10a1614cc2b7847300a20f42111c2db002a003400d82230526379475887090e223a8436c82df03322b6216fd26d237a2b9216dc00d0036088c09f80eb15990b4e8048ac685a30acc50c418389ea3d1c0c1852a85670dac159426386d62872129d2631f69088e1b2800d128e006e3308c68801b098c111800d0036094c29f90b30bca0d844b7427b8c6a4592131c00d0626006c75887091c363a84131827b22ca185c722855f057706647f382db0aad09ee1b2801b001a088c131827b002a17944c9427b9d621c4c3dc87110db2129c35791bc84c7006c0068aff002a0d9447b801b001a3ac438987b904462bfc6c7836511a9088e006801b06ca088c57f826304f64cc4478427b9d621c4436c8b9b2662281a131c01b04a600541b2892f233e003475887110db224c45cd8abc844700541b0836514f6094c006801b04464cc45364223a33e29cc75887110ece1b641118b9b1221094e00a83611506006c0068eb10e123a8400a8365127e094c0cc8ad284a74aa4511400d86ba00540068a5c80930f942d2400d86ba012400d8365002a241c129800d0a6a2942006c36506ba44cc006890284a701241ae8365002a241c00d8361233e28da024c36106ba28f41ae836500360124129853f26622402129c2630f5e1c2c129832084c736344764253862223b2024c35d06ca0054483801b04a6003600683991dba1cc430c9112801b0d74024800d232218c4534400d8c262e94166826d04c6192430c83210e221b643c481bb03823f8c720859103ae126c23f8701001a164a131c7af0f6e1b54385878903820c542c8847f0b2501265d282cd0c260d74149864b23861ebc3db86d50f1206ec0e08e410b22075c02480f9093611fc41886e284a70d7429f801b04c60e5c398870b04a5098e1ae933104af3bc45244253a1564cc44f342238a6a42820dacd9725bd059e0858f2e803704cc8048361003629d41b08365003604fc4898015122a059c11a85a70bba192c3d7876306920f2c2d5416786c20d9400d813f1226005448a81b51d5e1c4438987670f720d2432586490796059c31990b7122d074e31985e10c8d04f609f8a18803704f409f81332012006c50c41af8bd6169a0d0ccb91a22097c670413d826600541b2813d201206844a18535126906860999009036a0d941b681a10a6a441446f81af0ae224b20d7c36d228a458c3eb873904da3b3a0d0c01506ca006c47b413d836a00541b2813d0afa250a09ec365036a068409e8948834315f449e419b8be2169a0b3c16706ca249a0b3c3650bca239209ec57114c9035607d81a081974a8c1cb401b8266402406a801506c20d9400d81330196402448a8a74819700541b08365003629ec31a80cb027e244c27691410c9208d43d78763203216aa065c361003603ac53a401b86d641841b583170c6a0a4c00d87211b160d041cb90810e6605dc7ac87190d7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153454b4887957a157c49847ed8fda2a92274c53f249a13a46c7488591f22864504853925a9220e04f809b2125140e80383ed26460904281487d81fe01fa43bcca71fa20b12438c6230b5521ae42788ba8ea318d43a8864690d3036403a83dc907317ac41c47518ea21eba432c2651a19098e13182d91181215607b885489230404248456f8c6615ba430c5eb23e120662f58818857307ac15c452d812a14b234ac4f7242d0b2e165869485f70bec2fb485d80d2394a137c04304dd08ee167823a90ab012c7d6402b806200aa2ecc5e90bb1086e31a821a889f0bcc22743fd82f60ff2159c2b313791e7631f879c8d6b478435a42b3936e0acc29f89c88a9b190c2a6484f8a72150c460481f82ea320a205c0370816207a3f6c55b0fd91f763ee8998861b0adc186484b9306178455947df8fbe2542424ca230a6a2862422c8e50bc2251241ec95b0bc228a241cc40924ee3ccc40c4835862227c2419cc6d02f22da2413c1eb1de5124e1f1849287d30fa40308516904b1ab42f089548d5b26744d3416f88121ab4315816f24d214a2410d141103515862b08a0f0ace28522b0c5630ac2283240fc4fb24411ab632084090d59206e40d85650ad6283a1dec3bd1302159446e476586b61d9240dc8f30ac623da3f3c7e7141a15ac47a47e78ad2159c47947e58fce15a43f248198c8242e23e6c7cd0579205e2b4813f2359205693c865e90270414160480990124bd449548098ad6157c55446af8d5e29a2401c5430a7e233a400c6fd20111ff638487151c251fee8a08a1a8fef0f8432f47f587da16923f9c6731b3d1fc675e921315891e1e27c87868fdb159c55447e792fe15ac46f47e58ace23723f0c9790a72262a3efc5e113b91f762f08ae88fa31f44253c4a713251f462f08adf0a6a2b222efc5df12f2178454f45df8bca177c4ca454d8a7e15323e6d1a305811f1690185a68f67059c0c8421781be03bc10b43d987b2197a3d3c0550a291e5e00682c28f0f1bf428945598c6215642b887868f2b159c8d847818ad246c23bfceaf20463b3a3bec4fb23291cb609081528e4f1cb439389228ef70cdc6a9476587061ad23a8c70b236e40220ddd009026606ea347c311064215b43478708848f14f4123474d8f06488a3a2c6471d7618d450544078c1a183c079425784ae27dc12b84071465095e12b836b1de2282a0dec1bd0aad1cb62af856b15211c9e2ae891e8e4b1c942b5856515251c964928563123d1c7e06e8dca8423037c077821080cf019c583846d08f62c1238dca9d0a8222ea2bbc3650176490a1eec36507b9007600e85768a07007428142d3803a0b4a2a8c01d0aa112a600e84a88e0300743a646fd803a28c225dc01d09750ab600e82ac849f00741274391803a0e42373c01d1d1500f600e803c8db70074966400f803a003a0afc01d02bd1b4600e920e8d9b007487046c3803a4b4a35ac01d23d11a9e00e8e888d0b00749414681803a1eca0a2c01d028919b600e8a44870700741c1465f803a4912269c01d09a518be00e91dc8c4f00748f14625803a472a311c01d2181186600e8f0e8c2f007482e4615803a35f2303c01d193107e600e81f88bf700746ef40f3803a03ca26ec01d09b900ee00e803a89f3007427c45ed803a02ec8a389371d1207422e8c39504f20bcc861457d9fca1e5a22bcc8b11750f7605d82c287471954551416b84f205aa1bbce390b210c5e1ee851085730d340d5407582223ea2033c45716010076033884500ea0074130c6712035091e09d90ae80e72d3c5a1825f16c1007600e911e80e30c5c1238377065100a660f8b1104c2306a00ec01d07460cda00ec3a30fce01d400e807300e208c401482b90747083c03a42b98412054213dd20d185d01de0bd8179181501d603b80750661063624c83f880eb01d48ff40e98cae4a42073c31104f501d603b818d201201d442740d986ca036203ac0750406447a06cc0bb058901d6073886b00ea04fc3fb407589fe0074014815901d20364185807500e220242f78b228193032403f41959f12201a073c2b900ef0e8c0738077032a4cc43f04195a23e065499883a280ef039c03b81330afa1f9a0cac073032901de2f680e710d6300c2b6807309fe4aac430819500ee01d4014801d02ae1fb461a8c210ba21f942de85bb2025039e2f6886b0bf603a4073807500e618541c78607256631c2303c0e901ce18541c780d902e6084403980710462070c0e6883d00ee01d48918629202e181c0bc8b69064e2d1a30ac0e701b205cc108807300e208c40e181cd026620f403b8821240e204c80b86138c562a222fdc17300e601c42fd460780e6420463683711069065610181948747019c40a883d00e601c41d187df046204cc855870b0e620e5c1b8884a8bf7447411843a380ce20540398071032204cc2f688490c6a20f403a80710622459486e83a3100117b68ff80e90ca617b441e80e7071e01d440d887110ca20241b8901e8bb709ac5a845d180ee01d48bc85db0bba1b9a2d8c28f06ad167e0319098869f18b41a792ee8b1318cc31a89588afb01c403981908af317bc1f385a48aef48bc287874c865b3a441964227844e169a2b7c36b253a422c0e9455380aa022a2a8c09d1fb51536570915b1589151e14a8bd489470034162412b80ae089c251812a89a311ec0258413076e) (ReplayFast.packedGroup 6 0x187229ec93d239e275a1dec33f077a261c26f8935132625e44ad853f11de2bf42e6433f867e0f9c2d5433f802a19cc6fd8015067e14f42bf820f0f76402433fc64125e514f6086808f267214f4045457f867e0054321857f18ba17c48548b3e8aff00544c388e50afe083c09b888c8aff487c5c9895a8a7b053428b433f802a083c19f4447a2ca2e4c18989f0867f169c47685ab130e190c19b927f16b20cfc4ad88e50436223219fc64316b224d446d8543111e222c9678878847b200c38d41f3944614fc504419b927a24fc0bec4790d5e3f9a021c7e50bfa269a00ac6430b56169c0cd829302fa11ac1f683e5066623b40068877035a00541c48257196a335c5b4897f043e010c11e86df0d421eac5f481091a6a10cc0f940158c86066c0be83330b56169c1f2800d10ee23b482483ed079641fc4c381ad05f625cc1c48279002a1df4187864b0f5e111c390876312fe0cfc4b040158b4e190c00a85aa888f16ac0cd81ad0f5e1d8c0be83ed0796242c3678138835b0d7414482fa82fb066c14985a70b5641fc32187e107122014006867f066623b40be81af087a111c22583eb10d6243c48582870a6a14f43118915015a05b42bf852882fb0ccc3f0838905263fac0be8e1104ae0c742f8877d00b2017c4bf81ad18662fa46478b69036605ec053467f833600342d585a720fe190c81083e1121e0a1c01d83e70cfd201632185ab03361f841f788051c2200344b9831d05f6169c83f85f10efa017c03a82c4900b16ac0cd800d12e6190c1f785a720fe40841f0803b0cff13d42f888b1266a04a433f47e1900a017c17543ef8526169c2d58411088e112c19988ed197233846a581f316e1066e0cd85a7060e23b432183330bd616ac1e5907f130e238480383df07de1f845ac9339205a2434497888704ad24be65a8cd704be3432486c5a7033623b43218333060e261c2d583cb0bd6238480381a10fc1221e32086050d991f863f0864b0f5e1d8c44386cf131523860cd85a7060e23b432183330bd616ac4c388e116b24ce402c80df21ca243433a81a10a9a17d448883670cc524462d583e10b4e41fc317860509f228aa486c5a7033616ac2f588ed0c860ccc183898711c22d6499c820d24fd238649a899910123eda302c3190c09237e4c280e91321221e470834911bd162611c8702833716ac1e58987121a066c1f2888712c9066e48685890335221e48891e7125e221c7604911922214e41d1492fa3ce191c3d7870b125e14e449392a1141124be32387af0e162b3c4e68a1912c629d23f2ca950a7e2aba2c4c5ab217a169c4c386430822111c225833311da0c1c4c087e5126a16247608af915ea2bc457b8aed125e2bea4d3c9d70a7e26ea4b2d2190f5e1d8c4b28349110e4a6c49c4965a4321ebc38591e7159e221c4e68a1914ea3edc4b1c371234e0a84344492f853e07ca0cdc643033524362d385ab0c8624ba458c5c50a5e17d2435cb6919ae34d465a88b103e5095e4868256909f21ac427853d152d0a2e14587648c0b169c476860492c3258c4b08965133b14e41a449878bba169a4c0c5a70b56112c1838b5892ff49cc65a478d83ba1e3249fc93f135925f61348cd492e70a1c17d49599d1e11524a1c305169a097c5af494187be16aa186c05d061924fe2fe8a4a927b26942fe8a108037006c2d5493b84b223b4113493592a217f44c149338b4e16ac497c3e70be124b62ee85a49257248c4ef4929850e243a491c5fd15690e4601d8391023e14aa128c04304a1221e44385690ab624e2490c5351399162e8fb8ad30ab62b120e7c58b0ae6073a48ac9ed1229247e3eb90628aff15fc47f41ef83d2405c0f7835286af0d441c781eb86a207ac1ab491da02a246e7b185f4922f03c48c744fb89f63eba148c291120524565308a2715091bb606e80df0c2119a631c86690dda1f4a489c28d1205244632a86571581243e99282bc921b48ec29c890ba67648dc1b6837113d1100e2018526906720cc69b46518cde1942484cd6116f210746ad4907959e14d45714905a3ce19223d0cf630f41240e23285f891e341fc3be48d9a49e103c45ec8f10a55228645082491179233646c88cc919f233c481842d08663472481cb61084a2d72467c8cf16c523ce25784e2903f314c40f8b9e8bb723cc2ed8437085610c45c1477d8f821df401d4901a02a43ac2fa48ffa1ca0ba247ecc3d1882105c62248fba2722c7247bcc4b209a30fa47acb0d04be2c3a479c5db11e610b42128b9891e72e1c2198d6c91e303bc7ad48ef932613144c145db8bb623bc2138429173d23be5cb842f1b0d236e4b9897b11b64b3c4be48ed8f06117c2fb48d591aa2d1a473c51124f613e2471cce102f23182449d16b112516ee5a68415169516d62da85b70b76351a2daccdb0b6a339a46ec5ab0cda17e246cc8d9169e10b467648d9886610945a548d599b6107466f4011802217da2edcd6f1ad610d45c2427b84f644bc5a28265196509ee66a85db195105d60ba826504f505d6614817518c9233e9838d28919b2d44677842919f123166528bd705363332461c42d084234ea460c8c116a1054e01b802502a52306677841719e5033e25680ce916b3bdc10948b191622dbc20c8b6c916310846bd48af87da137a455c10f011d224e4498d3e9153131455a489396e2105c6a1454da2b6)) (q (ReplayFast.packedGroup 6 0x1e9e27a863f1f7a144c1f088d90c1103ae8c090ab01d62a5a196c31104920cb48e747a3849225e23cac63d0bd228243278aa30ce219bc96e8a6d153a08d490587858ae22a6a392c24904e7473c17c82728e3717a44e746fda4aa3ac44dd81371b42249a375c37b0dd50aa681282a886cf275417c898e839b07341b346e58216371a36fc241047e00ea134c2690dbe2e441338b4c8dbf09c41328cf484d334945af826919a51b3e3168de9025a1b6a361cb7b0d8609c41348cd08d872d6c1338b488d5f04148d142cb80de026424f8748843f087c165825f26211a566fe8528858719841838eed0c320b0a340c5f9057e4142237c3e5229a0ba423785f48927135c249451f8a3e14646f4418381f2060a33bd22f208519ce24b846d0f91132e20984ca89c31aec73984a518621382322c64511220be444c465f939a0be453a464585f222ca319c95512d9186e5ba841916ed182e0788efe875f44341d7817b02ee2caa302ceed0c1517b659185ed0c0a05dc0bd8b2704ce2c92302c17516a217fe1338b628bdb207c0bb817b1665173681890fa8b8712c430845a1811219dc3d345918b2213e42884577806e15da2cfc51107c21bf22c8c23f0b5513e681084f88b13204c3e6457f8b1a1e1485045618f0e13e42acc3e10a2114f670b81c08a6f23f447d450985ca1a5227bc4f707b1053e0a7859f0a2913de0a786e489d3119449b44c795c222a455044c3880e17521eec4070bed0f661ec86c2850f0a1c1ee44a9880e0012237c4630962122a223c8530bee0a3c01d438387061a0221cc1e902e20c6c953442f86220dc492c4383851e1ad2059c2891fd20f1c059838286af0a247f6860f06ad0fbe189883487d700341b343bd87da239a1d9c3650bd90c5e27b8316837b157c0de42a38cba0a8a15fc0f1057d09be217826e87170c44189895286f318d450d433f81f6142211bc5fd155107ce27a84a8834310e4440419b860a250c5a040758c8e3aec8f240718bfa278200ac1a100ea16ac00a83e71422288c5178a0903e613142ac8a1c802b00540d0819b00ea190c03880eb130e257478989528343261c03a85ab079606842b08a19109228445118a1d145e47ec2ac846f1f6d068600a8075143228443ca8203114d01d600a8237130e18d4323802d00ea068217dc9930ac6260a0d0c7af0e42068212bd0210fed08de03a8635130e191c3d7870b215604cc80486350c8e1ec449a88df0fda3eda0d0c99902d625a20cdc5ab07e20f8483f86050cbd05ae1c5816b08f1051671588ba80eb190c00a807500e2169c2d583e711da18d44c386470f5e1c2c8e7819b134e05120cdc5a70c8616ac1f383651b4221dc0cd8674828b275c4e189d523a615644f040718fe601c203ac145002a0d9432185a720fe16ac4b980750342073c19987f10a9a188c225816d24a5073e10087f08343261c00a814506ca16ac17d802d0c6a19143d787630e4209e41e581a108f22b6c1a48ace8343295c1a48a5080eb0d942d582fb050600b42d388ed1e760ccc03a81a1035e112c47f8eff16b1066e1d983b116b1051632185a70b5623b40a2819b06660c1c4c08b591c223fac02c933924c223720cdc1450c86005419f85ab130e0d8c31a86470f5e1c2c3908763239e08dc0cd8921039d08de1e589bf138226ac4e290a302661e8c0c99084839f18d432387af0e16473c3db87890e42066c2b189e1135a073c912838b08f208dc98290d4833714f44e4856704ad05163218015067e16ac1e5907f130e18140cd8145239e1c4c3dc8ebb120d051632182b30a6e0fac1ed8144833718d4322819b0f5e1d8c4e6834913a90cfe2d388ed0b561fcc199830713022d64085933884af3edc4ed40718b4e16ac1f388ed1c5601c49318e9683430e2443b825712fd01d619985a711da16ac0d0836507de21dc5ac8075015d068619985a711da0c1c0d0417d827e426c7a7864480872a6c1e584ed05b5005600a89870b56010c3f38a190b4e05f42f58a290c6623e409f83cb067e111c3f0893c867f35dc30d91be85b704fc90892a082fb00540218884802b261c31a86470f5e1c842d58043002a0b6c1b087e105f609e4223817d16510b6e4c386350c8e1ebc385804305b6473c4e692a111d50b6e4c592a111c901c619b927f16b1010e998833f008607cc021833f0fca261c31a857f0c8d010e2748a1109d2261c32587af008600542d5833f077a162403882db0b421f845254071952a261c32587af0cba18d43d687150f6e1e2439083610b560fc448785910986131c426831125b209e414985ff0512292c0388f8d06f21d4a2c4c4e9067e2aba274c3bd067e162451184e9141116264c3864b0aff1ebc3908043002a0d842d583f1121e09e419f83bd0afe13a41448a4708f22a8a2bfc2790512297423c8ae2877b0ef44bc853f12b6261c31a8647077a260c3db8789249a25e21dec33f1325010e02186431e0e16ac2d3926307e217c487285f90bea170c48884f525dd066e31a8e3b239d010e1de833f130e010c0cd857f0b1207ca2bfc57f0a7e0e8c39285cd133d15fe47489a3138215ac2e6865713a5066e26f864b0f5e1c2c2bf82db13ae26ec4e18ebf098a2bf2021c33f00860ef432185a70be216ac1f888ed130e09ec325808b0f5e037c39090e50bea17e44888279033515fe11c91cf1036) (ReplayFast.packedGroup 6 0x42c5a38ce10226337c471817b1842047c29185210a360f0c380810719b50a1e23580810226337c2388cdd08f63a3466c42518b462d620ecc11319be03d4265875f1d322032083cccf194a041c76c8e48824f39cc40640818226337c67181270101069e231811319be03d481f84e68307338c093c58719c102060898cdf19c6126c231808119b604145eb810b02222d1c667803f024e3374238834d067e0bd4784412782162d1c0888ccf034e044c66f849b08c603d409384c90eba1a7c1d987aa824f0444667810b168e024c037811319be126c23180f501b611ec2f98cd9199a0b2409386f71d361bec75186a921be201c0ec8c6102e649746434127852e0b24037827d2052087400c8ca50db61b740c181d903ba321c0938c60834f339c211809300de044c66f849b08c603d406d82cf09221d7c3ad8ea30ea6069c08581dd190e2d1c6308807024e14c2083cb4716b20944652408199c602040838cdd08460b3c164828719cd041e0898cdf0936041c3af875d1d461d5434f82b90847044466742b988c6044c66f82cd059e0b2466b8ce7199a04145eb82b919b2069427384228573116c6ca854f03620ae464344e791ae1ffa083c4630226337c07a84c908e22f5c083937b199d020604080ab820a2f5a040c11319be338c24d846301ea024c0408c6100d6077427340818126044c66f8ce30936118c07a80df01ba035c08587db168e333c034803f0aee069c0b08c8719ae02ac9c280808157049c5a3803f199e118c0898cdf01ea235c2ed88070d261a6c34f87610156124427445db82e607a22bbc03f08c6044c66f80f50d221d6c04084c90922235c274c47b19ce069466c434d968e00fc0348ccf0126044c66f849b08c603d406e8471067e13247848293052e1d6c5ac8ccd034e05848288c87069a335a273c7530eb61324254c46b08e2101a231c11319be3384219842382162d1a203c52f19b90f7e2908cda8793420c1d9c297050f17cc66640ab815602a414b81b120ca333210cc36b00a104c611a898681b3084421185511e6204c2058c0b1043248bc06c83b306ca198c31f867484330864824907f0dbe0a1c01d421987be13a2058c3b3005a08642bb80b084330d941d9866301b2086433a43b3a0fe0d9406c80bb1b7a02bc864828303f108661b280bb03a241fc231812f025a3eba058c0d9245a101c01b802507be0f24058821901da43cc1d94407a482044c203446381b21b7c4344407a48224dc1f284e681b302ec83f80d9080e0eac10281f721860a0c07984632192170c2fa40d9875608140fb80d92186168c14189370dce451a203d07f075608140fb90c3080e12a43e592228ba3498c3e6405180a204cc75887090e163a8439885d11f19014605d836500a2074229ec565026e14f4856454d8bfa1a0a203d07f080d1506085867887470e8c293441b8f42176a1d1c52909fa3d02123c909048e186a1b4ccf91a5209945cb435780464bda181c0971f41091e21984211ab101c60388ab6828b250400a4043848e010c49381450fe629b45048aa306e217742d38235060503ae07585dd24f20da42d34145848e2a742ee80eb1542169c11a8a09028a15348a0414581d6177455085a7046a28240218927028a4502123c247154505162a08144848f03ac5508ebb0f5e1c2c1238235234e2822123c35714da010c49380eb154218c400a841b148e401c54b82470745106e0758aa106ae29b475d87af0ec6010c49380eb1542005420d8a9d200e16ac54b83cb214604ec1d1c20111750d5e0758aa11d761ebc3dc87390f5a1c5438589791d6e2822021c0eb15420d5c00a823500861c0c504404381d62a841ab801500861774075927906d316944239009003a1904914404383620d5c3938a9706d217740218a0886d303ac5508357002a08d409f83250e261ee43a2435781d62a848e38a970ad204fc1ab8aa31d761ebc385876323360c941e5836886af03ac55091c7152e0e8c4c38a09243e08d41ab82f688af459c7584369846a16aa1abca97027e19740758aa117261774021c0430b4902ce824835d05123fb40b189030d6a18bc98e80b306ad0c0e188925881d728240758303065b17a46ee4303860629b454f832d06d22a8c337878515390da60758f46865b2a8c1b8831106590c0e1818456865b1e8c19441ad835a16aa181c0eb15462824196836906e20c0a1b4c31120fa13d4536851302664822196ca09154603ac54b813b233a0c0a194c639065248c43354303a0fa29b2075c795153e28244bc80eb13762a8c1968235048208fc18187090e2a1bac52383690c023fb21b4ca09154618e43848d9301d626ec31f88470cce15b40b1879d0d990c0e18188bb0f2a28248c1813b0f4e2a5a196c303066219c43ca8a9f141225e445d80eb13762a8c2d5832d0e121c5437581ad148d0cb685686fd124e00b4523430381d626ec0068795153e28241888aa3065e25e453683030e2e1a3438c870b0e421f5c399831f22ea08d43008dff1fda291a075ca09154603ac45d832f12f229b417c8239236903ae504831102e61f8454b80eb065a2a741048330865b37bc54d40eb8fc2282407587090e2a1c3c37881730c7e1e5454f8aa30c720c444938155237629b43388979049208e4196832906d22a7c50489790492193c2ee827512761e623f0c1730f2a))) (q (q (ReplayFast.packedGroup 6 0x337c1098c61079600ac0558f59042a37c466d869725722d1c22285a4842700fc0bf81e3010e084c10e8b46842b085440642e1807e11ac23d836f17ad0ace7618b3e843b02ac0d881cb1ae62f5a0dcc3110ffa42aa015c02b069e33646708b47033b10b402141818aa62d1a0adcf9f190d00ae0ce802b19b6026c0558ce103722d1c210821d030237c41258cdf093203fc0ad874f0d36201c9a48bd682b711ac0158cdb00c6026c05592bf07f23374004901100fe2f5c349815b0d3e321c0548f590362374c630424b815612242418bd702ee337210ec02b19b6026c055928d0782092c66e41b980c600fc045419d8056336c04d80ab023e04847088c61190e3d646f88ce1067e060634b80ab08423a944038cdf09122f5a015c09b00564d0409187c1123900ae04d8063077e0fcc844809b00c60efc1f980b1005631d491785a70b922472015c09b00c60efc1f98181190e00fc01d808b016206742d381a519ce338410e81b90b4e3294670803f061203b407882dd05c200ac7d98ccd19ae0cb419e82b3148608e44b541b9968e329423580ab199e2d6444485930d362f5c3b084891e02337a0cecce1077e00fc2d18ce526722d1c21b819d113e25d44bb85350ca625ea0cec30901e20b8c39541818136056e09081c307ed026e09980ab09fe067466f8ce126620604630834d06ea2d1c07f809b1172052c49285450ed61dbc35d86971eb2201c97e8fa70371026e1a58cdb07660efc287819d19be0dd45a380ff19c24cc40c08c61069a02ac01f858719c612e40f38df702b6321c7ac8df10d2e201c97e8bd7194a026c0e5851f1002084a0adc063013a070c090862502b50ece1ba8b47033a337c0c08c610156336495c869105eb1aec17a4375a6620d3e01f8552869b00fc212843319b22d1c031808a83034cc4670819d19be00fc1a68425086210cc66c8ce5168e143c0c085a0869b33840ce8cdf0696336c99880ab0a42338c2c3817f11710d2e733819d19be4cc46308335067f37d45a3433581563a946f882f59eb20ae61bf8c86850f3d646304251a57211b41dc91210d2506760ce8fbc83e300fc128419d833a00fc0f88251895613920f8c1f108922d1c0ce803f0eb2336c6708cdd0156092e0bb837517ad081698b854883e3137c0cec03f033a336c25691d683a33d64643419d99c202ac7de848907c6120c5eb8cdd1bea05dc5a3417b8f1631820bbc42101b70eec24f9137100d02ae0bd80db19be02ac2ca8ce319c205cc6d58cd9033a11342218ce519b64b143a3873f1d1e413c61091c9194902ae0558e8f184102ae0b9813319c205dc6308dd9007e078c88d80ab03d20742055ce7d0155076679e868681b7036c0b98f4b01b602ae0558c211ca2072c0b9803f03b2078c5978f3b042507664718b4683af11c46e141a785c612dc79840ab81562d1a06dc0db19b205cc01f86c102f72d1c0d38ce082c310d4021410781f63ffc05440db82e600fc06d84110852023c5a340db97ae11ec1e584bf01b6041c0b080e31f4a05ec766416181ea2d1c23d817302c20a4c7e686a50ec21f242c283ab0c0905860b98fa519ae03d45a3806901f6024c01f81610362365434e8309058e1d4c0ed81d718c207a4643416182e63e9466b80f5168e01a423d80fb012600fc0ec875b06120b1c3a9816103b6075c6718c61257a321a0ecc7c90b0a22d20bdccd7013a027c05091b9190e3334246833d1055041e06d8b47199e2f5c083847b0d421d5c3af87ab12be0a5c6738ccd0be61e6c66e4107968e0f2c0b98e991d461ffc5ac80ab18420184083880d19b6238c28e90f2820f308408f88e281b72f5c23d804b01b6007c02b8055194a3084083817b199e344c72485930d420064956417b88f6012c07a817b0e820f5c2828ce0833b05cc040417b88f603ec0b986a10ebe365426481b1036616141258c86824f049c39e410782e600fc047844519c21fac66d40db82e6036a07ac49d0936339c3428ce281b700fc73a40d188f6171a040c08f007f00fc04040ab82f6338201fc11319be00fc66c80ab02162d1c95c86911ce61aec4068cdb0a4231840ce8f5919ae321c985837f184102ae085803f19b2044c66f8b470156336c06f80db01ba181c5eb847b03b102ae29088e2807f044c66f810701a6034424e849919ce336c0d2852119c2318408580ab0c5218ac23180f501be036c06e80d7168e181c30b8bd7199e227c01f8335225a04741498297190e0d3c666410799c2042c5a38107034f238c0bd8e671841041e0838b47033b02ac23180df01b603743038bd7100e1a4435d81a718c23d64643819d069608148c341a7815604a40f8820b2059041e05586290c56118c0898cdf01be037406b8cd7020a2f5c0858617168e333c16681a703ae076c6438c610a42336c2ed88070d2239cc0c692bf076a337444d86cf08d6041a0d3cb47007e333c049846301ea1aac12888d6815702ac0858b4719c202040898cdf034e336414388e30fd60f7a143c1a719b20a1c06b80df0102037430b8ccf02162d1c67084630226337c40390830d221a6c14b873b0ec233347808ce70be6227466e41a7850e035c06f808101ba185c667810b168e3384231811319be0ae440390830d360a7c14b8761194a33347808ce70b4617cc0d382c9892e337215cc28701ae037c04080dd0c2e) (ReplayFast.packedGroup 6 0x3c30c85f68137129403787491d324b14042cda919b1016e0048c210366338402ac0091842046c0558da919b2011696291fd1ee500ae95c8ef50ce5002602d808519b6002466c8055015600ac01b8123024a0484643809b03162d1c02280a919be03847c4821c81c312b422087ce8153062c5a3802b0242321c0048cd901563e2495c409b824a048c01b808519b6002466c8ce108221094215811c8057002466c8ce1007e00ac208842d030100ae1bf8c8719c200ac2c280ab007e3d643628df10ee21a5c2a284ff013601540558807268e2f5a042c08500123ef2042c055010a2f5c054815b18c102a60ae803f00aa02145eb91c507ea002466c802b015614a42c0800d01c236ec643821519bd02161fa802b010a337c73385950a510216670800919b2105402a802b0b0a126417080fb0b521322004c08519be002466d8ce11b2e2d1c210808519be365c5a3805502122f5c03180ab100e1a4434b86bb0ede02a427f8159023e04840e88c6081533384015858501561512042c00919b6338402a80ab007e1064042875f1d46055c66e80a917ae201c04d40a9890e0dba042c00919b602140a98ce10832126425f802b0b0a02ac0c58b4701fe02a42648bd708d6201c946869708aa1dbc2d180150a95062e01f8e8682a7338420c849900aa0f040a98cdd02ae1d7c0ca818b168d0656015858501fe02a414584c882af338420c932c810b336c6708419093201540158585007e02141e0831719ba316c5eb80fb03ad021627f8cdb19c2106424c802b0b0a02ac2a2876b0eda39cc3af92bf19ba464c25a889b21ce11ac5eb80fb099100260048b47087e37d2004c08500aa002466f93410a1e43d421d84ad007e138a004c00917ae12a40558ce10866201c34d876101ee00ac2c284c9093a125c6738cdd01420f2407a8cce8013338402a80ab007e0dbc084848708d6337c66e849702ae2d1c07f843301521d7c3ae8ea30eaa01fc004845c82af018c01f843f0115021602a802b0b0a02ac01f8117023e04846308c8700d602540ea815717ae0dbc0848cdf010a0594362876101524ce45a340a980aa042466f803f06de3384015858501fe10cc0544085890e337424b80ab082210fc21e8b4719ca03fc054875f0eb63a8c3a98085058e0acc9154157823e31840908c87077e02ac0ab8411087e06545a34157823e31840908c8703aa0494091811719c202ac0b28df10d2e37d45a38807086610dc08eccdf19ca12b43e740d3885a338202ac055039103362108ce0815311ac24382c909910156747805519b206c401581c3190e02a402d408799be021c5a340a981560754054859519c63d6435e86cb25e2153c6d48cdc815304740ea80ab1d5a337c5a380ab0d22201c043c43319c1015602a80f71d1e2d1a02acce100aa016e7338c6080ab00ac02581b100b61d2c35180550152336c2358475080d016e055821280ab4b0c9628cdf0b2a338a015c0ab007e00ac20880d302ae336402a805b0362072c235848517ae012c0f88b470886021c66d8c61019a02a4350869d0d7e13847ac8ce31642321a066c02b01a602ac208805b0362072c2358055090a2f5c0ab8cd9009607c45a3844319b6338401f808718c2033487c874b0427070c6f881d083e3201c07b8faa8397034c0f8805480b70154069803f00b612141b7405b807e016c04dce87168d016e5eb805b0242321c01584110156201c34886bb023e0a1a02dc0d300aa12ac015809b17e610445eb80ab100e1a4c34f803f194a139423590831c920a4c4628ccf1df2186202ac05500b62f5a0adc11f268d015601f8055010e055c0158b4719b233741dc8411015603dc23a913e80b7072c02d809b1ba6015666e80d3005610440558c6100aa11042268cdb168e036c95f8bd70e9637c47ac8c8703c2038202accdd02ae3364015841119c2056c02d805500c22f5c5a38b3f2279056e6308cdd01a600ac20880ab02b6110c66d92bf0e9637c47ac8c87038602ac015841101a6110c66d92bf0e9637c47ac8c870136062c396415b98c233740ab8cd90056104404d80ab168e0114109821d0d221aec7ac815a843b2d1c0558083100e227c59f8e9d17ad084e0ab8cd9015606c442a81c983962f5a0abc0d300561044055844908762d1c66d815718c2084c66e80db257e2f5c3a581091be207240e84213968e336c670824b03e1055e04d830881a7026c1098cd900c6055c83f8c6119be084c66c802b01a6336c10e844b066a2d1a10ecc6101a6256401540d38056337c1098cd905ea087420880ab01a6033424e8499092e130407a8ce719b63374667843d087e339444f8b4712ce1a6438383c905fa3b5c5eb42f58426336466f802b01360c2463082f50932125c66d8cdd087a10fc05080f5113e264a184c06302af047c0ab42f584263364031809b043a336c17a81d5190e070c7cf428b88e22f5a10ec21d19c6079c1098cd900c6337c01580ab007e0efc21f84b9168e41fc07f80f3058e1e2c643812103863f3c7c5828b00750bd66708cdf00561044055800105721a44747887d168d0ae673986bb07f2005c0b2421d81360874630811f04263364031815782fe055a10eccdf19c200ac10e8b4705ea0ae210ec15d0ada084c66c821d00550ae620882b885eb02ac17a42b981fe126c2c38f0c843b10fc29442138572)) (q (ReplayFast.packedGroup 6 0x13c00c8c87023602540098bd7015600fc149802100a601745a38ca500d2093c1638283199a088413e86f71d4619f495c83b719be01f466d402181363364010800918420064643811b00262f5c67080ab007e02fc0d88f730d660d940d88c87007e198c1278283199a1b2466b83a50711026e009803d17ad008601f8021049d02160938e54804300246108ce100262f5c25a90e719b214140278019190e046c05080ab007e0a34666808502861acc364802119ad02160098bd7007e06c404280bf004a226a042c009184200640098bd7051a333467084b521ce336428280a10a2e1194042862f24c6014c05c805d199e32945ac8295129d0216146803f06b200862fd85f68033004c5eb80a1007e026c67184b503da03cc00c81b11ad206ac010812d017a3fa42fd90ca8033021466f8ce100262f5c04d8ce3096a439c66c842500123084282804f03da00fc05080f30156027463081191ee61acc35c86f31ce61d0c9618cdb0a5e11ac1e780190146071411140a3858e0cec146827f1999027604d8ce300262f5c0e292bc8137004c5eb81c50136004c5eb8459010a337c0438ce100123084081848719b2145c28289308137004c5eb8459010a337c0438ce10b0e126c0048c210362040c235848719b2013c2828425013613243af874107ad026e0428cdf19c2004c5eb81b108b2021c081848719b210940048c21009e11ac34385870936064c05580c7018a0404667809d055e3a746308ccd194a08843c684f10379021e5a380ff008d02160098bd7038a4ada009cce10012308404d8b4701ee004c64381b307fa0214005401381362d1c0558ce10146336c21088070d261cfc0048c21002636a466c83b707a5004e22c809b010e338c5a38ce10146336c21084b501ee337c00581b1257a37b40098c608147116404d808719c6079c01f824f096a2d1c67080a100120f140518c871b5e002c0d88d91035206ac95e8021025a0a340c8876501b1028e07b8009184206cc1fe811f023a336204dcce100123084055803f014e0f140658cd90a0a028c2218dad013631840688c87015239aa068c0a103c21a9c06883dd051a49d2051c0a7019612cc05180091842337c00581b10366321c0f0809d18c2041c0708ce30a5e09342c140e181f6126c07041078352034680a80a1006a0084096877c819700fc9b740a799c2336c0658cd91b52337c20c80a68197336c67080d100b231840048c21082a032c05380899b9e338a02ccce100123084055803f030a022402c8cd90a2e4cf2068c411014e36a422685a481971f646f992c4814f336c6708009184202ac66f800b01f606c40d98c87013a31840098b2119c6161c0534013893202ac01f8585014e338c127859704460b1c00981db0cc60d1c66b40a789321384786409da57a37848058dd8813706140404087968e03dc023407d836e4c4a023cce119ba00246108b47008202ac023924719bd016e5a38ce119be002461080ab0082491a023cce1168e00fc255804709ca12ac0048c21008202ac01f846b090a120c5eb8cd9085a01fc0f88691036206cc39486bb190e1f642a88f8b18c20b1c1c983ab07363f4c6678cd706760f240ef83810cca339a023cce1168e011c26b8483033a3362023c58519c200246108b47008202ac023807d0d2e1dbc6d4903719b1011e5a3803f008e0954382889f167e10ec1868cdb17ae026c02d8c86808f16146708009184201040558cd9085a14149754017a62a01fa005c0ab002e032c0328121168e002c6678047113e029c1498124808f005c2d180ca801704840438121020e0a4c5a38017019601940048c2101a2046c643809d02323184005811719be03ec02380ab007e07c4403846b08e23a8c66e83c10cda226c1148ce3199a126c0d38fbb19ce335c0ef83028243005c065806501a200240908c2081970024610801701960164068812182323aac63040cb8196041e5a380ab010e1f0a068c0ab002e034408e8107168e1f0c14980cb00ca04846678125852e3b7c6664121807e49f2065c293014600fc06590571189041e00b803f26de337c00b8ce101a204740048c21008e02ac083846b0242050c35c87711d1a338c2c385448243337c06880170782041c235805909fe0fcc225812119ca00246108ce10a0211f423f8cdf19b6126400b80d1023a028407d803f15ee133c3af875d1d323a6c1ff818d0b6a16cc2dc8019096e17cc0af87a5199a335c18982d704fd04862358ce10b0e226c671410799be336c24c801701a204740048c21008e041a068cce1002e337c0048c21008e02ac01f8cdd08e203445a3812108224ce2090c01701560024610804719be338466e847101a22d1c01f8fdd26de336a068c43303e1005e66f8cd9002e1094670401799be33640558009184233846ca86a10d6e03ec2828f73002e034208fc0091842011c055938303e1032e5a38ca50156333c5ac921c807b00fc004811f090e0b7c83c80ab024214bc06585290bee0e34770803d002a05b44684121890e3a3208fd0092021047620883c1007e047408f870519bd047e25f841100122f64043411d882200fc2419339010d03860498009184202ac01f811903ba39a4163855081533e1c359409b8956028401f81e10aa20b1c04d81df19ae0b9c0af85f68137338404984ab014200fc04d80f9199e) (ReplayFast.packedGroup 6 0xf3c235847517ae468c0d881c5007a3dca007c00b168e003c66c80d3001e33640058001002633740048c21015600fc67085170a0a22dc0c88525002e11ac23a8bd7003211b47c08cde803311ac328820315321abc00a4017815600240078517184233646708505116e002c0c8816d267e004c66e801719c60ee45a38041079e1cf43a1873b0d360e844038c8706e62f5a00bc00f19b2002c5a380010012308405585210a32064467085150a0a10b445b400f8026000400781a50be9003e0058b47000200fc672801719be003c630801917ae01140048c21023241fc0058b47002602ac01f88070d221aec0b2930b03ba335c67185fb0be900662449054801f00046d984ad20fe0024610800b168e01040098cdd013202ac01f81e30a423cc467182c70942006466b81df2446003c667889f01fa217200cd07f007e3d14911401799ca0024610800b168e0104000801319ba02ac24b80ff086a01fc34d8761002e31842908183099d005e055800b168e339421a80091842010407f807f0d221aec75184bf20fe000401f815d0cf63d640ee8c8719c612e42a881910031002e00080cb19c2002c66f801319ba00246108cd9009e0ee4212846d0a0a0f3c39e873b1139002e6cb8ce10002110c0048c2101563364282800b002e31840c290ef0a2e2f5c43f91350366321a00bcce119b200042218021002633741dc847500123084282804f07aa0024610873d0d761f64044400b8002002c1018da68017000422180808003004c66e8009184202ac66d849f0002005c0d8800b005606146d58cd919c243e43a38e5f1ee6045c792402b99b62d1c06680091842002c00b801319ba336c05580db257e2f5c3a7869b12e203f47e08cce8017002c0008cdb0822016446a400b802e06c40058bd719be000402380ff0055011e0098cdd19b64afc3a7869b002e06c40058bd70002002461080ab12e200ae7a18b46802f000466d801319ba002461080ab008e337c0158dd9168e235402080ff002d00ae0238cdf0002078c66d801319ba00fc2c2802b030a07645eb80fb08e24c3c20880588057011c66f801319ba336c24f8b4711aa00aa023c00119b6004c66e8009184202ac02385850b2a33846718053030a2d1c0bb842117ae4afc084874b19b21dbc81a4053802633740048c21015607a48048c870a9e0682023c0010026337466d83bb00123084055803f1bb22d1c0208ce102ee10845eb92bf081a04243a5873f19b21dbc72a850508d615248d180148057004c66e8009184202ac02080ff005601fc66c869b0ec2132423584710ee62f5a000c0010026337466d83bb093e011c9a186bc808f004c66e8cdb18c2000402992bf08220eec24f80470012308408c806f013202ac01f8f592616321c66b8f2f194a013422e87570cfa08847538ccc80a7004c66e83bb093e4d0c3a3404798c2336c0098cdd001230840558b470082011c02992be808f2d1c0668cda800300246108c610026337466d849f015611ac0008cd908ea2f5c0238b472176013c7ca80538e961d3c6f8869b019219ea023c009184204640098cdd093e02ac0298103074e06c46438ce103aa10547b982b90d650006630800119be11ac66d803f008e2f5c02a8b47089223cc294405580263374055817719c1011e630800119be004c66e8cdb093e002461080ab0212071464381d5008e333c6cb8b47008203f4670842100fe0ae434840479f820422000c46b0012308408c801319ba336c1dd806f013202ac01f847108da2f5c66c805f0ee641e41d381b1190e07540238101199e0abc15b8ce1199a329400082211f05011e0ea80091842046466d801319ba011c35e86bf0d960b2c0cf82c70a9e338c0f38607097a339c16782d5199e0abc666404783aa002461080ab0cf5011621b8ce0807b046c6434021994e2f5a00cc0ed19be2d1c07f8069007e008466b81db003203d430c9393199900660558018804302ac30a8019913e2232009c01317ae00f400c8cd9090e14ba00cc0550362011c00c8c870042338c0048c210236004c5eb8ce101563dcc02286b280ab004c5eb804700a600846718ce100123084055803f017e12142438cdf19b210942c385050a8a0024610876b008b1aec3ec809c807b004c5eb804700a633840048c21007e336c01e80bf08d612142438cdf010a336201ec02119c6338466d800918420064643811b00262f5c05581b1008a00f466c40478042338c00c8c8700262f5c6708459168e011c04380fd19be333c242807d061a336c210806b03620152035c009184202ac084801519b2141410292c480430024610801317ae3384055803f004211ac242848719be336404d80bb00d62d1c95c86930e7e395466d81e71e7a14840c8406b8042004c5eb848719b2121466f846b19c20024610806b010a336a04ecf4318c101ae010801317ae026c05c80bb090e121400c8c87078a027466c8ce119be10942358095007e079c79e818518c201ac0ea85ad088a32c459c8ccf0476339a04ec01317ae026c25a8f7f03ce165c2c1409b80123084670801317ae00842438cd90a0a013c2428cdf084a11ac00c8c87023602ac01f809b017a06c47b986b90e860f5a04dc00918423384282804f084a02ac0298b4725721a4c39f83d6804312d40098bd7007e008495a80c080430024610809b19b2)))) (q (q (q (ReplayFast.packedGroup 6 0x12c83e83ad0051018e27e8f98805341f4197863f240a19c432780290c7e41f419783a300bb0ea46dc4029820600a42d18043022614da025c63f214a41f4197805d011a012a02ec2e502aa103c92784f51179012e83e804b23163d0401b8c75081e3c1c014404ba14a018c047806d0ce241f4072839f075a0ebc0148077059a099458f8b0b064e076c025805d1efe46ba025d01516362c5c00180f9009611d406a8db11f7e123458e84251409035614986e301aa125458e811307f503968528063202a023c83e832f075a00a408d80e51f7e12b408983fb1b61046e02e918b235d039647b848d1141018e338863f0c9e41f41978fb3077e039425c80630b460eb4014406386ae018c1c8408f8c7e429483e832f011e046c6d98121245e11da090d07d065e49fc5878c29184e047e2198042823741f4197927f0c7e040c5878c29184a045e2108042811f429483e832f011e046c08b80428207040c0aa411ba66e43bc86782f11156307c001811b053e3062047c11f011b023c04680df2699047e02188cd1f7e0b946118b0f085a30a207fd27f01fd04763388c688237309c0018c250df2308a08ccfed13e1045e46085bb085a1084675407780ee44a45b1407780ee05d2014c02911ea09ac1328c1882130be44eb410389ea1822080c31124160dc488c825f065103fe867851681f717dc00886ed0ba103de2e58c1c81eb240c35a88270bed03ae1888e95215503a631a80e19c2a1ec48d381310c8d036e27d8900818f2d6405340c58af21e9a053c0ab017e322c030c95b00c2254401088e5018a029c4c9888d02aa14f405291c7130502ae4cb895b0153029c4c980c502664aac4c580e719e214fc0544061818a04cc06d80bf0042031409980a7132601844c580eb02a9018601080c5017e018407080c7029a22348c580aa81c31c4400a8997014e264c3c485790086263c4778d711331018606281330042239405389930aca1c4436c81c10f120184063898301c211fc2c7898f0ae22662070c9831c2a03a44c740c7a6460ef205fc0c7133100864cc8655014e038417d80c50266008449a80be804300840168968804300844ad40eba556322c4cb402181f60cec062813300421c246c980a7132603ac4cc40e1818a04cc053899301c225a44ad80f5111a008438987b91b46265c57f896f06c603da07dc37b133103de062813315fe40744b740f5814e264c062813301c2052c4c592ab132e162c4ad89690cb20084384870b1d421cc4645896f06d608646c591f3072a0a644a840e1818a04cc053899301c225bc4cc895b21560dc43848d9301d74a044c740e1814e0d7c80e8997133203ac25380e11ff503ae053835f203a265c0628993029622342bd80e18f5e1c2c062813301b5031680480a7131603144cb84a712b6450411a895b014e264c4c785ab0796390a062c00b0189036e855895a81b30d0485540c59332031464580c792de029c4c9898f0ae22aec4ad40c5808622344c5813b014e264c29989990afe263a053c09d01b2029c4b7895b132e23944cc80c50d6204cc06340d99332029c4b7895b0c720dc4337809d11ca1ac44c590090dc204cc34740838cde020a06bc45f0dd1034e1f3859081a3156c7dc40cda4f6140a002c60d0009032e2b482da819304cc8ce40c7a012262a062c95b062242ac07387091b261c540629174813b02744cc40c58bba180470982450b6e488c4ca409d814e25bc4ad809d04062232053c209014e083c44640a791ca02ac053813302e605544ad90ab0e221b64172880b0c7e1eec0a8898f006a157c36681bb033225a2060c3cd008502fe8f9895a817b159414f82a1238102ae4728997026e02f4055898a817b23943c08996815723944ad821b01ce150c054c07d01d5029e4ad900913160b6485587110ece263c850853b0147002c021409d814602744c940a386e2028c4c590090266440a051c98f02e6156c05091b1132d02861c99046813b2aec2b8898e813718d48da8371046a261c34440898e024032043c4f509ed02162858998810719c448a408195d60db4545407fa00e005203ec3e71259002e2f7800a80df018497d406ba4be169a034ca171312473c4e5405b8c6e445a02cc56b0a9901566d88edf17f1014e6d88468808f21945b440458ad205f2020c2a50645006e321801b002900fe8348014807b0f2c496402b8e062692010c38b064100663858731217d004e11485f68017379c329863f0ce2002c00c801325a1006632980191e56169a00cc00b1bce18fc3388653139e114c22a83e5003214a40c392008033114c1f28455095e139406b86950c46146c6f485a6802f2d442ff8b9e80171024202800a802705b4198400f826645ba005c5a508e623fa004c0dd05c64c62000c0010012338a000c01719b20004007843b0016016a004c00908d6005c66c8001001e10ec66f801319ba11c45eb805f0156002c5a380ff074e321c83f8497007e079c25c80f30a420b1c0bd40098156002c5a3800f0822002461080410002005c66c843b19be03fc03f869b0ec2004c4ec8cdc802f33840078411001230840058b47008200040098cdd015614141288cdf0882005c3498807010608745eb8fc1113d005e0048c2119c21414055800b168e004c66e83b90002003c020841104a2337c2208ce504de329401f873f1cbe) (ReplayFast.packedGroup 6 0x261c3f981d714e9049e4c3807f008616ac1e5800301ae2b3a073cebb06f2191a06bc5390d162672064c043130e01fc064921f0c8e1ee439c87af01ce098c06b853902f62b3c10790bf14e9035e3b1807f0b560f2c4c380d7034a24c2074d1cf014d035e4c383110e1601fc83f8015008a2b3c0b5898b14a2474405989cc819328640d088f88147000c1a48ac521da028c924823913a1028e1a48ac521da1fea050c043066e224a04dc04300431794053401981ae0732001c0030052026a001ca7d0282000c715809b0146287456d801906e20c440a08411157a14cc01089ef13aa02c409a8aa880332b4c00182030281000e50e800301922b6a001cabd0006006411c89571196049c56d4019919604ec56d832500322872001c0030142026a001cadb0006268406480e880072b6c0a08a1d004e000a09ad1d50ac60dda026c9ef014d000e1b8815702b222fc817870b215604d48d3804d046a1f8c1b886390622026c55d82d1072e15d411287330e320cac00184ef0f22167496e88c882b3467409d8abc82af0dc456288c70e1a4602074c9a1138e049c44a40bf84720be41548da48137055c56c8a7d017e2874074815b01362b6a074cad90c6a055c53e8141016200b400a8a57046a0c44074856f06d6136c3918f8d03aa2b6a0abc14115b2055c01f82350fe62b4c0ac8a1c82af076c4ea814115b2010c01082390bca055a0edcad9028202c400a8241047e08d456d885b005a1fcc52b8ad3244a13cc2ee81da82d73aec3d7872102d5076e29a8815157907662fc808f0782119c01280550b55050656d8a1d1272050453e919d026604fc8048abc828300a456c8adb0caa18c40a08015046a287440480e10e061a0c0ec80a70bca1784021883915ad050650e8939028224b44c383ed07ca08d455e80430a7245020a0c3110ea2050455e41d9846e27520ebc64716061ee20eac2790bee18048ac87a90cd107463a685f6839b1e0c2fb41cb884a010a0e4c271014d071e83f835d038b00b404841bda0fe052a0ddc50d123d05f6321801b0be205f20dbc3190b6105ee29c817a836708d40d5ceaf16520c920d3d141127a18720a4cbdf0292151c5f041a5808a0d2449c41a18a7201120cfd1771efa16920cac5dd0092177a0c8c6430ef5063699482890bf20ab4807418ba39e408c76841858c9a2e7a0c1c35f0705050e3159016802f050c00b4181a4f2169400e85a682fb01ac76f417b8a7e2b12001c0031f0505de00182fe82eb34f42d18cb682e3157c7508e1b0575017660e805c82cb13e42cf851282bf1334546415b86ce29f20acc159157a14d48a0415980fa1c0a0a0c13f0281055e3818a1c82a704fc075414fa02a17d20a6c35f22fd052e006809082932f7c227829b195d050e0a1826504e233fa0a1c97d1a5d04de06e860f081e138c4898290824b042c09241318832010a092d3390bcd048620a80428153169c43885f0813b0fbc18f40998a76010a04bc5730c06404a049c1ad046a0c9418f8133061e03341c340038006024c05381d310ce487c32385e5125a010c1f283db011e1e0c40c409590c23cd440c40938f5e1c2c36a8003103a024c40891cf0151024e00180950126469c11a80150162401c3fc894d10a1024614480b301f5000e090883f0122000c40840918122048405f409184720be40498097054e1bfc39a8ed080bf08e405340038006218c006917f10d9000e0928565024221b40018091012a0264049813110be210c7f186d70da61b640de8e151c36027439b84eb09da15541ae88570ada18fc800852b104644d429e90ab234e0e643f78133046a0bcc28b816d058a0efc02f80d48263025404c8fe30da6386c6bc8858824b1fe4001c86d0242000c092412782764672092c0950132218c41f887310b235e42b887790faa348440e409d812a025c750809d1076217c1a1882e813b3a8470d80950132025c6bc8557068a20da001d2e10242000c04e8aa7024a1354048917f0cde025404980970b2a2cb40e381f917a22f1c29682e70be62f2418a8bd2824b45fc1af88670cde025404980970b3611841038b2d038e2f1c29682d30f8e2f4c5e285bd0a5e2f2a001c66f013a080c049917f21c62cb40e687e90926000c09d8850813b45fc101835f0fd2027409d8125105214ec681882e813b0d7c04a8097024e203c04e882c824f0d7c0e69008813b423c11c809c824b401463d4121805221b208ec5fd13b903260649008823716f410f4103801a009c7de90090f76471c1f081030246051c3e0821111fd040e83f86df125200ea07cc2470085009e27a851301f2009c27a85110292040a07cc0f909ea144483f8257047e24ca081c00d09ea190499a81030639009e27a85110292003490d814f1c56009c08d862701aa3b941c282091d8a32aa08dc4f50ab1009e006802701aa0efc9108629254e3e8c80b40f99f7a38ac80484f50c7e18241df8149005203e433791df0e024b7406241039bd225ca07cc00d0cc503c66378b6f02f2352a072c3371a99023677382c4805f00c4017808c81ab00ec3178284811f4c9c2fb408da3be00ea03bc06500ae1142036c641081501763c18c5d0579012e06e8ee88053029c08e8261214a00a483e832f026640241314029a14a41f4197802904b2096c01a803901ba03b40788171081e01742944029a14a)) (q (ReplayFast.packedGroup 6 0x1405385e10bbe1f7c425807d0fa2298c5648adf0bfa158c32c803c809308d4010809c807f190c002801b046a0c1c01083891276029c1998001007e012468682670e060152024c021000a2094381922513e100fe1838389010a3434356802b849228ba010c01f004200fc015802d20fe36c463a80c9034601240ec828f051a3b7c31184dd00ae081c03b84010975012601680c90fe60d7c1f284d7049a02dc77080f48057008401f8643003e41fc001802b0142438c0e786748057001400f802d120a1ebc3b1802b21421c2c010803f046a4cc400280a700d217848e1402b80a6001400f802d120a1ebc3b1802b004200fc60e8411014e01241a484590796013c2fc85f5057e0ba47708edf0b86125402b83d100ce11d4236806080a7190c00f802d20fe008401f8005183a0d7c05386631b6219d41d283b1030600048f380230c921ebc3db870b0f12021c56280690b1a092450d40498c86007c0028349079624b403a87af0eea3f840c980490cea438a024c01f06be06dc0168021007e012402b8242809300140158021007e307400f80a70c86080419b92568057008401f801f005a41fc77c8f0724c603cc08a8ec31ff2001402982e88043007c1af80050c8600b4010817d0be200442fb806b05de1ad200fc02b003e00ac02180050092190c2f8900f0bea0afc09285c3083500ae015907f01a60124002800d01f609e40de809b0e121c4c75087b900ea1f7441e84791c0d026e0d98014811f1f7470387d109e5012604d803f005641fc38e80b30092177411a8005011d026e00286430be2029c02185e5005600142d387f5046a06f4047c0750f5e1c2c0d5405988b211ba015c00523ce00ac04d80590fb900ae00291e7014e00ac11c86430e0601d447c8a2f0f5e016438580a3027a0c9202cc655014e00ac11c8005011e1c0c070884500b2212a047c005107a23e4508893d259d00ae002808f002a08d43ef802a811f001405386430036277447580a3046a074c04790f081471c742f887f4812b24f4982893e80ff277417c8a8680ab269417c89fe808b17841248ed303a500866d88144800b029c32180950086007c2f2805502f600141998044800b025400f8019000a01ac0cf85a50796015405380950086179400f817b0c961eb46c987af0ec6074430080a3012a015405380430bca007c0bd864b0f5e1c2c03f823520fe033a002c055014e025402185e5003e05ec32587af0e1601fc11a907f000a0084067c0b30139008603f800500aa029c04a80430bca007c0bd864b0f5e1c2c11a80210b8a3fb404e406197b609945f2402180aa025426f807f000a090411f85a30c8223c40448ca71b920c04031831c800b01840028055014e025402185e5003e05ec32587af0e16008403f823520fe07ec10583dd01e60a3404e406180fe08d404a801f00aa010c0bd858b034d015604a8055041e008202ac0a7012a010c2f280190c860ccc0308055024a227c5b982530866353202ac095003e010c05385e500c214e407387b50de21ebc3858643066601fc11a85a3019e01542fb85c51186224c13b8ca701ae197a02ac5a3003e010c05385e50a72039c3d7870b0c860ccc11a8ee101ae3b7c32f805700aa233a06bc3010139033e2d18043060e0aac06781970bf101863218333014e025402185e500fe00646a985a300c2436c1299256819f498c58c889280ff06bc03f4095812a00fa066d331003d026e49683e5013500f675f803d0af903261af839d1ee102f656582491319028638e83e907b200e406440938126196c8e040938cba0a8c0e086d70db2385439b8325017a0e62047c13f139902261178451008501ee1be80fd02ed0116022807f00f6168c092407b808a01fc11a8643008601ec0448d531a7e104c2f88d430b921474884862c811301fc010823524ca1eca03dc6f51aa501860b3807e808b01fc0218d5316e2168c82c804500ab010c03f85a3112612b4010820f040607f46de8f3720fe0fac269800d051a04dc2fb4045808601fc6a985a311262dc482c8033895a44aa010c04300c2179401081910112190c03f801f00c2010c2f283370042015403d82f1006608d42d1804520b2224c06780f724ad011602287f30e0621ea044c64300fe0cdc01082f116e101ee178804300f604ec5b98b130be2190433b40558c86007c0218061004201fc1788337046a01542f28703114500ce03f82f10c86007c19c8043109e0184019805580f62dc2019c8b3114e46244694021909e007e03f801f00ae008411f8ca70116037c087926b00a9008603f801f00ae0084019907f0f0d00ce01c80330ac1008603f82f1003f035c03f801f0042022479d808e8113402406b807f0206007c0374021803e010c01080890a8614fc3a888a48113010c03f8089004208d432587af0e164504757809313e10226044801f01ae01fc11a823d104201fc11a81a6811f31d47de83f1213d022600f80d700fe190c1f685a50be20224810867f0199022600283ed0a1231d404480a0803f471c03f8fbd07c2007c83f808f0452158200fc023003e00941f881f281af009c8e3807f1f7a0f841f8824300fe0326114808e811349ec6fb84f5011101fe00185ab079601fc4c3804301ae2864093898700fe010c2d583cb0006035c07387b70f12032409a817b0b1a2b1209ac63100fe) (ReplayFast.packedGroup 6 0x114010800f00aa196400d8b80801f006c00a8045000a162c058865900dd00160078209013a003c0108053008a006c107801f0009005600a800f0526008403085670036012432a802501de011400f802c804b006c0234015804201842b3801b0092195403e8014801f0094007809d0036021c8af806c804b0164007c00f004201d401f802500ce013400a402580ce01d4022801b00a201842b386591e51006e02080770006009400d804500420c4c02f87f3009e37bc016c2010009006e012802109da0104030907f06c200b404b809100aa006c2f580c101950096012804500420254027808100be02bc13c8457040601a204ac585001a3cfa03dc45923f6000a036c02500890166017804500be000a020c05900aa008432e808700da00bc00a80450626000c276819902e21b4c3848041037d01b602c80550042028404a804480b3016404f80b1001e008400a80490fe6013c00180a5218a1164237868100f616ac1e583490ed21c4c03640a58eee3854036405980ce027c02c8048813f003c022405981620db400a809f05420a7402c8ece813f489c14c877e812b0ad4001407b814a013a037c6831c2a0054036d255014d01a609d800480b338d47c64047813a006c04391f2804b0d74331867500b2014c036806f03fa00bc012800d005a36448d4806903890096017800d004a46a40b78142804b00bc0598069005e0c6c18c807b004a011a047c657000501ee3158629080618ba037c02f001a01ba036c02f001a01b4037c5970cc501b6017802d00b207f4029800d00da05b40d490170c5618a4293806f00f60d541c78fc701c636f42c482c1017203541e283bf091501ee04f8281041a03ca037c3c7005d01b6017802d001a225c2949017020e058a02cc02f005a00740298155067200140068059046207bc0948fc480b300bc7a5810b1ebe0baa029cf3b005f003c00e8087003600bc033919d009100be1ad8db7012a006c00e808721561c2470d804f0042012400180d9218a01640644027862218e4168401da012471c7de8027003a00bc03693310b46003c029806f01fa0452037c0e5219e0cdc5b780cd1a95014e00e933100f6082419c838900ea03ec0708d36804f01b4013802f00dd009e00e802f000a01b499884f5004e38247338337232a023c2f8810f0b4a03ec078402f80da00740a38fbd07c200bc03486de805f01b47de85a309ea00749988e2b238e1f14061823502664654047810f005e014a036d007015601b400e810300ee027409980030cae02a2036ce67003a01b400280c5112e184c25c820f03f6160a062c01d09ea4654499406da66202ac00e84f502e603147de87bb02a20cdc0919195011e17c403640c5a662007473380f1003a4a4a055ce67266200747159007001e02ac3f984df00f60312055c01d000a4cc405540f189be01ec6378d4b02f237d45b740c5800a03fc19b80f081570e2419c8075219e20ca036c10f01f500f601a83191c1e08a48cb402f8caa00f4579401d803a02ac062401d815618fc0148c690bd201b4337900921a616942d3802f003902ae31f8029015631a42f48661201206042d38883212902ae7de83e109ea402431f857902fe49ba04ac0a7002a025403b801b239e1c4c3638048815347cc00d405f80aa0ad4010400f80be1fcc0548193001e008400180ef009202ac00d804f239e435c3c7407d803605a4053405f80ce03bc024801b06e20c444f780aa801f003c02f80ee801f03bc00791c700f9003e00191c7001e1574030400f8006195c007900881df00b400a40a981520d7c331811d01de0e941008353087218ac3148fc31e2217d208ec0ef06be12cc25a83a504020d4c21c916c8153047483f80a8823b0d7c146931f06a902a60fb86d0814b0324010405180a2019a029c077013a45ba023c6df015100f6023803d014a014a08ac3e7115d043e06980a681f703ec07ec5950b321b8207dcd4d24fe2dcc08f8d5281eb0c1408b827a8087105c02140ed883a010a073c42900850386218804281af107c02140d38bc6010a067c4270085033621b8042819314cc021400981da002205bc63b1c410026071800881670d742e640a3a0fe111a050d07f01650276001855f00a900fe1898311007d026e2628042812f41fc0c64005800a2342040c005010102560028ab0811f00145734087800a400a03ec005124501ee00284c680ef00144954075800a48ea034c00510dd019e0028a8a80c3001455a4055800a251a029c00513c5013e0028ae0809300145754047800a2ae2022c00514cd00fe00289f2807b00144a54021800a2b3200fc13b22bd006e0028a2c802b277c002c0cd003e006c0588015046a0084002803d07261fcc0478021003600148f3801f0162005411a8293014e01d484887af0f6a1c2c3788eaf14c629a44188a5d13e2025c12491ef008a09d4166807a807b029c01e85e1000a006c00f80b1002a01d43d7870b009100f600d8005003e02c400a8c1d0c860ccc00080af05620aac0108389014e1ab40238d0d17d2099c69c85f10b4611342228d311a6a1344699401b800a00f40ca80750f5e1c2c00d82350042029c75783ef23a226b201ec0cd003e00fc3f9858b007a00148f38021014e013c029809500e1014e0108fb71a023b02027c00515662ba408e8fb6807b007c01f87f30042))) (q (q (ReplayFast.packedGroup 6 0x1d42a080250056029c09280290192029c03a8017005e41fc067816104da2e145a287c518ea08b2017c001015e04ec07389a91ade31d484a9203045900ae03a8025010a00bc01480c91b0e07245cb402993ae029c033818b1445009601280291a5603345b04029823e03845b2402596c634a40b08d2e80470be4053402180de000200fc09b0139003e03f80a6801b3cbc84a8db118ea015c009803a8003030433080210002011402e400180421e0c0248029003a01d4079802b00020324011800d001e05244eb400d8b96096400f800c801f329c007808d0061008e09580f70b46008a000c02100ea1e0c0008d051cfe3d42000c0690052275c00080a7134a0094080402b803a273400e80a10042091402485dd014e09cc50c402181e600ac0108035008e00a4019800f8046003a010c02b0042329c0288167094501460248029036a00742d58057001a090a015c0490dca012401085a3018d00860608029025203cc08d804700560114010402b82520142000c04515d2029c000802b05da09742fb402b84b6029c000c02b0001007e6d9801e80a304346e48ca70265007e2569015003d00fe57180c9159d00e60338371144500d601a81cb023e2daa01acd3f01ce2dc2018cce9008d008e0118b6d033a34ea011c121022e2daa010c02116e2039c0768d3f1ec2350a010c1cb023e04c45b58f6116d90066097812d0c59003600680391202004c011808b014a01f409a92770cc201d411385a722ba1754115801906a2050200cc661012a07ac05c400d804201d400c80130046022c00680a7002e09a409880d700e5008600692768033089c006c07d007e003401080530b463fcc03a80190026008c04580648043008c006803f1fd600d401081071eea028a010c013004600e433080ab0c4e00c4069400d8026008c045809501f2036402a80130046022c04a80f90246003493b822700ea005a006c013004600fc045809501f2168c0108c5d02460364028800d00ab020c02a400d824631743c18089168a2d5c5b18295001a038a044c0ed1a4609ac6614051808e2cdc02a8051172d015604c80c9015a040c10181150cc500862d180950026008c0458089166e008406f8b771ab2045c6b04021812a004c011808b1fd60f2c08280550026008c045812301b2008404882dd00ea08cc058830f102e03ba082c095023e04c45ba80df8246008404882dd00ea3e743cb4089808e023404a924b024601565bc80ed1ab500fe009802301160222018c0390062008c0c1403d807a00fc02a8b62811b047c0988b6c80ab010c691403f824206745af403d96ba346c08b8d1e8027041408880df002600e401f8b3900a61984046801d009e162c20785cf004637dc089810b0b4e45742fc82351bd2000c22c84eb0a3a050c7b8803d0326070c0ff85570eee1bbc0a280a7002e17b408e8055019a34aa0a2c0a7002e17b408e80e1023e09da0a1c0130072037c01f8b39081e014c088810b003a173c7278141814e04f636180170107020c06480d8807f00e406f8013081e01f401f4063a4662b8a01fc03901be004c6fb840f044e1752009c03f0226042c08280df01ba004c07286108027007404485a71fd6004c247403f807e01f4089810b0112168c031869480cb00840534063806a042c08880dd04b63d04063403f80fa0374089810b0112168c088820d04b601bc0634021804200fc13d4013811201940548063002619b2039c117173100861b4819b022e01ca00ac021002901fe010807e800b0534002413b830a001209cc71b000904de010815e826b31a400240858042021206dc0db0009020e04180048267008416141298042182a093c0211d990496010865e82470084319411d8042191208dc0210901045601083ea821f008444141078042245a081c021122903fe010871e81fb11cc00240fba5c20012079c2df000903c6010825281df008409c40e58bb20012056c0210159038e010899a81b3008448540d5a5ba0012069c0211f15031687e8004818745fc00240c19e8e001205cc0211de502ce01087bc815f193c00240ab8cde0012054c63f0009029631e80048143008453a409f8042210204ec02114e1025e0108918812b00841c4409180420c2a043c021071d02060108a8680fb17a40024077804227fa03ac021060d01be010833080db17bc0024069804226c2033c021150501860108a0280bf00845464059804228f202acb99169e099c5b040539bce0012005c00b000900be50c802114ea0dc401780a680a3331c1358d28800f0084003404f939e0012023c00505be011a024c65300090036006805c808f00141968d4b008e40540248b6f033a246c69e4049809e011c02480df1ec216aa027c005008e40543298e5b0dda17d2024d3390b55011e6a58d41022e2dbc6538d4b01ae045c5b781211a7a2fac99c8d4d1a7a3f4468780dd0dda353c0ba811b04b60002022c32d000901060698ae8807f04c40cd402d814e00b4567402f8042001453a8311072e496439982350e324b7405b8ac8805b008450c8a7506e204040168ac90492009a016c0050e3600945624029995a0012012c571000500860148004803f476c26f401b800a174c12d4015842e37b2007cb711a7e010c6a14005803a012432a8021000a162c00d804f0f7e386c007802f0006431422c8162801f) (ReplayFast.packedGroup 5 0x1dfc4f88a19014e195449e8a1105ee3e4c2b388f90e260d7c18f830f017d00262d38235002a00240108077003228a431b800122b2071c4f840218012169c00c80a70b4e08d48d387090e2a008404080b7038e000a010c5a7046a10bc00a4019803a090406280e5077e002c1f94009803a02c401685a7046a002403b80970622469c09f85690e121c5400c80c5027245341e58067019246b200cc077013e029c00a80810dd6052c02c4009803a02c493b802d014e169c11a8015001200a4015842f1eda096447c89f1027e0d7459180c301650056047804f014e0024019800b0152009c517800924ee096400c80b10029006600e8ae300c6137c6c38cfb019202f200ac01d004e169c03585a5015e198493b802100120964053802f006e006401280b301fe0054313813c805f16942d380af0cc2043c93b86df0db6058c91c4025803a384401b8ca71e5e009452a8694804f007451780a7005e013c2c58035014a1f142d380c50c5a08d41e584eb234e1c443b38acf004e141a01ac04113c205a407e80708067002c020402f809e00ba018c05f15d21c944f0402f80ea021469780278016007401f4003800622b46df401f809e288a008c0a9065634840ae8e32800f007c0334003826e01da000c02700da00440008079004e000c2d7860100ee029c476800701ea3e9403a80f11fda3ae407c40118c0216bc00880268003009c2d7860100020046036814e8003029c0178001002208d4013800300ee23b411c89a5035a02544f8836d006500be03680268023009c018806d0c0216bc0018027000f004403b80a70b4617dc13c8007045200bc01e824100270be44d240119e5e015c06e801300ee004413c802e8063009c47685ab0dca00c2019cb750b7a2d22018cb3d0b7a2d02013c027000618042fb85a704f24574035802f846a090c9138118804f01dc001c02f004e18042fa845901d21c2470d8715014e007405b80a10cca0344001402f86e2009c188804c804f18040538249004e16bc03485f7038e09e409b80591f1a423405b402786e2009a000c541000100ae795800080531e7c00040258312000200dcb370001002603e8008802b079404340098002029405780ab0042002400d8661021e061c93b80d504821df400a88968013029401281290012049a012c001014a02bc010866103fe006c087818f015600a405a80bb004a089c0b280e5018a1d648fa8f7c804b008400d80a5015e198408781f503fe0092014c02103ea0294057866103fe006c08782c10f06009605284c28037007400d840901c9006e05280af01560094895804b096212b400d85d6804b029400080af0156)) (q (ReplayFast.packedGroup 4 0xc1b280010142029c2d7800b0162017403b824901f6001c26f800d00cd000e0538013000600042d781c7003a092431d80a1012e04dc0a9400380ee000600980a70002000c4a480151b42004a006c0c919f1000e00a8da1000a177400688f88003029c0098017003228bc0008003037627c200cc0151fe5005e00e81b1005a04fc2d7863b049206e407588750296000a009c0a70026005c04b8019000a17743928017002623e200bc01d003208e4016813f064a1c2c398800b1da2007400c802d0036005c030401b847204fc192870f0f2600142ee8637000201dc18882490b7e454c2e0861f0086032a00cc069134a00142ee85af001a00c2009c013014e28bc00bc0050bba16bc0184013814e006400b80130002006402d801521c622b200cc077002f005400b90e30005005e000831104924a5c05b87170e16473c034401580360012006c00104920dc48ba86690fa6188426c4009803a00b2002c009003a169c03a80a7005a013c0029203212a31d4054800b001a032400b822d018a3072002c005014e169c11a80150072019c0848f84800b007400a865500ee28644d2800511f204fc2b48093003d001600e85a7003208d403b8015134a008c3bf89f11432001407e85a51a32288c06483cb00f5006600e85a7046a01dc00a89a50046) (ReplayFast.packedGroup 2 0xb000a01f40008a29000e001403e80010102001403e8001001a003c0018008801b001403e80a706e204041ca856d0e661cbc38c8d93065600440ae862b01b614a2004c0090d622512003c00500fa00045744003802a3682000c01d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29238 : (runProg 6 (evenMask 217) (s29238,get4 s29238 0) p29238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h80 h84 h90 h91 h107 h108 h109 h110 h114 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4142 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z796 80),(R Z5441 u91 91),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1791 u43 43),(R Z7027 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2825⟩,⟨⟨Z164,(R Z4743 u109 109),Z164,Z164⟩,⟨Z1051,(R (R Z5631 u109 109) u127 127),Z1051,Z1051⟩,⟨Z1943,(R Z7287 u108 108),Z1943,Z1943⟩,Z3323⟩,⟨⟨(R u7 Z344 7),Z4967,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),Z6723,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2140,(R Z7633 u28 28),Z2140,Z2140⟩,Z3545⟩,⟨⟨Z574,(R Z5141 u84 84),Z574,Z574⟩,⟨Z1577,Z6857,Z1577,Z1577⟩,⟨(R u107 Z2434 107),(R Z7838 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4366 u91 91) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z7097 u28 28),Z1827,Z1827⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4802 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1089,(R (R Z5705 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u7 Z1992 7),(R Z7392 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),Z4992,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6745,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),Z7713,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3591⟩,⟨⟨Z625,(R (R Z5214 u91 91) u109 109),Z625,Z625⟩,⟨(R u80 Z1640 80),Z6884,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R Z2530 u50 50) u53 53),Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4460 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z909 114),(R Z5520 u127 127),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1850,Z7147,Z1850,Z1850⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z296,(R (R Z4865 u56 56) u120 120),Z296,Z296⟩,⟨(R Z1126 u118 118),(R (R Z5767 u109 109) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2032,Z7547,Z2032,Z2032⟩,Z3427⟩,⟨⟨(R u26 Z460 26),Z5040,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1470 u30 30),Z6799,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2261,(R Z7749 u28 28),Z2261,Z2261⟩,Z3635⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5261,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),Z6910,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2638,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4662 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,(R Z5571 u127 127),Z973,Z973⟩,⟨(R Z1897 u53 53),(R Z7217 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4913 u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5850 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,(R (R Z7593 u28 28) u108 108),Z2078,Z2078⟩,Z3495⟩,⟨⟨Z505,(R Z5103 u84 84),Z505,Z505⟩,⟨(R u126 Z1541 126),Z6834,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),(R Z7787 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3696⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u114 Z1746 114),(R Z6982 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2675,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z800 80),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u107 Z1799 107),(R Z7033 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2850 u56 56)⟩,⟨⟨Z189,(R Z4754 u84 84),Z189,Z189⟩,⟨(R u117 Z1058 117),(R Z5646 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z7339 u108 108),Z1963,Z1963⟩,Z3333⟩,⟨⟨(R u71 Z364 71),(R (R Z4976 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6727 u108 108),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2159 u58 58),(R Z7674 u108 108),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3563⟩,⟨⟨Z580,(R Z5152 u84 84),Z580,Z580⟩,⟨(R (R Z1601 u91 91) u127 127),Z6863,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2465,(R Z7845 u108 108),Z2465,Z2465⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z7103 u108 108),Z1831,Z1831⟩,(R u121 Z2957 121)⟩,⟨⟨Z269,(R (R Z4812 u91 91) u127 127),Z269,Z269⟩,⟨(R Z1098 u30 30),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),(R Z7497 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3384⟩,⟨⟨(R u65 Z427 65),(R Z5001 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R Z6754 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7723 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3606⟩,⟨⟨(R Z647 u109 109),Z5222,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u80 Z1644 80),Z6889,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z5531 u127 127),Z926,Z926⟩,⟨Z1857,Z7155,Z1857,Z1857⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z4878 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z7561 u108 108),Z2052,Z2052⟩,Z3441⟩,⟨⟨Z473,(R (R (R Z5055 u56 56) u120 120) u127 127),Z473,Z473⟩,⟨Z1481,Z6809,Z1481,Z1481⟩,⟨(R Z2266 u43 43),(R (R Z7755 u28 28) u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3645⟩,⟨⟨Z683,Z5270,Z683,Z683⟩,⟨(R u65 Z1703 65),Z6923,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2647,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R (R (R Z5585 u56 56) u120 120) u127 127),Z980,Z980⟩,⟨(R Z1919 u109 109),Z7241,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4930,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),Z7603,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3503⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1553,(R Z6839 u28 28),Z1553,Z1553⟩,⟨(R u62 Z2367 62),Z7801,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3715⟩,⟨⟨(R u71 Z742 71),(R Z5421 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z6992 u28 28),Z1753,Z1753⟩,(R u114 Z2694 114),(R (R Z4039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4243 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z805 80),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1818,(R Z7049 u108 108),Z1818,Z1818⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z194,Z4771,Z194,Z194⟩,⟨Z1070,(R Z5655 u109 109),Z1070,Z1070⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7358 u28 28) u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4981,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6737,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z7693 u28 28) u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3569⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6867,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R (R Z2480 u16 16) u64 64),Z3787⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4409 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5508 u91 91) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z7126,Z1835,Z1835⟩,(R u57 Z3019 57)⟩,⟨⟨Z288,Z4828,Z288,Z288⟩,⟨Z1108,Z5736,Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z7515,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3390⟩,⟨⟨Z436,(R (R Z5018 u56 56) u120 120),Z436,Z436⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z6760 u108 108),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2241 107),(R Z7733 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3615⟩,⟨⟨Z652,(R (R Z5244 u56 56) u120 120),Z652,Z652⟩,⟨(R u80 Z1651 80),Z6893,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2614,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4579 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R (R Z5548 u56 56) u120 120),Z942,Z942⟩,⟨(R Z1866 u108 108),(R Z7167 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u7 Z315 7),(R (R Z4901 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5788 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z7579,Z2057,Z2057⟩,Z3449⟩,⟨⟨(R Z487 u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1495 u125 125),(R Z6814 u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2316,(R (R Z7763 u28 28) u108 108),Z2316,Z2316⟩,Z3654⟩,⟨⟨(R Z703 u110 110),(R Z5276 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1735 u50 50),Z6929,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2659,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R Z5605 u56 56) u120 120),Z989,Z989⟩,⟨Z1928,(R (R Z7253 u28 28) u108 108),Z1928,Z1928⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z332 71),(R Z4954 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R Z6063 u28 28),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z7613,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3512⟩,⟨⟨(R Z540 u91 91),(R (R Z5126 u84 84) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1560,(R (R Z6844 u28 28) u108 108),Z1560,Z1560⟩,⟨Z2404,(R Z7819 u108 108),Z2404,Z2404⟩,Z3732⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1758 114),Z7016,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R Z2717 u84 84) u120 120),(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4338 u91 91) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z809 80),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1823,Z7082,Z1823,Z1823⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4781 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,Z5670,Z1080,Z1080⟩,⟨(R u7 Z1984 7),Z7367,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3357⟩,⟨⟨(R u1 Z389 1),(R (R Z4988 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6741,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2226 107),Z7703,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3575⟩,⟨⟨Z609,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z609,Z609⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6876,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u80 Z2500 80),Z3821⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4430,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z875 26),(R Z5513 u109 109),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1843,Z7140,Z1843,Z1843⟩,(R u57 Z3031 57)⟩,⟨⟨Z292,Z4842,Z292,Z292⟩,⟨Z1116,(R Z5752 u127 127),Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R (R Z7527 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3420⟩,⟨⟨Z453,(R (R (R Z5033 u56 56) u109 109) u120 120),Z453,Z453⟩,⟨(R (R Z1445 u84 84) u91 91),Z6774,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2256,(R Z7739 u28 28),Z2256,Z2256⟩,Z3619⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5251,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u1 Z1666 1),(R Z6897 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2621,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5564 u109 109),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1871,(R Z7184 u108 108),Z1871,Z1871⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z319 71),(R Z4908 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,(R Z7589 u28 28),Z2069,Z2069⟩,Z3456⟩,⟨⟨(R Z491 u90 90),(R (R Z5097 u84 84) u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1499 u125 125),(R Z6829 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2351 62),Z7777,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3670⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z6964,Z1740,Z1740⟩,(R Z2663 u113 113),(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4733 u84 84),Z141,Z141⟩,⟨Z1023,(R Z5616 u127 127),Z1023,Z1023⟩,⟨Z1936,(R Z7274 u108 108),Z1936,Z1936⟩,Z3318⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z6495 u28 28),Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R Z7623 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3522⟩,⟨⟨Z555,(R (R (R Z5135 u56 56) u84 84) u120 120),Z555,Z555⟩,⟨Z1565,(R Z6852 u108 108),Z1565,Z1565⟩,⟨(R Z2424 u43 43),(R Z7827 u108 108),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3739⟩,⟨⟨(R u80 Z788 80),(R Z5433 u91 91),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1787 u43 43),Z7020,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z4111 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4162 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z797 80),(R (R Z5442 u91 91) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u107 Z1793 107),Z7030,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2842⟩,⟨⟨Z165,(R (R Z4748 u56 56) u120 120),Z165,Z165⟩,⟨(R u117 Z1053 117),(R (R Z5635 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,(R Z7288 u108 108),Z1951,Z1951⟩,Z3325⟩,⟨⟨(R u71 Z361 71),Z4969,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z6724,Z1222,Z1222⟩,⟨Z2149,Z7636,Z2149,Z2149⟩,Z3546⟩,⟨⟨Z575,(R (R (R Z5145 u56 56) u84 84) u120 120),Z575,Z575⟩,⟨Z1581,Z6858,Z1581,Z1581⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7839 u108 108),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4367 u91 91) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1828,Z7099,Z1828,Z1828⟩,(R u57 Z2947 57)⟩,⟨⟨Z247,(R Z4803 u91 91),Z247,Z247⟩,⟨Z1092,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1092,Z1092⟩,⟨(R u7 Z1993 7),(R Z7394 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3376⟩,⟨⟨(R u65 Z421 65),(R Z4994 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6746,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u107 Z2234 107),(R Z7714 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3593⟩,⟨⟨Z628,(R Z5215 u91 91),Z628,Z628⟩,⟨Z1641,Z6885,Z1641,Z1641⟩,(R u114 Z2602 114),Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4467 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5522,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1851,(R Z7148 u108 108),Z1851,Z1851⟩,Z3071⟩,⟨⟨Z298,Z4866,Z298,Z298⟩,⟨(R Z1127 u118 118),Z5769,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,(R Z7548 u108 108),Z2035,Z2035⟩,Z3428⟩,⟨⟨Z462,(R Z5041 u127 127),Z462,Z462⟩,⟨(R Z1471 u30 30),Z6801,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2262,(R (R Z7750 u28 28) u108 108),Z2262,Z2262⟩,Z3641⟩,⟨⟨(R u80 Z679 80),(R (R Z5265 u56 56) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1694 65),(R Z6913 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2644,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4663 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,(R (R Z5578 u56 56) u120 120),Z974,Z974⟩,⟨(R u117 Z1900 117),Z7220,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z325 71),(R Z4914 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),(R Z7594 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3498⟩,⟨⟨Z514,(R Z5105 u84 84),Z514,Z514⟩,⟨(R u126 Z1542 126),(R Z6835 u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2362 62),(R Z7791 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3708⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5312 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1749,Z6985,Z1749,Z1749⟩,Z2676,(R Z4017 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z801 80),(R (R Z5453 u91 91) u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u107 Z1805 107),Z7042,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2851 u53 53)⟩,⟨⟨(R Z190 u84 84),(R Z4757 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1060,(R (R Z5650 u56 56) u120 120),Z1060,Z1060⟩,⟨(R (R Z1971 u110 110) u118 118),Z7346,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3337⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4977,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6731,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2161 u58 58),(R Z7682 u108 108),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3564⟩,⟨⟨(R u80 Z583 80),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6864,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R Z2475 u64 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z5502 u91 91) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z7105,Z1832,Z1832⟩,(R u121 Z2963 121)⟩,⟨⟨Z270,Z4813,Z270,Z270⟩,⟨Z1103,(R Z5730 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z7502 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R (R Z5009 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z6755,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7725,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3609⟩,⟨⟨(R Z649 u109 109),Z5224,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u80 Z1646 80),Z6890,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4510 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R Z5539 u56 56) u120 120),Z935,Z935⟩,⟨Z1860,Z7158,Z1860,Z1860⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4880 u56 56) u109 109) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5782 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),(R Z7562 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3443⟩,⟨⟨Z479,(R Z5056 u127 127),Z479,Z479⟩,⟨Z1485,Z6810,Z1485,Z1485⟩,⟨(R Z2267 u43 43),(R (R Z7759 u28 28) u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3647⟩,⟨⟨(R u80 Z689 80),Z5272,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,Z6925,Z1712,Z1712⟩,Z2649,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4722 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5586 u127 127),Z982,Z982⟩,⟨Z1924,(R Z7244 u108 108),Z1924,Z1924⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z329 71),(R (R Z4934 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z7605,Z2083,Z2083⟩,Z3505⟩,⟨⟨(R Z519 u43 43),(R Z5113 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1554,(R Z6840 u28 28),Z1554,Z1554⟩,⟨(R u62 Z2368 62),(R Z7808 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3725⟩,⟨⟨(R u71 Z745 71),(R (R Z5423 u91 91) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1754 114),(R Z6996 u28 28),(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u114 Z2695 114),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4314 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z806 80),(R (R Z5465 u91 91) u109 109),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1819,(R Z7058 u28 28),Z1819,Z1819⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4774,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5656,Z1076,Z1076⟩,⟨(R (R Z1976 u110 110) u118 118),Z7362,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4983 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6738 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7695 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3570⟩,⟨⟨Z599,(R (R (R Z5175 u56 56) u84 84) u120 120),Z599,Z599⟩,⟨Z1606,Z6869,Z1606,Z1606⟩,Z2488,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4417 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z859 u113 113),Z5509,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1836,(R Z7128 u28 28),Z1836,Z1836⟩,(R u57 Z3020 57)⟩,⟨⟨Z289,(R (R Z4835 u56 56) u120 120),Z289,Z289⟩,⟨Z1110,(R (R Z5744 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z7518 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3412⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6762,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2253,(R Z7734 u28 28),Z2253,Z2253⟩,Z3616⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨(R u80 Z1652 80),Z6894,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2616,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5550 u127 127),Z943,Z943⟩,⟨(R Z1868 u108 108),(R Z7168 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z7581,Z2058,Z2058⟩,Z3451⟩,⟨⟨Z488,(R (R Z5088 u84 84) u91 91),Z488,Z488⟩,⟨(R Z1496 u125 125),Z6818,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2318,(R (R Z7764 u28 28) u108 108),Z2318,Z2318⟩,Z3661⟩,⟨⟨Z705,(R Z5285 u109 109),Z705,Z705⟩,⟨(R Z1736 u50 50),Z6931,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z2660 u113 113),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R Z5609 u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1930,(R Z7261 u108 108),Z1930,Z1930⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z333 71),(R Z4955 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z6095,Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z7614 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3517⟩,⟨⟨Z546,(R Z5127 u84 84),Z546,Z546⟩,⟨Z1562,(R Z6846 u28 28),Z1562,Z1562⟩,⟨Z2409,Z7821,Z2409,Z2409⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R Z5429 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z7017,Z1760,Z1760⟩,(R u117 Z2761 117),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z810 80),(R (R Z5472 u91 91) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1824,Z7084,Z1824,Z1824⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4782,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z7379 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3359⟩,⟨⟨(R u1 Z392 1),Z4989,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6742,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2228 107),Z7705,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3577⟩,⟨⟨Z615,(R Z5208 u91 91),Z615,Z615⟩,⟨(R u80 Z1635 80),Z6877,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R (R Z2501 u108 108) u110 110),Z3822⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4439 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z878 26),Z5516,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1845,(R Z7141 u108 108),Z1845,Z1845⟩,(R u57 Z3033 57)⟩,⟨⟨Z293,(R (R Z4846 u56 56) u120 120),Z293,Z293⟩,⟨Z1119,(R Z5761 u109 109),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z7529 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3422⟩,⟨⟨(R u26 Z456 26),(R Z5034 u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1447,(R Z6775 u108 108),Z1447,Z1447⟩,⟨Z2257,(R Z7741 u28 28),Z2257,Z2257⟩,Z3620⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5255 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u1 Z1672 1),Z6898,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2623,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5565 u109 109) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1893,Z7185,Z1893,Z1893⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z320 71),(R Z4909 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z7590 u28 28),Z2071,Z2071⟩,Z3458⟩,⟨⟨(R Z492 u90 90),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u126 Z1530 126),Z6830,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2354 62),(R Z7778 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3689⟩,⟨⟨(R u7 Z722 7),(R Z5297 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1741 114),Z6966,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R Z2665 u113 113),(R Z3915 u91 91)⟩⟩,⟨⟨⟨Z161,(R Z4736 u91 91),Z161,Z161⟩,⟨Z1044,(R Z5625 u109 109),Z1044,Z1044⟩,⟨Z1937,Z7276,Z1937,Z1937⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R Z4964 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,(R Z6551 u28 28),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7625,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3524⟩,⟨⟨Z561,(R Z5136 u84 84),Z561,Z561⟩,⟨Z1566,Z6854,Z1566,Z1566⟩,⟨(R Z2426 u43 43),(R Z7828 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3752⟩,⟨⟨(R u80 Z790 80),(R (R Z5435 u91 91) u109 109),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1788,Z7022,Z1788,Z1788⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4170 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z798 80),(R Z5443 u91 91),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u107 Z1796 107),(R Z7031 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨Z166,Z4749,Z166,Z166⟩,⟨Z1054,(R Z5637 u127 127),Z1054,Z1054⟩,⟨Z1954,Z7313,Z1954,Z1954⟩,Z3326⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4971 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1229 u84 84),Z6725,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,(R (R Z7648 u28 28) u108 108),Z2151,Z2151⟩,Z3547⟩,⟨⟨(R u80 Z577 80),(R (R Z5147 u84 84) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1582,(R Z6859 u108 108),Z1582,Z1582⟩,⟨Z2454,(R Z7843 u108 108),Z2454,Z2454⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z5492 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,Z7100,Z1829,Z1829⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨Z267,(R Z4806 u91 91),Z267,Z267⟩,⟨Z1095,(R (R Z5714 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u7 Z1995 7),(R Z7491 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3380⟩,⟨⟨(R u65 Z422 65),Z4995,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6751,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2235 107),Z7716,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3595⟩,⟨⟨Z631,(R (R (R Z5219 u56 56) u91 91) u120 120),Z631,Z631⟩,⟨(R u80 Z1642 80),Z6887,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4502 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5525,Z917,Z917⟩,⟨Z1854,Z7153,Z1854,Z1854⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z302 7),(R Z4867 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),(R (R Z5771 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,(R Z7553 u108 108),Z2041,Z2041⟩,Z3430⟩,⟨⟨Z467,(R (R Z5048 u56 56) u120 120),Z467,Z467⟩,⟨(R Z1472 u30 30),(R Z6802 u108 108),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2264 u43 43),(R Z7751 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3642⟩,⟨⟨(R u80 Z680 80),(R Z5267 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1698 65),Z6919,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2645,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4698 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R Z5580 u127 127),Z976,Z976⟩,⟨(R u117 Z1903 117),(R Z7223 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3231⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5852 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),(R Z7595 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3500⟩,⟨⟨(R Z515 u43 43),(R (R Z5107 u84 84) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1546 126),Z6837,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),Z7798,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3710⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5418 u91 91),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u114 Z1750 114),Z6987,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2686,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4187 u84 84) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 Z802 80),(R Z5454 u91 91),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u107 Z1808 107),(R Z7043 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u117 Z2863 117)⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u117 Z1064 117),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),(R Z7349 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3339⟩,⟨⟨(R u71 Z366 71),(R Z4978 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6734,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2162 u58 58),(R Z7688 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3566⟩,⟨⟨(R u80 Z584 80),(R (R Z5156 u84 84) u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1603 u127 127),(R Z6865 u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2477 u16 16) u64 64),Z3773⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4383,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z7114 u108 108),Z1833,Z1833⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z272,Z4816,Z272,Z272⟩,⟨Z1104,(R (R Z5731 u109 109) u127 127),Z1104,Z1104⟩,⟨(R u71 Z2010 71),Z7505,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3386⟩,⟨⟨(R u65 Z430 65),(R Z5013 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z6757,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7727 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3613⟩,⟨⟨(R Z650 u109 109),(R (R Z5232 u56 56) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u80 Z1649 80),(R Z6891 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4543 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,(R Z5543 u109 109),Z938,Z938⟩,⟨Z1863,(R Z7159 u108 108),Z1863,Z1863⟩,Z3115⟩,⟨⟨(R u7 Z306 7),(R (R Z4882 u109 109) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),(R Z7568 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3445⟩,⟨⟨Z481,(R Z5059 u84 84),Z481,Z481⟩,⟨Z1487,Z6811,Z1487,Z1487⟩,⟨Z2308,(R Z7761 u28 28),Z2308,Z2308⟩,Z3649⟩,⟨⟨(R u80 Z690 80),(R (R Z5274 u56 56) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1723,Z6926,Z1723,Z1723⟩,Z2656,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z5595 u56 56) u120 120),Z983,Z983⟩,⟨Z1925,(R Z7248 u28 28),Z1925,Z1925⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4952 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5991 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z7607,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3506⟩,⟨⟨(R u107 Z523 107),(R (R Z5114 u84 84) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1557,(R Z6841 u28 28),Z1557,Z1557⟩,⟨Z2401,Z7810,Z2401,Z2401⟩,Z3727⟩,⟨⟨(R u71 Z746 71),(R Z5424 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1755 114),(R (R Z6997 u28 28) u108 108),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2700,(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4322 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z807 80),(R Z5466 u91 91),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1820,Z7059,Z1820,Z1820⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4776 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5660 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1977,Z7365,Z1977,Z1977⟩,Z3353⟩,⟨⟨(R u71 Z370 71),Z4984,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6739,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7698,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3572⟩,⟨⟨Z603,(R (R (R Z5184 u56 56) u84 84) u120 120),Z603,Z603⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6870 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u80 Z2489 80),Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4418 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5510,Z864,Z864⟩,⟨Z1837,(R Z7130 u28 28),Z1837,Z1837⟩,(R u57 Z3022 57)⟩,⟨⟨Z290,(R Z4837 u127 127),Z290,Z290⟩,⟨Z1113,(R (R Z5750 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z7522 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3413⟩,⟨⟨(R u26 Z450 26),(R Z5020 u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1443 u90 90) u91 91),Z6770,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2254,(R Z7736 u28 28),Z2254,Z2254⟩,Z3617⟩,⟨⟨Z659,(R Z5246 u127 127),Z659,Z659⟩,⟨Z1659,Z6895,Z1659,Z1659⟩,Z2619,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4586 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5559 u109 109),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1869 u108 108),(R Z7169 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z317 7),(R (R Z4906 u84 84) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5821 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R Z7584 u108 108),Z2061,Z2061⟩,Z3452⟩,⟨⟨(R Z489 u90 90),(R (R Z5089 u84 84) u91 91),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1497 u125 125),Z6822,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2319,(R (R Z7765 u28 28) u108 108),Z2319,Z2319⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1737 u50 50),(R Z6949 u28 28),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R Z2661 u113 113),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R (R Z5614 u56 56) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1931,Z7262,Z1931,Z1931⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z334,(R Z4956 u91 91),Z334,Z334⟩,⟨Z1183,(R Z6363 u28 28),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7616,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3519⟩,⟨⟨Z548,(R Z5128 u84 84),Z548,Z548⟩,⟨Z1563,Z6849,Z1563,Z1563⟩,⟨Z2411,(R Z7823 u108 108),Z2411,Z2411⟩,Z3735⟩,⟨⟨(R u80 Z785 80),(R (R Z5430 u91 91) u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1765,(R Z7018 u108 108),Z1765,Z1765⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),Z811,Z811⟩,⟨Z1825,Z7090,Z1825,Z1825⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4799 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R (R Z5690 u56 56) u120 120),Z1083,Z1083⟩,⟨(R u7 Z1987 7),(R Z7384 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3372⟩,⟨⟨(R u1 Z398 1),(R Z4990 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6743,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u107 Z2230 107),Z7707,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3579⟩,⟨⟨Z620,(R Z5209 u91 91),Z620,Z620⟩,⟨Z1637,(R Z6878 u108 108),Z1637,Z1637⟩,(R u57 Z2521 57),Z3823⟩⟩,⟨⟨⟨Z35,(R (R Z4458 u56 56) u120 120),Z35,Z35⟩,⟨(R Z887 u50 50),(R (R Z5518 u56 56) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1847,Z7145,Z1847,Z1847⟩,(R u121 Z3046 121)⟩,⟨⟨Z294,Z4854,Z294,Z294⟩,⟨(R Z1124 u118 118),(R (R (R Z5765 u56 56) u109 109) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),Z7532,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3424⟩,⟨⟨(R u26 Z457 26),(R (R Z5035 u109 109) u127 127),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1461,Z6793,Z1461,Z1461⟩,⟨Z2258,(R Z7743 u28 28),Z2258,Z2258⟩,Z3632⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5256,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u1 Z1678 1),Z6899,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2632,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4646 u109 109) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z969 u91 91),(R (R Z5569 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1894 u53 53),Z7208,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z321 71),(R Z4910 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5837 u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R Z7591 u28 28),Z2074,Z2074⟩,Z3489⟩,⟨⟨Z493,(R (R (R Z5101 u84 84) u91 91) u127 127),Z493,Z493⟩,⟨(R u126 Z1535 126),Z6831,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2356 62),Z7780,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3690⟩,⟨⟨(R u7 Z723 7),(R (R Z5304 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z6967 u108 108),Z1743,Z1743⟩,Z2666,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z162,Z4737,Z162,Z162⟩,⟨(R Z1046 u53 53),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1939,(R Z7279 u108 108),Z1939,Z1939⟩,Z3321⟩,⟨⟨(R u7 Z340 7),(R (R Z4965 u91 91) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u56 56),(R Z6675 u108 108),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7627 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3525⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5137 u84 84) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1572,Z6855,Z1572,Z1572⟩,⟨(R Z2427 u43 43),Z7830,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3753⟩,⟨⟨(R u80 Z791 80),(R Z5438 u91 91),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1789 u43 43),(R Z7023 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u62 Z2792 62),(R Z4118 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4172 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z799 80),(R (R Z5446 u91 91) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1797,(R Z7032 u108 108),Z1797,Z1797⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R Z188 u84 84),(R Z4750 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u117 Z1056 117),(R (R Z5644 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z7322 u28 28),Z1957,Z1957⟩,Z3328⟩,⟨⟨(R u71 Z363 71),Z4972,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6726,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2157 u58 58),(R Z7656 u108 108),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3550⟩,⟨⟨(R u80 Z578 80),(R Z5150 u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1600 u91 91),Z6861,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2459,(R Z7844 u108 108),Z2459,Z2459⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4372,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R (R Z5493 u91 91) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,Z7102,Z1830,Z1830⟩,(R u121 Z2956 121)⟩,⟨⟨Z268,(R (R (R Z4810 u56 56) u91 91) u120 120),Z268,Z268⟩,⟨(R Z1097 u30 30),Z5715,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z7494,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R (R Z4999 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z6753,Z1358,Z1358⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7719 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3596⟩,⟨⟨Z646,(R (R Z5221 u91 91) u127 127),Z646,Z646⟩,⟨Z1643,Z6888,Z1643,Z1643⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4504 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5529 u56 56) u120 120),Z922,Z922⟩,⟨Z1856,(R Z7154 u108 108),Z1856,Z1856⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z303 7),(R Z4876 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,Z5772,Z1129,Z1129⟩,⟨Z2048,(R Z7557 u108 108),Z2048,Z2048⟩,Z3439⟩,⟨⟨Z470,(R (R Z5054 u56 56) u120 120),Z470,Z470⟩,⟨Z1476,(R Z6808 u28 28),Z1476,Z1476⟩,⟨(R Z2265 u43 43),(R Z7753 u28 28),(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3644⟩,⟨⟨(R u80 Z681 80),(R Z5269 u109 109),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1700 65),Z6920,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2646,Z3877⟩⟩,⟨⟨⟨Z88,(R (R Z4699 u56 56) u120 120),Z88,Z88⟩,⟨Z977,(R (R Z5584 u56 56) u120 120),Z977,Z977⟩,⟨(R u117 Z1909 117),(R Z7234 u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z327 71),(R (R Z4920 u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5866 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),(R Z7596 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3501⟩,⟨⟨(R Z517 u43 43),(R Z5108 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1547 u90 90),Z6838,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2365 62),(R Z7799 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3713⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5419 u91 91),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u114 Z1752 114),(R Z6988 u108 108),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R (R Z2689 u50 50) u56 56),(R (R Z4038 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4215,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z803 80),(R Z5457 u91 91),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1814,Z7044,Z1814,Z1814⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z192 u84 84),(R (R Z4767 u84 84) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u117 Z1067 117),(R Z5652 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7353 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3341⟩,⟨⟨(R u71 Z367 71),Z4979,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z6735,Z1235,Z1235⟩,⟨Z2171,(R Z7692 u28 28),Z2171,Z2171⟩,Z3568⟩,⟨⟨(R u80 Z589 80),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6866,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R Z2478 u16 16) u64 64),Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4391 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R Z7124 u108 108),Z1834,Z1834⟩,Z3018⟩,⟨⟨Z287,(R Z4825 u127 127),Z287,Z287⟩,⟨Z1105,(R (R Z5735 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z7512 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3388⟩,⟨⟨(R u65 Z431 65),Z5014,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1439,Z6759,Z1439,Z1439⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7728 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3614⟩,⟨⟨(R Z651 u109 109),(R Z5234 u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1650,Z6892,Z1650,Z1650⟩,Z2613,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4578 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,Z5544,Z940,Z940⟩,⟨(R Z1865 u108 108),(R Z7163 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u7 Z313 7),(R (R Z4886 u56 56) u120 120),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),(R Z7578 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3446⟩,⟨⟨Z484,(R Z5063 u84 84),Z484,Z484⟩,⟨Z1490,Z6813,Z1490,Z1490⟩,⟨Z2310,(R Z7762 u28 28),Z2310,Z2310⟩,Z3651⟩,⟨⟨(R u80 Z692 80),Z5275,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1734,(R Z6928 u108 108),Z1734,Z1734⟩,Z2658,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4724 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z5597 u127 127),Z986,Z986⟩,⟨Z1927,(R Z7252 u28 28),Z1927,Z1927⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z331 71),(R Z4953 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z6031,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),(R Z7608 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3510⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1559,(R Z6843 u28 28),Z1559,Z1559⟩,⟨Z2403,(R Z7813 u108 108),Z2403,Z2403⟩,Z3729⟩,⟨⟨(R u71 Z748 71),(R Z5426 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1757 114),(R Z7005 u108 108),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u114 Z2706 114),(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4330 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z808 80),(R Z5468 u91 91),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1822,(R Z7064 u108 108),Z1822,Z1822⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4777,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z5669 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z7366 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3355⟩,⟨⟨Z387,Z4986,Z387,Z387⟩,⟨(R u57 Z1248 57),Z6740,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7701 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3574⟩,⟨⟨Z606,(R (R (R Z5190 u56 56) u84 84) u120 120),Z606,Z606⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6874 u108 108),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u80 Z2490 80),Z3810⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4419 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z866 26),Z5511,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1838,(R (R Z7133 u28 28) u108 108),Z1838,Z1838⟩,(R u57 Z3029 57)⟩,⟨⟨Z291,Z4839,Z291,Z291⟩,⟨Z1114,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z7526 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3415⟩,⟨⟨(R u26 Z452 26),(R Z5029 u109 109),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6772,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2255,(R (R Z7737 u28 28) u108 108),Z2255,Z2255⟩,Z3618⟩,⟨⟨Z661,Z5248,Z661,Z661⟩,⟨(R u1 Z1663 1),Z6896,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2620,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4587 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5563 u56 56) u109 109) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1870 u108 108),Z7179,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z318 71),(R Z4907 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,(R Z7588 u28 28),Z2067,Z2067⟩,Z3454⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5094 u84 84) u91 91) u109 109),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1498 u125 125),(R Z6825 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2320,(R Z7772 u108 108),Z2320,Z2320⟩,Z3665⟩,⟨⟨(R u7 Z719 7),(R (R Z5295 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1738 u50 50),(R Z6961 u28 28),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R Z2662 u113 113),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u28 28),Z5615,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1935,Z7273,Z1935,Z1935⟩,Z3317⟩,⟨⟨(R u7 Z335 7),(R Z4959 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,(R Z6411 u28 28),Z1187,Z1187⟩,⟨(R u121 Z2117 121),(R Z7619 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3521⟩,⟨⟨Z550,(R Z5131 u84 84),Z550,Z550⟩,⟨Z1564,Z6851,Z1564,Z1564⟩,⟨(R Z2423 u43 43),Z7825,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3737⟩,⟨⟨(R u80 Z787 80),(R Z5431 u91 91),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1771,Z7019,Z1771,Z1771⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4110 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4362 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z5486 u91 91) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1826,Z7096,Z1826,Z1826⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4800 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5699 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z7388 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),Z4991,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6744 u108 108),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),(R Z7708 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3589⟩,⟨⟨Z621,(R Z5210 u91 91),Z621,Z621⟩,⟨(R u80 Z1638 80),(R Z6879 u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u57 Z2522 57),Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4459 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z897 114),Z5519,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1848,Z7146,Z1848,Z1848⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z295,(R Z4860 u109 109),Z295,Z295⟩,⟨(R Z1125 u118 118),(R Z5766 u109 109),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,(R Z7535 u108 108),Z2030,Z2030⟩,Z3425⟩,⟨⟨(R u26 Z459 26),(R (R Z5039 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1469 u30 30),(R Z6796 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2259,(R (R Z7744 u28 28) u108 108),Z2259,Z2259⟩,Z3633⟩,⟨⟨(R Z677 u30 30),Z5258,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1689 65),Z6900,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4647 u109 109) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5570,Z971,Z971⟩,⟨(R Z1895 u53 53),(R Z7211 u108 108),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4911 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5844 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),(R Z7592 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3491⟩,⟨⟨Z499,(R Z5102 u84 84),Z499,Z499⟩,⟨(R u126 Z1536 126),Z6832,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2358 62),(R Z7783 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3691⟩,⟨⟨(R u7 Z725 7),(R (R Z5310 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1744 114),(R Z6972 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2674,Z4002⟩⟩,⟨⟨⟨Z163,Z4741,Z163,Z163⟩,⟨(R Z1049 u53 53),(R Z5630 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1940,(R Z7283 u108 108),Z1940,Z1940⟩,Z3322⟩,⟨⟨(R u7 Z341 7),Z4966,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u56 56),Z6713,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2136,(R Z7628 u108 108),Z2136,Z2136⟩,Z3531⟩,⟨⟨(R u80 Z573 80),(R Z5138 u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1574,Z6856,Z1574,Z1574⟩,⟨(R u107 Z2432 107),(R Z7833 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3754⟩,⟨⟨(R u80 Z795 80),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1790 u43 43),Z7026,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R Z2795 u50 50) u53 53) u56 56),(R (R Z4131 u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29238 ok29238)
