import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s9989 : Store4 := (node (node (node (node (node (lf 1204357) (lf 6241869909) (lf 1204357) (lf 1204357)) (node (lf 18143888236557) (lf 16040911023) (lf 18143888236557) (lf 18143888236557)) (node (lf 106114751783085) (lf 3547567) (lf 106114751783085) (lf 106114751783085)) (node (lf 663623) (lf 1835104) (lf 663623) (lf 663623))) (node (node (lf 94567664820356) (lf 6510338139) (lf 94567664820356) (lf 94567664820356)) (node (lf 14966579355) (lf 25233924184) (lf 14966579355) (lf 14966579355)) (node (lf 172627285327898) (lf 3408249) (lf 172627285327898) (lf 172627285327898)) (node (lf 794705) (lf 8265123246295321624660) (lf 794705) (lf 794705))) (node (node (lf 14161207443) (lf 1153045214430691536) (lf 14161207443) (lf 14161207443)) (node (lf 125905692565667) (lf 25636487262) (lf 125905692565667) (lf 125905692565667)) (node (lf 516155) (lf 3506559) (lf 516155) (lf 516155)) (node (lf 121510599237829) (lf 7010456379322219577356) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 14497022102) (lf 136904835916005) (lf 14497022102) (lf 14497022102)) (node (lf 8707709976289488486564) (lf 3195179) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13356277955) (lf 8412670146501176623132) (lf 13356277955) (lf 13356277955)) (node (lf 66526963769429) (lf 855768595756744730) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 1597603) (lf 794717) (lf 1597603) (lf 1597603)) (node (lf 86322065875085) (lf 2023603) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550824099) (lf 3539285) (lf 12550824099) (lf 12550824099)) (node (lf 14698504387) (lf 116559775957036) (lf 14698504387) (lf 14698504387))) (node (node (lf 1695889) (lf 123710025195679) (lf 1695889) (lf 1695889)) (node (lf 35736342749213) (lf 136905775456441) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844155546) (lf 3539321) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 696403) (lf 9150593983432754987092) (lf 696403) (lf 696403))) (node (node (lf 5704491029) (lf 13134568226422339960868) (lf 5704491029) (lf 5704491029)) (node (lf 1400875) (lf 17249018049) (lf 1400875) (lf 1400875)) (node (lf 105565935583390) (lf 105563585773596) (lf 105565935583390) (lf 105565935583390)) (node (lf 9002984002601856041108) (lf 891789696731185164) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 102815008792731) (lf 130857723248810) (lf 102815008792731) (lf 102815008792731)) (node (lf 3288719399) (lf 3424565) (lf 3288719399) (lf 3288719399)) (node (lf 13624729795) (lf 136349911810076) (lf 13624729795) (lf 13624729795)) (node (lf 16711885013) (lf 855785095410728998) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 10000375941) (lf 761885) (lf 10000375941) (lf 10000375941)) (node (lf 990878240020267148) (lf 2040053) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2523156) (lf 3318163) (lf 2523156) (lf 2523156)) (node (lf 7449862223) (lf 8265006138411358617658) (lf 7449862223) (lf 7449862223))) (node (node (lf 139277) (lf 122610177917086) (lf 139277) (lf 139277)) (node (lf 10625756950164884652048) (lf 893021) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12685107357) (lf 3416479) (lf 12685107357) (lf 12685107357)) (node (lf 14295916739) (lf 125358956118106) (lf 14295916739) (lf 14295916739))) (node (node (lf 14295408773) (lf 9003074083391570215076) (lf 14295408773) (lf 14295408773)) (node (lf 12550758563) (lf 3547567) (lf 12550758563) (lf 12550758563)) (node (lf 175926223028256) (lf 125354795368476) (lf 175926223028256) (lf 175926223028256)) (node (lf 1777753) (lf 828747003763834900) (lf 1777753) (lf 1777753))) (node (node (lf 120409073885339) (lf 7315693613) (lf 120409073885339) (lf 120409073885339)) (node (lf 16040468655) (lf 3424567) (lf 16040468655) (lf 16040468655)) (node (lf 125908377182403) (lf 105565599039546) (lf 125908377182403) (lf 125908377182403)) (node (lf 12765570287955625000986) (lf 972885284000301124) (lf 12765570287955625000986) (lf 12765570287955625000986)))) (node (node (node (lf 17716871172) (lf 15101305045) (lf 17716871172) (lf 17716871172)) (node (lf 990895282651824268) (lf 16645021926) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16711688377) (lf 3391845) (lf 16711688377) (lf 16711688377)) (node (lf 14966972619) (lf 125356808634426) (lf 14966972619) (lf 14966972619))) (node (node (lf 14027202705) (lf 1013431976714764496) (lf 14027202705) (lf 14027202705)) (node (lf 8338730055520019054755) (lf 2105533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 3359103) (lf 1564735) (lf 1564735)) (node (lf 981901281160872082) (lf 828743704692031500) (lf 981901281160872082) (lf 981901281160872082))) (node (node (lf 10604437650) (lf 131407277777063) (lf 10604437650) (lf 10604437650)) (node (lf 103915460059277) (lf 3293455) (lf 103915460059277) (lf 103915460059277)) (node (lf 141300197695665) (lf 102265050841116) (lf 141300197695665) (lf 141300197695665)) (node (lf 794713) (lf 855765297221861396) (lf 794713) (lf 794713))) (node (node (lf 981886983818403986) (lf 15906676909) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16040452263) (lf 3506491) (lf 16040452263) (lf 16040452263)) (node (lf 13826056386) (lf 125358553464916) (lf 13826056386) (lf 13826056386)) (node (lf 122610245066907) (lf 999917876880851032) (lf 122610245066907) (lf 122610245066907))))) (node (node (node (node (lf 1335429) (lf 761947) (lf 1335429) (lf 1335429)) (node (lf 15944730714125) (lf 131407076245678) (lf 15944730714125) (lf 15944730714125)) (node (lf 106114751766673) (lf 3391829) (lf 106114751766673) (lf 106114751766673)) (node (lf 729159) (lf 1867876) (lf 729159) (lf 729159))) (node (node (lf 1216014783430770704) (lf 6510338139) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12819095703) (lf 206716307046488) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 3424633) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034097870) (lf 119860995244116) (lf 15034097870) (lf 15034097870))) (node (node (lf 12013756563) (lf 15504023779) (lf 12013756563) (lf 12013756563)) (node (lf 125905692565637) (lf 25636487230) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691405487) (lf 3539327) (lf 106115691405487) (lf 106115691405487)) (node (lf 119311307415701) (lf 7305604284502109274124) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 14497022100) (lf 16644907238) (lf 14497022100) (lf 14497022100)) (node (lf 8707709976289488486540) (lf 3211569) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13624713411) (lf 8412697168098940895260) (lf 13624713411) (lf 13624713411)) (node (lf 8120901717) (lf 891797393312579610) (lf 8120901717) (lf 8120901717)))) (node (node (node (lf 106663500726404) (lf 6510321693) (lf 106663500726404) (lf 106663500726404)) (node (lf 121506572230797) (lf 1859763) (lf 121506572230797) (lf 121506572230797)) (node (lf 12550824083) (lf 3391835) (lf 12550824083) (lf 12550824083)) (node (lf 119860593516738) (lf 119858310889516) (lf 119860593516738) (lf 119860593516738))) (node (node (lf 1433759) (lf 123160269373646) (lf 1433759) (lf 1433759)) (node (lf 35736342732817) (lf 141303956185305) (lf 35736342732817) (lf 35736342732817)) (node (lf 846779546229620890) (lf 3219847) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6107603027) (lf 125358553464916) (lf 6107603027) (lf 6107603027))) (node (node (lf 14295408787) (lf 128108474179749) (lf 14295408787) (lf 14295408787)) (node (lf 1342097980676988962) (lf 17248821441) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 105565935485086) (lf 116558702215196) (lf 105565935485086) (lf 105565935485086)) (node (lf 9003002017000365523092) (lf 855785093665898508) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 120407194837147) (lf 129757540335786) (lf 120407194837147) (lf 120407194837147)) (node (lf 7449485359) (lf 3506485) (lf 7449485359) (lf 7449485359)) (node (lf 14161633475) (lf 116559775957036) (lf 14161633475) (lf 14161633475)) (node (lf 16711950553) (lf 909831590682116158) (lf 16711950553) (lf 16711950553)))) (node (node (node (lf 13221601413) (lf 15101305051) (lf 13221601413) (lf 13221601413)) (node (lf 990895282651873428) (lf 2007269) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 20669825044) (lf 3408225) (lf 20669825044) (lf 20669825044)) (node (lf 14027448523) (lf 8486367067296275890234) (lf 14027448523) (lf 14027448523))) (node (node (lf 270353) (lf 1843297) (lf 270353) (lf 270353)) (node (lf 2617548835) (lf 25502253148) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 3441021) (lf 12953559213) (lf 12953559213)) (node (lf 14295916691) (lf 136354072559706) (lf 14295916691) (lf 14295916691))) (node (node (lf 954848892909928580) (lf 131407277777123) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (node (lf 175926222913568) (lf 1277980) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510288981) (lf 7010456383720266088468) (lf 6510288981) (lf 6510288981))) (node (node (lf 837756402579759250) (lf 892973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11745452199) (lf 3522871) (lf 11745452199) (lf 11745452199)) (node (lf 125908377182341) (lf 116560715481146) (lf 125908377182341) (lf 125908377182341)) (node (lf 12765570287955624935450) (lf 936857586492899398) (lf 12765570287955624935450) (lf 12765570287955624935450)))) (node (node (node (lf 1155085) (lf 15101304989) (lf 1155085) (lf 1155085)) (node (lf 2214846487) (lf 2039929) (lf 2214846487) (lf 2214846487)) (node (lf 16644571321) (lf 3309935) (lf 16644571321) (lf 16644571321)) (node (lf 16040714443) (lf 119859653066816) (lf 16040714443) (lf 16040714443))) (node (node (lf 10134659219) (lf 1153045214564942040) (lf 10134659219) (lf 10134659219)) (node (lf 1351717) (lf 2007261) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 3383707) (lf 4362592315) (lf 4362592315)) (node (lf 12544200349672429731908) (lf 7010429357724455305228) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 14564139157) (lf 1908841) (lf 14564139157) (lf 14564139157)) (node (lf 97318390243469) (lf 3490077) (lf 97318390243469) (lf 97318390243469)) (node (lf 1153027620231151800) (lf 7822284264148849655836) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8120967257) (lf 891794094777696276) (lf 8120967257) (lf 8120967257))) (node (node (lf 981886983952621714) (lf 1957999) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16040583343) (lf 3408193) (lf 16040583343) (lf 16040583343)) (node (lf 126457663250626) (lf 1736788) (lf 126457663250626) (lf 126457663250626)) (node (lf 999920078253867210) (lf 8191327260602071187536) (lf 999920078253867210) (lf 999920078253867210))))) (node (node (node (node (lf 1597573) (lf 6241869853) (lf 1597573) (lf 1597573)) (node (lf 18143888187405) (lf 2007267) (lf 18143888187405) (lf 18143888187405)) (node (lf 97318457409680) (lf 3424597) (lf 97318457409680) (lf 97318457409680)) (node (lf 729169) (lf 2031736) (lf 729169) (lf 729169))) (node (node (lf 1302673) (lf 794719) (lf 1302673) (lf 1302673)) (node (lf 14966579351) (lf 141303956300009) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844221098) (lf 3449251) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14027440272) (lf 9150566961834990714964) (lf 14027440272) (lf 14027440272))) (node (node (lf 14161240211) (lf 1876195) (lf 14161240211) (lf 14161240211)) (node (lf 11678310562) (lf 25636356158) (lf 11678310562) (lf 11678310562)) (node (lf 106115691405471) (lf 94568469331996) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003002018649834406084) (lf 101164465258508) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1269787) (lf 16040681643) (lf 1269787) (lf 1269787)) (node (lf 8707709974640019669132) (lf 3375413) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14161584323) (lf 8412724189696705167388) (lf 14161584323) (lf 14161584323)) (node (lf 8120967257) (lf 104465953177632) (lf 8120967257) (lf 8120967257)))) (node (node (node (lf 303109) (lf 761941) (lf 303109) (lf 303109)) (node (lf 121506572181645) (lf 1728691) (lf 121506572181645) (lf 121506572181645)) (node (lf 102266595197074) (lf 3440987) (lf 102266595197074) (lf 102266595197074)) (node (lf 5436432397) (lf 125355869110316) (lf 5436432397) (lf 5436432397))) (node (node (lf 1695903) (lf 123160269373598) (lf 1695903) (lf 1695903)) (node (lf 53330676293661) (lf 141303956185273) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559227) (lf 3375485) (lf 12953559227) (lf 12953559227)) (node (lf 745555) (lf 123159932829786) (lf 745555) (lf 745555))) (node (node (lf 117108525670547) (lf 9003074085041039229124) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234467) (lf 141303889002688) (lf 11611234467) (lf 11611234467)) (node (lf 105015844126878) (lf 119857237147676) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003002018649834291348) (lf 936849886958714892) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 102814874558611) (lf 1941613) (lf 102814874558611) (lf 102814874558611)) (node (lf 3154468903) (lf 3522869) (lf 3154468903) (lf 3154468903)) (node (lf 1613893) (lf 123156845821996) (lf 1613893) (lf 1613893)) (node (lf 136354476007636) (lf 936853188446388286) (lf 136354476007636) (lf 136354476007636)))) (node (node (node (lf 13221666949) (lf 14832853205) (lf 13221666949) (lf 13221666949)) (node (lf 990895282651873420) (lf 2007253) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 20804255782) (lf 3490145) (lf 20804255782) (lf 20804255782)) (node (lf 14966989007) (lf 9150449853951027707962) (lf 14966989007) (lf 14966989007))) (node (node (lf 11879456909) (lf 12986944728738600517712) (lf 11879456909) (lf 11879456909)) (node (lf 2886000675) (lf 2105589) (lf 2886000675) (lf 2886000675)) (node (lf 12953559197) (lf 3506557) (lf 12953559197) (lf 12953559197)) (node (lf 14698569923) (lf 125359358771296) (lf 14698569923) (lf 14698569923))) (node (node (lf 1237015) (lf 135805726957799) (lf 1237015) (lf 1237015)) (node (lf 59926672416805) (lf 3211529) (lf 59926672416805) (lf 59926672416805)) (node (lf 141300197744817) (lf 7084387479601361141788) (lf 141300197744817) (lf 141300197744817)) (node (lf 729173) (lf 7305604288900155785236) (lf 729173) (lf 729173))) (node (node (lf 981871590655615122) (lf 1941733) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226795) (lf 3359035) (lf 12819226795) (lf 12819226795)) (node (lf 116561454579844) (lf 1523770) (lf 116561454579844) (lf 116561454579844)) (node (lf 12765561280206010400794) (lf 972886383511928902) (lf 12765561280206010400794) (lf 12765561280206010400794)))) (node (node (node (lf 95118293082253) (lf 14832803997) (lf 95118293082253) (lf 95118293082253)) (node (lf 10671579287) (lf 206716307046488) (lf 10671579287) (lf 10671579287)) (node (lf 172627486793770) (lf 3252619) (lf 172627486793770) (lf 172627486793770)) (node (lf 16040714439) (lf 125357211287616) (lf 16040714439) (lf 16040714439))) (node (node (lf 12013707411) (lf 1153045214564942032) (lf 12013707411) (lf 12013707411)) (node (lf 6778363941) (lf 1810621) (lf 6778363941) (lf 6778363941)) (node (lf 4362592315) (lf 3408255) (lf 4362592315) (lf 4362592315)) (node (lf 12544200349672429731860) (lf 7305577262904345001996) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 12349259924) (lf 66527500755045) (lf 12349259924) (lf 12349259924)) (node (lf 103915460010125) (lf 3244321) (lf 103915460010125) (lf 103915460010125)) (node (lf 1153027620231151792) (lf 105563585773596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 991321) (lf 855785094202769428) (lf 991321) (lf 991321))) (node (node (lf 1286173) (lf 1648378493358686254) (lf 1286173) (lf 1286173)) (node (lf 1450033) (lf 3440961) (lf 1450033) (lf 1450033)) (node (lf 126457663250626) (lf 1785946) (lf 126457663250626) (lf 126457663250626)) (lf 999920078253867162)))) (node (node (node (node (lf 1597587) (lf 6510321749) (lf 1597587) (lf 1597587)) (node (lf 10478164982626875768844) (lf 2023651) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105564995960976) (lf 3490133) (lf 105564995960976) (lf 105564995960976)) (node (lf 1663051) (lf 7084387488397454164012) (lf 1663051) (lf 1663051))) (node (node (lf 1433745) (lf 778331) (lf 1433745) (lf 1433745)) (node (lf 14966841503) (lf 136905775456473) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844221082) (lf 3506553) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15034097808) (lf 123159530176596) (lf 15034097808) (lf 15034097808))) (node (node (lf 1220629) (lf 1876069) (lf 1220629) (lf 1220629)) (node (lf 15436464295) (lf 17249018081) (lf 15436464295) (lf 15436464295)) (node (lf 105565935583406) (lf 102265050841116) (lf 105565935583406) (lf 105565935583406)) (node (lf 9003002018649834406036) (lf 855760899175350284) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 50031738724379) (lf 130857723248842) (lf 50031738724379) (lf 50031738724379)) (node (lf 8707709976289488437388) (lf 3391797) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15235326147) (lf 125354795368476) (lf 15235326147) (lf 15235326147)) (node (lf 15101272277) (lf 855785095276511268) (lf 15101272277) (lf 15101272277)))) (node (node (node (lf 2483200005) (lf 6241820701) (lf 2483200005) (lf 2483200005)) (node (lf 846763051944411276) (lf 1108019663920054450) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2523172) (lf 3490139) (lf 2523172) (lf 2523172)) (node (lf 7315529741) (lf 7822284280641524072506) (lf 7315529741) (lf 7315529741))) (node (node (lf 113261375897744) (lf 123160269275294) (lf 113261375897744) (lf 113261375897744)) (node (lf 53330676293649) (lf 9445854497302812229816) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685107373) (lf 3391869) (lf 12685107373) (lf 12685107373)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323))) (node (node (lf 14295474325) (lf 9003074085041039229092) (lf 14295474325) (lf 14295474325)) (node (lf 12550774955) (lf 3449251) (lf 12550774955) (lf 12550774955)) (node (lf 175926223028272) (lf 123155772080156) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376071191) (lf 7969930265536739541004) (lf 6376071191) (lf 6376071191))) (node (node (lf 120407060603027) (lf 893029) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819243183) (lf 3359031) (lf 12819243183) (lf 12819243183)) (node (lf 696389) (lf 1409068) (lf 696389) (lf 696389)) (node (lf 1794139) (lf 972881985465417790) (lf 1794139) (lf 1794139)))) (node (node (node (lf 13221798021) (lf 14832853149) (lf 13221798021) (lf 13221798021)) (node (lf 8117414155484147122316) (lf 16712130791) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 20804255766) (lf 3514795) (lf 20804255766) (lf 20804255766)) (node (lf 13893198023) (lf 116560715481146) (lf 13893198023) (lf 13893198023))) (node (node (lf 14026940557) (lf 12986944727638820388896) (lf 14026940557) (lf 14026940557)) (node (lf 11476983971) (lf 2105565) (lf 11476983971) (lf 11476983971)) (node (lf 12684992669) (lf 3539325) (lf 12684992669) (lf 12684992669)) (node (lf 14698569875) (lf 136354743648356) (lf 14698569875) (lf 14698569875))) (node (node (lf 10671546515) (lf 131407277777095) (lf 10671546515) (lf 10671546515)) (node (lf 97318390292621) (lf 3227913) (lf 97318390292621) (lf 97318390292621)) (node (lf 106115557171377) (lf 8412553052910864777244) (lf 106115557171377) (lf 106115557171377)) (node (lf 8120901717) (lf 101165002129428) (lf 8120901717) (lf 8120901717))) (node (node (lf 981886983952629915) (lf 1941677) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16040452267) (lf 3391803) (lf 16040452267) (lf 16040452267)) (node (lf 843847) (lf 1572928) (lf 843847) (lf 843847)) (node (lf 12765570287405265141786) (lf 972891881070067792) (lf 12765570287405265141786) (lf 12765570287405265141786)))) (node (node (node (lf 85771571798148) (lf 1826911) (lf 85771571798148) (lf 85771571798148)) (node (lf 12819095707) (lf 25233924200) (lf 12819095707) (lf 12819095707)) (node (lf 172627486793754) (lf 3375481) (lf 172627486793754) (lf 172627486793754)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519))) (node (node (lf 10403111059) (lf 1153045214564909264) (lf 10403111059) (lf 10403111059)) (node (lf 10773348923200854310916) (lf 1153055660864929980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532543) (lf 3441023) (lf 532543) (lf 532543)) (node (lf 12544200348022960848916) (lf 828747003226963980) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 14496743572) (lf 8121032805) (lf 14496743572) (lf 14496743572)) (node (lf 130303739076749) (lf 3195173) (lf 130303739076749) (lf 130303739076749)) (node (lf 1153027620096901296) (lf 8043735265026314502172) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510288981) (lf 101165404782618) (lf 6510288981) (lf 6510288981))) (node (node (lf 18143888236565) (lf 16040911055) (lf 18143888236565) (lf 18143888236565)) (node (lf 1369121227842879504) (lf 3522881) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 581701) (lf 125359358771296) (lf 581701) (lf 581701)) (lf 990912328639266970)))))
set_option maxRecDepth 524288 in
private def p9989 : Prog := (q (q (ReplayFast.packedGroup 6 0x3ec121810701c602340f6805e811704dc034808b005e03c40714009848a09dc067826903660a4c22080cf048a09dc13582690336072409b818704f600240a1812900ca01a4017810101c6022c20a83af076606b40fa830f068210ea004c155019e091413b826b04d2066c0e48411051a04dc0c382930316058c1268143025201a4017810101c6022c04481cb019e04dc13b81c9028604a412d829d06420c2c032844104f600240a281ad03e905161d682250659050e0a181448367072409b8071042e0f840cf812882ab055414981b3088309dc10d83d2882304dc205812500d2050c01741c9826e007408180e282ab07441228277019e09a4135819b026e0a4c10e82bf082204dc205812500e20554071818b011207e40e440bd817a0b8a0a5c07103fd0096013802502951046146841a874b080c1d1409d844e06b404e82c082f30b1c0f581788613080c10683a4837f0c240df4405835a089c04e82c486270c6c202810e85fb0bf408841df83be0c4c20840978026025a21fc19903fd05f6085812b02fa049a1e3c3c706790e860b78410801308341d04003800600240ba43a18412080c1d043a983b207540ee83a883330664117443d824e042e084810b001510ee11382c0887307a421443af840608241d74235834208d21a7c2a10176108a191c211069d021e19182a08037006c043443783c60a8221ac04906210d6e108835a82cf04fc0b341e183c20c42219c22705a510560998414881304ec204429185220b1c15f442d827e0b0a19fc13d053e0bc408e40b181620cfa130c07f02a10566130815888470f1c19041978272065a0a9c11105fa054a073c10301cd1056148842c8813105415043f381860942058c2d9053d00ce01980b0840309dc10041f7835a07da18dc13f058900de053831a804300dc01043e384ea108a022c0a100890f860fe828d02550f261228275049d0b5e16b806280f708640e34039807208e2022c04500f50d460d781fc865b0cb41604345868a02f41a842438146052a100c0cf01c106ee10081ab037506e60dc828e816302c400c4159848609320abc15902ad06160c283f2832f065c14f42e185c204421e1c3c307c6020c1e443c3810a01fc1e143d984f20afa1a1c13f058a053c17f834287af085c15f403d808600f4049427d83b60d920e4c005001206c40e441f982c6062a03dc1f900f5010602080588047008c13e43d3859610220e9c20703a50f460f38428878f0b9c08943c1821a0a3a1ddc20d06690ee61eb83d101020ee2188c11105da0ca415040238622008a19cc14108050c8e19082e7021d0c26176830884a7094c14742dd86460b741ec8083078d0b3e167833e86470c8c1f042d1822e0a84168832886570af40af432387a602141e042dd80fe02041dd4021804204dc00f419785ba0c7a04ec32303e100fe04e803f00b105a60cb816885fb104c17e423d834a08f2182c15f065609020e9c1a903a60ce40de8305067d10c60f5842f843608ea216c2c9057d05f607a814a82f304640bc416982d205f2215c01302c605d2214c215035e071a0fbc22703ed109e0d781ca884b033c2054423848a099a210c21708410c4e1818225062608d2210c07103f9107e18383270541107609782be863b080418e4415882a054220dc04f038d10660678268866f016c0494325864a0a7219ac32505410c760d581f4824703d4091831c8667004c00f40998436026211fc09d007e01ca11cc23f056e08e206fc27501bd0cc610e82be82af055c15f432f807206920a2c145005d0cae07780a70831067e053819e85af00ec02c419f81f6067a06fc24504d502c616b80b081bb037c06e82be833b03ec1414161833a0582010c03700410ace13b80e282cf0acc17f815082cb059c0b2828e863703ec0a5431786660c5411a430186620cba17fc30105fd0bb618082ec862b0c5c18a430f862e0c3a183c317060d0b6e18b82da86230c4418d42df86560b7a159c33705650cce19a82b2865f0cbc15942af86660aca127c293049d071e14a81c6849b0a4c1264251852609420e6c2950399072614a81c8838b0a540e241cb852a072a0bcc291055d02460b48178811f024415e808e8463028420c4029804a00a41184419807206540174355827e0d5220bc0f1020d0bde19882f6882b0b6417e433b853e0c96159832106620cba191c33d06170cc418542d9864a0c8a011c2d900450c0e198830286730894162431d813e053216ec33b06720b1216bc2dd063a0b5a17ac33b05e90b8e08782e1882a0a7a07fc2e105c603fa169c2d305890b8e19582e288030b0c196c40105390bce16182d386720b4c0a4c32d0565051e0a4802b028d0b4616882f285e30bc417a441586420b9e19882e685df0cec177440586720cec17242e982220acc20282e8860b0c9418242f9861e0c5c17c42f186760c7a167c2cf05e2045a209c32505d1069e09a82be8347068c01481a688230754207c1a903751036000800702e9064e0b48192881704bc095440982660afa203c0a500b11016192833282f3065c0bc419f833e00ba116c0f10505064e0cb818a82f7058c0c9416182c205ea115c22d005a08aa0c9c19303150bee159814f065e0cc417d431986620c62201c29f0586100618f83ff86760ce20d9c1db03ae0e9a0d8c1b10366002a1fec13b0239) (q (ReplayFast.packedGroup 6 0x27a09ec1db0701018e0eb83aa802f0e5c09e80168077018c01d8060831b0fb41f5818d07950716106821106c1069e106835a80f7083403d419d840a0ec20b5c20306c5050602682c280a3084c028411f84360b2c0d3411584f20f4a025c1b1009501ee108834a8097012c03d409f84060d7a032c14107fe0bd4162821f023e0194093409d859605aa019c19d033d00be13f8281005d00360068032808b027c0494021843a027408a804f03ce0714120823b0026011401041c982620f5a08bc0c9022d071e165815a832f02ec043415f843e065a095c2cb026a057a047c215084d00860498021011d03460eb841f041e075c2074097851a05dc068812a802b005404b41c5843a07320dbc25f070505de0db81b5001504de0c3819b021d03b6104832281bf08941da408182ee0202065c133026e037c1ae833f06b102d605a80ed019504be09780cf056505f60be814681bf04dc1b4402581be009407c41b384de0e620d2c20f00ce06ac0a2c145023d01e60a0835480a71034029401985aa0062039c367075610d41db405180e607fa021c04300f1012e02580510015007609a801c81bb0b2c06e419f859610ba061c1310185027610d809c833b0b2c10d8135060a065208ac1e70229066614983d881bb086406e40f784d6099c07b82828173034405c40a384ea028a063c1db05410286104823481370964063407380e601e405081fa8067026c0194069845201a2072c277019e04bc0724195859604d40ad411784f603e2045c1310115041e08b81cf0589022e2108107011606620c3c277019e09aa0bfc131052a0cc20b5c13502b9058e141819b04d5028e122825080b3028c02c415984aa094a041c083077104a609f812882ab04fc0a0838682a305041c84125825e0492034c21700d1014e00a8052824b102c04f8124823b0a8417883fc81030f0c040403584f205cc1f9401f819e04bc07f80e5006a007a053c2bb056a029c11d408b8142022a079c1410239020e0a8808301e5054604280f2825305041c94081877a0f6c04083d481e70f1403f83be8107020c1ef40c5818a0902052c061014a0b5a062c23b032a0cba020c2cb0432079c11d805f038e029402040b7816e03cc06240f984ea04a2063c0f9018d052e108833a828b0be40f84143859e0b12094c24504d1049e10a8350822b087420d411382760452087c2770831041e10b814a81ff04bc10040fb858e10c2074c0e901fd03c610182ae81cf012408840e3841a0e8203dc1e700f503760f3823a80d70bf4035401d803a039a06dc20703bd026609a80988187002c036843c8183089418b409d809e079c11d808f008a071a046c21f0475022e0538126811304f408f406f841a0dca003c245000d01ae09e815080d301ac0fe403d827e00f2003c00704d1013609f814106e100ae104802a807b05041ca402b834208da013c21d0362002c02681c6802f05041c7400784ee0914003824f0182093400b826b02c601a409b82930112085c01382bf059a00ac10b824505260a5c147803d001500ae0348277048a09ac003824d049e005c0608089042e058c013819b050600ac005806f011502260b180258336062a003c277011201a4122827704d6066c125802502b20954004829304ee04dc16682bf048a09ac10b818b000e03040b583c0804b091413b826b03360a0c06180c100d2091413b826b033609ec01580f1004a085c0c4800b00de06dc045c22f03f9009609b827701c6091413580090316001c0b580c104b60a4c086828f004a0a9c15282a901ba0234031402581760094087406984ee01a4044c13701ca038400e841680d304dc13b821b052202ec1c281dd010d00de0eb83ba804f06dc005402585ca0bb41ff8329053e10b41cf4009826e091413b80cf04d200240128071042e0f8401b8128804b00941228277019e09a4135819b0316058c0c9800900d20874013815903da0222013c13705060674013808b0251022610e811b028901a601280090526091413b80cf04d209ac0cd818b02c6093409b82bf059a056415582ad045a067404480e2804b091413b80cf04d209ac0cd818b02d6058c12880bb004a00240c3827b026e086c148806901b603c40838099012a011c03280fb03ce0ecc184809c81f70ecc0e280390612087c0f9830d0826044a034c02504ee0914067826b04d2066c0c5816304a205ac09b821b052202ec071801d0286079c1d98309043609ec07d802f00d204a40498139008e0f1c16140fb84f603ec09480650139050e10d827b038a050c184812900ca02741d940258012091413b80cf04d209ac0cd827b026e062c0b18251049a02ec12d802502aa036c07881070132011c0bf81d108460a8a0bfc039043e02c605882c082ab033c122827704d20024135819b0316058c1268137004a0a6c08d818701c600740bf80cf026e055412d827b033e04a409c8402833f096c0e882a306420c2c03281f682ab09ec12d81d102a905fe0a18089825202240314143833e069411c402584ee0914067826b04d2066c0c5816300120a6c08d824d0326061c0a181370536096c13d8293059a009420e8129043a01940a281d102aa0a74196822306420c2c18e83a682ab0e6c09f8400828b0ea41fa817f07e1050e004824504ee033c134826b03360a6c09b8293059a107410e808b0252) (ReplayFast.packedGroup 6 0x419a8149001704fc0114001802609cc0018019003a0004001800b003e00940638162804b0c8419482e705ee0bfc088839902760984044402387fe0bbc083401f86ca09f41ab80c70812047409d831f065202bc17782ff0226053c07480b4803b006400180130002000c00582b1027e06cc00e803f080a0ec200ec3d100ca011c17281108033000c005829b00c601ca009c0050006002c1ce40118016000c1b34001800203e2007c0c907f9002e002826f001609740158377001e0d4a005c01100f603b4108820300160d32008c26f0675003e0b3813f05f602a405582f305a603ac0c88022800b001400181b6800b00141378061001e0e02002c011001e0a7c193831500060012008c00f00060ed2007c00f002611041428277003a086c1658019005209ac134827b033602c410f823c800b037c0124001819e007c072801100020014047802d051601d421240138026000c0c281b8805b061c09b818a805708441a940138006004c0c2802a8017002c170402b80f60cea014c101043604cc06b8099012a048c0ca805b039608c40cf402784ee033c0878125005e030a00cc44104ee086c099812b013a03fc07080f50246053419b80a6801f000c0db800f0006009c07c80bd00c20db2007c0030052016407c829f0032003c190831f02da0c640d38045049208441a2402981f20a7c1908029017a0dac106830080530de410681a6801f08640f3800f039900660f380dd02be0062013c37f0412069a012c1e50141006610c82cb025a03140ae4015805200e2005c04707a1000e001800b02aa0a7c0048014801b08241c0400b801a09d4005800302aa0a6c1668025004e05fc00c402782aa009a012c1550536002c0068003059a09d414981c9003100360068155053e0b640b4802a801b0554001800b001a006614f801586420bdc012400d826a085c05180710306005408580970115002e00582790526000c006821b02aa0a6c00483d3053e006418f83ff048a028c13c811b028209ec133819302f6024a015c0f106f9002e001829304ea047c006815500160a7c18f82ef07fe0134083400b82aa000c1498275023e006410d800b004f05a4036833a80330554001829304ea0a7c19082f701460064012400d804e09e4149800300fa002408f814704660a6c08d804d07ce0b4400683e4804b00941ba402780060084015400b814605cc0b88131005a002c0e18026805b091405c402b8056028c0b68155053a0c8418182d9033900ae001802104ea000c1498155053a0c84051801905ee05a4192806f004b0ce408b80f28033047c10d813100e2060c00a843d012e01a40be4017809206fc073400382aa0a7c19082e700060dec0738352800700b40f28019005a09e400b80030062040c0aa829f064e0c5419082e70222068c1498353016e00ac051808506660f3c01283cc8063055414f8019005a09e4001813301c2032419082e702220c9c18a832105ee0d4c01580ff00fe04841ba402d802e0e02012c1c102ad00660aa801702d206e200bc00302aa004e020800f808e0b82001c1dd004a0a6c08480a301ca051c069816d07920554123802d00a6046c04d829d06420c0c00b83ef03da000c009800e802f05842078016801f0f9c1f483dd001e02cc1e580bf00620062001c40d000605d40bb8050805b0a6c1e4811b004a028c08480e504c6024401681a3006a00f410a81af0386015c02e403581ca00d401ec3f503020fda01ac1c300ba08fc2038126805b00940f38429008e0c42012c0a30212039414d814702da0f24122815505260094001840d021a05940a8825502360f8c01e809f02f610ac1e583ed031e0c92012c0a302e200940518171048a042401a829b01ca051c066802d009608ac08d83ef07f20894068402d8146042407281550536052c064829d06420bdc0e081c302e2091401a80cd0362051c13a83c905260b340d1819901b2020408d804307c6062c016807702d5010e0a3826502b2010c0418079031902060a3829b025203dc016807701020b74065414b821203341228035014605c402540e5803e004c072410982aa04240c4810902aa05a40da410983ba05540b4810901da0c92084c29b0236028c122817102e6079c025814b0173042405c418980f60cec0f18188837303b419d41b580f60c920cec19d031203c41d1419d837606741c5414b828e05540a583ee82d7013416e834707fa0d2205cc3c9013602e20a8c29902a101160b5804500ca07120d3c0f90675055612d83c88297055403c82730295059613a824502c901d60928074831309cc1c4418584de0e0a0b4c27306dd05960a8825080330b7c00c4011803e0044072416384de0ed20a8c1650371034609f8150807b01e400b80d10079058609f81a6825305a40b0826680af015c11f8162810301e40408128830701c410b81b5031207fa028c18900a1058e21f81fc81f309bc139838c81ef07e407b40b783420e0204dc0b7013603e2061c16304d10246048825707c500ee01d815a8127060c0c2406d841a0e92022c21106ad00fe1b380670761002e06180450015008601f82b90262008201fc21b009e079c049803f00bd0116036804502f9067613983ba80c3082419d401f84ee007a003c277000d016602780408077018401d805882d706740b541cb8596090204fc211041a))) (q (ReplayFast.packedGroup 4 0xfea008c00503b20e02001c011000a003419a808700060612008c0050279002e1bd800500220e02002c00506ee002c1be822700260d4c102801506ea04fc189843300560d0a008c16f00210056009835300160df4102800506ee019c09d81ad044e0512005c21300260d4c0028377002a0dec073804905ca002c1ff838506360b1c0f5808c802b084c002837707a2079c023811100160b941c283ff058e023418d400b8622044400582e48027086c0098017070a00841bd8437002a0c8200bc2c7003d005618180e2802700141bb813f023603ec0f5821f0636050c19e805505ce0444023805e800b004c002805906f5004e1658353002604640bc81eb05120a1c00b837b003e0af4109801d038e0df400a813901de089c0d28105004e0dd200fc1eb014a08ea00bc0a501b9004e1c2800103ba065a002c1a9000a0d4c024820f01ce0bac18381d503790016002801f0709001601b8017000a004c00bc21b0432084c1a9837b06fa06ac158816f002d001600283828027008c0b4400584da00140098415070900ae07e80bb01aa03fc1b7402582320092014c1330075000e05d8002804b0b240ad40238526045200fc11903d600ca00ec2b7065500660ec827303420302009c27106dd00460d080da800b097c00280bb05c5000600882110026) (q (ReplayFast.packedGroup 3 0x82c00c4001800a0e0400380090266000c0238001070a0b2408c815b0272074c005837a800300040ed834e80170b2408c81e9005100260048169001600141c0800706a60ddc056820b0006011c088815305d603f416d801b025d002e0038377000a0e041a980ad0006011c0358374800f001c0c28009800a0034001804705d1001e002800d0006011c003816905d1001e003800906e9001e002800d0006011c005837702220ba4172818502d20bd40078006801700140018047070204d4027837b03c20e14012813903a5000e0058003070a004421c837c802300141c0800b00060e1411081ef002207a40d181a10456) (ReplayFast.packedGroup 0 0x106de001c1a980050702))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9989 : (runProg 5 (evenMask 217) (s9989,get4 s9989 0) p9989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z5135 u20 20) u56 56) u84 84) u100 100) u120 120)
  have u38 := (R (R (R (R (R Z5145 u20 20) u56 56) u84 84) u102 102) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s9989 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z2354 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z654,(R u117 Z2864 117),Z654,Z654⟩,⟨Z1210,Z3620,Z1210,Z1210⟩,⟨(R u36 (R u4 Z1825 4) 36),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u43 Z2402 43),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u71 Z746 71),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z3859,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u38 (R u36 Z2041 36) 38),Z5761,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩⟩,⟨⟨(R u65 Z428 65),(R Z2506 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z897,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z897,Z897⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3885,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2173,Z6923,Z2173,Z2173⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),Z2694,(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1124,Z3519,Z1124,Z1124⟩,⟨(R u65 Z1689 65),Z5015,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2254,(R Z7298 u80 80),Z2254,Z2254⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u62 (R u38 Z2362 38) 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z683,(R u121 Z2957 121),Z683,Z683⟩,⟨(R u121 Z1279 121),Z3715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u117 Z1914 117),(R (R Z5274 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨(R u71 Z322 71),Z2431,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z761,Z3106,Z761,Z761⟩,⟨(R Z1497 u125 125),Z3864,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5772,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z2586 u58 58),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1023,(R u126 Z3303 126),Z1023,Z1023⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z4908 u20 20) u84 84),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2186,(R Z6939 u80 80),Z2186,Z2186⟩⟩,⟨⟨Z628,(R (R u117 Z2767 117) u125 125),Z628,Z628⟩,⟨(R u7 Z1135 7),Z3566,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u65 Z1698 65),(R (R Z5054 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u76 Z2284 76),(R Z7588 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 (R u38 Z2368 38) 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z700 u80 80),(R u126 (R u121 Z2992 121) 126),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z3756,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1997 7),Z5514,(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z2453 u107 107) u127 127),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z780 u12 12),(R u62 Z3191 62),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u126 Z1536 126),Z3875,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2117 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u76 Z481 76),Z2611,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u117 Z1067 117),Z3339,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z4915 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2242,(R Z7058 u28 28),Z2242,Z2242⟩⟩,⟨⟨Z635,(R u62 Z2790 62),Z635,Z635⟩,⟨(R u71 Z1165 71),Z3575,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1746,(R (R Z5102 u20 20) u84 84),Z1746,Z1746⟩,⟨(R Z2318 u61 61),(R Z7744 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20),(R u126 Z2386 126),(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20),(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20)⟩,⟨(R Z704 u80 80),(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u76 Z1439 76),Z3776,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u71 Z2018 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u71 Z370 71),(R Z2502 u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z859,(R u126 Z3203 126),Z859,Z859⟩,⟨Z1553,Z3880,Z1553,Z1553⟩,⟨(R Z2131 u107 107),(R Z6891 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z2646,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1110,Z3388,Z1110,Z1110⟩,⟨Z1650,(R (R Z4976 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u43 (R u36 Z2247 36) 43),(R Z7073 u80 80),(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩⟩,⟨⟨(R Z650 u69 69),(R u126 Z2816 126),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u71 Z1174 71),Z3595,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R Z5151 u20 20) u84 84),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨Z2334,(R Z7763 u28 28),Z2334,Z2334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R u38 Z2356 38) 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z657,(R (R Z2876 u120 120) u127 127),Z657,Z657⟩,⟨Z1222,Z3708,Z1222,Z1222⟩,⟨(R u36 (R u4 Z1827 4) 36),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u63 Z2404 63),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z748 71),(R (R (R Z3097 u28 28) u58 58) u64 64),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1487,Z3860,Z1487,Z1487⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5765 u56 56) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z2535 121),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z909,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z909,Z909⟩,⟨Z1581,Z3886,Z1581,Z1581⟩,⟨Z2177,Z6925,Z2177,Z2177⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1126,Z3546,Z1126,Z1126⟩,⟨(R u65 Z1692 65),Z5030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2256 36),(R Z7300 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u62 Z2364 62),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z687,(R u121 Z2962 121),Z687,Z687⟩,⟨(R u121 Z1280 121),Z3735,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1919 u69 69) u102 102),(R (R Z5289 u56 56) u120 120),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2448 u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z772,Z3114,Z772,Z772⟩,⟨(R Z1498 u125 125),Z3868,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2089 57),(R (R Z5776 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u76 Z470 76),Z2602,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1046 u5 5) u53 53),(R u126 Z3306 126),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z4911 u20 20) u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2187,(R Z6992 u28 28),Z2187,Z2187⟩⟩,⟨⟨Z629,(R (R u117 Z2770 117) u125 125),Z629,Z629⟩,⟨(R u7 Z1139 7),Z3569,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u65 Z1703 65),(R (R Z5063 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u76 Z2287 76),(R Z7735 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z2377 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z701 u80 80),(R u126 (R u121 Z2996 121) 126),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3759,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u71 Z2007 71),Z5516,(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z2454,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u1 Z814 1),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1541 126),Z3876,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2119 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R Z491 u90 90),Z2640,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1076,Z3341,Z1076,Z1076⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2243 43),Z7059,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z646 u69 69),(R u62 (R u38 Z2792 38) 62),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u71 Z1167 71),Z3579,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1758,(R (R Z5105 u20 20) u84 84),Z1758,Z1758⟩,⟨(R Z2319 u61 61),(R Z7749 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩⟩,⟨⟨⟨Z247,(R u126 Z2390 126),Z247,Z247⟩,⟨(R u7 Z710 7),Z3071,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z3824,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u71 Z2019 71),(R (R Z5629 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2503 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z864,(R u126 Z3205 126),Z864,Z864⟩,⟨(R u27 Z1554 27),Z3881,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2157 u58 58),Z6892,(R Z2157 u58 58),(R Z2157 u58 58)⟩⟩,⟨⟨(R u76 Z588 76),Z2666,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1114,Z3456,Z1114,Z1114⟩,⟨(R Z1655 u80 80),Z4981,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u43 Z2248 43),(R Z7075 u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R Z651 u69 69),Z2825,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u71 Z1175 71),Z3615,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R Z2342 u125 125),Z7843,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z2358 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z663,(R u121 Z2951 121),Z663,Z663⟩,⟨(R (R Z1231 u84 84) u120 120),Z3710,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u36 (R u4 Z1836 4) 36),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩⟩,⟨⟨(R u71 Z320 71),(R u63 (R u43 Z2407 43) 63),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z749 71),Z3102,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1495 u125 125),Z3861,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z5766,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R u121 (R u117 Z2538 117) 121),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1582,(R (R Z4904 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2183,(R (R Z6936 u28 28) u80 80),Z2183,Z2183⟩⟩,⟨⟨Z599,(R u117 Z2761 117),Z599,Z599⟩,⟨Z1127,Z3563,Z1127,Z1127⟩,⟨(R u65 Z1694 65),Z5036,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2259 36),(R (R Z7444 u28 28) u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u62 (R u38 Z2365 38) 62),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z696,(R u121 Z2963 121),Z696,Z696⟩,⟨(R (R Z1282 u90 90) u91 91),Z3737,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u38 Z1928 38),(R (R Z5300 u56 56) u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z2450 u107 107) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z774,Z3115,Z774,Z774⟩,⟨(R u126 Z1530 126),Z3873,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5820 u56 56) u120 120),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩⟩,⟨⟨Z473,Z2607,Z473,Z473⟩,⟨(R u117 Z1056 117),(R (R Z3315 u120 120) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z4913 u20 20) u84 84),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2188,(R Z6996 u28 28),Z2188,Z2188⟩⟩,⟨⟨Z631,Z2772,Z631,Z631⟩,⟨(R u7 Z1141 7),Z3570,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1712,(R (R Z5066 u20 20) u84 84),Z1712,Z1712⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7736 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z2380 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z702 u80 80),(R u126 (R u121 Z2997 121) 126),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z3762,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R u71 Z2012 71),Z5519,(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩,⟨⟨(R u71 Z363 71),(R Z2475 u64 64),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z823 1),(R u126 Z3200 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1542 126),Z3878,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2126 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨Z493,Z2644,Z493,Z493⟩,⟨Z1089,Z3352,Z1089,Z1089⟩,⟨Z1641,Z4966,Z1641,Z1641⟩,⟨(R u43 (R u36 Z2244 36) 43),Z7061,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩⟩,⟨⟨(R Z647 u69 69),(R u126 (R u117 Z2803 117) 126),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u71 Z1169 71),Z3589,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2320 u61 61),(R Z7750 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩⟩,⟨⟨⟨Z287,(R u126 Z2393 126),Z287,Z287⟩,⟨(R u71 Z742 71),(R (R (R Z3092 u58 58) u59 59) u64 64),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3854,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u71 Z2022 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩,⟨⟨(R u65 Z421 65),(R Z2504 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u26 Z882 26),(R u126 Z3209 126),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u63 Z1557 63),Z3882,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2159 u58 58),Z6894,(R Z2159 u58 58),(R Z2159 u58 58)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z2668,(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1119,Z3471,Z1119,Z1119⟩,⟨(R Z1656 u80 80),(R (R Z4988 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u43 (R u36 Z2250 36) 43),(R Z7128 u28 28),(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩⟩,⟨⟨Z652,(R (R Z2848 u53 53) u56 56),Z652,Z652⟩,⟨Z1182,Z3616,Z1182,Z1182⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R Z2344 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u62 Z2360 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z678 u30 30),(R u121 Z2955 121),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1233 u84 84) u120 120),Z3713,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1871,Z5222,Z1871,Z1871⟩⟩,⟨⟨(R u71 Z321 71),(R u63 (R u43 Z2413 43) 63),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z751 71),Z3105,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1496 u125 125),Z3863,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5771 u56 56) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩⟩,⟨⟨Z440,Z2560,Z440,Z440⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u126 Z3302 126),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z4907 u20 20) u84 84),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2185,(R Z6937 u80 80),Z2185,Z2185⟩⟩,⟨⟨Z609,(R (R u117 Z2766 117) u125 125),Z609,Z609⟩,⟨Z1128,Z3564,Z1128,Z1128⟩,⟨(R u65 Z1695 65),(R (R Z5044 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u76 Z2281 76),(R Z7522 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 Z2367 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z699 u80 80),(R (R u121 Z2964 121) u125 125),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3739,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u38 Z1940 38),Z5511,(R u38 Z1940 38),(R u38 Z1940 38)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z2452 u107 107) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z778,Z3120,Z778,Z778⟩,⟨(R u126 Z1535 126),Z3874,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u76 Z479 76),Z2608,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u117 Z1058 117),Z3333,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z4914 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2196 43),Z7027,(R u43 Z2196 43),(R u43 Z2196 43)⟩⟩,⟨⟨Z632,(R u62 (R u38 Z2789 38) 62),Z632,Z632⟩,⟨(R u71 Z1163 71),Z3572,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨Z2295,(R Z7737 u28 28),Z2295,Z2295⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z2384 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z703,(R u121 Z3046 121),Z703,Z703⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z3763,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R u71 Z2016 71),(R (R Z5548 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u71 Z364 71),(R Z2480 u64 64),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z849 65),(R u126 Z3202 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1546 126),Z3879,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2128 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u76 Z520 76),Z2645,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1105,Z3353,Z1105,Z1105⟩,⟨Z1643,Z4973,Z1643,Z1643⟩,⟨(R u43 Z2245 43),(R (R Z7072 u28 28) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z649 u69 69),(R u126 (R u117 Z2807 117) 126),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u71 Z1171 71),Z3591,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 (R u36 Z1773 36) 43),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R Z2321 u61 61),(R Z7759 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z2401,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u71 Z745 71),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3858,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u71 Z2023 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2505 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z887 u20 20),(R u126 (R Z3210 u125 125) 126),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z3883,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R Z2161 u58 58),(R Z6922 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R u36 Z2680 36),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1121,Z3489,Z1121,Z1121⟩,⟨(R Z1658 u80 80),Z5013,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u36 Z2253 36),(R (R Z7297 u28 28) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩⟩,⟨⟨Z653,(R u117 Z2863 117),Z653,Z653⟩,⟨(R (R Z1205 u20 20) u56 56),Z3619,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R (R Z5172 u20 20) u84 84),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,(R Z2346 u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9989 ok9989)
