import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s32755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 7453250294686092181516) (lf 106115691323553) (lf 106115691323553)) (node (lf 15637979301) (lf 127557845844072) (lf 15637979301) (lf 15637979301))) (node (node (lf 614411) (lf 3506557) (lf 614411) (lf 614411)) (node (lf 6644097059) (lf 1144050653250650196) (lf 6644097059) (lf 6644097059)) (node (lf 14564237449) (lf 8560081965106489327636) (lf 14564237449) (lf 14564237449)) (lf 7449976913)) (node (node (lf 10805715081) (lf 15435874315) (lf 10805715081) (lf 10805715081)) (node (lf 103915460010125) (lf 8559919828922833928200) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 7010555466210603302938) (lf 16040730831) (lf 16040730831)) (lf 1007675)) (node (node (lf 101715094462601) (lf 9371783742546483036184) (lf 101715094462601) (lf 101715094462601)) (node (lf 16644571321) (lf 972886380290555912) (lf 16644571321) (lf 16644571321)) (node (lf 14832853149) (lf 1044936279760633894) (lf 14832853149) (lf 14832853149)) (lf 3277079))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 10805829787) (lf 14630469718) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 118759604977676) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 1044953874094161990) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479093893) (lf 864774695634010123) (lf 112710479093893) (lf 112710479093893)) (node (lf 95668720124038) (lf 747672313188892680) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175256455500821782538) (lf 828750302432985110) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 974931)) (node (node (lf 12013723795) (lf 918839882200645639) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 7305586267904576503816) (lf 7449600047) (lf 7449600047)) (node (lf 15101206733) (lf 6494001599448057430048) (lf 15101206733) (lf 15101206733)) (lf 140204310388959)) (node (node (lf 7969822190145161576584) (lf 94568469331996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816351084699) (lf 7231790286609372577804) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 8560289140584953397286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293661) (lf 8486367067296275890234) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953868503918561476612) (lf 8191291194421656813580) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 8121032807)) (node (node (lf 647215) (lf 85770967367708) (lf 647215) (lf 647215)) (node (lf 1333122666856742920) (lf 101166210834470) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 44535388872717) (lf 891813891356016662) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495)) (node (node (lf 702645114753925252) (lf 126452897726548) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362477615) (lf 6125057697579801018376) (lf 4362477615) (lf 4362477615)) (node (lf 12544308434414017740820) (lf 8560226086891635212320) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162371)) (node (node (lf 120409073901723) (lf 105564659515436) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956091) (lf 6125012663782550487052) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1071957878195994672) (lf 1843297) (lf 1843297)) (lf 3424567))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 123705863938193) (lf 981896874993303628) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 6051252713483388846100) (lf 15503843527) (lf 15503843527)) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 12885426187) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 936859781019861066) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 6125039693076896153626) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307144808)) (node (node (lf 86871620378758) (lf 94568200896536) (lf 86871620378758) (lf 86871620378758)) (node (lf 105564995944592) (lf 828759097586614280) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844702937114) (lf 118759605174308) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195149)) (node (node (lf 88521223397525) (lf 94563772039212) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287689374) (lf 7674566187574735667212) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 141302345490593) (lf 1044939579503476798) (lf 141302345490593) (lf 141302345490593)) (lf 3178821)))) (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 8117414157133615890572) (lf 13690912844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 828759097855049740) (lf 106115557171361) (lf 106115557171361)) (node (lf 1605796) (lf 1071984267011932264) (lf 1605796) (lf 1605796))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 11476967587) (lf 1117015860944044118) (lf 11476967587) (lf 11476967587)) (node (lf 15638077577) (lf 999900282278887444) (lf 15638077577) (lf 15638077577)) (lf 7315726417)) (node (node (lf 14027071633) (lf 16643981323) (lf 14027071633) (lf 14027071633)) (node (lf 846771849111306380) (lf 6051198663690790535176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 936849887898239002) (lf 14966972615) (lf 14966972615)) (lf 2105533)) (node (node (lf 101715631349909) (lf 918817892505059352) (lf 101715631349909) (lf 101715631349909)) (node (lf 136352328261784) (lf 999917873659625480) (lf 136352328261784) (lf 136352328261784)) (node (lf 1008927827197264028) (lf 8781505954281794551846) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 10671579287) (lf 17046683734) (lf 10671579287) (lf 10671579287)) (node (lf 6644342851) (lf 7453340366678639755276) (lf 6644342851) (lf 6644342851)) (node (lf 135805324288167) (lf 1044953874765250640) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7526974222789667537028) (lf 1008889888475185176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1035923583015338118) (lf 936825696159399948) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 828752501456273430) (lf 120410282221763) (lf 120410282221763)) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 981890277923356683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 8559964864919107715080) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 828759099197227040) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153061708850118878)) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846779546229620890) (lf 972858892767887372) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202833862875) (lf 936849888971980842) (lf 140202833862875) (lf 140202833862875)) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3260783) (lf 10000343173) (lf 10000343173)) (node (lf 87046201075363972919820304) (lf 918839882737614912) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758931139) (lf 8560289126291302236172) (lf 13758931139) (lf 13758931139)) (lf 16712016103)) (node (node (lf 1302673) (lf 1144000075715018763) (lf 1302673) (lf 1302673)) (node (lf 10994466657705893576714) (lf 101166881873968) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124496039062568972) (lf 999900282413105174) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8523800663)) (node (node (lf 85772108734596) (lf 123151745466379) (lf 85772108734596) (lf 85772108734596)) (node (lf 401453) (lf 7674584199774221926408) (lf 401453) (lf 401453)) (node (lf 65426780905495) (lf 1071975469308297248) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 119858310889516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 7010456379322219577356) (lf 8523341883) (lf 8523341883)) (node (lf 193520556818464) (lf 8560145030894435418160) (lf 193520556818464) (lf 193520556818464)) (lf 3440955))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 123708011454617) (lf 8265123241897275113548) (lf 123708011454617) (lf 123708011454617)) (node (lf 15637995717) (lf 972865490374623252) (lf 15637995717) (lf 15637995717)) (lf 8523735087)) (node (node (lf 3288473613) (lf 13691347020) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 127557845344360) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 7674584209669826576410) (lf 5436465223) (lf 5436465223)) (lf 136905775325369)) (node (node (lf 13745439023113) (lf 102264782405656) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 8560081958509419560968) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 828759099599880230) (lf 122610379350171) (lf 122610379350171)) (lf 3326221)) (node (node (lf 86322065875085) (lf 12482936890) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 6494001588452941152268) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 999906881764573252) (lf 141302345441489) (lf 141302345441489)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 4228128799) (lf 136353133035596) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 8191147079233580695564) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616103) (lf 8560199081786545356862) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12013887651) (lf 9150593986731289870426) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476048404616) (lf 972891878654083092) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1657385143260479536)) (node (node (lf 1543675923) (lf 17046683659) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 7010429355525432049672) (lf 3288719399) (lf 3288719399)) (node (lf 5436465229) (lf 972891879056736282) (lf 5436465229) (lf 5436465229)) (lf 69826438225983)) (node (node (lf 119309428007061) (lf 981868287690981400) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751532957909018) (lf 5682263784414951669772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001999) (lf 8191246172719034187814) (lf 53332690001999) (lf 53332690001999)) (lf 3293467))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 14966579351) (lf 139652607492186) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 7453376395475658784780) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1044957173837004894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139275) (lf 774704906874748956) (lf 139275) (lf 139275)) (node (lf 3288653833) (lf 1071933685383413772) (lf 3288653833) (lf 3288653833)) (node (lf 14698537163) (lf 972868789043773462) (lf 14698537163) (lf 14698537163)) (lf 2023635)) (node (node (lf 46731190542357) (lf 112159246434380) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 6493974564656153624584) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 8781442900588476366880) (lf 5704933443) (lf 5704933443)) (lf 1148553160883421374)) (node (node (lf 87421711769747) (lf 123155772080156) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107357) (lf 6272568601973985820684) (lf 12685107357) (lf 12685107357)) (node (lf 140202699612367) (lf 8191210146121038413866) (lf 140202699612367) (lf 140202699612367)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954589) (lf 8486511185782886891584) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 6493929535256949604372) (lf 1630279) (lf 1630279)) (lf 16040681643)) (node (node (lf 1433739) (lf 918828887084204043) (lf 1433739) (lf 1433739)) (node (lf 11745468587) (lf 999895882152001584) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 972881983183503382) (lf 121509793849541) (lf 121509793849541)) (lf 17114800375)) (node (node (lf 5838675991) (lf 1008926169741606919) (lf 5838675991) (lf 5838675991)) (node (lf 401425) (lf 828753600028393480) (lf 401425) (lf 401425)) (node (lf 15101272217) (lf 7674593222366639472676) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 18143888236565) (lf 139649520484396) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 972862191302819852) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212121) (lf 999917876343980080) (lf 123710025212121) (lf 123710025212121)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671624773784) (lf 9372062994310682837068) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14027382921) (lf 6494001592850987663380) (lf 14027382921) (lf 14027382921)) (lf 16040911055)) (node (node (lf 5435957257) (lf 704523) (lf 5435957257) (lf 5435957257)) (node (lf 11068532857727317475340) (lf 5903588682303826657288) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 6494019610548032061466) (lf 6375989323) (lf 6375989323)) (lf 136904835801273)) (node (node (lf 1261025489527685128) (lf 10201251864) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 7986274327) (lf 118759604944904) (lf 7986274327) (lf 7986274327)) (node (lf 122610245001371) (lf 8560081975002093977638) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 121506572230797) (lf 126456320278586) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 7674593209172499939340) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005191888) (lf 1044943977549987910) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 6375596059) (lf 15033172052) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 882806691430170636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214782563847118798918) (lf 8560289153779092930622) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293082253) (lf 10201653272) (lf 95118293082253) (lf 95118293082253)) (node (lf 94569074278532) (lf 9372063002007264231514) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 828747003898052630) (lf 1663051) (lf 1663051)) (lf 974965)) (node (node (lf 10403094675) (lf 918836587893719098) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 6051207670890045292552) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 1044953871141371930) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 141304358953199)) (node (node (lf 119309428007049) (lf 8486484142194890063896) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916399648923) (lf 6272559594774731063308) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 8560226090190170095654) (lf 69825364451415) (lf 69825364451415)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 53328528793629) (lf 136354877866086) (lf 53328528793629) (lf 53328528793629)) (node (lf 945866985711370435) (lf 972888579582279692) (lf 945866985711370435) (lf 945866985711370435)) (lf 1108013067185733798)) (node (node (lf 90119) (lf 837755296490422283) (lf 90119) (lf 90119)) (node (lf 7046832165) (lf 792721503602212896) (lf 7046832165) (lf 7046832165)) (node (lf 44535388921925) (lf 972874286601994262) (lf 44535388921925) (lf 44535388921925)) (lf 991349)) (node (node (lf 83418980732527781374738436) (lf 1117004866834595916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 7674566185375712411656) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 118759605141536) (lf 14698569875) (lf 14698569875)) (lf 17249018081)) (node (node (lf 120407060603027) (lf 864776896133988380) (lf 120407060603027) (lf 120407060603027)) (node (lf 864795044787617948) (lf 8191029985643268849676) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1144037465621479582) (lf 936849889374634032) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 981896874993287244) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504854511622) (lf 8559964871516177481748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15973564586)) (node (node (lf 1695879) (lf 1144008871808172043) (lf 1695879) (lf 1695879)) (node (lf 11745452195) (lf 936853183950094398) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 999917874599149590) (lf 121509793800333) (lf 121509793800333)) (lf 2039929)) (node (node (lf 87421443301523) (lf 1144037459110920203) (lf 87421443301523) (lf 87421443301523)) (node (lf 105564995961004) (lf 8191102041038283653128) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 972874287541518372) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 10477894764999764770828) (lf 9150449846254446313516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551866543) (lf 6051252709085342334988) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345490649) (lf 891817192172601406) (lf 141302345490649) (lf 141302345490649)) (lf 3473729))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 1335331) (lf 1008926169741606996) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 8560036929110215540756) (lf 14564335813) (lf 14564335813)) (lf 140203773452495)) (node (node (lf 9731940489) (lf 15033171975) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059301) (lf 6493884492663606050824) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 7674611231267590848538) (lf 7449862223) (lf 7449862223)) (lf 1121531562716496056)) (node (node (lf 119307280507029) (lf 136349643374616) (lf 119307280507029) (lf 119307280507029)) (node (lf 1396180759026647062) (lf 8560145008904202862600) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 999920078253801626) (lf 909828290939273254) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 103914654638221) (lf 12885590080) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 8781397853597086302220) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397715736690848) (lf 999913478834339920) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 8117414157133615939732) (lf 136352327729216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744817) (lf 8191120057635816423436) (lf 141300197744817) (lf 141300197744817)) (node (lf 1900740) (lf 130856380727406) (lf 1900740) (lf 1900740))) (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 3422904355) (lf 1035947767908483158) (lf 3422904355) (lf 3422904355)) (node (lf 15637979273) (lf 855785094202769428) (lf 15637979273) (lf 15637979273)) (lf 7449944145)) (node (node (lf 11879456905) (lf 15436177510) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580123812) (lf 5534689829625983565832) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 7453277323980437848090) (lf 13893198023) (lf 13893198023)) (lf 1007725)) (node (node (lf 119307280507017) (lf 864774697110732824) (lf 119307280507017) (lf 119307280507017)) (node (lf 136352328261784) (lf 7674755336560062316552) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305037) (lf 1071957877524906022) (lf 15101305037) (lf 15101305037)) (lf 3326231))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 15033172054) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 999900281742016524) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 8560289158177139441734) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835717) (lf 918817895927611416) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035923583015338118) (lf 999873891919446024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 7674566193072293806102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 974899)) (node (node (lf 14161207443) (lf 918839882200645643) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 7674521149379438624776) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 828753601639006240) (lf 14027432081) (lf 14027432081)) (lf 140204310388927)) (node (node (lf 7969822190145161560200) (lf 774704903586414620) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855787295844221098) (lf 7305577262904345001996) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105785658228184424395685918) (lf 8781650069469870669862) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293657) (lf 102260353433658) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459208065340948484) (lf 8781587004781436207116) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 860263)) (node (node (lf 81605370723245044590002182) (lf 85767678558219) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1333122667527831560) (lf 118758396878886) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 59928820162573) (lf 909828289865531414) (lf 59928820162573) (lf 59928820162573)) (lf 8121147479)) (node (node (lf 85772108734610) (lf 119855827861590) (lf 85772108734610) (lf 85772108734610)) (node (lf 401455) (lf 6272631650169745866760) (lf 401455) (lf 401455)) (node (lf 1531287650685190164) (lf 8781587015776552484896) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3195139)) (node (node (lf 120409073868947) (lf 112161729380396) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592303) (lf 6272586616372495335436) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 7453340386469849055280) (lf 53332689952801) (lf 53332689952801)) (lf 3522871))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 123708011454621) (lf 1035940071327055948) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 6125039689778361270292) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8523735143)) (node (node (lf 1187857) (lf 13690830855) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 999910175803162698) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989720716) (lf 6272613645666841002010) (lf 990906280989720716) (lf 990906280989720716)) (lf 141303956299993)) (node (node (lf 86871553228934) (lf 7084324427007554584600) (lf 86871553228934) (lf 86871553228934)) (node (lf 483379) (lf 7010555456314998652936) (lf 483379) (lf 483379)) (node (lf 12765696388194831515674) (lf 1044936279626416164) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244301)) (node (node (lf 88521223397517) (lf 9150593961442522431532) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588751483038) (lf 972865489837752332) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709890961617) (lf 909834889216999492) (lf 123709890961617) (lf 123709890961617)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 1302559) (lf 119860458373196) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 7453277316283856453644) (lf 106115557105825) (lf 106115557105825)) (node (lf 15570862244) (lf 972886383914434622) (lf 15570862244) (lf 15570862244))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 12013838499) (lf 1144040757645852758) (lf 12013838499) (lf 12013838499)) (node (lf 15638143113) (lf 1044936278552674324) (lf 15638143113) (lf 15638143113)) (lf 7315529777)) (node (node (lf 14027202705) (lf 16644137080) (lf 14027202705) (lf 14027202705)) (node (lf 846773498580074636) (lf 6124985639985762959368) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 7674701303260138422298) (lf 16040714439) (lf 16040714439)) (lf 1810621)) (node (node (lf 119307817394325) (lf 918817892639277080) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 1044953869933412360) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8191237165519779430438) (lf 1826911) (lf 1826911)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 7674701295563557027852) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 1071975472529522768) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 1035911486239457304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288653861) (lf 936825696562053132) (lf 3288653861) (lf 3288653861)) (node (lf 13758980291) (lf 6494001593950499291158) (lf 13758980291) (lf 13758980291)) (lf 811059)) (node (node (lf 1220629) (lf 1008911876090232843) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 5903651732698609958920) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 7674638256163890004000) (lf 1728595) (lf 1728595)) (lf 1153061708850118846)) (node (node (lf 85232590831888008332066826) (lf 10469670940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 8191020978444014092300) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195679) (lf 118759605223466) (lf 123710025195679) (lf 123710025195679)) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 87046201075363972919787536) (lf 8486421113790339317824) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1679557) (lf 8781650055176219508748) (lf 1679557) (lf 1679557)) (lf 1908967)) (node (node (lf 1433745) (lf 11543085067) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833034) (lf 855780694075883568) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12249124497688531337228) (lf 1044936278686892054) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1040503)) (node (node (lf 1237015) (lf 126452897726550) (lf 1237015) (lf 1237015)) (node (lf 35737416605713) (lf 972867688592605192) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672326) (lf 8781695102167609573408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3449251)) (node (node (lf 8043618171440365453450) (lf 123156845821996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341871) (lf 7305604284502109274124) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457250336) (lf 972888581998198832) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473723))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 123708011454609) (lf 9150566957436944203852) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277897) (lf 8560009907512451268628) (lf 13356277897) (lf 13356277897)) (lf 69826438291535)) (node (node (lf 5435957261) (lf 1106004) (lf 5435957261) (lf 5435957261)) (node (lf 11068262641749675245580) (lf 1071978764957499486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 828753601236353050) (lf 6376005711) (lf 6376005711)) (lf 141303956185305)) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 102266595197074) (lf 855785093397463048) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733373595) (lf 7010555472807673069606) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 103914386186389) (lf 12482953274) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 828753600296828940) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 936857586492899398) (lf 123709622460577) (lf 123709622460577)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 139651667968076) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 8560081960708442816524) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 8560226103384309628990) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 1105931) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351717) (lf 9371954915616207143002) (lf 1351717) (lf 1351717)) (node (lf 1044953874094915720) (lf 999917874464931860) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1657385143260282928)) (node (node (lf 1812111379) (lf 17046790270) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 7674512142180183867400) (lf 4228259887) (lf 4228259887)) (node (lf 6510223439) (lf 8191291202118238208026) (lf 6510223439) (lf 6510223439)) (lf 14093884496544902529118)) (node (node (lf 101715631349897) (lf 1008889885857857560) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532957843482) (lf 5903624713299868942348) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701911) (lf 972888581327110182) (lf 69825498701911) (lf 69825498701911)) (lf 3326235))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 8191246158425383026700) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365787996358) (lf 1071984269159415912) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 253969) (lf 10469212167) (lf 253969) (lf 253969)) (node (lf 7046832167) (lf 936830094205911060) (lf 7046832167) (lf 7046832167)) (node (lf 14698504387) (lf 8191102048734865047574) (lf 14698504387) (lf 14698504387)) (lf 2023603)) (node (node (lf 46730922074117) (lf 112155958018059) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040452263) (lf 828750301493461000) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 855785095008075808) (lf 6107619411) (lf 6107619411)) (lf 17249067257)) (node (node (lf 102815008792731) (lf 126454307012636) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559213) (lf 828744804203675660) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612319) (lf 1044953872215113770) (lf 140202699612319) (lf 140202699612319)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 106113677910169) (lf 9150593972437638709312) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630687883331) (lf 828744804740546580) (lf 56630687883331) (lf 56630687883331)) (lf 1949898)) (node (node (lf 1695883) (lf 94563771711499) (lf 1695883) (lf 1695883)) (node (lf 11611234467) (lf 1044931878828441648) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 8191246163922941165590) (lf 112713566560397) (lf 112713566560397)) (lf 16712130791)) (node (node (lf 5838659603) (lf 1008926169741606923) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783085) (lf 7010510420318724866056) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930329) (lf 972868789983297572) (lf 136904298930329) (lf 136904298930329)) (lf 3383707)) (node (node (lf 18143888236557) (lf 837764094328520748) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117051) (lf 8191048000041778364428) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025212113) (lf 1044953872617766960) (lf 123710025212113) (lf 123710025212113)) (lf 3375425))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (node (lf 8265006124671624773776) (lf 123151745466452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638143175) (lf 828753600833699860) (lf 15638143175) (lf 15638143175)) (lf 16040911023)) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 11068532859376786243596) (lf 6051162634893771505672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 828755800259641370) (lf 7449731147) (lf 7449731147)) (lf 1153058410315186392)) (node (node (lf 88520954929301) (lf 119856968712216) (lf 88520954929301) (lf 88520954929301)) (node (lf 1396149972701069334) (lf 999900281473581064) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 120410684874907) (lf 855785095410728998) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 88521223348365) (lf 136351925076026) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 972868788372684812) (lf 175926222913568) (lf 175926222913568)) (node (lf 8302034753247350751392) (lf 1071965575314260038) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 4228112407) (lf 15435874388) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 891813890684928012) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563847118798886) (lf 8781695118660283990078) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479126669) (lf 10200743947) (lf 112710479126669) (lf 112710479126669)) (node (lf 319523) (lf 9371981940512506298464) (lf 319523) (lf 319523)) (node (lf 50032947060803) (lf 8559982887014198624278) (lf 50032947060803) (lf 50032947060803)) (lf 958563)) (node (node (lf 12013707411) (lf 102260353220619) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 6124994647185017716744) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 8781650062872800903194) (lf 14027448525) (lf 14027448525)) (lf 141304358887647)) (node (node (lf 6789122479188201341064) (lf 8486511163792654336024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 6493920523659648335884) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451407) (lf 8781587019075087368230) (lf 69825364451407) (lf 69825364451407)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732825) (lf 139653412798566) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 8191264172823892541452) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902)) (node (node (lf 253963) (lf 864776894657298443) (lf 253963) (lf 253963)) (node (lf 7046733833) (lf 101165808181280) (lf 7046733833) (lf 7046733833)) (node (lf 44535388921869) (lf 8560081966206000955414) (lf 44535388921869) (lf 44535388921869)) (lf 958549)) (node (node (lf 86321931657363) (lf 1144026463994478603) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719405) (lf 972865489569316872) (lf 3288719405) (lf 3288719405)) (node (lf 119860928987282) (lf 999900283084193824) (lf 119860928987282) (lf 119860928987282)) (lf 17249018049)) (node (node (lf 120409073885339) (lf 8486367050803601473564) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 8781325796003048243212) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 118759605272624) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3506477))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 106113677893785) (lf 1035940071327039564) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217821735768159698950) (lf 6051225691885624573972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 893005)) (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (node (lf 12550791339) (lf 1044939575007182910) (lf 12550791339) (lf 12550791339)) (node (lf 990906280989769924) (lf 1044953870872936470) (lf 990906280989769924) (lf 990906280989769924)) (lf 1693419988264583272)) (node (node (lf 711652314142883974) (lf 85772107743256) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97318457409680) (lf 8560036922513145774088) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 8560081973902582349860) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 1279039888305635348) (lf 918828887621337132) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866527) (lf 6125039685380314759180) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025179297) (lf 936853188446388286) (lf 123710025179297) (lf 123710025179297)) (lf 3506497))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 2885984291) (lf 1035947767908483156) (lf 2885984291) (lf 2885984291)) (node (lf 15638077637) (lf 828755799856988180) (lf 15638077637) (lf 15638077637)) (lf 140203773452463)) (node (node (lf 10805715085) (lf 15033491552) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 7231754255613330292744) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 972870988335497242) (lf 14027448523) (lf 14027448523)) (lf 1153058409375531192)) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (node (lf 1396180759831953430) (lf 7453367386077380771848) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 990912328639266970) (lf 936849888703545382) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162391)) (node (node (lf 121506840682637) (lf 12885606464) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389105) (lf 828755799320117260) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746396616225063072) (lf 1044949475108126800) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 8117414157133615939724) (lf 139650862661696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744801) (lf 8560054939110678544396) (lf 141300197744801) (lf 141300197744801)) (node (lf 1900708) (lf 1044957171689521246) (lf 1900708) (lf 1900708))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 6644129827) (lf 1117012562409111638) (lf 6644129827) (lf 6644129827)) (node (lf 15638143185) (lf 936849887495585812) (lf 15638143185) (lf 15638143185)) (lf 7449944113)) (node (node (lf 14026940553) (lf 16643981319) (lf 14026940553) (lf 14026940553)) (node (lf 792728653582860428) (lf 5682263782215928414216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 7674638252865355120666) (lf 14966972619) (lf 14966972619)) (lf 208915397509228)) (node (node (lf 119309428007063) (lf 8486367048604578218008) (lf 119309428007063) (lf 119309428007063)) (node (lf 16644513944) (lf 972888579313844232) (lf 16644513944) (lf 16644513944)) (node (lf 15101304989) (lf 7305766428382346068006) (lf 15101304989) (lf 15101304989)) (lf 3490073))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 12819112095) (lf 15435874390) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1044936278015803404) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 8781650087062056714310) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 83571944112152) (lf 112711552966797) (lf 112711552966797)) (node (lf 126455045701766) (lf 1044909888595886088) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410416455883) (lf 972865490508840982) (lf 120410416455883) (lf 120410416455883)) (lf 1007715)) (node (node (lf 12013756563) (lf 105562176667712) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 972859992011096072) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 7674593220167616217120) (lf 123709085556881) (lf 123709085556881)) (lf 140204310257855)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 7453151215494289850380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658223678075989245982) (lf 8781695105466144456742) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (node (lf 87045020344130017658339344) (lf 1144016568389910586) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13758931139) (lf 1044953870201847820) (lf 13758931139) (lf 13758931139)) (lf 8121032807)) (node (node (lf 1187979) (lf 981870486713761803) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 999890384996515878) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 936849887629803542) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 991351)) (node (node (lf 83572884127876) (lf 119852807929867) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362477615) (lf 6493992579054663139336) (lf 4362477615) (lf 4362477615)) (node (lf 47834326425623) (lf 999917875270238240) (lf 47834326425623) (lf 47834326425623)) (lf 3227907)) (node (node (lf 6862900449933387776138) (lf 11543412780) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523358271) (lf 6493947545257412608012) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818512) (lf 972881984928333872) (lf 193520556818512) (lf 193520556818512)) (lf 3359035))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 106113677861009) (lf 1117004865827684428) (lf 106113677861009) (lf 106113677861009)) (node (lf 14027382981) (lf 828750302298767380) (lf 14027382981) (lf 14027382981)) (lf 7449927727)) (node (node (lf 1140957193) (lf 13691314252) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 999913474338046032) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 972865490777276442) (lf 1695823) (lf 1695823)) (lf 136905775456473)) (node (node (lf 1253401) (lf 774702704563159064) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 972874285662470152) (lf 417827) (lf 417827)) (node (lf 104576584825607806998102042) (lf 8560226089090658467876) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260685)) (node (node (lf 103914654638235) (lf 105565599039546) (lf 103914654638235) (lf 103914654638235)) (node (lf 1144019871287591070) (lf 8781370831999322030092) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709890961569) (lf 936856486981271620) (lf 123709890961569) (lf 123709890961569)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 2214846491) (lf 123158993305676) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 7674638245168773726220) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 8560181067388035842110) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 11476983971) (lf 1144050653250650198) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766020804) (lf 972886381095862292) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 7047094321)) (node (node (lf 7674638256168252833928) (lf 17046683655) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 6493920521460625080328) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8560145018799807512602) (lf 16040845519) (lf 16040845519)) (lf 17181671612)) (node (node (lf 101715094446217) (lf 8043699234030272217112) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576050203) (lf 8560289124092278980616) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 8560172046994641551398) (lf 53332690034775) (lf 53332690034775)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8191210129628363997196) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 8781650092559614853200) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980976582794) (lf 1116976279532273688) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2617548809) (lf 999876090942701580) (lf 2617548809) (lf 2617548809)) (node (lf 14698520779) (lf 828753600967917590) (lf 14698520779) (lf 14698520779)) (lf 679987)) (node (node (lf 46730922074131) (lf 1144019866924613643) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 6051252706886319079432) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 972874287273082912) (lf 5839167571) (lf 5839167571)) (lf 1153061708849987774)) (node (node (lf 85232590957989897477251082) (lf 10469687324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559227) (lf 8559955859918876213260) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862863) (lf 1044936280029069354) (lf 140202833862863) (lf 140202833862863)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 88521357631641) (lf 9150503900445091135552) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613957) (lf 8781695091172493295628) (lf 1613957) (lf 1613957)) (lf 16712016103)) (node (node (lf 1695889) (lf 837764092583575563) (lf 1695889) (lf 1695889)) (node (lf 10994520702000933650442) (lf 936845487771353136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301387) (lf 1071957876451164182) (lf 121510062301387) (lf 121510062301387)) (lf 974951)) (node (node (lf 2080579607) (lf 136348502523990) (lf 2080579607) (lf 2080579607)) (node (lf 4362477613) (lf 8560027915313891016712) (lf 4362477613) (lf 4362477613)) (node (lf 12618104422856248672278) (lf 6494001601647080685604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 126455380754476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 7453178237092054122508) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457250336) (lf 972891880533131312) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 7084274890716363292816) (lf 9371927886321861476428) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14564335815) (lf 6125057704176870785044) (lf 14564335815) (lf 14564335815)) (lf 13503584176538181550126)) (node (node (lf 2214731785) (lf 688139) (lf 2214731785) (lf 2214731785)) (node (lf 11068532859376786292772) (lf 5460866824533992112136) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 7453232287984164061210) (lf 7449747535) (lf 7449747535)) (lf 141303956185273)) (node (node (lf 18143619751945) (lf 112160387203096) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228276247) (lf 891813890416492552) (lf 4228276247) (lf 4228276247)) (node (lf 122610245066955) (lf 7674638259462424887334) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 121506572230805) (lf 119859250413626) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028272) (lf 7305658327697637818380) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441441) (lf 118760544862278) (lf 141302345441441) (lf 141302345441441)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 2080595991) (lf 704596) (lf 2080595991) (lf 2080595991)) (node (lf 7121298999747529801888) (lf 8781442889593360089100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808365639) (lf 999917877283504190) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81000834017453136398098442) (lf 774702701744422923) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611185315) (lf 9150621008329054142554) (lf 11611185315) (lf 11611185315)) (node (lf 1044953874766020744) (lf 1044953870738718740) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1657385142991847472)) (node (node (lf 1812127763) (lf 864793387331960843) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 972858892499451912) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 8560226083593100328986) (lf 6510223437) (lf 6510223437)) (lf 14093884496544902529086)) (node (node (lf 119307817394313) (lf 1143997876692238360) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104749883086422042) (lf 6051198665889813790732) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 8560199068592405823526) (lf 53332690001951) (lf 53332690001951)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 8560181039900245147660) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365787996326) (lf 8781695136252470034526) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 385041) (lf 10470088732) (lf 385041) (lf 385041)) (node (lf 7046750217) (lf 765696606900404250) (lf 7046750217) (lf 7046750217)) (node (lf 8043708269824413548682) (lf 8560036930209727168534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1728691)) (node (node (lf 46731190509573) (lf 981896874993221643) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040583343) (lf 7010483398720960593928) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 891813892027105312) (lf 5839151123) (lf 5839151123)) (lf 17249067233)) (node (node (lf 120407194837147) (lf 136349911810076) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559197) (lf 7010438364923710062604) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621479630) (lf 855785096081817648) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954585) (lf 9371981922920320254016) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027664488512300269574) (lf 7674521155976508391444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1949866)) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 12550774955) (lf 114361558278224) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849485) (lf 972891878788300822) (lf 121509793849485) (lf 121509793849485)) (lf 17114783975)) (node (node (lf 5838725143) (lf 1144034160575987723) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766673) (lf 7674593206973476683784) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711884953) (lf 8560036937906308562980) (lf 16711884953) (lf 16711884953)) (lf 3178761)) (node (node (lf 15944730714125) (lf 864785692227010604) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 8559982881516640485388) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212065) (lf 1071975470382039088) (lf 123710025212065) (lf 123710025212065)) (lf 3408193))) (node (node (node (lf 10268844169) (lf 3219847) (lf 10268844169) (lf 10268844169)) (node (lf 8265006124671624741008) (lf 136347495612500) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14564253833) (lf 972868788909555732) (lf 14564253833) (lf 14564253833)) (lf 17114718415)) (node (node (lf 5436088337) (lf 14630469643) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 6124949611188743929864) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7010528444612839030810) (lf 6375989319) (lf 6375989319)) (lf 1153058410315186360)) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396180759832051750) (lf 1044936277747367944) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 999920078253867210) (lf 882806693175001126) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326223)) (node (node (lf 103914654638229) (lf 139650460008506) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421881) (lf 8191102043237306908684) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191840) (lf 936859785516154954) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 6375596055) (lf 16643981396) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933327044768) (lf 909828289194442764) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214755541699262988326) (lf 972891881875308612) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552868493) (lf 837753102634795032) (lf 112711552868493) (lf 112711552868493)) (node (lf 6912598055) (lf 9372063005305799114848) (lf 6912598055) (lf 6912598055)) (node (lf 99739700883462732043010058) (lf 6125039690877872898070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 958547)) (node (node (lf 14161191059) (lf 981886979388424203) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 6493929528659879837704) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 6125057710773940551712) (lf 123709085573325) (lf 123709085573325)) (lf 141304358887615)) (node (node (lf 7969714099905612644488) (lf 9371954879332323426328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 828743704692031500) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 999917875672891430) (lf 69825364451359) (lf 69825364451359)) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 53328528777241) (lf 139654620758136) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 8560199054298754662412) (lf 46734412128323) (lf 46734412128323)) (lf 1108016365720617126)) (node (node (lf 385035) (lf 918820094950866972) (lf 385035) (lf 385035)) (node (lf 7046832137) (lf 999887086058979360) (lf 7046832137) (lf 7046832137)) (node (lf 42336231399437) (lf 855785094336987158) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 86321931657349) (lf 9060401236) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416622125) (lf 8191075019440519381000) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531287650685304900) (lf 1044936279357980704) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 17248821441)) (node (node (lf 102815008776339) (lf 8486511165991677591580) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362592315) (lf 5903651734897633214476) (lf 4362592315) (lf 4362592315)) (node (lf 1144037465621381278) (lf 999900284157935664) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3359031))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 123705863938201) (lf 1117004865827668044) (lf 123705863938201) (lf 123705863938201)) (node (lf 13893165251) (lf 6125012668180596998164) (lf 13893165251) (lf 13893165251)) (lf 892973)) (node (node (lf 1695903) (lf 12482723851) (lf 1695903) (lf 1695903)) (node (lf 12550758563) (lf 936857581996605510) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 8560289131788860375062) (lf 936861435992506508) (lf 936861435992506508)) (lf 1693419988264583272)) (node (node (lf 711652314142883974) (lf 702645110525100056) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 864788446912544912) (lf 8781397851398063046664) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 855785095276511268) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326217)) (node (node (lf 1279039888305635340) (lf 8265060173910305767468) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144299262110) (lf 6493974566855176880140) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 118760007991358) (lf 141302345490641) (lf 141302345490641)) (lf 3522881))) (node (node (node (lf 221195) (lf 3441021) (lf 221195) (lf 221195)) (node (lf 2886000675) (lf 1117012562409111636) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 828759098391920660) (lf 14027366537) (lf 14027366537)) (lf 1144045712428351662)) (node (node (lf 11879456909) (lf 15033524320) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 7453115184498247565320) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 8191120065332397817882) (lf 14027448519) (lf 14027448519)) (lf 1040507)) (node (node (lf 101715631349911) (lf 7084387477402337886232) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184537) (lf 7674728314962298044424) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305051) (lf 118759605190694) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 103914386137229) (lf 119859653066816) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 7010528436916257636364) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 1071971072872398928) (lf 6913024067) (lf 6913024067)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 8117414155484147122316) (lf 13690896460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171377) (lf 8781415867995595816972) (lf 106115557171377) (lf 106115557171377)) (node (lf 15570862244) (lf 1071978769453793374) (lf 15570862244) (lf 15570862244))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 11208532131) (lf 1035951066443415638) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 118759605043220) (lf 14564335753) (lf 14564335753)) (lf 7449747505)) (node (node (lf 11879587985) (lf 16644104312) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580123788) (lf 5903624711100845686792) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 8191147086930162090010) (lf 16040714443) (lf 16040714443)) (lf 2105565)) (node (node (lf 88520954912905) (lf 9371810764144247308312) (lf 88520954912905) (lf 88520954912905)) (node (lf 136352328261784) (lf 8560226073697495678984) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832738461) (lf 8560145025396877279270) (lf 14832738461) (lf 14832738461)) (lf 3522841))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 14966595743) (lf 16643981398) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 7305766414088694906892) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 1044953874362597450) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 6346382602072256233604) (lf 981868290710913048) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 126455515504774) (lf 792710508485935116) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893214411) (lf 8560009908611962896406) (lf 13893214411) (lf 13893214411)) (lf 1007699)) (node (node (lf 14161240211) (lf 105558888153099) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 8191029983444245594120) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 8560036935707285307424) (lf 15101206673) (lf 15101206673)) (lf 140203773386943)) (node (node (lf 50031738724379) (lf 105563585773596) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 7674512144379207122956) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195727) (lf 828759099868315690) (lf 123710025195727) (lf 123710025195727)) (lf 3326241))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 87046200935750735069642768) (lf 9371981919621785370682) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1614019) (lf 1071975467966119948) (lf 1614019) (lf 1614019)) (lf 991337)) (node (node (lf 1187975) (lf 1116978478555529244) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1044926381270302758) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124497688531386380) (lf 118759605059606) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523800679)) (node (node (lf 85771907383428) (lf 123154362794070) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362477613) (lf 828752500516749320) (lf 4362477613) (lf 4362477613)) (node (lf 52232641372183) (lf 1044953871544025120) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 8043492070650799079562) (lf 11543429164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 828747003226963980) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457250336) (lf 8191210149419573297200) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 123705863905425) (lf 1144026463994560588) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564253893) (lf 7674566191972782178324) (lf 14564253893) (lf 14564253893)) (lf 8523735119)) (node (node (lf 2214731789) (lf 13690830859) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 1071971068376105040) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7453223280784909303834) (lf 5436465227) (lf 5436465227)) (lf 136905775456441)) (node (node (lf 18143619768341) (lf 9371720692151699734552) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 8191147077034557440008) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 828755801064947750) (lf 122610379350219) (lf 122610379350219)) (lf 3293453)) (node (node (lf 121506840682651) (lf 112162668904506) (lf 121506840682651) (lf 121506840682651)) (node (lf 1144019321196232862) (lf 6272640659568023879692) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709890896033) (lf 118760410644548) (lf 123709890896033) (lf 123709890896033)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 2214846487) (lf 126457528238156) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 972874285930905612) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616135) (lf 8781541996272953114686) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013854883) (lf 8486511200076538052698) (lf 12013854883) (lf 12013854883)) (node (lf 972891882010476680) (lf 7674755343157132083220) (lf 972891882010476680) (lf 972891882010476680)) (lf 1657385143260479568)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 828743704423596040) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 7674755346455666966554) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 119307280490633) (lf 8486421091800106762264) (lf 119307280490633) (lf 119307280490633)) (node (lf 11585104751532957909034) (lf 5534689831825006821388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 972886382303821862) (lf 69825498701915) (lf 69825498701915)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 12819095703) (lf 136354072559706) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8191237151226128269324) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 8781695128555888640080) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980775231620) (lf 1143997877296545816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7046750245) (lf 1071933684980760588) (lf 7046750245) (lf 7046750245)) (node (lf 13893198019) (lf 7674593214670058078230) (lf 13893198019) (lf 13893198019)) (lf 111830139851395718072385586)) (node (node (lf 46731190509587) (lf 112159246417996) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 6125039683181291503624) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 8560081971703559094304) (lf 6107603027) (lf 6107603027)) (lf 1153061708313116862)) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 8781316788803793485836) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862815) (lf 7453340383171314171946) (lf 140202833862815) (lf 140202833862815)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 106113677910173) (lf 1144019866924793920) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931077) (lf 6124994653782087483412) (lf 13758931077) (lf 13758931077)) (lf 2040041)) (node (node (lf 1302667) (lf 864785690750451723) (lf 1302667) (lf 1302667)) (node (lf 102816082665643) (lf 118759067967536) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 7305766419586253045782) (lf 114912724082829) (lf 114912724082829)) (lf 974935)) (node (node (lf 47830836387863) (lf 139646433148939) (lf 47830836387863) (lf 47830836387863)) (node (lf 532529) (lf 6494001586253917896712) (lf 532529) (lf 532529)) (node (lf 16711950553) (lf 828753601907441700) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 7674539165976971395084) (lf 106115691405487) (lf 106115691405487)) (node (lf 193520556703776) (lf 8560226095687728234544) (lf 193520556703776) (lf 193520556703776)) (lf 3522875))) (node (node (node (lf 1677860873) (lf 3506553) (lf 1677860873) (lf 1677860873)) (node (lf 8264866511433774596240) (lf 9150593979034708475980) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15638077639) (lf 6493992585651732906004) (lf 15638077639) (lf 15638077639)) (lf 17114718439)) (node (node (lf 3288473609) (lf 1106006) (lf 3288473609) (lf 3288473609)) (node (lf 11068532859376786292748) (lf 5682227753418909384712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 972868789312208922) (lf 5302214727) (lf 5302214727)) (lf 141303956054201)) (node (node (lf 1261025489527685140) (lf 10201235480) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4228177943) (lf 936849886690279432) (lf 4228177943) (lf 4228177943)) (node (lf 122610245066907) (lf 972874287675736102) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 103914386186381) (lf 123157785346106) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 7453232280287582666764) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345375905) (lf 999907981276201030) (lf 141302345375905) (lf 141302345375905)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 4228112411) (lf 14630469716) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 855785093665898508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 1044953873557291070) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 10200743943) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185285) (lf 9371981937213971415130) (lf 11611185285) (lf 11611185285)) (node (lf 1044953874766004360) (lf 6125012669280108625942) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1657384043480219696)) (node (node (lf 10134659219) (lf 918836583665713163) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 8559955857719852957704) (lf 3154468903) (lf 3154468903)) (node (lf 5436448785) (lf 8781587012478017601562) (lf 5436448785) (lf 5436448785)) (lf 14093884496544902398014)) (node (node (lf 119309428072601) (lf 8265123213309972791320) (lf 119309428072601) (lf 119309428072601)) (node (lf 94905178124557991190806554) (lf 6124985642184786214924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 8191291208715307974694) (lf 52232909938767) (lf 52232909938767)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8781541968785162420236) (lf 14161633475) (lf 14161633475)) (lf 1071984270166769830)) (node (node (lf 647185) (lf 10469212171) (lf 647185) (lf 647185)) (node (lf 3288637449) (lf 936833392740794394) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 828759098526138390) (lf 1679437) (lf 1679437)) (lf 16510501042)) (node (node (lf 10182728842672787832836) (lf 1008918473160097803) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781505959783715651750) (lf 7305631303900850290696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 936849888300892192) (lf 14698569923) (lf 14698569923)) (lf 17249067201)) (node (node (lf 102814874558611) (lf 139648446742556) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 7453160222693544607756) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 891813893100847152) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454623) (lf 9372062987713613070400) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106338197510) (lf 972859992816402452) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1654954)) (node (node (lf 1433735) (lf 1008900880973791243) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 14497022075) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 8560226081394077073430) (lf 114912724033677) (lf 114912724033677)) (lf 139654621749478)) (node (node (lf 84023517438318590189256710) (lf 1117015860944044039) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864788446912544912) (lf 972868788104249352) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007576) (lf 828759099465662500) (lf 136354476007576) (lf 136354476007576)) (lf 3211529)) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 8781343810401557757964) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025179345) (lf 882809992917844030) (lf 123710025179345) (lf 123710025179345)) (lf 3440961))) (node (node (node (lf 684626317392527492) (lf 3375485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8265006124671490523280) (lf 139646433149012) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15637995657) (lf 8191102047635353419796) (lf 15637995657) (lf 15637995657)) (lf 17114718383)) (node (node (lf 5436219409) (lf 14630871130) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 6272523563778688778248) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7453250302382673575962) (lf 7449731143) (lf 7449731143)) (lf 1153058410315055288)) (node (node (lf 101715094462613) (lf 126454038577176) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396180759832051734) (lf 972881982243979272) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 999920078253867162) (lf 891813892429758502) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 121506840682645) (lf 112163071557696) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691421873) (lf 8560036924712169029644) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005126304) (lf 118761215950928) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342667)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 6375858207) (lf 17046683732) (lf 6375858207) (lf 6375858207)) (node (lf 9445602263833815416992) (lf 936849886958714892) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118569510) (lf 8781587036667273412678) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95118293049477) (lf 864774700399067160) (lf 95118293049477) (lf 95118293049477)) (node (lf 843815) (lf 675614719150833672) (lf 843815) (lf 843815)) (node (lf 12175202411205714526218) (lf 6493974572352735019030) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1007735)) (node (node (lf 10403111059) (lf 1144016568389681163) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 828744803935240200) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 6493992592248802672672) (lf 15101206735) (lf 15101206735)) (lf 141304358756543)) (node (node (lf 7969822186296669536392) (lf 9371981900930087698456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 7010429357724455305228) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 1044953871946678310) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777233) (lf 864793388808405050) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128261) (lf 8781559983183671934988) (lf 46734412128261) (lf 46734412128261)) (lf 1908841)) (node (node (lf 385055) (lf 85770967351324) (lf 385055) (lf 385055)) (node (lf 1333122667527847972) (lf 101166210785318) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 59928820162629) (lf 882806692101259286) (lf 59928820162629) (lf 59928820162629)) (lf 8523817079)) (node (node (lf 702645114753925252) (lf 5772050443) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719405) (lf 8560009900915381501960) (lf 3288719405) (lf 3288719405)) (node (lf 1531287650685304852) (lf 972891879459389472) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1157564758855778496)) (node (node (lf 120407194820755) (lf 102266124582956) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244527) (lf 6051225687487578062860) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144036915530023070) (lf 1044936280431722544) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408183))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (node (lf 106113677893777) (lf 1144026463994544204) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503777987) (lf 972862191839690772) (lf 15503777987) (lf 15503777987)) (lf 7315497005)) (node (node (lf 1695919) (lf 12886007872) (lf 1695919) (lf 1695919)) (node (lf 6862972516324592599178) (lf 999907976779907142) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769868) (lf 6051252716781923729434) (lf 990906280989769868) (lf 990906280989769868)) (lf 206716307161204)) (node (node (lf 83573018345606) (lf 8486204919017992585240) (lf 83573018345606) (lf 83573018345606)) (node (lf 105564995960976) (lf 6494019600652427411464) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696389844703002650) (lf 936849888569327652) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178765)) (node (node (lf 1279038238836817932) (lf 9150503889449974857772) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287689390) (lf 828750301761896460) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025113761) (lf 999903583229689918) (lf 123710025113761) (lf 123710025113761)) (lf 3547567))) (node (node (node (lf 352267) (lf 3473789) (lf 352267) (lf 352267)) (node (lf 3422871587) (lf 1117015860944044116) (lf 3422871587) (lf 3422871587)) (node (lf 15638143173) (lf 972874286467776532) (lf 15638143173) (lf 15638143173)) (lf 7449976937)) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 7674476113383164837896) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 828759098794573850) (lf 14966989007) (lf 14966989007)) (lf 1007707)) (node (node (lf 119307817394327) (lf 8486340027006813945880) (lf 119307817394327) (lf 119307817394327)) (node (lf 12886417560) (lf 7674737322161552801800) (lf 12886417560) (lf 12886417560)) (node (lf 14832853197) (lf 999900283486847014) (lf 14832853197) (lf 14832853197)) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 123158187999296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197744825) (lf 7305676342096147333132) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024035) (lf 122060287705182) (lf 6913024035) (lf 6913024035)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p32755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393273dc5df1cf53f460f9804f02913f3e11385db04dd118e03584629f9b176c20ec2270b79105620e870908291fde3e887f69d2f012c74b4077809201da7e5c75f0f1321cc3c442a180d200b41504fc981fa0d7a7e3c085045a3eea775c0691dd53f1614383331e053f0e11180e08f5f032406685be8ee31ebc16640c38ee2030a7e0c04b1ce53efe2a885fa9f7b042c27e80e09f77042c7dcc4ff01c13c7678e80929e6b057400c8f3480ef05d403b4fb786520d7a7dac3eb04893ece3f387549f63017404087491f353ebe3c587e89f5b10ac2514fab82163c2a7d4c7e90fe721d43f94f0b810e0c8c07047eb820e09ba3b7c0c31e16055a3b5c0c30ed61dbc43988630eaa1fac038800908a93e9e034832501c13e960668fa381be0d6a7d0c50d0b7d0a9e03482a69f3f00d40494f9d819a0d7a7cdc4e700ba10ac22b4f9980ba115a3bac77501853e5e02e816b02ad3e560648f9381b60d6a7c8c75910093e3e06d80d505413e363b580c290bb21ec42e86ae9f17017401d80709def030c77b824a9f130b841ab4efd8026030c77e87428f6720cc3d94f87822e3e16033823102b93e0e09889e88fcb218c3f24f8185120c1a0afc06702bd1fbe3e887ee9eff0fec1af4f7d8db20e127bdc11702893c7678e80c29ef3014417d8f7785120a623b6c76d01853bfe1c680c31dfe06a23bbc03700ba03b40e880710eee04da7bacf4f07e53dce07e83569ee30174072808f00e23dbe3ac8762858f0e341634f6d8a6616342af4f4380d23d0a7b5c32707c53d7606d8f5c9ed301fc1634f67857e3d963d5886c9e7f1ae479f4f63868e0fca7b0c3c107d93d7e44487c790f61f1a7aec0c906bd3d3607e8f4c9eb7041c1af4f5990121f443b44f5780aa05123b3c7b310661d9a7aac0fd05fe0d5a7a9c32506bd3c8e04180fd05fe3c8a7a8c2690bf53d3e43487d69e9b0bfc1ad4f4b864a0a8236ec6dd1e931c14433887b10f11eae42c87aa9ddf030c77780709e23032406a8f109e8f019c08b815e9e8b05dc0b984188e9f1d3c4094f43864a3baa7a0cea30b913cfe35f86dc9e7b0bfc1044f3b9112208e43d88229e730d3c1f6486990d621a23b9c7730185203640e883f111d1f4e43d880c8f8b0fb43e987c48e2f1b242c987169e6f0d8c1e483908eef1ddc43a87569e6b04040bd80769e6714040704f3184560f9a78dc0f91e353cbe033822f02b53cb616487af81863bf43d747ad90e61eb2795c7a30eb3218c3ac4f29910e1f12793c1090bd609d23b0c8750ec13c963a987169e4701440534f2190ea1eba78fc20d03a6030c0488f1d8ed621cc3af4f1b8106011c0534f19808e012410347498fde030c3a487749e2f1dbc0614f158186115c3b78f1390c61faa22dc42b0a8e116a788c04900ed3c3e0448f0d89f603823bfc8630efd3c2e3bf88630edd3c2602882988ef721cc3bd4f0781863bbe77787549e0b0cc4781c06905411e3e425878e9e03019403b478b90ea1e2a3f3c8730fcd3bfe3c58efd90ea1db277dc79f048d3be6079824501863bde777879e839302140e44ef581920d5a779c11702b53bc643a8776839b021408f81cc9ddf21cc3b54eed80d20cc4775c2870541215e348874d8e9a215a774c6bf0e2a3b9e72386da9c9300740188298910b1c543a9c8850ea621de43b87048f8702140e643e18d7e39221efc3e101b60f7a3a8c7510f851d3e3a7886e9dcb08f42e44ee38136138a770c1a703b51d2e434874b0fae0fb276fc6bb0a5a14fa76ec0df0b793b2e38285cb1d9621e276dce8300651f4e3a987d29db31aec296883b101e14fa76bc6cb0e2d3b561f783771da71f4c3dec8870f793b461a78e5e9d9f1714766c80d1d9721ec41c4ec984820fba763c6fd0e2d1b7e35c86de9d8b15fc3864ec38a5a3ac2760c15106ed3afe3cc880f90d6203a410c821110e1e5275ec6d10e551e163a787849d7720a441f87cc9017202c75cc88710413ade410888710c93ad63a587c106ed3ace4058817910e205a758c6cf02a21532757c3b50e193ab619682de9d5715fc25684da9d531bf4389868f110a221c4284ea78db63a962e28ea390d221ac41d4ea18e661bd274fc6bb0a5a14f274ec28b05120ea274dc28905f20b7a74cc3d307493a5e032810300ed3a5608d813e8bdf10cc2f74e938e721bea748c3af07513a3e06480cd0b6d3a3639b8e8b87661c32744c0cd01ba09ba3c0c84b0f01189e31386b69d0f08c40b14e8581a603640194e8385161ada740c6d10b6939fe28680e09cfb160c26f4e7b89fe39e611385b69cef1cec37d4e758da61be2739c10100ca064c03b482d90e620b2738c173022e050213bc58309c509c613b80c904e139be2a786fa9cdb1b4437b4e6b86be39a606d82729ccf041c732c40d06bd398e28c87e710e62002730c3290cf917be0448503096917762f785e70e1916e62ee85d30e1916d62dc80dd0b69397e38283ed10f221ec3ea4e5d8b0e396e1db870c9cb3161c3864e578aba39563828821110e21da729c28d05bd39461768e4f8e0a1ee442c887e9c9b160c3864e4b8a3e149c0704e498dba1c54723c8651c8b221c4424e438d721b0c36f4e41824e071a71fc6b90d8a1b7a71ec70106c60ef41c742a9851a0cac1544e3b8dfe1634299855c898b196c2624e39869a19741764e37853e0afa36dc6b90db5) (ReplayFast.packedGroup 6 0x4640e24143829200640a150d7865a0f9274dc32f1d35435635d8860a1a7143433e50d181fe14a2867c37d0ded4336430874d0d2d432e07f80aa9027204c43e50c98b1e17222b2c5990ac9431e29687d30a7943161e08392a187196c42f508d8cb64232860c57f0d7e12b42ba86530cc2162c38950bf85aa3a4285ec263083142762bf909ca173160485c50bb9072171285cc1bb0aed42de34187128ac3163c2b050b5904a42ce407853ea1631ab41ca50af8d7e1b7a856c44b09c542ae19683e2a153145432d84c6a14f01ec03f834905dd42961d7870c9e9f3d3c1f750a384c2094407050a190d238fa84fc34d05dd42762568574a1370eec1f7509985aa195284bc8290ac542560c88202a1270eb4386509185aa0e8a847c7fd104d4236040807b2111422e7a486dea11314542635087846e106a842c7250749420e03e807b210309040ee507d9eda41f4412507f8876180a83ec8690dbd41ee39e870c872f0d8c1e48396a0f314bc2b15077865a0e7c7985075810603ec070507380320a62838c70b09b541be2bf857a90b7186c423885aa0db014c054506b8ec21fa27dcc22702123ee2834c5850411419e01d845720cb3ecc0385063808e02a2830c56f1c8117e62a885f38bf21c1c2f9505f823208840f081c4a0bb03ac02084c10125416e0e281c9024e15d282cc04f0289415e1128274a0ab042c1ad50538ab216da828c4ff0b79413e2e8870ca09b00bc08d811d08c618b631686b683f307e4386504b8bda1c32824c32706b9411e39c870ca08b153c1c45043886a1ada77fc07f06323bfa3b8c07f06320e343b85041864e0fec81d503f8826102c386503d8a5e157281dc10b06bd40e627587f09f3f01547cf8858a06f101c3865035806a130403890339ede0242818c75106ed40be76983eca05b19d43944f2f83023cbc815c0191e0140a60c08e96a04f0ca41ab502586520d6a7e1c0671f85408e2009021864e3d6a80fc31b1e2d40761c683190f121eb480e800d059940761c682170351406e1fd9019864e0d7a80bc3d101c1405619382331f75404e1198e7ea023108c22a4fd9845e019c7ec500b8a1a402a807c50908c539fe19a8e7ea01b3cac123500b8e4e3fe2804c02d02893e6601a80e51f31400607981d7007a4002803c4c10121401606580c907b9400e6188613187940061728f989fff188c23143ff87fe1c327fec36307223fee79488769df71fc477d4ff9866a19f27fbce9d05313fd60e781469fd33fa41ee4ff3885a118a7f8c02305313fbe1c583dc9fdb0e2c0d44feb80963c027f4c3350e513f9e3098fe58846115a7f1c4fd08c53f863ee87049fbf014407d830103f2029a7dec727066a0f927d8c44b0c051abe2a5881d0d5d3eb611781609f3f00b40a34f99811e1d9c1644f9788621ada7c6c2190fe13dc619a871d07c939b63998e6c8ea71d4c38941878202061c79bc0491e013c9643e8f1f907a1712788cf1102b93c763ff887c9dd3045c0ae4ed780f63c72743c6fd1e4939ae0738f1e910f13bc7d842c780fe0b1a441c0f10a3122060408fac88b713c422d477782261dda43fc07b1ee10f8637e83e090f7041c735487980d63ef243ac20f1f2d21ce2748f9890d701ec7cf48638e023cda42cc0550531213e37e8ee8909b1bf476b484b80ce3a1a038c05d00e1159637f85648ac31bfc2b0455d8dfe15720d4c07d0351024e03d8092859301fc16441ab80fa06aa0d7c07d035d115e0318456811f01ec047449f8102127a22ac06308a911660318458835b01f40d6415780be055a24ec0810939128604084a0812301ec048409580f60252262c5150989150e35d85428a831aec2a0453f8d7614fa166c07f0599128e04084a28e271bf4389438f8e020e3a2b1c6ff0ac5157e37f855e872f1c041cb43958e020e521c9c70107250e4638083908dc31ae4370453d8d7614f238ac6fd0e290b2e03f82ca80ef019c03b484590d6211240dc86b10351f0643587c08f5321ac3d4483f90f621e23fdc87b0ff51ede43d87b68f2f21ec3cb474590c61d123bcc8630ef11fc64398f8c8e8321cc3a047df90e61fc23eec7df0fb91f3e3ef87ce8f3b1f7c3ce47878fbe1e1a41ec83f107920a641f8828903b20fc40e4813907e204a3ffc83f0ffd1e6e41f879a908f216442347fd90b21ff23a3c8870e8d210e44388428fa31f4442748358fa220d2404c7d1101120ce419884c9063212c41847a590961e923a1c8750e851f8e43a87e28e0b220c382487d91021c1243cc8790e09218643f870490bf21f438246af90c21aba42dc85f0d5d1d1e42d86ae80271d1c00947458e8a004a3a1c74300251d063a080129fab08347ea4fdd81f2011c7804f4b80d23d2a7b6c6ff1ed91c5e37e87169d5b021c7564e9580aa3a5274dc0871d3512d604484b4815f020c05740ab810602aa152c06905490a8e03482a285bf021c16f4e53810e394a0b1c06702c502a604180a8814f020c05340ad810602b20aec06702b939060428e40838f02140e341c5810a07120e5c08503950aa603482a89fb71cd43864fd9866a3cca7ebc7a3048905de0bb8f4682b7019c111817d02b53bce0b28f4682e7088c03381731de53f5603e811303a206a219bc677066d1ee642c87b88403088c0b0c06702c107fe100870b03fd3cd6033822302f63cd27e9c73d0766)) (q (ReplayFast.packedGroup 6 0x34ea5b3c065171a0acc5b345cd96e633240b48c8887ef0fdc06a80d90b7a17347168c7700ca019c7118b27056a3372711c5cd02a223ba63bc16500d2019c0328021002a2d646598169028a31da6d1ce231b4236443078da29c4738d471186111c4938d630986171c6938b637884851bf117361fb80d901ae03542e6918f0c1a12142aa867d0b7a22bc3318e2ca31f17342aa864d115517362aa85cc914f1b4c31c489d80d637ba2e6c3f701b2035445488af23c2479c39d918f0d6622942de85cd07763c7c42645cd915203540638ddf079222741d683a50832069411b826f0b9a06ec41c88a710463db28f3c3f7115e036406b80d5113e0f941e285bd1bbd479678f8ec6a3c7198c38951e187ee22bc45486e90d96478478f8712a3c301ac03486610c76198c4554f1f9e3e223a8efc3c5109a47761f687dd11212da61558b68a1d30edc87451d98b0206ec10151d3a3a63ac262ac16b02da31528e8c947048624922e3c29f11550fde1fb86f10aaa171a709cb2f05662cc26e7c0d7018e0d7a5a4c2b5057a34822e3cb4906fe373c2e388fb0e6608dc709903187a63ace1d6841a9c2708dc3998899047a23bc47588db116a05441b186cf0a5a0ed4758841b103e0eec8184deb904222626e7c7330da2036406a91d107f616dc39645c791d623ec2e3883b1036226476188ee9b5316043864d6580d201946358c63056a2c1a640cc81161a0ad46384b7f8a9a3acc29e4b4981ae031c034806700ca2d245c38d9919ae0ac46e7835f07f60dbc7094b498da2475c035806900ce01945a48b7f16462d54309894b02a222aa5a4cb4901b2035c06a80c700d20af415a8d971ada16dc1af835b05ea3a342b38656969301a40328d651b52354415a8b489b5301a403282af05762d526b2c06900ca2e1c6cc82ad1ac90fde2aa87330da2036406b80d5018e01ac034806500b63a8423f848523b237946fc8deb1af62dbc2db82b1055a00ec6dc8d5f06b60bfc17a83f7183e36a4386807b062e16042b3856904de37d46848d37097a13bc73543f780d235ec0338cc507ee0dbc6ed4d3580d6019c0328cc116da05ac69a51db85620ab46ab51d980ca2dbc0348d7b01ae031c1af82b11b71475e03580690c714756035806516da0ac46db51d3902e20da8e8c73b01b2035c063835b226e0ecc76251cf9e02006c78151cd8eb61fb422a800900e13b4e76983eea397049408d82029f970ebc1d2476781d608640ea855b200e3f2c3b351c98fca1fd28e3c62b2279349e69782b11a4d47162698791885e12d23b3c11303aa06aa163c31501d23c5a006c56f0f85001e1c682e5000e06a4002800d0ecd001e3c8878f0f661d941638007011d470e1d88e58a383156c0d74767861e1d9a8dfc05f043a1dca8dec0c7018a10bc02b8032a37715c42f751b98246058a86cc1e921b146de1db820520d204643e151b5834a0e428d9c06700ca46c6134819c904322d409888ea83bb20840ee51af8daa1ca28d6c6c10db546ae39e8e8a9fc7124c7f18496a35316142fb51a7844a44028d2c2050406013c0554e9b8cae3a6c32951a3895a13828d0c2d10ca9467e32f808d233b21843fe84caa3371c1c25384dea333163c2ae4f1d9e3a13128cbc3b7014a0c1a8cac447089a00ca8c9c053015d4646369918f8e761bd28c6ccb71ad20dbc6da518b902e15328c4c1311dbd461e3258602a30b0eec3955183811202142c08578a3030c5c3f8517f80523c0a8bec36b0d6d440e88185c8a2f714842fd51798b16198439751778b0e137a8bac8671c7d45ce2db872ea2db15f48b651718106021c1835169876a020c0429168a2df31840e98b9487c31ae41e483e0a2db022404285a90af145ae380908b8d72422a8b4c58504c608128b3c63f0c094596297853e9d831b3c76051638d9e0544098854d1d6614fa8b0c7011025457e12d8384a2bb005c0148298a2b721843a6868e90af215c4305159860e0344062835ea2af21843a68692a2ab1c0441f4f458e161c1c7a24eb59d6a222a8a9c75110e1454604480870cad453e2c7855e9edf00d40388f6f10d53b563628363077a3b528a6c74f0a7d452e3a68860a16742cc42f5149902614f28a3c70b083d2f8e0ea8be2a28b014c055514385221ada8a0c8231072172289fc07f061e1dca89ec287054544ee2de9139819214a27d4cfa9094544de0858528a26b04543b75133857a3602898c31d043e3c5a897c0fd05ee02aa896c22b073e0712895c6c70e2944a60839127844a0382892c1072247089c070512186460d6a88fc32305ea447614482dea2370894193840107b944660808feaa22f14bc2af5115897612e45d05113869a397a888c691221f1d344365065a0ca1152886cf3b0abd0dee08480fb174d0dce1b986a306f5442e01a84bb012144262ad849c8ecf0b9404787671ed1441e3c787650121441610a81150351440e41e887ca203021c19680e0a1ff04943e1476f80be1dba87ec7350e5143ee1aa83b3013a0c1a87cc30f04f60b8c16450f789ee183c22b50f5845243ce08f8162a1e308ac1cf832d07b943be1cf8eac86c303f4055435986c2032c1ac50ed883207dc38650eb9c7e391c76350e98b0e029410450e78aa217d2872c5151d51437629690dca1c7164c870c7170b92437e41e888ea1bb1c5c29f880f1115436e39d870ca1b3) (ReplayFast.packedGroup 6 0x66c44c52358dfa1afc8455233869e4332918c32306bd076e12081daa45f19443974c938da21cb2648cc691922170c6494f499e921b828e6c5931dcd46de2c291b6800f0c4c0034eff842e3bfa3b8c2170ee1349e07891cc96932d2469342c780f60b1a898c061226144ee27f913aa09b142c8265001861e4002443c0f1110d483e083920e9cff020c73f4d65807e3592716c0611c59473e19291cea38308648e051a38afe468a803c0eb200d44a61939128a2c714b48b145658a66159281ac0eb2069116e031845a8eef05b43bb487f806a21fa914c58124510a3e14782a4a3ff139c8ff51f7845a47da916c22d206d39ae01e8e6a928f161c4a3522b878a21327dec2331f793cbe0818f2e90d703944354e99875a3a62737c7391cdd0036116800c96371ccc58d5061845a418275ec7331d79394e1958e529d1305fc7445229837615e2913c1bb244b15dc35a83a8a4471434910c32f01c1487e28a85c4a43b1bf437f8954a4371acc1d152198672106a3a7c74f1c8546a613191a8a42f192437986350c660cc42338eeb0c0d485672782eea4270f4c3955211864a0a9a3b5c76b0006002c832520f881a09ca906c2870549482e25a8656a4131a5c88786e0a40f03fc05652058a1a08cc39385ba9eab1cd43964ce580aa051a5f1cf5517c63392901c10b020e17ca900c10306bd0036093800c9cff019407c8e7ea0c703e48314ee78d7e3b9c38951ff884a12e424e51fd87ce0f941d683a8a3f7049c2b987c2a3f308ac8794045808a110a8fbc5050ae216ea8fac4ab0ca547ce16a8302a3e3198c38a888b0f8221141ba86ab0c3547a602980a6829f108c27484c10082417476b8763029e3c4c22a51e18b0e08228ecc7df093d47460f180a8a31f14bc29e51358e26391c36f5067869e092a81bc571038d3fc610780f30edd3d560eb81d117a13cf641e87da9d43102438645e9843a151c0ab42fd85fa3a822f1c5e30bd13a8600a8ff09cd7075c07380909c6b1ce4726476780861d9a716c07b062203a43ba45e98bd21c326b2c2e901251a568878694989f0ec43864c1b8fd22e0e3f9849e96ff2e5c5b4c2b117352d9e6e7840f881e40da5adc663078a44aa59bc2410b9d2cd61588dba96572d941598b8a964f367c1588dd296371b443794b1985562d5a57fcb83097a2bfa140c28104fe1d1a588cb6916b52c1e03e8e6a960b083c6704b038122306a578c6bf0e252bbe2568652928f0294271494187620f8a492c42b0939228e10a9134913f051c0cd489d90422c1c57681d3160920864108af103aa2caa410c1d703a22bba31dc0d5018e059413a8b6686e3419c44e83710c761bc406b80c700d21554326889f06be171c1a78d688c77419c1b886f1113a03540638021002a059413a83f7828a2d9a1b8c3f711460dc40b4816b01aa2274063816504ea05940108015028a35921fbc37101aa227406388a302ca09d4034806707ee329c15a8c9c87ef05940348067004200540b6814518b20ad4627437181aa227406388a302ca09d406c80d700d2019c0328021002a0dc45948b27163616dc0a28b0305660abc4108b1d163216041ab82fd1eaa08221b8c0d5113a031c451816504ea0fdc287806b00d201940a88925128e4744248918f167e2cbc59b843b1c5a184c1b78371128218ec59a48a98da23a82451d0670aaa0fdc45188a892970ec48ec48a380d6019428788a2913b419c1fb850f00d60194588889d0de20df445488a38922112c28a88a2913b2c4439d906716fe1bd43698e2d1c6a2274034894b1afd38d62aa88aa9c472d4465dc03b00e232ae22187e30ead31de01080150aaa05125bfd0670aaa2c4483383f70a1e036406a80691152193423f851511462dfc6bf8eab0b6d2dfe58885c696cf019c0328e229623193c0b2873b20ce0fdc28780d901aa01ac034806700ca008400a849108762dfc3748145162231dc2db8b6719560af471a8cb4995701a40338cbb189e32ac0b6840d193932ee034816b02d235942068c7096cf01a4032802102ca00540a28b0b10422cf61da8da89623419c39d806b00ca0fdc287849108762dfc3748cbb23c20acc157802102ca00540a280651e7a2cf458683fb06de2c4259ecf3d01b2035403280150046059c4108b3d16ce47a45a24b3d81b2035403280150046103459e8b2d23d316f42db82990b023a3279ec02102ca00540a280d901aa019c032802316062c9c58e8b19104216dc203840d0532160479e51e180ce019471a8b28997700840b28015028a019c15a82b11c6a32ec62c840d02da329a71ac02102ca00540a28e3500d2019463c816916b538d68eb81511c692dfe37a86bd0da638b444e8c771282252e3098e04928325044a5852d02a22dfa66cc15119b1419e8f08e2d23d135b61a783f29aa3108c8334b5580d201945aa8d51056e35b28f3c29f11fd0fde8f38e2d07ee47a68f6873323d147be15582ad16c947ae5ab91eb1aa547b606c80d50b7918ee7de863aa3d70adc6b74e2d81b2035471651e98c9e1bca8f3c3f723c301a48f08d9d056a193c71851e180ca2e228c7c0d5018e01940b2824304ea2cf271ac29f129538b636885bc9c4734ec7118b0f00ce0194712c167163d388e0338d3b00ca2cca69dcd3b02d605b46294d3b98ca05a46504b139646059c5894cdd804200540a24b8d82d6))) (q (q (ReplayFast.packedGroup 6 0x19542839371076e022424c8661087e12d4012842f26ee405c30183a70c7e06940d980e106a60c1c04581f121b6131c9558563104e20a43fe888f099214448548a9c8a231b2c5448712899329948868a70898f2a445428a6b1532164c364865b21c9100e16a86570caa141c9b884030d6602242c39245232e12ac74692dd1cc2192c8eb443f8db20b5432b86550a0e4dc41db8089093212d4012842f0c12180c1499017074e06cc0708353060e078c20a838505aa0edc9b89377202e0e9c0d980e10ce64bbc31f8353060e1b6c433882302ca022c18681a526e6198421f856320f214cc539856114ed10fe97786db10ca391443687ab10ce1fec530865b0992131c288843f14f1144628a85110a2e2a3c4a989511526422489583cd1ddd29865348a6d239a2982844d379151d29e652c908914f1405e1e79016a6f30a7c16051eda6e20edc0dd8581244a0e9c74691ed20254dde33b83d301c24dd60d983a6a6e716148d5440381120edc74883a3036606ec1e780e1004a12d48e18403232d4dc61db809906aa0c1a9b7c5090929123624a848d1e014db66dd8df70d0e380a9b5c0cb01920f9290cc3bb24314da60a88cc6a6cf0c9c1f25365878a0fb298dd31b10ed4d8e364880d0e254d8636987390a9e4d7e32686f2a21b1b242cc8533221a1c4a8bdc7390a9e45ea867c7390aa6433a442c6c911094d761d883db03660e929adc5211f7d4d662a9837ea55714bc95552d587b24b541d145258a4a147407053578d920544915880d901a1532875c6bf21d5462e8c58864a6ab090c0a88ca0870f05941c353538f6e1f529a8cf590a310bb616282eca4ef0eec93b534f8d9214cc2cc910d1d8d4d3605091e099730d3465c534b86fe22a29a4c16919714d1e2e18ddaa68b0a7c30d53438e663af42868c92a013006c80453418a0a16da936c51b24d94cfe28a90cca67b16342e4533ba086118a82cc20320b2081299cc60300b20a6299bc555266b193c58d4e478dbe391c38a507d8d8641f2999d1370216037c1ae533181be0cbc8b9532f8c8e0d3c904532d8a1a16da8b9c73722e54cae091815ea653474c2e253278daa1caa94dd29b1c75443e8878696a64b059c2e45295a52a1c12991c3490d214c86323931f8692482298ec34d10ad455e1a69156a6373ae42af4ecf9d9e463a73bc55506fa39da98cc59323c54c5e2aa837ea62b014c10353138a6616347585311a32a180a86bc3a921ae0e9284ac02d006214ea428c1972129210e30d884310a14b4601892d086970d2c19e80c2a61f0d1c348530d868e477a985c0cd0b794c263a093078fc2110a982c58b0e594c0e191841a90231ff440840138f1e004a72ace55222d4c06101820701f602aa8a7c52f229d4bfe2248608a5fb197436e523b8b0e028491d52fb8d961c5297cc34905d947c636591f0a5ef0d1c1f652f58a5a452200fc085003e4b92968c02d0a764b42979d2dd07454bc60848ee2966b35f459a8b70a5df1afc95950bb9eda163485d52ed8a0a141c94852eba5d628c42c68a28a5d7164c2c78a20a5d3282c2c68a08a5cf14549674f498d723d22972c3a5074e021c96e52e3810a021c1d352e18a1a39e296fc5c31b994b761b3836900654b6e0428083040d4b6612c820901f20672941d28325a54b5e101820701f609d296ac32f0e554b4e39b83d30e594b461b386b6a59f163485d8e3a8df3192437c52cd8b263c7c57852cba3ba1c52964c59915e14b1e8888f3ea58b3a0c14c52c3834a158a93cc53324f14a8e37f92a2a58320fc3ea83f2a57f145404684c69dcb164c772529b90362092948c733252148be1d6922f0e6e4a6a95ec04f014d4aee3db8866a57314cc2ae52b7878a1c5a544c5990b1e2a2295acd7b05622dba959c6c10d862a2a36ec6b90db94ac67a086dea55f023484052ad878a397a752cea51e7d4aae2998a749dc7161c77152a98d7620fa953c1f1061149ee93d86daa54b1aec72a52a38a5e4522950c0fb014d4a7e098897aa53b151c5d551cf8206473a94dc3d324354a662c98712a52f07041ed85770d621cb294ac7dd1ec54a4e2b986b6a2931aec8a4481582a220543c3816ea5231b44394528f80a202ba913c5810762489a946c4370d6d4a2e0858356a5131ac42bb52879c9e0bc2942c05101514a0e3598e98891b12340268494a437486c3965281844208941d3527f9d220e8c11581c6a4fb0e040cd40a381460c1a60acc43182a1a34626527b90ce208c71d52798b32157293bc6c90b323a1a86dc3b321b549d63998c92a4e70cb4938c22b07c53cf679e83f2a177208c85d526f805e00740a2526d8a4603827bacf750dbd49ae36583c50e2949a612680e0a4cf1cdc39452658daa18f2931c42f0c0549861448604a48719048f19243111546b632091aca4bf112c8c3525d8452047c0e3525b852610ec304522f87a648ba92bc64924ad49663248602a3c71b1c8f152578da618ca92acdb91a52170c6de52538a5e4662928c52f23321afc75b480b8a5e41e4405853ca49f16645434eb79d6e1b6a926c221083548be39b922e9fc33f841f8524b81b609d2751cea30dc143862c983c104824382924c64d0c69491e22586089e9f3d3c71f5245889e0a5c304524390d23cfa920c6b90d76287291fc663225548f611080e0a477113c27152398dfa20fc4338f3ea46f) (ReplayFast.packedGroup 6 0x2c729bbc78b0ead41a61da826320d14dd611983e2a6e742ac112822b04094dc614a8604a68f032c925533984421f0a98bc209040a04647ab52e7844a07fa712c033036e4b9269dc5931e492cce69d8b331c4a2c3a96fc22d03fd4b1e14c8b60a5671c241044c578112315a934c233074949561e08390a0a341442bc4a77837229da928c5bd0af148e619183290ca948d691d8f76a44b0c8c16f4f3f8c0a3cfc8f6c0590c0534b696f8d2c9deb036c77a50078082401a8efc28b2671476e1149073823e05726e5c22b0f85364e0169072970b364c5c282b11b95315e217803296771ae491c4b15967631a458a816b18ad475e088815696772cec592816d19492cee0b38169167510de21b84b4a3970cc41514b27964e2e2a8dbc1b10406088c09448a38a8e228a1f7c3c107dd35166a28e1507d6374289ad25507d64d1a895cddd1bfe1c44701510d836a15da872c65f05e52d865b08b4723b6353a856c1230d6d429606580c907c53cfe32b8dc99eee18125b0cf3f16c11326264865496f337245bc82b11b0d422619982a29c8f1afc72350598d7e44d2823cd7d1ac20ab45b84f9987823b1c7af83929b7b35fc6de82b116e53cfe15b82ab16a13bbe5ba8dbf056236026dbc209040e09343e14981877a26024cac58d13292d866b491db16c136b61b58f968ed7018c3b54d2980ae051267fc585208d309608d811d0d6d2a6637a93170de52a5606680dd04e92a4e09386b6914f19244534a858b0e42b212cc25924d129865308d69056a2d8252bc58709c1145e5c5887f188914462c085748993132430282950c06016432b842f0a22141c04483b70a2e160452b870d0e7e2a142c086d30ce6475c35b80330236472c09282070aee089c83a4a858a22195c26486030c0a016414a85170b0210bc52b8507011219f406b80db006606e45424a91869e477a28bc42f0a0e02241db84b5238a161c8cb832906be031c083803321d2046410244c98a2e144432b85070c02132492c862105960edc39f870d0b0e195c2c084b5005e0a5421b917c8993195c283867d052e0a5428886570a0e022406b80db06520ccc19a84c90b0212cc01981b90a722a162de85768993465c32b8499059612d401784c894f31bc46f2485784fa1dc2264c7c30c7e193c1c084c9104e0d3c4ff8a0513fa49444fc45118cae0b2c28b88570a2129de29c857694d7196c36e4a698db63cfc9594857814a465c256832906be032413091b68a2f0edc184830301323eda288c2cb07be0edc2c2870d208e195c28381cf052a0a5c1c085110c0610bc25a8a570a2e215c3398f0314d2490432389f31406284451e87010782196c72f4a6985c236046d68de11b7e09f418e82ff240230947cc8b7494af141c04486b10a7200cc06b91d70cf9215e1db8339060e026432b850705961614823870d052a0a5c2888603085e12d41c080890a2e19cc781885714ae298615982bd16a1295e6c082b116e9215e032847d1e02428c07085ab0bf1213e1e489e48a23141c04485110966213c29c803301ae2982427c4b30b0a141c04485170ce6188435b836b2396008485145178b0a141c044867d01ae00cc0dc85770bc21b5c8e586b68a23141c25a802f086e0dac35b86210dad13266d38d691b6a33fc1c684c7853e27c2201c65b21150b2e1db82d50caa100c16581bb0b0248947de83a685970b2c16a86550cae141c28884b5085e180c01280310992100c0448499076e131c33b866f0a2e3c0c04c8307226e193c1c0884f1422289c9738a34909f29ac5488a950a2a0a7c6bd44c785aa195432b85070a2212d42178603004a0224427864b076e19f47fc80cb098e0e9a427c2cb08060b5432a86570a0e144425a842f0c060edc386864f0e7d0b2e16a86550cae141c28884b5085e180c1db85850e1a1cd4165864b1cc10b2e201851109920b5432b86550a0e12d42178603076e1614823870d0e6a108401280310bde0224170830701320b2c2f185ed0bb228bc37f83810c7e198442788271a5236dc6d38db91b7a084c031807f09d203d42cc84551e263c5c18683171e0635a2427ca8114e2295c35d865b069e215a165c3810595209e1a78a028a23100c16a8657011219541db80a50b0e49148cb84ab06120ca414a835f018e041c01981b70409132620182d50caa195c2838089093219841db84b5004a10bc30486030c7e14442c2870d0e6a132419c82ff0652428c10281a50dc2219c411882714d2159442783c513f529a651485330ac5132616a86550806195c28384b5085e180c1db85110b0a1c3439a86d9070200bc012808909320b841838099099217b41db8a690b0a29dc2a8905894ef18fc37088671046069483c8a1f0aca2852534ca0b0cb648d451844c98e6a0b2e2e084c9074e06cc070830d071636ec6d58a6905961eb43cf4a69839e0e9c6ee81e31a720fac07982110491144616a86570caa141c25a842f0c12180c31f8293004a19841db851101320c1c19c8a690cde1b8443687ab0e9a1a4432d8a739c6e283a536c7230d6d29a60658a618c9619f2413c82712a3196c5054827a58e28c2288c40305aa195432b850701120edc28885178cee03841ed93748a231b641db873f214a131c1d384c98c963fe2263c3b7036607c4070843f86520c1a201c2d50caa195c044937323da100c9b982d50cae)) (q (ReplayFast.packedGroup 6 0xed410253b9a2860b7a9dbc5050ae21e429dac22b073e416a9d9c559276314143c853af841e05ac9d253ada2863ab29d4c72724c93bde1898ef6a74f10ac2778456a74700d4038439186c60e429d0c22d03892c761188160825b04b458e8b0ca6ef01fc03e8bc29b5b00c40178daca6ab059c5ce530588fa17ea4decd7706de37624ddc3b719fd257e4de895f048626ea96bc97512e2164c4bd527d8202088c13a51f38e7217ea8f3c28d06563c0a788c1171e2147760818f52a36b4b5c1118202a31701240a250eb820209d2868c5030866118a863d23f21730d3c8ee49838b26260c121824112b9260e4c1823d137142de1948f9d1cc1421627c84ed0b89420627c866ca0ff15f42d48576a0b30ccc1534f7d8fa641fc74f4f758a0a12d278ec6630c820f82786c4b30ae93b9e02c8c569d93133c8684eb59072222485b85c49b2f1ce42a786f298ef3aec2af4811898a204474f4c51a18e42ba5b9c55b19d5252e30b86111be1243e110808502123c32479c221038907e60fd81f8912700dc08981d101da06ac9bb80708e8f118c01882a487f313bc215845486ef044c10681aa86e3047c9164285880a0fe4386413381fe13ec26780a9003a12d2096c16d02d6314202dd3050b91004e47780130a9601a4033889902a232c46638385163619348f340138d9e152c0ed88fb01ae035402d855706e21ccc2c585950b1a1cb41dd889902a2224c4798c7711d61aec296874707ba236c1bb870106c61efc42e87c70fa63b7c74f8133026204b42148391071e06ac14280128e8f076c47d80d5018e4b4c13a88df0e8e252c121890f16e50dde39b872d25a60eec46d836306ed36463788ca696b349d42ab490f80d601943ea87d70fb61f4c434883d1c86241c37888eb1d3e47cc2e7454b91f6036406a85bd1b2223bc487854b1c8621947228d9716b1152e72188651c8a1c5c2c990590642224c437883d102e219c3e986c300d2019402d816511d614b474f92b10b8a15342a5820f01ea13a478b875923164e8a6cbcf7d1b212d66034859316b21c5a6c8c8ef11f6241c487859306e1362e3648eb50e2d32ce32d8f1c971b1ad41d24b59a75235fa0edc1db274d1e5e35986b1037642e41d8908486e737b43098d7c83b70dcc0ed88de8b231b7c43887dd1ad9076e5ac858b11f61af4358805b112638fc433886f10e21e5c3e3883d0fba23bc2ca858d0b2223cc5c683bb07860ef446d90b9116a09042e78f7501ee1db43b08cb3034a42040ed803d19a612dc7b1809299a714544724cb38d661ac42bb870b07492e365b990b90b02236c2bb836323692dce76488b48a6b044429a854c96b323ec35e86df10de20f447788670fa62d641b988eb0db2019c0328edf0256172411b927c96bb33245c68b7296b323bc47d8373018e035413a88990db20e0c3a34ac583762a861d883a48e8f019c9aa88de8c2b069c7b64453a45e15d21b9c8ef08a632cc9d3858b0e6e1af436f886d10ca211c3de861519a61b5447f86bd06f20dcc35583bb0e5e1984322861a8c2b1af436a88ff0b16151c14f86df10ca1ef443688470c2a0eec1e988db0e830d8c1ba46158e6e1cbc33086450c3d114e9d388ef0d7a114c721886511d6205c296854a88a74e9c6598cd30daa23fc47786b90d7a01a403286df10ca1ef440b87410a9a114c5508b590e421c945ae8b530c2a0db43a347418d5a15141bc44538d7a4e9c47d88ef19661b5447f86df10de20f4432881708a6334c39b88930d66031c034805b0a9a3ac40a988eb0e8217243808ac5046e236c3908725075a0e8c84c912108351d0635c886710ca21bc3e9883d1d3e172401d80ed00e21d543a083650bfe1d1a669c6d523cd32ce9d388fb11de036406a85bd121e164c659806900d636440338cd306de43aa659c8fb11de243c2c980d901aa16f49d386d900d2019c9d68d9d19664e846d08ee709ee4ebc0b2806900ca2d64242847f1b2e362c36b80f10c1a35429d7c8fb11de243c2c9806901b203542de85571b394e8647785450db218fc477890f0b264e8447553ad8d7a462c29688eaa757198482c518ba1d60dbc8c58e42a753019c1b78cc8a74f23ec48388ef06e21b442c9890ea74b03b41228f2b9e5601c29d1cf8b16b14e8603580652742222444787d3107a14f48f985c4a7431af403580690e26198431b86d6a73f05a40b38b3e82e303c407a8170a29b453436d539d8a8e00129cdc363077a0dd2863d0c710cd42461d79090914f01ac03488a6a42f0a4c92351f38876143c2484d2789d2349a52bc0a514ad45ee2c1917aa3531cf48d44e7f846639fa876c3af23e535960748d6499271ccc6494a778b0229da0a7c05f029d41961da90ec90eb1b4c90b400582d6349c3c08875001e0014832539986aa0d4c07053898e6a15f49c44c938da21ca419a8c92a72f1dd43e8866c8cf71b5433d872aa21f443c36f4ed18d763b429cac5af0bed4e4e0848f32a5ab1cac19792d5074e04940e3539184d64e2a9c7c34d07e13b863208a6a9d7f14bc098853f1d7e3b829c6c32922494e2e1eb83d501c14e262d485f6a70f09042e45385990e2dc40b48cc6a707163c42653818caa394c31e537fa4720d6a9bec083011213829bdc085011215ea094c6b10d6604a200fc3b1019e03441f2801ea6f303e4055400781d2001a58ec16d02ce) (q (ReplayFast.packedGroup 6 0x5ac5c98b9d1cca2ea2a27c54708b139967328bad2897036c7338b9b0d0e12145d34e658192036c3428e6517350a361468bad15da03b45cf820b01b6017477591e7054e2e545cc862b0c4a2e8c5d784f7286e1d649e2529d8192036c312902506be0aa41d98308851b0a345764f8f85ea0d6a146cf8f05760a1c5ca4029971e01b4014828d0ca900a61438b950052008ca258631289e4a745d1544b851a2e641438b95006200a40118c811746151c5d58ba90a1a404c393823328963f34a1a810ca8c708bc0b154618a0a2eaaa2fcf03005a057aa2ecf431729516e0838fc2a857139c212849ea83b50ac5d751cf973a5074a148bad03263f045ca82b9239e2e6aa2cc683174d50ae3428b9aa83b2e5ca148bad28562ebca2a8b9b283a3a5ca2bc2af17295156a149416a8572e5ca2a942b173551561948101284e0d7a89fc60d28a22e9c1958b99064a2e6c1998baf00be0c3489f88330cda037c06d870f0e222eac2de94538bae2ea2a28c32517360ccca12544f8c4a2eb406680c901960314a278aed020a50f4a0fd41f174d513e31282bb175942b609090aca89b1a0c5d6544b82162e9ca25810315da0ab45cb80cb289e2e8ca2682a2a89f041c5c9810315da05ac107807f00ba042c5d380e3000a151c9e28bab0eaa1d643f8943706362e7c8058baea89b00c40668462a897139c2749449974a43445d1544787f63ef2a22c16502d605745c7544389da2e9aa05c2330e4e1944a0585bea88304145d38103173611dca19543f88e22e9aa1ec06502060382a1dc2f506b150e610883130fe150de03f83191e2d3eae188831717363eac5cc54358a021c9c2eb85bca8671a345d65053a0a647faa18c3fb173950be0b18b8ea85b2e5415c8b9aa53b404c94e542b973a3f041558b94a853122c5d45427881a2e72a12c687175d508e2118ba0a8431a1c5d3541f8d1a2e6aa0ec1931739506e5cc90f11721506624494178d0a2eb2a0ac2b305622eb4576868709122e9a9e3cba903322e729accf3517394a7e15b8b949f5f06145d44f359e6a05f45c9820d21ea2e4279ac20b02c13cbe7978bad055e2e548148b9c9e5f11dc5d18483174201fc18f80610c2e13dc2118f3517262e747978b9f0912115c7d78ba6a21b06045ce50f78c421ada523c3b701320822520ca41077a291a85ac3c5148126064c0898696030ebc58049a192c2268409889c49edf16048864eef8b0e136a647ceef191e12f45d34eef898212e45d24e13884643da6b1c0e51edd3536027814697072e0c4014cdf80ae051a640c50b08c5003e007845498f32d1c6b18d81055a2dd25a3cc79056a0abc5a34c799a9e0aec5a84b498de64d6437a4b019d2208ac1d14af984aa17d257acb0116922be41598af496930ad415e8be89603304c9e38b0094c329847774b3f9692384c59f4b4fa53e26da5a2c52f216a15722ddc5bb1a9a0382588cc8116222c5c1588c78968304940e24b1199be0acc5854a4f96222d3c57b8b4116222d3c57b8b44948b29141de8a4e969f2c4415c82bb055e2d3a5a0c2b316810bc632f82f0a82713442b393b09ef7015c7bd541187824f9aa07c4650c05494628a85ce977b069c5de4c5f97c6317a8b7c5851fb5353606980cf011202149284cdf856a0af463848139dbe1aec4094c839d76158a32cc089010e1962630c65d2225132e04684ca98b705a46414bdba2de316a5eccbd919be07546304af7856a0af415d8d4c95e707545ed42e395ee503c57982e315f1503e17282e7168950367758604a81716f42be857aa8130f2474354078f2650163fb84a2a79f074c1234faf8fde4f3a5afc087010a2d0e1d683a688b7116c7d791c095ef2bdc5a182e916bd3646018802f06d532966528d9119414e86017853720de4e842ba5403894a169c2ba5401805e0b541b490990cae3a4428381c3096943b616a83af21da4ffe18480fd01514ff674b841ea7f70cd432a4ff98a0e3fe29fcc4a70ca54fde2b88e789f673ecc1fc53f584c617d29f7c7e70fc1124e249849527de135c83653f3820e0c2a9f8c0f11f154fbe07f80f909294fb629382670bf54d163669344a7d719bc32a53e9877a4f9e3808e5e8c7b479c31e5185984a00ca70ec3d3082d0fb61f68661230929e653c8e1c90eb19bc43a53e58dfe217a9f1c10104dd21d639988751d794e36286938ca4d319bc9485229895a48a26adc50d0a0a194a6aac22d24d12d3636a866f0c691d0614f8740962335545888b4c9aab355415882ad1ab535566aa82b71ae12c8602e805f00c62c829f0c5c304914f7e02e80ef061e030a9eec0310052008c00d83b125e52bc62c78af09d4f1b0c2c68ea6901b14b436487170b2620329edc57d0b0a071a9ecc425093e47268e48442a6f3011c9bc53d787920d8c1c75293a5260ea29eac2d5074e0e8c092922d0cad4f4e267804f21954f4608c811d0aed29560eb81d11781290652a83c914814f3e10880f50ee94f36366829f27351f1671e83bd0f89355e6ab8d631b7e0aac6c04d579aae0ae41578d689aaf355c1598d4e98d31cdc9c5872c98c717c408485f498bb31745cb4c5f9752317c0e98c6898bb31740e98c62a79700bc0b153c980964b128bfd17f01c14f1e1588bf6a78b00e403853c396e205ac66353c1806a023a0abc11502ad4efe08a81aaa77b19cc16c8654a777) (ReplayFast.packedGroup 6 0x2dc06f802f08c52dfe08f8b91016e18a45cd8327173e0c8c5cc838d064a2e5c13e84a11e420b32314d415172e2dfc576802d0242048c15e8bad054a18a435b4b7f816e032c00c8e64894702dc06f811f17220084013820d042e2e4c5cf91cf22520cc45bf8aec816f009c25182a1172e21245d69471004e008411784a301c2038c05b8b9f05422e5c030811f172201f42508faf175e185ca0a84f7173644a45c9820d173a1dcc1fd883326d64106387866c9f5f009c1508b97094621245d680b7173e048c09090f70cfa04840918a6c910310aca0287748947128c05b8b9f05422e5c88681af174e2ebca0a8b9b10af41045ce44a3a6b2139406680b7173e0a845cb8061023e2e4403e84a10eea1fdc2518baf282a2e6ca18835e89471394285850d0a0e2e8c5d58857174902de1508b9700c2047c5c8807d0942085c05b81af09461394285850d0a0e1dd45d18bab174a1fdc42bc55b1101128e05b82a1172e048c0908027094643dc5d68849845e0acc15a8b9b287a2bb2251c0b7035e047c5c882a1172e048c090802f1092128c42b8ba4894700bc05b8faf19022e8c0d7811f172201f4250821705422e5c0308121024621243ba87f7085608bc25185590d6e1c842df4faf816e06bc08f8b9100fa128410b82a1172e01840178121024621243ba87f7175642045d2855b094610ac7d750819722215e030865110ae2e62424c849175613d47d7cc8117453a265cd8d5b85622bb2424c67d09f31c8435b41af8042009c11780e3221a03842808ba6816f047c5c8821705422e5c250810f0042009c1178baf035e038c88680e1174e13f427f8ba31756185c3888ba9016e212484040b7a21a2e9c27f8bab09f62e942ad80b70f1e20c40d585a1039e170411f8e89172506be5d781af023e2e4403e84a1042e0a845cb806109e61dd43fb8773106613e45d58d5b0c2e18445d18bad21a211bc5d28469174e156c8ff8ba09ab71c44250908089f32e747d78b1c89e713dc2799448835f2ebc1508b9700c2047c0108027045e42b436a8161035e139427c84ed17562e9c72585bc835f18345d78b91042e01f42508773018620cc3c787a50cda1c445d58d5b02ca085c0878021004e08bc07085bf0b7a15642e08267035e2e4c1e0824aa90f048435b44a1861a00b478184a0a38347045d25407855a2e52250cb97062e2e6418e8b9f290e0e7ca03831f175e08bc2508bab1f571c9ca0585390b7d12865cb831717320c7c5d78651174a0c745cf9487073e2e441c580211f562e9c060810f0ab647043c987f70946128421591151746119c5d45487972e0c445cd822f004e0c34a03831d173e00840708317173200b4756835507b9501e5cb831d173e0c34117948707ce0c7c5d78507174a142c5d1842b0a1a2eac18b8b99063a2e7c060810f07160e7c5c8855b280e4702a43c31f0cea2eba7d5c31f175e08bc2808faaa90b13b427b84f3174e2e8c5d2808910f1520e8868070a90313b41908f16a8ff01845cc807f0eaa1fc45ce947d973e086c5c782171722047c1088b93045e05f40ae547b8c464342a3cc3351eff040c7bf4f3386523ccaa3ad41517353c9e0bf8f26a04351d410f8213173e2e4ca189020a8eb13dc18d807f28f651e430b9474a8f301fc18d84f700c644343ba87ef0fe21d541179478a8f7018c88687750fde1fc43aa822f0c1a51e6439944f00122e3c038816502c151de18d82c88ee318343b89475a4222e5a3b8c60d09d24434031822f0c2e2ebc286832920162e7ca3a8f0b01c22e64042827d0ee22e42a3ac06708b30dbc5c7428d97362eb43428bae845f0a34576822f28be2e8a146c28d172e11641179471974651b62398ba8a21b03c407a910ca8bf11d45d44b839706146222cc2b5175908bea2f8ba7051a2e5c030820b09d211645c7822f0452088c5cf8b9117260c7403e80f51e2e3c4ca368aed17520a7c22b82b508462eb423f8ba0a8db517c5d384e908b22e3c1148b9100fa082c1468b9700c2088c5c980f5045e2e7c18e8fe79e2e323e7898c8f175111661468b9708b2151c5d5823328d5323e2458481175a3f9c5d04459a8be2e9ca368b9301ea13a41468b9700c2082ca3a8b9f04562e4403e9471191e3c5c7898458991f51c4a2f8ba728da2e4ca3a8b9f04662eac2e184e901ea00145768ba9051a2e5c18f8317175e2e64240845917423c4c40285190ca2323aa38d45f174e51b45c984e901ea00145768ba9051a51c45cb5475851a51ce1b78b96a8e3184ca37c48b175951b61468b97044a51ae1b78b9ea8d30acc5cb545fa8be2bb42438ba8a8cf0ac45cb545fa8be51965d684851751517e14682b5172d4f1e3288634a53b03cc077910d9726473c5764e65a21a3c02146c0c901b63c0c00d8287051a05947808aed1cca4a745d7428d81b63c0c00d80c9051a4f1c780544b89ee2eba146caed0192036c7818287172a0adc5cd835f15da2e7415b8b9b081a0fec1468b92a53b2e5415d82b7175a4a745cd54239e062e5a732cba91cca512c5c94e6582ca036c0b58b8f1cca517c5cb4e65a8ca39945d6816b171e11cc5d180ed041601741178b9f064208a45c8807d1e2e3c4ca33847f2846115aa33c61708e62e8aa25ce65175a512c5ce5465a8ca2ea2732c16501b60ad45cb8e6528be2e3aa32c4f709da2e8c2368ba69ccb))))) (q (q (q (ReplayFast.packedGroup 6 0xccca33406f851a2e8c1d58b91024a049c03784f709ea13bc2748baf17562e945d386b70e42514c8fb406f87562e440378b8f0942043c0108027045e02dc5d581550536116c5d785a30a1a03840d78ba706f63f1c0828b9317362bb40b58ff0835f116c5d782a1172e02dc5d58021004e06bc5c991cf271a3a220d7c29b08b62ebc2d180b7175606bc0aa82a1172e0a345d1806f171e017c250820f000a3c5c6478aec88b702dc5d5829b035e05541d58b91051a2e8c0378b8f0942043c00c8021004e08bc22d8b9b1f8e2e9c2518b93041e0014576943d020614147808ba502ca02043b744a38536116c5cd806f171e0a8442b8b9688b70a84a0a8b9685370a845cb806f171e0a6c5d7836f173e0c9ca3a429b8542189a0aac0b717560554886929d035e2e9c5cd80df094505560378b8f02aa0a845cb8833173e0a6c1938335173650545d7429b8536168c3148bae853701bc5c782a1172e2e744198b9f17520eac5c8805f094208bc3b68f210536116c5cd83fb21e20f745cc838b1ed20b841ac445b85620acc22d483380de2e3c15094728c530a345d182a1172e185c33080b717560eac5c88021004e08bc0408901174a14142b880e124ca1eba150c2a10c520c945cd929d00de2e3c1988b9f043644fa2d2c50d0e4e3f321c3c50527ed06be0108027045e038c88680e109fe2e9a05bc02d035e2e5c7828b9f035e2e5c05b8b9b253a01bc5c7821d005a0a9489f8f02835f01bc5c7836f173e21e45c985a517360a345d181af1066162c1d58b9100de2e3c250810f045e2e741fd90f107ca2e64948807f070e03b49008aec870f08742a383870edd21e62d28b9b106616945cd806f171e215e1b78b9f173a0fec7ad41af8b4a2e6c0378b8f043a0a345d1854707562e44250810f045e0ca40d785a30ede215c0b2836f17262e7c200810707ba06dc13648578b4a2e6c19481af00de2e3c10e828d1746151c250810f0ede05ac9aa836f15da51e45cf45a580de2e3c10e828d1746017c250929d05622bb4a0a8baf1fce168e03f80811cca2e621d5c3ab0b45116ea378aec8757116c5d783ab172e01bc5c7807d051a2e8c2508021004e08bc19481af0b4a0384a1e810702162bb45c98ba702d613a45ce88a317560dbca238b9e8b4b116c5d7806f171e085403e828d1746017c25084e50a0e14343ba8ba517561fbc2d245a388b62ebc0378b8f042a01f41468ba300be12845cd929d12fe1dd43f785a30a0e14345d28bab0b4b10ac2a384548b472e6c94e806f171e0854250807d00be25fc3ba88350eda3c841d58b97173a0dbc5cf885708b62ebc0d2802f00320084013822f16d22eac5bf8b9910f20eac5cb827d051a2e8c0378b8f0a8e116c5d78215094200bc117870f0e3a16942d185590ab62e9425a82cd07160f741fe83f517261c342e184cd174d2dfe1468ba300de2e3c11781a508b62ebc5cd885707562e5c1b78b9f173a2da45d58547253a0854250807d00be25fc3ba88350eda1e2c0878b7f0e1e16942ad8e658ca22e925bfc22f07ce19441c591c096d3009c010802f00321c9c7de83e707ea4b747d583a892ff01bc5c783ab172e0dbc5cf885708b62ebc0d2828d174600bc00c8021004e08bc27a84ef17562e94393865110f30f9c96e91fc90af116c5d783ab0c4f2e5c0378b8f066a51aa22dc3ab172e01bc5c7845b10ae2e6ca2a8aed06de189c5cf485788b60eac5cb883380de2e3c193946a88b70a345d183ab172e185c0378b8f021e0084013822f1066038c886929d01c22e9c5cd836f09fe13ec5cf8b9d17562e941fd8fef08b520ce1d58b9728ea01bc5c783ab172e2e741b78b9f051a2e8c27b8215094201f402f87731066185c11783fb20820f92319cf9b17490eae1d58629805a0a92279c7270f5d0eae1d58bad0c4a11868f38654875701bc14681a50c7e0eac19982a0875704a4319428d88c22bb40378b8f0042009c1468b9706de2e7c1d5821d041e2eac5c9850922522da21d5c06f171e0a345cb8b9d06de2e7c2308aed09e60eac306805f094200bc00c8021004e08bc3138629173621e41fd8ba707ca0f74886870f0daa4b7415a8bad0c461adc5d78127172201f49cb462988c2356a313c32716d10a361d5802d0c6218ac7a5828c88c301bc5c7802d08c218a45cf446187560084013822f08c211dca208bad01c20cd4193941c89e713cc3138b9e89e713cc576806f171e00b4314c36f172e3c0ca28943e8c4f13cc57684e50042009c117944101c20cd45d78471288513ce27283ab00de2e3c013802d045e13cc0658627175a0af415a8b9b1f4e2e5a313c62b0c462e5c5d7836f056213b45cf8b9b10ae2e9a279c22f1e062e5c15a82b1175a2e6c3119485175d128e0378b8f0042009c11784a2875700bc1d58462894740540858b9f1f4e51ca1d5c02d01be0a8c5cb945f15da0ad4091d46d175902de19282a080df006405b80cb00de2ebc1948b9b06662e5c1588e6515d901be25180b7023e2e4403e8123024212843148b9b06460c945cc8b9716fe01bc7978aed173a0ad45d683ab0c4e2e8a1d5cb9700c208bc27b876d221a03b45d38b93081a3c9c5d4406f96fe02dc3148b9b064a2e5c030811f17220c9c5cf832317320e3409083ab094601f425084f30eda3ebc5d186171e5e2e7457680ed00de2e4c0be897e9f5f) (ReplayFast.packedGroup 6 0xed420d432b89d603ac25d855b03561e4c3c787f70eca12740048090864b1c1c959431f84564b9a14dc0f5207109ee0298c56845f18a433e412381da4e7205bc0fd05ee4482037c4d3228900e61cf912d21de1f0c2c08a46805301bc13d8aed00522e5c188831d062e0ab45cd8b9f17322e545ce83fb287500a603780c100522e7c1898039173500a603780c1005101be05b8b9b04f62bb41588b97016e2e6c037827b15da0c7c94f40b780de02dc5d18123019a032c062822f021652145d38baf09ce0a6c5d28b97086621247ff8bac853702dc5d184eb09da2eac5d78631053502de13d84e909ee13d45d38baf016e2eaa18fc2870246032c13d8aed05460c7c5cd82bd175a471c312944b17450c7e09180cb045e042ca428ba7175e13a43188ba280df0c7c1928b97005301bc5c7812301c6032c13d8aed1e060a9c7768b95056e0aec5cd8bad0216041c3158ba717262e8c0148004864b0c7c0378b8f0246038c06680cb018a09ec576805d056221245cd8bad173a042c08383fb174e2e4c0b5820f06561fc478b87551e263e2c1928ba100120a7c439846917450cae03f807d28350c9609180e304f601c4576431f80de2e3c5cf9473063e2e6c5cf803984f62bb47a18b950072048c0378b8f020e2e4c0b5810b174e086c071805d23ce2e64a1b875929050c7e13d8aed056e0ac418f8b95050e2e5a18fc123019609ec57682b1284505562ed838680df01bc11781628247048c0aa8b9704f6356a146c569038d0556091815506662ebca10815506662ebc09194170c4e09ec576828d0246483494f428d82aa0ccc5d7832b173201fc1988b9f061a048c23d8ba10846183427b929d04f62bb402e806f045e2e7422b8ba91e260a3478b821b171d0556091827b02aa2bb217ec17f02b90b3625b849e82472e6c1bd8bad05fa048c5cb862b2421048e18f8ba717360bf4035822f08b2048c27684e7175e2e94194808901c1048e22c8b9b05fa01ac1178123175e0ca48a880e082472e6c091832517320c5c18f8ba7221a09ec576805d08b601fc3b987b30eea1f4413e83ab064e19b416683c9173d116e5ce8b9b203651f222cc325173209f418b827b15da2e7418f8ba7221a2e6c17e805d01be1394284850b17562ebc1d58f35043a2e3a1d5c07f0ee61ecc22d432584f62bb415685a2863f2e6c1bd8bad08de0bf61bd946507562e8c091822f174e0c7c5d283251732021c7858fa7172e18cc0338b8f04f62bb417e8887063a20ca17ec20f04360bf2192cba3024609ec5768ba7063e2e943b88325172e0c5c22c888726b22e3a192c3ab045e01a4192917e8ee30c7c5d28ba3174e1dc47a98b968ee3048c13d8aed1f361fa4790827d062e221c7db8b9d175e51f4a3b83271f110c7e5d383ab00de08bc0448fa7172e0c7c1af8327173e0dbca174633845e373c785431f875608bc0448fa7172e2e8c18f8baf065203840338b8f08b32e741fd946a863f13a413d8aed221a048c02e806f045e0c7c1568b95173a10341fd8b93173e08442518b9928fe50dc78984570012511403843ab9746037c1d5835f1f461394091837b04f62bb43b88b97284e2e4c0769465174e11645d7850d0a0e18cc5d58ba51e2602048988833a8622e7a22cc27b15da0c7c1568b95173a0bd41fd8b9928fa408444384588c6709ec57694650a0e18cc5d347719f461c2c8f38f4306110eae06f835f081e2e7217ec2fd173d048e1d58b970ee23edc091477187562e5c3b8902502472ebc30b8ba306f6048a3b8c37b175a51c41bd83ab172e51945d382e104f62bb4274877110662e6417a940690672eac886827b15da017403f831704fa50c45cf821f1e5918a628386568c4f11bc5d143ab8c1a48421bdc27b15da0ad415d945d172d0bf62008b9284f70dec306862904f60bf45cd427b8c5209ec5d79429175a4544032822f0c4e2e9c28083aa8c4f50a4a19437ba8522eb4313945f174650a45d6837b172e184c17e82b317350bf6a2f8ba304f62ebc8a891cf1726019411781af06520bf41af8ba701c22e941f4910d09d214342158bab08ae084c2e187ed1e261e94402824b0a32059488a876f809a3c02314d429175a189e0818105283d0eae070833328d109eea148bad04f6183c5d1847128b109eea148bad04f62e5ca2b83ab174e09ec5cb810528322e6c2518b991e5e2e745c7836f173e0c9c7bf45a397362e54251c3231f1d09ee13d837ba8522eb4908920d285909ee1bd8ba309ee50a41d58ba708fa2e8421184571e26018c33091cf172601bc117863704f6058c5c78f4323ce3bb41078b9b17322e7c94e943684f71984a14837b0c6e479c13d44a1862a3c5a13dd429175a0eac5d3847d172a0dec5d184f71742108c22b87e91e4204145cc942d04f60c9422dc35b05c251da22cd46117490dee1bd84fd174e0eaea14944c86f750a45d6915100ca01bc1bd8b9b05660ae45cb8b9500960a1c019842d0c050dee8a88065045e040c785943d1f4e2e641938b971e5e11645cf42fd8a0e0ca4a1e42a189d23f9214dd2110a122e6c231803121125092146c18502b906be0858f32816f2bb405b81af173601ac5d184ef174a01a45cb8b9d018e13941568b9505fa2d9c2dc84cd0a5102de8a8822f016e0ca47dd41af80d2519a05bcaed17360ac45cb8aed016e0556775929e816f)) (q (ReplayFast.packedGroup 6 0x332c0918b74977f2efc5ed523d8d061a346ea4bd9810a48f25dfcbd903ae07445df52eba5d64d6c51540e981d2307c07b8c0881d303a40758db887cf0f7493383e6a7df1304020842305424fbc2214bcd80f602045e654038d6e4d3e2b68505086d3d660d3934e9e2b139c25d85191eb2024a705ce150a8e382a27bc06309ee3c529efd3df0b6d4fde017922ca7eb1cd433d4cc38d6e0e1e29c853700650cae6508c9919862ecc6648387041a0caa9efc5bf0e6a1caa9eac6851b713f167e28460a79f162c90f53c38c9e3ec29e0c5fb044e17c29d0d2971ec93e8e39a8f550bea3e8c2f84cdf99ca337c3044c9d8c4e141c84c4c978322050a164c27d062e0b22582cb05041a085464e4b05960a325a9cec2d30ca9316e62d8b6aa72f0ebc16a8306a0d7455c835905ca447021c9114f8d80fa3e329bbc22b073a2d029adca370b32288a9acc3d326ab0eb41d1518580ca01248c24e09827607fa4a5ce09129636026e6ce2b0d0a3732998c3df1bb54c860ff82090b02372a988c3591b714c3e03f830f1e2d2ffe03f807b17fd47a626f91e909b54be62838790a5ef196c43b4ebf847a3afa973c6ff0e0227b2817c3bd205e4f3296ac22d03913aee75d8560a567145434b527d81d649f294fc50709694a761128c56a5330cd41f14b4f969e287a0cfc015004201940cf52978ce6194a943d371262149fe237940e98ef069c2978c770721067e0a3819e800f07540034b6996d225ca7c1cf8312d149f625d84e71dad495e4bc89b502622872743c3bd13e91a8e1e086fd10ee3a1c79486a324a9350e1de83909a63198c5cb4ca784820fba635cc6b273e329a695cd311a561a146a14d318d1a1a0c69852218d7627e2902c48709c50c7630484690c090c6618e83191acd47f60909462a3ef0f2438b484d87922132881c20d2205479632e930e9f4704247d14893841a224a8e8c2332869473e27a944ea38f1b2494c44a989524e828e0c3af27a9468e03f93dea24f036c8934007842e001a899c2b1226524962778924a2ff12e4a154faf8e7a3eba5c7c527171d323e0328c8ea2af13a480851418216409a17ec22305f93c462be94029d9303949d1417582ea3c420bdc17b24f90dde27d8ec8805707441bb401f8056007a33cc7350cf144fe03d9376839b08a40e65135846e44d289cc3d925a938961d88e24a26319748ab512787aa4cc2891c65d2641007e00b801ea243160c9ad51158b664a5a888c6530cae142c910510d81f641b2884c6b9145d441e07d91d090f315c443c4edb80aa3b6a881c0e7279d055e10a8156a17b0b949e0428d845644020f6c22d023207b414650b38b061484840c44b09b5410619882a69fc31c047f04ee18d823b8281cc59323c940962ff9308a043106c19c8fba96fb1cdc5be501b8d9a1d02051c3a101464b7280ac59328113f960a88fe49e833d047214fff8da63f5e92b86390ef33f1430245358a5a1b0c36f92b110ce219443787d3102e20f476f8e9f0a9a14d42e28043041e059c09b80f50ef23f5a7f7c4971fe612527f4c64d23213f9e6a086f11a6d3f961e483631b152e5e32d8b969fb7090c2e44fc78d560dd2760c3631d813ef62c18fda9f77444436d474b8e961b7a7d5c6bf0dbe3eac43846958d2a1b7a5bfc6bb16fd3ede21d91869f5f16149fa4fab8fba4d927d3c65d10bd3d3e1de839103a23d3a7d1c50108b13e6e32e92f89f1f15fc254844909c13e267bf80e10b6631a27bfc5b10cea499a7b7c08d1c9e0bca7b4c66f0ca53d9632b86531ea70cbc33e4f2d80fe3cb27a1c10704e93cd66c890429e670d3c3ea8f609e5f348c656816b16a13c9e6b3838d1ae53bb6375870c9d1307448814b7d96fa1cb2732c3d316fa4b4a70ec737075a387272ac70106c62172422c84526891d2603187489c270f0438b4d5b8a5a1b0c8a64941866a08cc3938d5b12821c9c11983350a1a16fc0dd83e6800b13a40024dcf841e091a4a0c205277625026adc5810b0a4812449c16d112515a62d186092346014417d85688c4b189482c46798daa16b433c87288c17112c3054b7d8e6e106420b938d0e552dee5be84bb16f534864d98a1b026225da68fc0fb0159347639e9092991f04048d34c579fd21cb25d7c5ef091e13ec25a4bad89e244225d5c0dd22712ea6102804f04052e9e02a8051040d2e9606280cf04e52e8e1d782d528020b2c93f4ba18232071a5cfc04f0151157e2c791410abd2cc632b83090a0e4712597c5ab1edd2cb65968b2f16620ab46904b2f856e0aac5974b2d9a3e2cb41588d1c8e93384c27b8748973b010407381d3220e06aa5cdc39f00192e6616a83af06112e5e28a868e972b191c36f834f1ecd2e4e32386df1eca0b025c8c3b704052e3e13385f896ff04c48594b69942e2bb609889ae9507278c28a89de93030224282912292ff148413b497d998a32140b48b6e91472a0c2c98a8e910f1c2c20c4879845a4d0242bc73d076a42f2424c3b5075a0712419d3c31a711fde32f808d250d1fa633086548fa3126433086528f270b749884773878a4bda3b8c13b21d119b632586048c67093c0f38161025118a611985bc8c4f0b5432b45a3895a195a2b4c0a701fe3aaa250c0ff014d127e37f86bb1ca9116e275821f0fe1116619a9126875703cc25043879932074c5d9437b93020f141e4897c8667) (ReplayFast.packedGroup 6 0x67c1be8023002a0a644dd8deb19ba01ac034918d0c9e323463a86131929067ea0a80248337076c8c686f6829b0094096837d00250366211844081af04b40338065270a03562068b14818f1a7c353914c80b7487c5cb858b0cc2499a012c0d70e0e053447d812d00ce0194010801503b6066c200854b004a16040a389070d8a1b7c437883d018e067411b83fd00b5031e0a680d7004a160448386c50dbe219c3e988ef0afe23ec063843b1d3e23aa063c6c511de1b7c437883d01aa23ac36f88670fa6031c76f40d5a4a22392063c015018e02a403488e5116a075c8c388ff0c060a7c242851517e10096096814d0a96076c06c80d5004a008401185b70a764b4c8be419b81ae0534483854b03b623ec36286df10de20f417186c50dbe219c3e9801300ce01940cf819b0b0204ac1c488ea85c704b40128021004608dc2e485cf0b164b4c1b586b70a7615fc66940d7829a236c06b870d025a01a4032801500460ecc204840b258d035e06b814d0a6223ec09680d5018e01a40328021002a0b8c31d8557032205940ed854b0e6e0fdc41087850766212420380a702de2cb457b88a50a991e160a687850259153609683e9118e22fc46086c30dc214b4a0c886710ca1f4c40b8edf0a9a00dc9d74821825a1cdc1f480d500d20194010858b25a61cb40e283fb02de2cb452780370b86084c24293a516aa07441568ce88c77053429888af00250b8e0a68531033f019c0328021002a051c0cd801281af053409688bd11be18ec0a6819f0aae14c444f819116ce05bc386812d01ae035406380650042005401183b310920eb405382df10420b8c458489f8c7605340cf85570a62019c0328021002a227a46fc3f7029a236e09688bd8e6e152a31dc14d033e155c0cb812d00d201942a5873707ee40fc5b0419f829a14c409680d901aa01ac0338065164a2e044778547171216f439b8401115e0fdc0cf8b4b241e18ea457c06700ca008400a8c98915b1e0469348a583ae074452a82b11789226614f864323e11e162a587370e190fde00a802307ee0a6231dcb1916c914c6096814d0a961cdc7574401829a004a0b7c06900ca05bc2008b0b05562c32200c2ad056e31c21fbce8b025905be034806518da2c241588c6e829b04b40b7814d070a46cc00a8021028e0d5e2c283b520f505be0a685510709053606b80c700d2019c03288a50aa222641ab814d129a05446568b1f05620ab415a8cb71952332c1ad82ff090a11fc4bf8bb3198a32fc2608938829b1544034806700ca38fc0a6816f02a232b415a8b1e86af008400a85db07ed05be71f88670fa6154409680d7018e01a40338065029a05446568b1f19960ac4156848508fe32dc65491a9198a32fc1ad82ff12fe2ecc2608356829b21bc3c288670fa617040358067127a22b431d814d0a6233041b78400829b0534664821302dd18ee096806700ca04ac0988b3304c62302298c5c1025a019c0328021002a14c4644863b16b910060968d35137a10048ea48ad80d601a40338065195a35dc5a88d7f029a05a4298c4f50a61226645285511131229645688bd11b638fc4328e450d8a01ac0348067114a331c6be8ded06de505c2e385471d8e37fc9d488ae915b236c45688bd825a00540338065270a008446d88330c77098c09f4389a2ca250a1abc92f1262462445e4137a69231fa096c12d1baa04dc3278388825b008c00a812d00d2019406380d706ae506a096c06900ca035c063835f0c76375409b88df00ce0d3c1c48c4f167e33740964c4f9baa03540638275137609b231dcdd50026375409b90450c7622bc99a83888c77237c6ea9045069e035c063835f189e229c31d88aaa08b04dc6ea90449c37045470d541f89d21152a0ec559096914c68b2859f105e3c4c80884550a62150270dc5590355383e2a38cb09b13386c6c486131c1d2c660348065056e2c6291bc3b7283937566ea9236a83b0294185541b8532293a993c3c521c548de09b80d7018e0d7c1c0855500d201945b28d6f056a193c6e940b3816601c26eac34f11bd333e39a93269933051c0ce474f8e9e3a7a627c381026d18ee06c80d70e1e198c33e8dd4826f23ac66789070c76226409b88fb0aa2236a09bc8ef0c76019c0328e430a5a219c3e9853f025604dc11b9236826f14b472188670fa614fc74f8043087604ac437883d0b8218ec66780d5018e01ac03380652832173c627850f27e2123c3ab85571de2066c13981cf206a04dc08881131766078c64c54198d8a4ac276ac213048d313e035806700ca2c7c2a38b6c91b7019c0329419034118ee66788df01aa031c0338065004200540b28145166618ec136890700ce019400a8165004205149c28b330bca17b411b88ef02a23b5462788da92873b7c4a1541984ba067aa0bcddd00d20dbc6be49bd80d601a403389bc999f333c736918d8aaa153c0094ccf81ae031c1af88df01aa01a403383e5069e46324dec9bd199d50563278e6f1152152a932c54f2669409633792648bfb17f4812540f85ba0ea298ac0572629502616a83a704661c347b89098a7731adc1d093b89ccb0eb41e992e31cc9501e132841ea80b194c32b832f27714d6e24c8e3aa2a72c747d692749be3193c3034d3d850e18123a0c3bd0e82454c8d64bdba02626043294b75897621aa091ce051be213d46f88d3d1bf6))) (q (q (ReplayFast.packedGroup 6 0x4dfa782c32f05bd3566117865499633d2c782841a969747ac8f78b4b0562356263ac7230dad04de63a82b1026d31d663a816919614b1e26e858897bf03940768bde9e8b518c7a242e79a9e2fac1738d669993377c664836f1afd06860d08418804b331c6ff8c211bda37dc0128de69f273e4c13752c3806e00d401452bf81da092a714c725083537366e68e331ba61a1c714529d8a8e37ca94cc1090a514a1e4608ba8a4db1b0c36e51598972130461c5085810e020c8ac406b8afa01aa77cc5150cb62e5c928921f0d2e421418a82131df1493e1de8f38a47b0fb44e25231a1a2123a911c2c527ad27561a489d4a41f48dc0118784a3e30a7c50051d58d623d528dbc2b11b6940b68168a36837b057c0b08121236d009e01381bca08b15f482247418d821d0285ec0e5217946be07a91ae800b03b4002406584560192254c57f09512f3603e8bcca26b062c0fb814296632cc432a463383ee18ca1ccc58b2269028e1cc80a2807308ac01c4b498e722d228dac50d281544e606d9138829f03ac0a74fff8c923ffa3c9c0870f2546ce07994388537084c14d51af84264f828d4c65f257d2bde9718af6a34f14942fb519582d2336a1f6c8710fba21b43a6834d07da47928c6d29d1ea945261598dbaa28344649fe4dcda47a3732834c2630b0a41a408c93baa16b45948648fd5229d3d46384830286c30bfc1b041a382c23eb41118418834306840d194629aab154439e8f5099c31cf4134912098bb162c58441a38346045c0d04af384563dc247fc1c111fe15e435a8d5491ff07042bd41bd875e00bc00c8af711fe0b3c0de80e0948342d45204a5598ba29545798ce09147228c2c7924e90a321441c2504584ae41126f1c3ad1bc53c3e7878302a25303ec1834bdb834e0e52353c22d17b51a8635386a0a24b050c01446a78d4e14f2888c6c30d822892880cc81201e1ca287ec4490c0542b632a86570cea12d2180c44b1f7a0c044bf50a3957209ac1d9841aa0f7014402a8208a0eb0964104506b823a34a2830c41920b7041c1ad43ff8196037c29443f587ea0ffa822c5ab0bed40b64f783c113fd405e0668feea027454431f88fb0c053ee6151908923413e8e2358fc50c713e2686884dc9337257c11d824113353dbe11592989e1f4a141834f0da3be1812785c58d15353b9e06680dd04e53b6e2be870c9db300640554ed3975202ac9dd4ec781924c2a75accc502d62dba757c23301c139a608c81ca9ccb197c7b744018afa100272bc65b27c9392e2d384b10ae919fe2c986b90cfd3896189845a8cff3ad441f86890cfe4b326f5c1190281379628a919e9bc724c457b48178b0e205a6eac4b30ca536de1db8d8b814a161c1024d5382a2362a69ac1d110c5349e0d38cd299d30d3c9b24cdd8e7a098c1994cd390ee3ca443147e98b0e1fa2665c6710ce603820eec1dd0ac5330e0658e689983033406e826c997f06cc55c4c19821a26f257fccbf15fe12ec25c8c1895ff378c2608c1c802b005457f84b909822bf265fcc1f1bea12f46f24cb7a2a226f2034c069040d32a639692e10e5532661c2841e991b1f0c9dd4b558da22d549484c7f877a090c7698ec098e312b47b44c6f876e02946db4785876e1e12636cc57063e1cb2634d1db2369313e1e9873725a64cb43954b7f8a5a2dfa5edd061038e0da435b412d8b5204b25ecc0fd0159004e0098bda96fb004c9114b7b80262f625b3c01319850e1e009838696bb004c7324b5580263e8a59fc0131db52cce0099110965b004c943428d80260a3258fc0131f112c660098b7c8147004c051479380261e4a4c0c01313012c360098f0e84f7004c13d4b0b80263b9a0d7c013035d116600984588b77004c2dd4b09802631a257bc01325e52ae60099398937b004c9c5494d80264e424a1c0132725243e009890e927b004c9c649398026389212cc01304b124c600990168a4b004c292492f802649b2483c01325b923fe00992e491f7004c8ca48ef8026469a475c0131e152396009912491bf004c88048db802644a2463c01320e9230600990a2917f004c7dc48bd8026404a070c01301c122d60098e4a8067004c01948b1848235b2457c23b07e522ae2c68f40914f145499748a58b52427244fc5150cb63c92410d05b0af1205e00980a521d2251c52b890f040d1a868a486a121151fa61db80a514ae081c24c92c28f0b029418444378d6210dc9a7902c8e9708dc76546f78cea4a4231dc3af2811171e057919300a218222a6c0132726450455c454ba4723dca298c50d0b79114e2bf84ad0b464ed42bc444180260e1c7868032827f0da409f4401802616a48b68fa307110fde3379098871316a487e42e3869e1d2a0edced9270d067e2d6902c83370f6433b872a82df190c14f8ac6829b0b143f4412da5a61ac42be845281af19bc8d7406b8b521cd42fa4069a6720822033c6ff1cad01961cf81c8804b151c8354023820e48c2010d0ad02b900565bd8afa802704b4012819f06fa005401193610b8e01ac009806900ca2d5c6a982bb0c9e367a00ac015025a00940cf837d0042051403580230026019c0328b1501ae098c6f5816e80d746340124023825a009439d814d0335004e0968025033e0df40098023002a04b4012819f0532229c1be806900ca26ec66e8deb00d622ac8c6864f01ae2c42035c12d004a) (ReplayFast.packedGroup 6 0x4e5aa29c47f090a251aa28c1051dc5513e8fa865505ba00caa25c13d2699508632a865305b65082298c587095a2bbc91488ff0a611fee437883d10da1d3443387fb211a3be2706d44b127132368ed815d06d22a825a5cc8d16961f0a61ad41727f12fde5fb86171869361e70686171b0d513616a83e4a8970b7457b5447a5ce3d228ccc73d075a3932578caf10fa24662a19c4ad0c4d453e16a9091193a43ec49850c9a2ca453c0e890c8a8630b5484c867307c94f5e01781c6a76b4e449f64ccf87ee333a3a5c58b0e954e8637e885ea72b12c4329531b8e6a4e528c1c5812305205e1db8816a08b1cf4822467f8d9219fa693c7011a4d4ace37f931aa02b1b2480a50a3818a428a83ad2db20e931be2c38c6e8c67096c3194fa389063e8a4cdc3e9133511067338440a513037c9d050398d9240e2051c08501452e761068b9ca4cf4a24933520386c6279a8cac2d52382486a732c3491cc945a61c282650835392e36186ff21152ca68b485851c962ca265fc6e110de20f49284b4385aa189c5a190990a0e32fa8afc661213141a63318a0ea08f0d24959502586920bca78ac3b50666457c20b4ed9866a106a769cd912519399e04280890af11ebe3d792029b7f0edc6d44b698d0e36fa533c0eb1e29297e52f8e9f14cd150e2a1918f16d1337e30484830c092d2e76c8b4a991b098c2c283b51da52fce6128cde9697098c2c290691919132ea189024872b0d8c1ca44c587c211ee0a693d6889b50cc304843b0d8a1134323835708f6281c50c84c50dbd11ee304843b0d8a132c23d86de898b21b43a688670ff61312265c60908761b1432386db10ce1f4c74f865b141111ee43387d30d41113632386c50db6219c3e987c70c12181423f864b0906113421d91ef28661ae423d83b31732465426586a11ccd132e162865b140e26a450789e70a862d2c14f8363072a02dc0ea8bf288f711ec32386c50db6219c3e987fb0c1210eca1f86a1138a286450389ab0a2a132a23dc6c508f5399e8aa89e888f7191c36d88670fa61814304847f090611ec226843b23de50cc9da83b3232a3b6c16894470cb62d2c19c8fbb0cc2194c3c885050be6399c82353b58db6219c3e9943f276a1a8459d8a1ea76b1b6c43387d30db21b7435086ff15ae285c9da8384a89319e433786d51ed20e243c85447940e463c50554458cb64acaa21c64b0c0d51063a692b293bb196c32e89dca87f196c32e89c2a87728840d389ac9ac335845b882b71b7550e61298265285143b62568aef0afe189c7b2850d01ba2082598c3af05aa2cc227cc4ad15de168c1698033070e41bc84e812509f12e668768053173150d611680e0a3d312b45778f65148a14048f454338c0a182436c943309060e048f79046a867182423f8604898b13143e88b96a863188c2f78652a85f332c6ea42d785ae378a76dc73d1db550b62be85769adf0ad46b75231925e138a902c481240941c69189070a8534544a0b52058e163f7490254279fba3a5c183530587fe40ea739cd1f240e17ea026c04d1ce64c12a12c50109fe1cbaa11d4170e5d27661a789d8866f0f6416d8336a843129c07053e18daa19bc9f0541b8cba4ea2563c5d103392a965638ad305622a92408c499102150665d39300a82f19dc33a80e0a82b20e4429805a86c301441b049db8cba196c4ed540b907e1efc9e6467b8e6e0f5433d49d986922762a04c39520f24ffe16293fd8932195a9c8c6d50cde4e447b453ed8e6e1b543378f6901ae1cac28283d70b6d4e469c88e8c8c73119c31c53e18caa194c32591e7278d4f7e256857f0af21c6c5774d3d854a47bc69e53bb896a194a452c06b114a10029dac57d0b521cd49c481970be14ec63de901a9d3712b474d53a986923eea9c8c56724cd306639b8c190835277e32e865b13bd4c76893911c999f1cd4337865501ae333c168939094ff197498e45258a4a39f2270d28d09c129f653a8a7d0c2a29fa9cfc44f0c114126824872ea6df4dbc7f753998a0e1ca29c9c6570ca619dc88e4c55a15a10bc32b4b1398aa2c4a9c8c5af07b94ce63858709267217da9c6c7190ca54e2e7ba8728a6ff0b7c75680db01be19dc9ef8730a6cb194439553499b961f0c116872ea67312142fa532f9f5a2c74396532d839208ac116872ca6433094019530b895e4bce33a8652a5cb1c847ba8652951712d49d88a8aa5c7155c7004dd58caa021c6ea8032a5c30cb432a52158a1a3d9282fd23109b52296358905f20fd114e2d488a508a6475262cc44900650c7e055831e965f023490a4b29965e03821aec10b06b90f961d183e5074608ac1d44b1798b22ca458b52dd8aa21c2c38493ec86bb48e41ae5183a3064b361c38576a1cb06ec2c08537096615ea6c2c6110c1e3612522c0cb019a19f251fca4507920f1451f47538dfa1d4a451c8a321c91176219845d1ec946569ff8302952f16fc2f9498593362612545c6750e5d228e4518a970b1a2a2a872c8a3153532f697786de98b7316c65e4f4b8956195a70bccc51bb60dbc6bd4c6b992a46545c5489d811a4392156c2ad11393166635816d02d63162003cdd31a3236cc70b8c95000e31126cec3252642106a594d39f16512efe15e82b51ba23d2c6ce42ad977e0ab452a500184fa40028f7d1e70c4a19526f9d1ef0c22184c6f951ef9aee183c6c151eb820e)) (q (ReplayFast.packedGroup 6 0x5222a51d12d1af6038ca50c801293f14642608d7528d3119c6be545380be32b29f9cc73206e35e29c6c18319594c5e3288d670c0243e46a75037839e074c6758119206d48de17292158ca2359a907c213042235fc8e88d729f0f0594797816d1f0e31ca8cdc46d1af944b60828b51021635a46be82bd090a3602860cb511a46257e764816512bd3efe049809105ca073c8968d66902f059440b8f2e9b1718048994c6f99d6316687a8cac94af39ac63949859a462d444afcf2f128f05b440bcee918e51e1639991c28a7739246c9853a8d9b1b341e2866325951dc625693248c7706ec16a863a86070edc1858303013e3efa38cc5690b460b4c860844f070d051636986f28277257c4c24069876e01a48748d8b02320512034c7710b0e0edc3868069028a309409d84c90e32195209dc069028a1dc409d878522320bd41bf844b0c06497ca29920d166905160a2924522a235ac90a8032828b1124a344069902e0b2c0348c6f028901a61db8587014a081c1109151102e491438682cb0ee24f0c39f84f900d243fc01681270d6e1b5438c938d054a46842538259064a3d0c2ab83831669205e8a88587076e1c343b880a522de1774264919b05a223023c2c771241d05163b8802f003a1124978827501b6051440b47718b0e3a3405283b70e1a45443c286050ee2497c98b903f04be093c8cb82d101c2129c8cd90fd0ca51e169229151076e251c8748d8b0232295c3c2860905a6316252bd1510c0251a46b549478b0e40fc12f824f246e465c30082d114ae2c344a3477184b61dc2913d2391e1d18ee31d9226a3830ec48b74a478e0e0edc04c93f3148d028e1d9909105aa426431391c11e961acc1d390fb0a0e2c2473080a2a55b0ecc16a90990c4e47049178507148a3984787529d8dfa4ab2703c0ed1df53336703929d199952768a88cca96ab153c5aa4f1f8b263c7c8e3549b8ae23dd280fc9ff069a272a73fc07f203d250673f8940a93315642da549784be0382a4ad1bd0ae9524e83d8298a49b3e549264f8fa1a23e3c79f463d8caa194c2f7863c9cb30ed439b8e58a8630eec63b53238466237a37cc6d30df14bfe32e9322a29f3de41034ff9a5fe24e25ccd245075e0b5484c86271e962bdc4838ff9229e50c2598c2cb05aa182459885a3173152461e983ad05964652a0dc647283540669b59018a587151c66d4d6b852e0a540194bb3a58601c25bccbb306de2faa5b1c6b71d0604945854b5396f22d4c15e82b51ad52d4e5b182b316a5523e07d9284a91b03d428c824b0cb60d1472f4a5180c602042778f169337108c22143338e760cca4afc16512be266c11e8a50a91305840af80c9205551fe7d19186a89b4dfc9f540838106022426f53638f520afa5a1c3af0e6e0f4c5a19194a4534f7c2568a57291147a62bf90ed23d13946a3f814d1ca123fe1d88581095a48a447f85b91cf94c9632b9289223942fe2c9852d238e4d8c444888f0fa620f49928ede9c830b2c580c3af2866426416a92451e962bdc4838335217e2c04a268e4114d9459e32e8e5114fe0a4c8b34e638982398c1504af190ce21944118e4515e151ce27384b911050e761ce90fea30301fc8c0400f8ef61f9c2a384f5001e17a2692c03b00e24fc40768d24a12b4254741542d899a1c324b1c349069e258a925c225044e49d2880ca95148a492c33e5043a08644028e6c5471711451e168830891e7176c479942c93ab0d3c4ea4f9d81be3e72635c209291a081a5b2cf4301b63d6a09bcc6b026e2d5c1598b64a1d74a3425a4ca3864e3af2633d04120b23af259ccc67167205a46514b6d80ba018c5b643258e121c1c1928207044243aa87ec5010cf937f63468dfc9ed71c1c8a34d4b9aee13d46bf4d41969e198c6904d2fa1563dac1834d2b9a5635046a586871a5d3e3e32590d108ba0c5e640865284fb09f418b8f2c98df00bc0528f8f18dd1dc687e87712399472e2db8728a113472c8448ebca4db51cc20c40ef81de32ea8e6d37100660a5c3025129852a1822752d1291e1d1a0637e926d239a1a04752548d84423d0aa30d461128d39763998e5ca1bf3b9486f9318a9171bfc2c6889ea91318242569392a90b19744e754838ada16da950cf230829210e02892a08d4b456c34786a50d3e210aa3ec65d0c86198ca3e547f8cba51f68a59322a8f3164c8f1c5c521be478aa3bc65d134151d625991bd08813f8619c8fe08abf14bc2af54738fd6105a766cedf1d9a3b92a38c09d021951be7748c68a8db145450844ab834e28ba21cc45d095610e2a35c6c90b321d4aa34c4ab14ad34ee37e8d3a8943014425048878e0e221aa33d2d712ea487c4b6546583a23db2755cccb0c69146e2568eab0a363d929bdcccb0ca93efe16984409e23160c9bd8f1101c109762c2825d1f7d512e1d885872895518605283b70b0e43a4a2a8204a89f191c7004d5d9b6a357415b8b6aa42b0b4c3c24e7d9cfa194c32b809b16f946f690a8652a2ef12ac019503b814a0edc2c3920f0f0a48dc874820505a20b4c81d811906be45dc8de84e28a634f7c1d88530a7bf161c1d893df0e19512ea259459289d4f7e0dd93de8883160453b8440a8bf148c771445f894e117c329545da2ca2882a2cc1b70276080a22fc4a70a023bba22ec45f08b94e664c09398a8af1424285872ea8ab04646944b439686) (q (ReplayFast.packedGroup 6 0x2e3168beb00ca35dc00580cd019603145a881ad1a4623946b4822f0b2a2d8424e8d23006a108c13b8ec902ca1db43d9c7630fca110a3b6c0c5019a032c4728d690bb600d4071886b01220b8417281cf1ace09c488e8e1d1f9909de01a8caa845f002c31680c5019a032c0328d77035a348c4728d69096e18b45f5912d1af6002c25d8d79269e032c34686871b02360c32890f70d6e1c8411741ad97d62d4401a912d1af613a40718ac1046e251c08682770ec61e343d187f5100a0ce4764875501b235d40d68519220612dc25d866599d64edc6bc41ad80f644b46bd84e900c6038c55f85c11d1e156433284bb098635e42b88ceb03a6083412281ad0fe20efc9f3466581c603247358091124a4fca06ccec90eae1f8c3aa87e7006a130482e91571cd6036432e88128c5b019400580f901fa03ec5a88d6904ee15bc6ba8b61057a18046c0456f81f6348c07e8d6901f22d448968d7b1aee13a403180e300763544038860d0eaa1d643ef86871b06402c6b98211286e45fc4428d6684ef348c7c38b5080cb44b46bd84731b0201945f580fd02a71a346b44065819a002c2398d8108ce35d48968d7b098219946b481070206348c5a882770d06360c032933b0e423982032cd75225a35ec260808b1b02002c07180c90c5a01946bc84dd09ce14642e08ec71d1e22a42ac856f0c8e33ac53291b9173a054c65642779a46201440187590ec2205c52b40658ada4d3c13b8e8e801744b46bd8d7f0016170c6918d7d020e35a40328d770ccb11cc2cad12d1af61a346c04065a25a35ec6bf851500ca35e406480cb019a44b46bd85c31a46231c5f581071ad2165417288308b2b032406580cd225a35ec2e18d23118e2fac0808b51006a01740838d6909d6038c43587631e2644cc5b083431dae16548ab849d8c0235d2032d12d1af6170c69181071ad2032406580cd118e2fac0808b5109d610ac25d834916ea1d8c3af8f130fbe0fe42c6849c801744b46bd8d7f00ca35dc0058beb105e348c080810716a235a401a86651af2529419d8a668ccb04045a881071ad219948968d7b09d6038c3b6851910061d8491b886a8edb041c6b4810116a201ec031912d1af613ac07180c9098219446ba8d67061e2e0c3d88f210f661d643b691bf1d920864656816520e633aa5c1d0f91b16353a4afc173195920be332807b00c644b46bd84eb01c6084c417829b1e2e1db440089471e4214645a884bb0982040c6bc8d751ad21a3498b8d80905f19948968d7b09d620bc5a881031ad20c4c1878d731ace257c40288031e261fcc3288d79085612ec1fc8bad093a151c6758559195a0e7c0e6495fa25a35ec0718519097622163288d78905f084c3328661225a35ec27580e3019a2afc5608947100a20bc28c84b70976130c2608d791aea1e44328855906321684442859e928f01b411b80c9128d19968968d7b09d6038c3328d79085612ec5c146659b063ba46b48103020e018c33290c0928f1d644af46659dd235a40838d230426040c5a8912d1af613ac07180cd0cca19a47318d75128e201441785190b4212dc2ac8790928f03247898759239e3b246568165128d4306691807b225a35ec064829b0eaa4302774d12d0d0e35ea005c0651aee35fc0058ee8a42b1a1c6c14ee99af203e45a8912d1af648547748d74a42b51cc40187f322fd3ba632b80fd01f22d8417d86011e7d20c63438ee8817f19446c1400b81f6348c10980fd1ad2018c8968d7b09d6038c05f868d0d0e36046c186511ace0c3c987800b1e2620c2005c0fd1ad2018c071800b08461db46ba8f21262d20c68968d7b01fa35a43438d8309d6038c28c84b701f6348c10980f916a20334064845510e6151c3068cad0ca229146b3870f234620c42d08559279612d205fc0fb1a4603e45a88063225a35ec27580e31002528c07e921480cb35fca5580651af202fc5f580fd28b635a205fcd7f295601946bc80bf16a2040c90acd69062a0c3c774d2151b0502fe0328d79017e038ca2d8d69020e348c7748c7302da075c806d00d1d913ba68968d7b09d6038c40b875d1012527a40bc06d01923ba47644065a25a35ec27580c92952201440187590fe61d840328d6901fa041c0818beb1a462d4425d8e6b102e3b22774c1651dd23cba032d12d1af60c4c1878d731ace52b45f580651aea11a489994af88d62d42032d1ff200e15642ad81cf00ca33aaa56c33901f229848968d7b08d245fc6ba54a9a25a35ec0718519097612e45f58d7501fa52a46b454aba25a35ec6bf8fbf17d603e407e80fb16a235a4a55868d28b636046bc846928e635d2a55cb5100ba348c8968d7b09d6038c40094a3a8f63e340b28f2f2943476c675547b80ba201440087590536000c038545ba25a35ec343868d1b0651ec6c04fbfa25a35ec6bf84eb01c601ec7df8cad00be08743f894a09f7f01ec8968d7b1afe13ac07180cd01960314a518d230202516c5a88d6900ba52ac7c6845b19d63efc6b954a98d1a11a46c04fbf823e2d4401a8d69225a35ec0719133295a3b243ab876129523efaa56c16523b552ae8968d7b01c6200428c913329531304a53c4691ae952965a8803500ba35a403d912d1af613ac07180cb0976299c28c82e105ca20045b08d671f1a116c88e8ceb073e35caa51c07b225a35ec6bf84eb29460a6c02e8b5100ea) (ReplayFast.packedGroup 6 0x13043d9905c82bb04040838b60827f041c080833a8073156401c813f19d605745f581d303aa348c6398101020e092419dc05516c109260058559007204fc675815d17d60754639811b1fe905760058559027e33ac01c81cf01f6348c0e88c730236353209fc039039e44b46bd80211afe13ac00580c9024a4ddc0e28d730742087c6b3813f17d603e407e80fb16a235a469191a30b860fac3d292bf029f05944c2413f801600e40e793771ae6049406481c50742359c0108d7f043e44b46bd84eb01c604fc6b481070206348c5a8805d128e50da09fc00b0072073c09280c9038a0e846b393771ae60c640108d7f043e44b46bd80e306720b940ae8b510202348c2e1814f07d6075c1258c7302ca012409f415da25a35ec0108d7f09d6002c35986b501c601b402e803524fa3b5c5b08d7909822d8c6ba4039a25a35ec0108d7f09d6002c071803917d601ec0ae8d230202041c5a88d6900ba00d46be824905d232b419d93bf19d618b424e808f1ae638943af433b806a017403d878f0eca030c19d808e893b041c6b4810116a2002c9bb862d03c221fc0b48c7285d3048417e4249804235fc10c821d18dd057601c8beb225a35ec0108d7f09d6002c07182370b86084c0ae8d7323fa32b41178d750492167c41a87a7048e188c7974249804235fc2a38245a8d235da117c4c126a2401a0aec0211afe084c8968d7b0b8608dc01c8beb0016038c064814f048e46bc0b283eb1ad2040c797812102b9053e0108d7f042644b46bd85c300f613ac071879f0f4e20b440485a10a321c4425d8d831af2194418c8fbf0fe2018c6bb4039a25a35ec0108d7f09d6002c07180f901fa03ec5a88d691a4601742e1803923fa35cc20a83eb062646bc3cf845b1f1a24ac67585f923b500e68968d7b004235fc07d8d230b8603e45a880e3195a3cbc6e787a30f3e1d640078d250b2a529c6bb4021801644b46bd80e3029e348c2d280391aea00845a882e91a4a00ec3aa87570eb61e243b087a5048a33ac1179007274a091c5f585c101fa3a3c6b4855907d606ac6b98115093908be1178beb029e348c1228ceb03a231cc005811b04923532122c0391aea44b40a7802105d22d4469287550fbe09240058d7b019204940e3922d0ed908be01c8d75225a053c01082e916a234943aa87df0492348c0058d7b0192074c1178ceb1af204940e3855923fd0086124814f1a46002c07c8beb0042074c0eb8ceb18e604940248146804300e46ba912d1af603e45f581031ad20924005814f1a461694803875f0f121a1c6c1802123fa4ddc2798cad1c3633aa010d12d1af603e45f580391aea401c3b287a5020635a4124800b029e348c2d286b301c603246b9841507d601d44dc8245004205446564249807235d40a78d23225a35ec1248ceb0ade040c07c8d6917d601042608ee30d0e360c4a08d73082a0fac1898921160e13a4417cd7d102f11d46bb456f849233ac0e780391aea002c0a78d230b4a44b46bd80e316a20ba4692803b206a1d543ad93a517d61e243d280fd048e35a42e083eb1d1e35cc2ac91fd035604546564249839e00e46ba800b029e348c2d286b30d6a44b46bd80e3019609245a882e900ba349481a875917d603f42b78099013635a49dc91bb1ace35e4273930e8493073c01c8d750016053c69185a50d6644b46bd80e30192040c07c8d6917d6010426090070c5a1d943d286871b0625046b983eb0626092412281650a260084a298ed6807300e43d6cb510c4712046be45a58422083c6b9849da3fa32b201cc0391af908be0eb822e835b224c6754039829e348c24e8cad041e01b4174805d001644b46bd80e308ce35dc27481ad01fa35a42d28759261e359c1488039010201f46bc8ceb024a09ea01cc00b00da053c69184671aee06b407e8d6900ba1274656820f225a35ec27480e305d216943ac930f1ace0a4435a80c90c4635cc1d58d83073646d409290d90071169603685a48c4701b40a78d2308ce35dc0d680fd1ad244b46bd84e905d201748d987550b4b2d843008594893b002c064812102c50ba60a7800b0d6603240b280211e5d053e066814f1aea0ba40b28d7d1f9a176c2ab847f11510ba60a78d75018a033406588e51ad203244638beb02022d4400586b30d6a44b46bd8ec90eaa1eb424e84b7097635e4217949b19d60ba443f81d518e6046c02b8033167e0a446a790f91acd0ba600580cb018a0b8417482e51a9e359c1458059120e0b7a0a7c0c5019a032c4728d690192231c5f5810116a2002c35986b5225a35ec07184c1102e33ac0a790351ac607541748c731a9e046c59f84211975053e40b8ceb0192032c06688c717d644b46bd810116a203144728d6900161acc35a8165004232b46be8169042a176c63986871d1e046c6c185a51ae60c4c0a782e105d20b946a78d6705162cfc74a90e505bd053e8968d7b00ba1a1c6c1800b0d6603240b28021195a00d40a7927d1aee35e486886232265205e06480cb019a231c5f5912d1af6130406288e51ad204045a8862d10d61d7c6be87df0bb63a3c43c876d8ab21db2316c00b0d661ad406582e105ca18b23b6d1ff1af118b69dc8d668b2b2d447648beb01fa298224ecd6305d2353c300859484ef139c6bc422fa06e31ca005c00b1af901965d08cea8017002c0818d69225a35ec346848b1b01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b443c84db173d07d600285450a92083c02e80f500fa04543a183650bfe217442d87bf29020dd2001cd7b00020a2c0fa8003028509be00084b709822e7c5f540038016000c6ba806d1a46073c81a8beb03d233ac03e820d04dd000e691834500063dec656400388ce35dc274848116da2d4423f80f50016083c00285470aae35fc45483710eb63b240388beb0006298463c80c3061a3d321b8c5b50ab2083c0e7878f277e5154675434588ce35dc274848116da2d4423f80571a4603d400081411bd6043c08e811719d62c14656807d000a151c2ab8d7f115216d42ac83450f1e06ac0e98beb20da134c837434596a2002c3ad80c3061a3b245f58a61067b3d3463c428b9af6002c000828b1aea015c240846716a235dc19e8fcf028239c46bf810f195a151c45685e8867b35ec5a880f11aee002c0e781f303c22fac67580351d921d543ab87890ec2024488584b71af234a47bd810f195a085400781ab276635fa145c28b030e2d42145c1430016073c0f9828a86771f7c8bf428ba06a2faa137c0f5001600045a8805d00764fc49d287550eb60fa43d282470a261fc4186834506be35a20facf3716a105a600084fb0a51057627f85288293055c67540179f663b22005cd7d02922fac0fa8b5101ca017403d80171af6002c6918165000217ac0ae826f1f9e082c11282231afe35cc656848508da11e46c08d771a9635d42a3842308aa3c4c78b8313063235a42518b4682bb005c6bd84791aea11b46bb8423090a36048a8800b1a4617ac0a48beb03ea2d44072807b02ca00048998d69168e2d94811828b0946093c6b98ceb063206bc0f08d8318e61d240b4815c851745446bb814917d607d45a880e500f6005c6bd800b1a4605945b29023049e35cc0d782171b0637cc19084f684db061c6914149802e35ec0a48249827e2d420fac0171af604fe2438d7c812717ac6be4023a07e024a00bc01702ca3f7400b800b1a4604fc0118c72827f05940058d23027e2d420a4c00b1a4605940118c73027f05a4124402382ca3f4200bcbeb0016348c0a4822119d6005c1458cad16a205a46398115044a35cc09f80cf0042017c07581650286073c1278eff0046359a00bc0171aea0594000876e829335f400b8d75027e0a2c656800b1a460594000848116a205a4639814904da3d0c0fa81f7209505260b2800b1a46005c6ba813f051632b42408b5102d231cc81180570676215c0a4433b827e002c6918413051632b40008165002e35d42408b5102d231cc811906504dd0ba63418d828517002c6918165040109261008cac8127024c530413f8002059400b8d750ede35a43468d81012718045b04065a3b632b200bcbeb098210ec287800b1a46005c032813f01a2408c0498f5a827f002c691802116a201742608165204604fc170905d0ed2202444185c116ca104c20582490fd6088c6568d7d02d231cc89a870c8493002c691840b08260b8482e875f1ae600841278ab904920c846c1870d20ca24f428381e718e635fc6bc876719d509266b980eb00f60594124413f82ca002c69190231ae600845a8805d01d601ec000813f039e401c3af835b061a09263f8821b02bb085ca508cac827f05940058d23204635cc0108b5100ba1304075807b000204fc40188010fe60d6c18687f108b6086c10b8d7f22fe32b467583711af104fe44185c11f25024e6b98085010e02245af8ceb1ace13741c6891880cb005c5a88beb1ad2024c3f2801700ca2faa049c4c10ec61fd4435868705ca360c6b38651285635e2032cd6916a213040209133133635dc2398d7c802f2fac03280170032012c0498d811aae04fc417414f88ea35f209fc4c10082002c691845108464fbc2218d7d1be61f8449e87e71afe455c2a3809585fa32b2049c48b1af901960b28038804313b42758d83127a35fa005c1650002002c5a88021195a059c79b8c7280730004780402182ca476c0058b5102ca000401080391af900fe0008039a05612046ba8ceb18e607447c28d7f090e11d46bd8d4b01ea170c1178fdd17d500860058b51000201da005c06d046e05b46398ef31e5d0006064809300022fac07c814f00022fac07c8b5101fa35a40108d7f0126348c8968d7b01c600e46b3800b05f62d8201cc2130b8613ac8d187a520cd002e0008beb01f22d4402e80fd1ad200846bf80931a46084c8968d7b0b8613ac00586b30d6a038c065829105be4ee41cd8ceb1ae601f41f58ef6800300846bf80931a46084c8968d7b0b8613ac071807b027e14644018801100e1d843d28039235e091c0488165000200fc01a829b1a9e2d4474b8d69067a025201cc15d18e6024c69180390192073c0e98064827f44b46bd84c1027e35d20aed12d1af600846bf80931a46170c27580e3007a075c1178d75027e4d44048413f807244b46bd80cd096e12ec3c88d78812700846bf800b019a032406588c7020e2fac6b4813f18e605743c6809305c20b943168d6719d6086414882df03aa044c7f6409382ba1d8c06480cb019a231c5f5810116a200d401c912d1af6038c82e8b75012635d46bc84b70f21057609f8c730192032c06688c717d604045a8800b0eb23b240b48cad05d235f209fc0c9019603344638beb02022d4401a810700161acc35a912d1af6031408d813f02ba0a2c59f842114c20a6430082e11aea) (ReplayFast.packedGroup 6 0x4ce099848716a104ce0ab8d77000631cc00580ed02f21d543ad87a503e6073c0eb8beb026615c46bf81f5801e31620f9c4fb000214a400585c10bae091c1098d7e82f303b40018c73006e002c0384157800631cc005848716a200dc0768f2b1aee121c5a880ed000631cc01b8ceb041a074428784990016091c23c8071112635d43aa8759259e1f9c3bd817902ae404465682311a95063e0018c73096e133c7358bea82f3000458684fb000631cc3c68fd502f235a447583271e4d05e61068001161a063c005817925c235ca0c7c00b06520cd46b48d7302f303cc7da40658a8e01940b4c547271a35f201ad469006905260018c73001608c4113822d195a348c67581d11b9d00d62e08d7b000631cc0058d751afa0524105847516a24fc4078875b0f4a11cc01a84eb1afe176c1168d2319d6074412340359b02002c6bd8b5127e21d7440485c101ce35e4441868d096e35a401a85ee829335f46ba85c11af6024c23a8b508127002c00080e71af20224868847301263602073d3f11f2251ca072c50921a215c42398b4d0b7d024e3418ccb1b05013e87a8cea807314147ba91c5096e2fac0758518806b41147ae40039afa000c01a8551028500d600185c10016073c01a8beb009e07cc0f48d2319d608340498d7501ca35ec07a82470f461d649f88b511afa063c01c40e5806a2fac0fe8168812700d45f581fd0006052401a8beb03e6348c0f48ceb041a01f40e780030b82002c6bd80f5048e1e8c3d387591012024c6bb806309d23bec3118b51278a01dc1a18d4f06c235a2049d4af006a2fac0f98d2303d233ac10680030b82002c0e78d7b01ea091c3d388090f461d6403693c51a9e01dc1b0860114c101de25b84d304ee146201ac003039e170403b8d7501ce2d4401a8d23012635ec022c0e500163b24022875b1afe1e9476a4093812633ac0f58169800605262f18d7c81b3359c85e8d68812700d469180e716a2000c2e0800b01b2440a01ac0e700ee35d40e7800303c209441318ceb12be024c5a880e500ba01ec6bd80351b02052409f84e908d235da0a4cb5100161d54764413f842a1e243f89105061a0f1c1c583dd1ae500d610a80350016050476484b709761d546bc8789277e156497c82e881cf01dc3118d7480ef01dc07280e704da2d4203bc1cf000617046be8077195a04fc24384751af635dc274822e827f073c2e0800b16a240d46bd85eb1a4603646e740779afa000c0e785c10016000408b81791f0a35fc03b8b51206a35ec2f58d230426403206cc7a3002f1d6476440038016000c0a48d75002e03640e7813f096e133c5f580410492050676480e5206504fe0018169002d036600b8003000203642678b9e81b303645a8813f000503665f58003002e13ec06c800b0006005c27d80010a5212dc6b182e11f3d03665f5800b1d921d5c3b080011a9e14a425b8d631aca0b841738d691f2a23aa00bc0030002005c08b80771afa12140bc81f501b205020fac1491aea000400b807716a200ec6bc800b039e07d45f58ec901ca12f481941f5802e35f46bc800308da35dc27784851b02000403b8b51029235d400581f31a4603b43218d50802f000c00b84851af9005e6568d79002e35f206cc05518f1005e001800b090e11b45a88d7703ea005c1fc8beb0fda298463c878101b23c8a0fac00308da35dc277848716a2360404081491aea151c6bf84ff03ea073c1378d2303161074454855684df13fc01d8d7722a2017c005800101da083c9d78f8b1aa21d546f987890fe247441868d7301c20efc116910519d507d600184ff08da35dc27781491aea121c212800103da1d543ef82cd0a5107b65a8800b1d92298463c8f2317d50526001811588f235f206cc1e90291000e0018d7c81831434070404581ea002c01a8ec90eae1d6c3b087a50122442c88184b70cc9001610980f500162014403947b0eb21e9476493c5257e2fac1a08d4f1e4635a2001cd7b0016000c0c5818f02f2348c5a88cad000a35dc23384731aea36049f887550fbe03646bf80c119d601140a940d980164fc43ae88090eb61e9407a85c309d6373c44181cf04dd03062848879045a414c6bc404580164fc43ab87e30eaa1dec8a8803b1aee083c02e80f500022afc560807d022a055c36780c105361fc46bf84ed09ce360c6bc88bd209a10cc6b9836d01b21d0c13c803300aa04f46a7826f0089036621384290d5d030600593f10eba20243ad87a50076083c0008abf15820c3406080d91ae652342e18d7f0a123aba06cc00107860c649d781cf03a62fac17b92bc800b000c0c58d2302f232b4107818f16a201746bd80f5157e13a400285470a8a35fc06c847f22a207b4675807d00121d8c3c68f17051635a40fa8beb006a074c04884c3277e442c033428b80020eac1898d83117a35ca0fac003031e2d4402e818b1a4605e4656820f1af603d400285471afe036423f81ed19d601f427480091e2e0c3419e40099b0211445a8800b1e261d64764807117d600245308c7910e637cc1948f4c83db36045a8800b10f208b46bc81ed0eb23b245f58a6118f207a479141eda2a20004528830d01c2143417440d9800605e4656818b1a4635ec0c78b51000a151c6bf84e908a203d40058001157e2b046ba849100764fc42118d510c7e1d5c3ac876101b22fac0fa8ceb03d2)) (q (ReplayFast.packedGroup 6 0x120423f8d7b16a2360407a803700e2454400487550f1a1f9c22b8df3117a35cc10891b3286e359c5be822d046233ac65681d11faa1f149d74027800a35e40108d7709de018c040800318e6002c0008d75004e13fc243848516a236040768d511f1645446f98755241e1fc418680e1045a08c46758cad03a209ba013c021004d00d68ec8754804f35d46bb80051af235ec25c800318e6010c27793d8804300146bc800b08ce35d4212846d1af603d425c84751c4500160018c731afa0084691800517d6075c015846d000a2fac0108d23000631cc0eb802b027235d40218d7d001604cc25b848702822d42002c0211a4601146bf8213006a133c6bd8045008e073c01a84cf1af6008469180451afe170c27580271aee03d425b8d7d0a3211d40028b50808b009c6bb80211a4600d42678d7b01ea35f40018c73008a11d423990d119d62d444498559009e17045a685b4808f008469180f5001635fc05f85c3048d011611680e4804f000c63980211a46009c675820d00fa024c0238035099e35ec25b81391aea02240008095061a038411980451ae50256274842300c603d402187f1260d009e049803509aa35f401381ef0e1a176443c4027808e00040448093045a03842b8922d25aa0064053802707b216fa049c035099e35ec09c8d7509d2008469180f5096e000c639800b1afe02fc10985c3048e14640e781d1100a00146758f1316a201948ab4047806a133c6bd84e90042348c07a84b7000631cc0058505094a35fc05f82130b86091c28c81cf03a22004675800f24ba32b201ac0211a4604e46ba800318e6002c00080951af603d401a80dd09ca140c28285071aee35fc05f8d830426170c12381cf03a2418c0548ceb16a200649f88d51038e1d542ac882d0cc6168201ac0350042348c6be800318e6011c6bb85ef2376156423a8ceb11262d42023c0351afa024c5a8906326f20edc02385d9209d011e0498b5126f2418c0e78047012a35ec2748063006a008469180f5000631cc43c8ceb1722044c2c085b7046635cc77f8d670ca244bc0c74093806a0084691800318e6024c2e088790eee33aa049c00b012a35ec09c8d7527e21d6c3d284e900c600d40108d2301ea35f4044800318e600040a480e1061a024c67588790ae2526c2ec85bf005e0074a0b9349213202aa049c07d041a074470340358042348c04a8d7b01ea04e46ba800318e6002c0008d7f09d6084c2e180bf048e092c0e781d107d2418c0548ceb16a200749f884b50eaa156441685a10e1e00d40fa8d76806b35ec09c8d751afa00d4049822b038240b46b940bf827235d46be800b0f461d649f88b51102e1e7c00581391aea1e8c3ac93f116a23c4c6bf80211a4635f4001915700ca05a4007803f807e32b204ac0211a4635f42368132804335f4000811f17d6008427d84cf02ad008609c8d750112002c0008d7b02aa2d4402e80f127e21d5404a8d770a060084070898116f608946bf8ceb1ae613ac7c68045864202fc18c4021801602246be8d7b02aa02546bb850308e6011465681391aea2d449f8875901b635ec5a880f100ba000406c8d730436054c01088eb286e359a0a9cd8102a635ea06ccd811af60cd417440959afa03642748d7d012a002c09c8d7502aa2d449f887550ef61d64078805d000217a46bf85db10f22604675830d00fa085478b4095800631cc08781110129055608f8beb1afa06547ee411f800635f409c8c73023e33ac0ea802b090e2d446ba80430016050425b8178823f04e46ba8d7d000631cc005811f195a04440aa8d7f03da466c6bb8d4b035907b66be811f195a05546bf821d000631cc088805f00f604e46ba800b000235ec01580eb039e07cc2758d770a062dec23a8473061a3c1c0f641f389d206b62f485470f061fbc80841399afa000c639800b02722fac2338d77022a35ec01580eb03ae07546918ceb09022d445d98755023e32b400781551afd047e08f82fc8273014c00084d3015206b48e28581027106b66be847f08f235ec6c0850705d104e66be847f0002134c8a2937104f6002c0018c730c462d4401b84791af603c4038875500a602a48e28a77037204e20c7d2151ad104e60e78ceb0112000c0008b9113020b446b3901d1ae622f432a408b8bbe14a2027c509086617bc25b8089000631cc000900f009e0524116822704661e843cf87a719d6348c6b98761101207440c7901d1af6359c328851909da360a027c0e10b6e16fc9bd88df27e900e60018c73044608a40d68d228057000c639802b022232b4089804e805735f46bd800318e600f4005822f16a200ac6bc84bb028100ae1178b51042e35ec075800318e600f4045800b08ce35dc5d981410eaa1d5c3bd87891de204e40158d230a2a00e46bf85e901b332b4022c17f040100e6001800b01d6022c2338d7717661d7440484e9085e02242ed803910f20362015cd7b0016000c639803d0282130c10b843b03e601146bf85c110f24a8c0158cea845f120410bcd7b1aea002c81a8b51000631cc01e8d7d102e401c105c7630fca13044cd40d98ab2036467541f3800631cc0eb85c3008903660018c7303aa044c3aa87570f121d8406c81aa82f3000c6398ceb03aa2d4400580011aea40d46bd8d7d09f6055e2f5852881b3000c63981d50002086410b8d7f1ae6141447788db01b1) (ReplayFast.packedGroup 6 0x15f40138b210b52038c229866101b245b438785c10ab20e0c0d686c5089a44f400081c503da0b840539005002225f42e68c5b09d6087c2d0827d106a2fec7168da6838b314c644821d038907b6a3b8d21134219049d441c58052321463d8c7d191213ac172827c835b03641c181ad24ae276463e41ad860a4834000925718fa0ac4587412da2da16a45bd845923aa41fa072c26704aa50a206cd16d0b521cd407280d904ae253413580e10cee1cba06cc1ad0b5204b439a857d01b207b4933872f07ae071401690ef0ca907b69c485270b52039465b927503da105439a857d21ce0e120f6d389035a0ca482a40d9a71216a439a81ed19ba3d543978329021603620f6d38901ca149c65b40e5835a16a409687350afa037c06680dd03da4e2427d851d284a1404072882083db03742d4812d0afa098c2588820837b191c51c41ad8e6a15f4745417988360ce415f400b802228e48208385053e002a077d29b2625019632788a88023011425b8011278601160d6804512f205e40328b1b12da06f44bb80ef12ea190c28a8c671b32075e23c8602837b01144bc887502f106b6022897902f221d414f897681df05e43688d9680cb01143278978808b1b6422680450c9625dc90680b2808b03bc0bc806512ee25bc022897081df25c4361896d12ea145432d81791c8621bc41e85cf046e191c0779209166e45ac19c896b12d206ae39b9030831f0d3ca0841798356063c4bd864f02f24d842a789770cc638cc14f90591b3d06ae0c7897b0c8605e49b08976831f25e4323897b12f21afc0c7896d0cb61bf436e418f835625ec0bc858326c245ec290854f0c9e182c225905f1f8239ba0bcc18f02f2193c0d5c4b7002300444bc418f9f6205e64b789710e1e4b5c4ba896d28ce145441c91e30fa625dc0b4cfb71d3d0516324814482bb1bfc41f4155853e1a3c35288550d362112077c9710d8625b432d889712ea1b6c3fd886d069e5102008c96d02aa497c4bb86c10db621b43a680a9002201a44b0865d25fe4c7c330850f246a1952008c96d0896497c4bb80a9052615a435c89730dfe25b40aa86c10db621a44ad8fa712c221b442387ab10ce208c3e988651136225c4b785430a5e4594021812f0bfa00449848423084a186483c8661034e42647c140118d7200441408b9301de0afa0abc2371ad90556320925f12ed054e1008fad0835053e0468a10829347b430241418e160e8c1d3836927b504fe7248f77241504e617c8f7682670f44759411f9c9212d208ad1b716d504466f9894a81eb09ac12b867b0cf20382078cf47265606f2073d257224903961f38b4b01b31ac459440bfa7ee526a05ac8250f925022023c66f0cf61b5402340b3870a014a054d2470899029e3138295052e50042598032812b48a42b440938a5e2bc2045d43f167501de2cc853325921f442ae4065a892180a029c29f0001013e79e9386807f00fc3014047a7d64e0488e831c808b46b47be8866807f119c7ff403989aa195a01ac5810c7500ae1e292ca804f476c58e932b0aed008e2c1844c8043230400bc5a907120cd47aa400f8e6e484a004c1ff0b1100166cd86131c3d000e5958b56800335f40018b51000200146bc800b08da119c6bd80271ae9000e6be8475000300246918001044635f40bf8160800335dc0048d23000232b4001800f0a8e35fc6be81951f9e073c7ee8beb090e00aa007c0051af235dc00783f9000a35e421584ef1835000e6568d77000a35e40018c7300162d4401b801700460fe200bc03916a2003c6568d770a8e35fc6be800318e600dc0028d791aee10ac277800b002e35ec078803500e1005e6bb80091a4600146bc800b1cf600842ac84d7124a2fac00b87f48073000c6398b51006e003c6568111000a35e46bb842b09de0024691800b1aea06b46bf80391af639ec2ac91c9124900e60028d790016009e9f8833b0ea900860048d230bb600040ae400f800631cc6568111000a35e46bb84ef0012348c0058001096e003c6bd80211aea06b46bf84ff0115008e3f687ef0f021d7405991d6804332b400781151af5003e25b80051af200246918001097612e45f58d7500a644348a29107039e07ec675800f01e21eb2007c215000631cc0888d770012348c0028d79001e1df43bf878b14a206ac186855b1afe089c463850d1b060c5418d8d6905ee359a007c00318e604440028d791aee13bc03180091a46020400585e91afe35f4113848116a200dc0388023027e1d52004c021001e35ec2e180051af2002c0048d77004e35d4073814f16a1009e1228009804e35d40048d7c804f00146bc842b0042003c6bd85c301ea13c400584b901ce14645a8880500723c4ca0f4009801e009c5f580211af6170c07a821300160004240847f00121e8c4028045048d003e0108213000a35e40018c73001604546ba8043001e35f4243846d16a235dc07680710eb22942007c00f049100e6010800300ca151c0b4803f1af9003e05a800318e604546ba8043000a35e401084f1001601c43aa919b1aee35440078d7d195a121402380391b0235a48a881af1be500e60028d7904522dcc01c404780020c4c18783151ae6359c6c180871fb101160e7807720d900866be80211afd009e0018c7303ae00aa010c027000a35e40108d77085613bc0318081000631cc005800108f2))) (q (q (ReplayFast.packedGroup 6 0x14a489b810501fe2b445518aad00ba3b243ac82c6861f164c364870f0b82471c3a98ea9111a223c3a6883d0d26172c1878aeb15ca14042948105057a2a8a187c1cf22763b1c573850d0b7a08b455b81d103a62acc5cf8aa8860b0c149e1830524be112c18c870f0b8228e498c8889111e1f1c3e98823107a0c5428d8a7c860b0c742c98305061e0c6c8708a4a8637296c3278e7722c6263a187c31d06360f2438b8891111e1f7441e8ee5061e329c524431d86320c1451c8a5d0637164c18d888910990c6e3e981688633164c37e867f0d010c1637e93191112222c44787c70fa621a441e8305062a297498c88890f8e1f4c447883d062a3b9444887dd0716164c38786fd061e29241e082410c9e172c1f883df0d161a3456d883e862b164c296853f1a6a1722187c22313110c36369863c860b1b2433f86da85fb19546ac8a45244d0be61db92a685db3d2c8e18af715e61952174c54f0e72193c1bf86fa85cf519499e42e580d21c6216bc34f28890b365cc82831c810a6e1e492fa8517161472d42838e6e524206cd15101b109f631287788307060ca44427ba8fe19b213bc061230108be361927a84530ec4a2c4117822e08ba072c73d045100de01b80e48237046c672426f91fe14c2136c22b0739099e33893f884c71a9c96a425581a20b5a128d37d2461092e1da8d9c8493196c823424789962d32122c65d213d08be7a28f468453032485142259aa61ab49ab42178caa0b1471c4211a19e2d220d6d1510c4e0b2c5858b01280103ce0798047035a28cc9da8225146e1b2c0798047035a28cc10b90db042222341d9909905aa189c33087150e260eec1d3856b25d5089651b86cb042222343e589ef079211ec38a421f8776406a0d6c21f035a28d2111c64f1ced087e108886d235908460d68a350d8a085c5198641043e27bc3808211035a087c4f78363042e28cc51a804700d226c48d6822310ce195457787c7058a2f6c5154223843e27bc0d68a35042e28cc32080f30f56011c1d9829f235a3c740548d3d0002219451b8293070a1ef439b9439057e486480d421f835a28d410b8a330c8203cc3628847008e23f484c82cb0cc20a7c8d6934510ca1aac3de83750776028e05192ac842f28d402388fd0c8e38fc43387c7042e08761fb90991662189c5cc80a725f2461a10bc0f3008e085c9da8a36842f13144f741ada786283432d804711fa193c50c8a230c062cb435d852d0876500429e916113dd03ce0158a0d0cb627fc0798a33035a27bc380821727d60b1410e8a350d721c143e78e3c843b085c07988751465085e0d6902d13de1c040158a0d0cb627fc7688a18842b069c64190c4835b03cc519804713fe00ac506865b07ee28dc37e820d035a2222106d15f24d500ae01589ff01e628cc023834f27d60fdc16287c513dd00ae4ff804711fa28dc365834f19d200ac3ea86610f8e2e6432a922313dd03ce321860d13fe011c17088f9041a28dc3638215146a29a4433886510e21f1c72287bd0fba49ac91586610cd6085c4f783ef1ec238f49cd821301e609f210bd099008d08561068a3713fe2d6c1068a371432391435d86fd0c9e180c22592f71419083602388fd03c228d410682151c82283210ac6c113fe011c32d834f22be3eea108ca6b141908364f781e1146a1d044ff41e1a66e193c9a54047841a407c4e5865d03c228cc0238a3506b2190c327860315a62864511843b25e908360f08d3d041a07840298a32841b07845198643008e28d41be8011053e193c69e86051446364c0a8815f196907860f0804710ea28d20f0c1e113fe28dc37e8047146a272c32486050526497c5068a190cbe1aec86a883f0f72222471c82c50caa198493541e183c2011c7f48a3483c3011c51a873b0da64d7c0238a3503af1bc401f404783c226c40eb804714661b0435c89cb0cba190436d886710d21edc1068211141a113404682932049084604a843b14461d3c50c420d94561bfc7d341e1939619740f041f58c8207ce36d886710da1edc3a681ed9c7205348f241e1808e28cc32081d70d821b7437f8701145627bc9ef844d008e28cc36086410db621a40eb86b911fa1b749f28701145627bc2c090e503761e5c1d894191d3a2e9c9904047808e075e0eb8647146e1afc4e5865d0c120a4c71f83492752219c33087b705da1952023c647001e4fac16289cb0cba07847a482930dfe11346388a2a801f19bc36a800f008d078636289ff1c724aec36d41d7887628dc50c8c51144507162239186835b4aa450c418b895213e2096c6ff0e0a1f3c3519255218a166c1418f2c81b3029c598406b85622e2a013c3810001005e2d4873501ae005c9c4806b090a005c9c481d700d500865fb8c4c802f45b42d487350afa009c06c826103c241fc2bc86b1002e4e6401040d98afa16a401393d101b21cd4096918d114a1ac4479412d8afa16a48b68735222a062c358857520fe04b42f88c63121e0f64a11412d825a009a0c5c027080204b60c5814281cb00f40218afa804f03642d487350afa009c08381ad0e1a0ebc88d872f0652039472d8cc1025906b68139048804f03642d487350afa009c2bc85750d621cb48788656804f03642d48735004e0e2439786b120fe43c432a4027a2da16a439a857d0a0e194433b88c10966118c072812d18c6042408080fb0a9e) (ReplayFast.packedGroup 6 0x246a05cc09f036a160472d80790176006c05c85731666194ca4e8901054a01ec040812d075502e603c809f0b0202ec0da83b7017204f405e86550ca60b442589074825b1bb460e40bda93a525425886511cc20c1a05dc1b9036a0edc05d8033068a0b4c9ce9239293a356205dc1b9036a00c4a179474817306e40da8581013e0edc13a82091eae0c2c8a3835e814b1b4c59f409f876e027c3998da9013e029405c82fb063502e662a80b18c9e180a04fc0a505c202c405c80bb017a01f4040807f013e0bdc1658303125624dc4a989ef0cb6431409687cd0d3a425a181c07d010201ec03f840b0ff242a4209892285ef25641fc893a813f0f640528581013e1084052807d00fe00d44708425085233e468582fb05ee0cb49ba8302885301f403f85151276245c86287cf1122384c4994425814a109428a842792760f0448b4425876e01f4040807f1a1e33e417b86511b52341468b86851a121bb468a442186ee2eac828409f87b2027c05289370cb600d44ac86fd125601f403f89ef218a1f3c44884212306162c426442180fa01fc1698ab50e09104e48b89351d764312205c07d00fe3ca4205892912aa431448e440b9e523ae403e808100fe15842b190b1123d0fe603e808100f625544a790a9211e3db21ecc3d90e660c6c17d84c887b307c472d41eb937607aa1b8cbf51896185c61941eb81de0f649b0854f0b0a1ce467f83f90a3e102c2fa841303d608b4879837109122c6c2df85711ec9104e2c287390a9e17d41d89361082607f49bc90cb0032212c1b8c19d06e1104e480807d00f601fc5e18bcd1ca619445e08bd70c2e18445e5846f17a9102e28f80790b0a33fc39c807d00f601fc2ef81f903ca23045aa8bd317862f3419683230ca22f245e28bd708031c4446c834d12590fe667f83b11202161439c807d00f601fc8f985f1278209840fc81e517862f345be8e5317ae2f0430b90d117950f6639c88e11196470c46e83d911d90fc603d807f04890fbe3658f9887cf2454986891e87b31c0435d807b00fe091432e8e4e87a31f2c3dc8244878f09149a98f6281df03bc48488ed009a154c1e38357116d0f1e1e38799101e00448c488f0878f01f403d81df078704c400841d9a54a41e2077c1d901e6242411188f50022020407788f083b324240ec804d0aaa00420ecc73b11da2cf407988b700fa01ec11e813103b21e644078edf11e10efe480807b00fe0f0c1df8be717da19443078bf8878724041d5807b00fe30143288020877f01ec3088613186e19445ff43ab810201ec8018bee873b50cc06c43898e6e36a21c1c5871dde138c050831686fb15fc746437596262ce21b6caf727ae0e9a1b2c4ab13e50d167c0830a868300c41698304862f02248bb43058caa4a7c32b42278e0e1c245d3415380b2012c24740d583f63daa060c2270181013639d8145266a0c141be804d01aa040c1a040d5860a0df40268341009a0414522864f1b990136327873b009a4f0c06a8345054e0ffc24a40d5a786013406a81531636293c724915d1b263f8c47d8289062e0ffc6ac43179f1e12520a9cfa506c9035658d804d278603541d9860526e2180c9068153062e119489d836d07060dd49618e30870747345924375856a383c5df436d9c42363c15a8b80862f180c223849521a20c5a0a9c04d27860c141be873b02c2054c06e8365a26e3fba1a2c3650da618ac379404d809a0c6a19ec9310749013619e8305009a0df42be8fc11fd60324066852724ca2a5a19ed33506360c14026837d0b0a050c9b0920d067a103413585e70c9e125c2468b11088e32041a2433d8e76013419e870b06da106c2be87af26c217cc28f84a31cc219521b6c305009a0df42c281431f5a0dc219ed3610ba6193c9b7404d8e760db42fd8527060a0df419e804d1fd637c219ec73b06da46ac182837d067a0c6c6c98f5706e32c54008436d8e763a841824365854e037c3a343419fd61dbc6f8433d84022c742fa431b8c9e181209bc46f1f11035606a873b028903563278605060a0df499a834101aa012c7f58f77148a195206ac30506fa0d040088d9302be483418d81430c9e4f0c19e80d502862c4457a813713422574046898a86830c141be8011060a483418d837d0286193c1a0840d04023f0409b43418e76193c37993c307660c1418d837d02864cd41a08b1502c2054c06484a305f90d166908d410c860a7c6d2434187665224a138e97010e106c596907702510cf618d830506fa3f7432784931f62181493f901725090a3e154828f20824d5219dc3c911310cd67c189a482673e54099431b86361cec0a28a2486431bf4a3e431d8ede181a18dc64f163628a439d86f30d660a7c30686430cc622641dd83c913d64d545508ac5055206cc6d28fa11f5e4bac6d04319888a10e218ac3b3082e0bd49aa430fa082484420b43058e76193c37d42c78652328a11fc515265108e63218e3681ff164c37e8305113e0c1425b865b0a2a0c3c33486670b821c3c07f85b522761564163823f04720c5431483c915b10c56282850915c22b74040806311010b1e18285150b26172c41b8e45109903fe18284b70cb6145418786690cce198c2e0859315ca03fc55e85cb253220e427e84fb10462b7c571861508563ea49d340ff8b8208f411f823901fe13f427d8adf15c610ac04084f681ff)) (q (ReplayFast.packedGroup 6 0xd400680a50176163c03e807f07261f2c3fe80bd125212b48468922817b01f403f83930f961ee403d8244817701f403d807f125a236402b891e814b003401a80bb1222164c02a405787a20e4a002c00d00ae00d43288e53000a029405e813d120243446d140bd83de07c4386854b03c649cc3758d4511c1029601a8651000a029403d8c4b18821a1c1ac8c10814b0014328837700f6312c01a8e5306ba30443428c4900f604f423783711201001601a8057001a0014052812d03620d7405e41b1a7862eaa05ec6511ca602f409ec6d3249102f6939865103622bbc0e680bd21a204f20d8c90123f649cc729807b07fe0b7c9dc802d02c6434433183bf125a236424286e7069a2de46e2412d814a001401a805706b200d4006805524e601ec09681b10b861a1c3418bdd1826079c0f28eec836301ec0968687181d04b603d8c0d080230aa052c005006a194402b800d03de07c40f481e306ee1c3402a854b014a078c09686eb1a5504b669f86871a590296328854b1ca6170c09691db036234b46488cd502ce02920d8c6eb0dde1b8c9e3890121a20442096c5551b9a1bb46fb40a5912a0d34450400580ae01ec01a800d00aa19440028ab1155e0294287812d0b26234c8988926825b24b489888d8814b194403d8c430b86311c5f281e703ca088438691fb0dd61b8c8a192251829001601a800d00aa194472981ef03e2078c1bb870d0a9602942e18e2b0dd61b8c71793c71202434400240a59a561bac6a4405780ae194401a807d00f602945e98d1b06ee344c2a586871a0d029602b8035014a04b4191928a825b04b41bb807d00f62f5c5ea8685178904b603e807b06ee2f4403e807b0de22f1a052c03500fa01ec0528bcf1a2e152c68286851a2a01f468886f11a11029601a800d00aa170c28a812d014a24b4491858f15de24a2096c8d111b22bbc2c788d4814b01ec03f83c680af01f403f913f19fa0ddc67c80a500ae33ea052c00d006a015489f807d00fe170c0fc8ce280af01f403f86ef19e5015603e807b00fe24ac4ac89ef11ae0f44862400d806a01e403e807f001a4bb402a805724ea4a443288cfd200a1164671913f00fa01fc1bb854b19f233c42e1892b069a235a02bc055001a00d43998057014a01fc03e8cf5227e07e42a58ce319e20fac47040a5801a00d402b809f8e4e195202bd2ed0da2194475e823329064eb202ac00d10f249d4649822b07b900363998035001a0154040807d00fe33dc01a80571d5a0a246738e5319da00342a5809e80af00d4006807d010201fc75e805719ee394c7828ced0512152c673809f8556340a02bc035001a1ccc02ac1ef03e21c32006c6d1179a015493a800d2809015639986d100f6020403f8c01179a3ab49d68291173630ec934904323f230c41ac8bb70a8e27546054035813e00d4165805700aa2f3405292752522372c136812714d90296052809f00aa2f3403d808100fe3004165812d18524294146412d8102015403d809f025a30fc01a82cb00ae02f461d412d813e01ec040805505962f347b78c29014a00d40e68bb700ae30ec05d8547186230e4233925900f6020403f8f531801029601a82cb013e015402b86f700f6020406f8bcd039a2edc61d92711852029428581b918610296040807b187602f461f405580ae0b2c01a809f00f6015406f80dd25da141c28183e3025a02940e690ff23f61adc369813d12020aa40da837080ab015c1658035013e015489f812d03621b4472e927504da43aa0d8c3b7227e10fc03d807f1ede2ff410491971eba06c2104c07f00f644fc0e68bb1180617bc5ff81b98a8e02ea0d8c7c3005e04647ad90e9096904b602b82cb25220f7c03d809f00fe301c02b929118060b2c01a80bd17f9015602b82cb006a027c03d86512522015436983df1202434415480a506e20734096405580ae0b2c01a86512522015485580a521fe47ec35b40a580ae4a441658035013e01f403d8bd317ae02f45e4405580ae0b2c3289291013e0edc03e807b014a161c9b9805517a62f5c5e48711122101561db91f5273a027c03c8221036247840198055207504b60da813c814b015c94882cb006a027c03d85ef0f2212d4017812d039a372c09e80bb036a2ab45dc8c33185e15140dc80a5125506e6040840b106e1714181893b12aa12fc03341b5817601ec05e8c370a8e2eea09ec07b185a309c5da85471292253c2c78944825b015c94882cb006a027c03e807b17a62f5c05e83df179102f638880bb12b216344aa4057806a027c03e807b00fe015c1168233179a2f0c3288ebd0b69015e01a82cb013e4d047408bcd21fe003435b4035806a01a41db805701731ccc6d440578b02027c1db807d00f601fc47080b900ae08145e193731792109c5e6807d00f614542589299179d02e603e807f126e25644f78a190cb61bf486286bb1ff502964ac83c113dd015e05c8ec7019a032c2c081b9013e01e405e85110966029409682d3006604f402a80570c1104f625980790b02396c6b58a46825b0edc18483071eae31aa052c511096616041db9075027a11041a282d3273a39840528308817b0edc04f81b51a5e160403c808100f601fc2b98c01185230ec3298f6505a60e1c05d80bd28de04f483a40bd810201ec5db8547186230e4239863108ea30f45f782b515f902ee493894f0782) (q (ReplayFast.packedGroup 6 0x128c6ac41c787661cec8c8830f14c106e61eb835522a2505c32a4147838e21240dc40b78e420a7c36a87370d664844000840703b20e9405b8e8b0caa194c88f94130c1102de14f86d52422000420381d9081a1c8432a872103723e547d291730d660e9436a921122a21b4488f9225064602dc00d802d287a3ef42268147055a26d20ecc29f0daa4844000840703721c8411681c7005e07647d291731f7a4b920ecc6b3053e1b549088001080e06e484892d4837b1b543688a39070234f402941b98daa454439b8017025a0df40da8389014602f636892410daa28e40798a1113e61c0432180bc836b191c00b812d06fa113414986bd0dbe03bc079886d0e9a1eac36883850e6e1b5409e866128722e5c20d833914e504b609686d101de0e143238737027a3b1435e81b1a87e1cdc330943920410556a1f8f48825b1cdc0968661027b1cbc32985670e1904b639b8ec50da2005c36a8a390c86277c0aa946d008d03be02087370daa0c3c0008419082e1c348f586d10daa03bc14f81bc81df15fc39b86d10daa1acc14f8a39089a0c5436a86d1248215fc00b873701e6131c507870101dd010639b8041082e454420c8257020e47ac8d585d52845010602080f281d70a4c0544041827a1b5439b830f0082162c3978419082e041c8a880eb04a6505a075c6d50da2000409686470b161b4435e86db10de20f497180a905ea0bfc3008b5904020b8411b8cc70b9e379c6108ddd1b56086c275905d01d609dc3af413d8e6e010420b858b0e5e0ca4830412d80a628e2020c737083208dc20b86d5061e010435e86d1025a014c36886d51472011c4558a2c825b0c3c029813d14710106020812d046e1b5435e8053027b4ac4543412d808208dc36a812d1e82014c547412d846e010445580f280831cdc368804104b6093c8328557002205849c2911919bd010636886d50e6e28e409e8e8d06a60b840839151025a3c8c30080411f8639e466440418e6e5094a2b804113024b1a020cde9184637bc6fc905d0082082a09ec0010daa180c0d8945702221c8409e41b19cf23fcc09ece050c2637ba096ce8d248e1622077c65b0a2a456c99f866106721cbc3a58414817b145432d8f2522f2456a05dca190a2a2962052c4ff2869020e28a865b0c12181421d863f19661f448ad408187a60ed439b8b4305aa486c84c8099074e08b4a0b407fa7fa41e203ec3491ca101ee50889b5011a273a03cc6471e91015e36b941718ea08d2006c7350b061c342fb931b01061c842d68b1d1cfa195454281fd013607bc26980e102520b641c14005801a219c71f8004806b03645d1400d806a00344738079059a02ea006c8cb00f602940064035800a12dc01a844d0f6e0a4c02b88ca806b12dc01a844d000900d625b88230f8e003403c807f006a38f405388dc80af01ec03f82f0801b001400686df0d8a001201ac07d010200d2006c86711c2003402b828301771f1c03e807f072a237202bc00d07662194722807900ae1984488829b11ba0b2c10e80b985aa0b3417e4057801a219c3e3807d00fe244484c839711b90036465865d10ce1edc853400580ae003400288ca80ab1e6c3ed8f62800b2424002829306350016002834700f601fc17587bb0f36420c3dc87d90f6a3ae403e808101e61dcc4888017006b015447a4005800a22da006c00d006a0014077807d010201ec47a88e1116e03cc476852f04820772006c03500ae23d403e8081001a015683c85630a6624fa006c8ed10561f3c75c86ff001a01fc35d8e3d11ba0ebc7de92f711cd0036488805501e603bc470800d006a487409680bd127e04b405e807d010201fc35d90790a5e3ae410a80b925ee02ea096c03511e902f603e80810aca20a44478599245502ee4848e3511cd02e61d7891a801b02e4414800c817300d400280b91189003600280ef11761f34447820d001902e603e80810aca230a02ac035000a03bc05c88bb1192015446240b981de00d403e808100f602e44aa892d04820774299894e817300d403e808100ae420c3ca8eb90ac223d202bc0ef11c100d601a8911121200140778017116e2384079908304821e6c3ed909b21061e7442092750b164e1a01ac0ef11c20e7446e807d00fe43143e38f32801b0014077807d00fe22e486288ba800b242407781eb001a23d400280570f0a00d437f807d0102232c47388ed0cbe076202bc0f311c2003447a891100ab0f1403e80810ac23cec9c1400d800a0ec405c8005006a09bc470800d1432256446b86bb13ba0d3494e400d9196020403d807f048a1eec3ff90a911cd0016002800d006a020403d807f07be015402b88cd123e0f146d78c29069a370c1918f7280af00d4006805500fa01ec03f80bb11b20ef402b40bb806a003402a807d00fe43143e788910f961ee41f888d7256e234a02ac07d122a24b449588630f9e22448fb8926800b01f4002858b00aa02ec48a88631ebe213205dc035000a162c02a80bd001a02ec1f340bd80fa01fc1f788cc814b01fc3db824480ab00344884005801a244403f800500aa0034052891507be0f146d840a580aa01fc03e80a50d923e6447040a5924e003401a8055014a02ee1e080bc814b01f403f88cf119a0fbc46c4055801a00d405280bb00aa235c2c988d280ab00d400680a5017601544f7859312350156006803500aa) (ReplayFast.packedGroup 6 0x3a640548d93249a051a187c6471cb2003c0aac70f02ae1bfc0aa43039dbe5172178c737282e30d48e542d19d461722136c40d01dd082e396850d0e5506d6972872e83630d049858032823701d41c240d986523b6204acf9709c101ae55c83550b5e2c22022c3b50e6e3262007c06b008a0364022873707a60eb4007806b012a18fc36281b503621caa04ac04507a601ac2268d930f26082a022c04500d6005c32386e110da1d34079943f1e921c044df824913cd0116035844d008a046c323809482371b5433d91870c963bac31c40958e6e0ecc022800f22a202540cb811b036a106c3968f7f0b662ae208dc00f008a454400b8e8d012a06140c8806b0dc2219c22680f310de20f443287bd10da1d3414b82950d720eec08d805b05e2406c4f3411b8e46194c6ea856b0251025639b83b3001e02541ea83d702361c8c9ca8ab9280e26f208dc3b30e6e3dfc58f8ab9280d02560da8b1880d7112c04a40458152005c39b8b3d008a180404a863f001e05941f486e100d621b4437874d107a03cc459826d135101ae022863f002e1b84436874d10d2192c90686b901e601ac8619445197e1c045618339046e06ac263406b808a192c31f8601012a1b8443391110fa6483435c8a09141e281c4718e9f1ab614b409a812f04ba01ac36e829f158501ae381943f10ba036490140458c8e2ba4022806b0b460552035c1491b910116302800f0e6e0b841d98e8d06fa4dc49c880d9241a011417a82fb05a201ac09e9439083501ae0a49151070e1cdc59e83d700d634642b58b4114da194a035c14922a20e1c3028737167a01ac5369395137a01d4593406b988a0594359811b163e325403a81d50a2d01169c886050e6e48346cf837d167a01140dc83b31ba60c1c831806a808b0ecc39b81b50e5a45442d885b315723a9420d400f8e6e2cf400b86d90aae050c36c800f070a321a007c303001e0c3c9c88d211dc201144d48131140d0c3e38080d90669003e0078d2128ee1b0432086dd0db20e1456b4309a87e422a181c0a90e6e15fc76290931d350bf69238fb1052618fc0f642df85be362217bce67259907f6179858d03f90bce512901b13d50b968ba82f300d2240c32386e110ca21c472287dd05ee0df41728a3a85ef26cc4588a0085e71ae4507865b01b245544f842f186fa283c32d944524a2455419c8237035627c2096c0f3139a197403c86fd0dfe1c0434f8a3b145a27c436f886710da21bc3e9874d107a286c350843b0c12191c04a829303e6283c500805b075a0f4c09642eb887602c216fcd851b0d0aae1d88e0c85371ad486b41d988c218d2051c7330145000e0ec800285230a7c512428d875e0b5464e8627059a4a4c875427793860b5c4e0427593ce0b5c4f2426f852e49142264005800a4c22136c0051df1097600285fc84a7001477e4245800a0d2a11ac0051fe108ce0028774818700140614221800a1d1210bc5150cba44c443080830cc21ee41498216843b143420e420d8dfa334a105c3ad23be0e8a104ca7114ca297486e8a6e84031c1c37d41fd945a406c4f641ef995204ca051c6d1153102061e9808107ee028a0bcc6430526183480d829f241a0eec000838504d205e20abc02b146102fe2118618807f190c97f402b807e003651791090c8e02fc4fe834f001a282c32d802b01e61b1439a86df221e219c43887b70fa61f740ab844d135e0a4c8aa889d1e7227b44e483bb075e46520abc735141628bc2c28a21142e3a7c260844d1cb60a4c17989c88057196c45389fc801b02fc51781ef135e00340158e43144100ae4fe8a2f0c8e23dc436874d005608dc121801100d2272432e91e51e921984a2592e6805721c43ee8d6d13f9003651780bf13fa1b1436f88710fba055c05f802b0e6a28bc0f789af0a42097436286df13fa191ca3089c9001a0fb20f7c9fd069e07bc01586c50e6a1b7c43887dd07e622bc11b9121002107be1208d6d0fae21a48d6925f145902fe51780bf03de004467080f303e31cdc5178647221207c41d98e3f10ce21b4432886f24be1eac3de883d145a0a7c0548283052627b415f915520360ce434583bb210e173a0f8ca2f0c8e272492f8a2d01520a4c0f1c29f03c507be36286df10ce28843e98e59135e462450b40bf945e285c0f780111416196c32386c51c7e1134433886d10de1f4c3a6883d1442356c74f80bf01e65114928916b067208dc0d589ec817f282c32d855104d20d5c4d7916b13da06ac19c83610d2e2f8c8ac80bf245d07be39b8a2f02ca11341c281ef0346057c1d98d9283df28bc3238a1702ca0e1451081651ab64da457683570aad00fe368873311ee285c0f089fd009a153c2aa8011265e2884079852d02a207bc9e18a0b0a2a4ca42c5929103e2190c01f8a2c83e31454a0a8cd70fa6121c1ff8bab1dbe04ac4a18b1683df193437881eb145907861f481e083d7319c02941e99da612d20f2c65d04824a520f1c3491ece38fa0ecc1d905620af46cf41d99ade374a0e3c40f06b1056e090815a832b06541d981c722823a5c7e2873d0002155c8a492e2838f3f740e383b30615071e1aa8e97063906561d9873b032a107c0e38e771d2e18120cad1910e760ecc0ca830f14c207640cac04d032a446430241dd83ba37f46e041dd8d064f520e3c1c703b30d4c1aa83b30e76464418788a918f2))))) (q (q (q (ReplayFast.packedGroup 6 0xfa40e78e591412281c97485348133001414a803706d60494004802522a236448c280f30e6e3a341d9800f0b1200e4a1386570caa126426a9439045e317c4d64039858a0bec1c784dd07764d92004c005001200e41aa80a900bf128c0dc4039800a3a341d98039089a0c2c26c8608807300141d9917100120f5c0128e8d001e00e402f858905e2148ca38405f8e6e001472c86d9076600e420f8385052a00248b883d7004a00dc007870f008226f404c8c190a1e03cc0ab805f06d61adc809824b0a563a9c09586c5229a285202fce0921fe2a4a020c67526164e2c97940398c8e08dc01c800f006e00241dd93ed0d8a1b6c43287bd03fa03ca004c025000a1cdc1d9800f001232a420d403985a203ca004c0250e6e1cb410580051d1a003c36c8ca90b6e00e4443822d070a0644020844b089a0d8400440418c12001439b8025001e0d54251802b0c8e1b84436884710ce208c396872b0cc2162c9f586c50cae126408692b90d52048a01cc005004a1cdc396820b006e3a3400786d9195216dc44380cf04620e140ce80391b5a01042268e5917e501066128d6a80730094007873719521b640028e8d110e0e14396820b0b6e08c40ce80cf225200141aa8025006e02a41378c25094600cc7698656804b001401b803900ae003c36a81050c0602a41a98f4d06aa128c74683b3008200940e6811703fe162409b805f205206e4077405f800a0ecc39b817f091d009639b80050daa454401c83550152128c08280410c8e0ecc01283fb0dc221b43d5805f028e1cbc0bb848f035e2eac0bfd42d0cad05de8688656828f1c8432a405f8c8e02a419c829300da0b0a012c737000a00dc8a8803906aa02a425183531e9a041430180570082017c1d982e101de0684392848908ee009202fc0050e6e02a41d986d9070a509c0d18dab198e03bc5b88d391066308402f820f0e4626f47648bdf1c0613943ac8e7e8083001401b803900ae1b64020855680af0ecc88d826c8083001436c86d5001e1c3c0ab864700720d5405484a322a20ecc32a81b90cae1984390804109321b840c2886710da015c4118847034a158c354853302474d145124105800a02a401c83550946003c223844b215901167138e310ab6346201cc00507660114183873701523a3436c81051e2a106c01c948e820b01143918654808b001439b86d50d7a00dc1d9800f0e1e0c6c3298499008a18fc0ab810510f2048c3974105801e1c3c36c8737000a00dc36a804502ae18fc1d9831b0ca6126435e81051e2a048e1dd80f3045e1b6c43287bd05e50416007800501520ecc18d8653052a09bc7468105062e1622082c0050daa02a402286010db2003c1d9831b0ca6434417d91511d1a162425384cd020a306424791350aae05fc0944105800a3a341d986d9020a03bc6478f6a820b0e140c0818d0251011600280a9001e0ecc18d865305f60a547468603161613440828589000a3a3436c86331c120112082c005006e1cdc36a800f07660c6c32992630c063a342688a8b077610ec24c86bd0e1e06940ab80f320fa289436f880b10ca4ec4521403785060016082803723320f4c002800f0e6e07bc6274105820a02a2086ceb70ab900de002800f0e6e113401b9393086e3b4c741937f21590416002800f017f364c84a853b22f900de39b8005089a00dc05f819b0db20f4c969800f1e2a3a3c1ad40bf889a00dc39b800f0b12424a01bc0050e6e0f4c10592d316ba2d7c1d6800f0db20d5c2d7913904c6038474c8e9d04d61ad41b488592792058c68e8ac70709001639b86b3006e11340028105075a0f4c74c80bf249a00640a34105806e003c086801d020a42b2086c037089a003c7248f77060900161ab8004820b00dc226800f0e6e44741448f0507aa06d205fcf7726b100de0028e59006e112c304884312fd00de00291511cb21b6401b844b0c1233844bf8385254100de2c1873707aa0f5c39291a6800f037461a4005862a454436a86bd001e1ae439b870f015239246c99393263a126486890ad0caa12dc25386610cee191c0bb8163000e1c3418d84d509a250f459086db02ae219c43686ff0fa6208c42380f31c76289450a83030a5e463c83c80370226097442e861b0c3209fc2118004800f1b540548d9302ee058c0078315263a1954a148e49215a191c39187212726434418781cb0db21c2c18e80bf1f3e001c0ce83850245001e78d8103020a138c3008006817f0c74007831501524c7432a817728521c8c72490ad017e48140818199082902fe36a80a9062a003c98e86550e46392485686470d7a1b6c43380f310da211c41187d3063a1c2c6c9817702c650a439086770cc24e4c25b90d1093245443878b210246071c497810d00a200cc13c81571c76289450a8303231e41e4089804304ba02fc0024123882a042c07e84e30c02048a18ec6d5015205dc0078315263a1954906830f0db250e43f593e308120c720bbc6d5001e02a418a931d0caa483436c8f95063605dca1c840922320c762ab8b3482ef003c18a86d501524c7432a8f950636032472490ad0c8e1c84391830f1b26072c8a886d9082a015c1c2818502ee060436a80a9272612646c981cb0d7a1c3c225815720e2143c25086db18be219c41180f31c76448c4d1431b8e461b6439b80ef083650e41c24315861e1acc39b83ad07a6) (ReplayFast.packedGroup 6 0x1b8443887dd10da1d3443387b7000a016c4fc804105261134927801680b71b84387815710ce1f4c8c7843b0c12001c05f4057800e19dc8d0865505b24dfa01ac29d0185005e17e89d2801b003400b87350515005e00986c5000a00d437f801713f2422c32e89d3007342843eb924e802f1b1437f908b0cb6197400b863f1f62270a00bc6c5000a00d400b80070db6219c3e9918f0876182484a944d00bd00d68e0800c8057001c91e89f88027005c015400d800a003439a80131c9a0ee400b80070152112c4bf92d11e11004e2268293000a003400b943f0c8e3d2437f869f13fa07cc4e4400d8c8e1b1436d8867000a333c36c80a9052a00341808098801b005c36c86b902ba0032003c6d10daa490400380170e6a015c01a80050072004c145805b000a005c1a08099854a0e0432d8001053e283a02dd2e710ee20fc79488671c8627ec4f5943b1a8500e601a8005000e005c02b86d50d7a1134a1f82930072190436e86ff00b627f201cca251c9628b201ac1bd00ae1b440038017145e1b5451c80390e6a1af43598357136a02641a0803507660a944f98365053e0d8c05a80010f521f041c2837902f2052c2a88cdf19de39a48d840998da2001c02b81bd06ae01ec2e380e70da2273c1ab86d5147234f414f834900022fa41fd923906b602dc5c7405f80be28044fe89c10c821bfc97e405f8526016c37f908b0cba273414f8b9480b728b40fa89c880af001c7de8fb10896491c4bf8fdf1ef2051c99c40398da2287402d844d0526001401c89f90d7a191c02b405b807200144fc86bd00461b6c433886d0f6e1d34075804080af1b6c433886d0f6e1d34020c1ed138900e600380170d7a00e400980a90c8e0c0497386dd0cb6281a01cc6d11439008e31f8fb0800f008c00380410d7a1b7c437883d10ce208c4fc8a190daa285450d864100ae281c01c8a170b1a38ec75393870932143c4d585872101015e436874d05ad010635e86d10046001c36f886d0e9a219c02092410d6603cc02b865b107e1c043239445069209d401a827680af113414986bd0daa1b7c43287bd10da1d3443387b7141e27dc32081ed1386004c9e689e680831af401186df10ce1f4c01c870f008210ec8c78156808303cc0118007007212dc36892410d7a191c30486db0526219c3e988230082015c76f8e9f008600ac7538e3b0a264f6202bc6470db6219c3e983030256288432386db10da1d3443388230f6e14bc4d689fb0fd207b44e3404190de20f443388230fa61f1c4349151060600ac37f82e71f4e27ec4e38f4f059a27aa01ec009035500e63588aef0e42427201bc6ff0b1a127c744881280471b4436a8a39053e287451380f30c86008c4e79485069200dc5088039104a2154348866115de194c9ad8a2e80730d2451c86430f52485c15f40378692190c124885310aa1f4c3d48e9f24b60afa011c6d124821b5451c801313e61c040118a110cb6502c5018737017a217c1dd80258f82406a011c6d101e62874009844b0da201a44da89f30daa28e4321829f144e1824149920d00020e041be81f106ca18542c690bb104a127c345936280271acc84887232131003e166803480174ad46dc40098e6e002436a866f0e560ff47f480090daa1cdc337872b07fa0f4c32c80d70cf622fc07a858b046e00140798a1113e6145432d870115aa3b2a004c005002609940058d3d00123af41fe80648017004c08480fb020e097c13281010192003c39b802307660d141838fb90ca2002c93683850c9e01348a98603192e119c5a98b2105c22c446908af5053e190c01e8d71196a36646ca8313043649f2005c0050015008e0098265000a008c005c3fd00ca002a011c0230c9e49d43688f0d28063cfa011c01301f6097c132800500f6039a009c005002650a4a1c924b147234f40594013801e454401280231d7a4a441ea8012804b194c8a8873707663a3414191a113021ca43978057137a12c4985858903f618cc6b5830a8047001451c8d3d001e1cdc0119395196e04f420480528047194c32a8737224e2604397922f07ae0a141fe8ead263a00b4930860919be058c2c4847f03ee096c9c28010801f00141348d3d24ca00260598a38800b0014746800700460a5c39b828b1fa60ecc00786d922a20a0c01285dd0bca095c1358269291e00240e483850286068c0778129036226f2012c025006e001400391510e6e0ecc36c8039070a1b145c785f90a1e147c4de841b0e5e0ce433086470d2900e60028e8d000e008c39b83b30832107c1aa805e806f45440028e8d000e008c1d987370b5a16bc2dc85d51572306420d82fb013d00968a88007000a3a34011873705163f4c1d99063004a00e401b85ad0b5e174455c8e29001100e6244847d0c0500de36c85f30bf2122c1c28194804b09a488c4009a2a2001c00282831fa60ecc0078737008201ac0f483070ca60cbc0048f55083603940604009929a1c9c2f940078152191c36286df10de20f4436874d10ce208c3e980f3004a00dc007805b020a001c4d289eb13d227b41738302800f003c0028e8d01e6009436286df10da1d34437883d00b604142c4844b06c600147469151001e03cc01286c50dbe21b43a6886f107a016c082858910ce1f1c00487370db2180c244848b001a026401c86b721f6195c2958007093231740864105801e)) (q (ReplayFast.packedGroup 6 0x4ac05482cb00bf3c240ff405b8152001416591511f2a3e9491c80e102163d34542812d017e047c7b24027a3ce0a9482093dc800b01dc05f805b089a48348888027000a1c0400684031425009e0a380bf001a017a002c0bf0db227d42638005004d01de05f805b089a48341499111028e1b643878131002e04dc02f84c713e2000432291ad02520e14433886d10ca059441187ab108e39143de80770582490c1a88343018104de02d86fd017e444409b41318dfa016c05f9111026204de78e8403141d04c60a3839d017e016c226920d0db2131c4f389f1000219148d6838110da0ecc3a68edb1a6203ca02dc05b001a051c05f90ec80b700340a380bf0db2454469e81311fa6191c166838114d20004438805b098e1f7479c83c11d0d04c600b800d017e03cc09889b3136e26ac04991ac826303cc05f8147002e454400684b722221ae40988a3b121a287c8d6852f10ce1f4c8b2853d059a04bc09a89f504ba3952098c017028e04dc098814b817e27a478e8a1a828f003404581470c8e02fc53488651c8a21b43a6886710461edc05491e90526005c01c8077138d022e0a386470115051e32380bf14d221b43a688670f6e02a4149803913a104fe1a4834f13ad03062cd80c10b3a1daa094c645053e3d9c8d6411b97e20ac460640bf8c9604fc3369187017602fc33086550c6e0bd493f84671b9902fe8c3843b22a2192c09f8b2d24be500400686c50dbe219c3e98647017e196c52f83e113cd02fe006866d0d8a1b6436f886d0e9a4544325813f165a043c92f9401230e02ec323868f0d22143c19c8343017e0e140b281471b9a367c00186710ce63e8c235811b031a3f040c08e2101c204a46a38cdb09d208b4798823506de382a0a3c3390902052a05fc0bf1c0104fe33686c5230e192c0a4925f01763ddc14c8655277a198436f886d0f56191ca0d813f09021b1436f886d0e9a191ca1f814702972a947a44147867250fc348413f85261b64a27838502ca367c6d982c90f621d6409f833906c20d6c1618c4501c64e8a09fc00326f206347e08dd31b3e31146d98d472002325209ec557091d04de00b858f27564262098d0af10de20f443388230fa64322096c5810376048e1d88ba71fed031e16985a2813b00642568387018e149404e8f10822f2cf400b410d8aea005a084c54f0099041e01880cb04a904160988815231103ee02082ec81eb03cc4da89f30c2a289a077c57f002d03ae5318151131d031e2d581bf05ed02fe2408a60817709f4230401782ae005c05f93c3009a088c2a78a21018e03ac07990bf01763c7a075c0170cc203ac331830d151d03ae2c980eb103620ec90f8a0a81d7164c07586631d8629ea075c661061a005a063c017132e26444c6851528f23c7c4cc8661061902fe4fe8017142e055c1e283e9144202fc0088151101a0ba407940bf9442055c1e280170c9e07841f48555017e03cc2da92eb207238c470a868d2032374205fc157078a005c9b090c71459005e00b80c713f9005e51780bf01d6005c51840eb869e3eac51740e58cae0c1421784af003a04fc30440bf81de03ac05f80e5145e1ce42a9834f028a28b4366815681d703ac00840bf801a28c436280bf13fa0f1417140eb81de03ac36289af04761642077c0bf13f903ae0728a2f02ca02fc17440e582ae1c3c05f89fd25d62a4205fc0bf018f28bc063800514621afc37e88f701ca0b3485789ed10ce0d8c1e487c71c8e05341c740e58c8e254436e40c7800a28c435f86fd0c8e4bf44e440bf82ae02fc4d740c18c3e18743888fc6817f0134111854f0022285c07980a1144102f65f9802881730d644ec8381181102de0cc8fdc81671fbc11940a7820e09ca047c1d3011d02860988ecc813f4b2c04cc66103b10256165805fa2a20ebc05c4039a5fe05347cd400d8db200149f0800d070234f400084c70072016e36c838123e20002006c00d05ba195433b9151000e0d9c14693e125a2168c226913d00b5003602f865527c20a948a88017001a0014054805b04de2c0405383af0b121c3438e836d01923d74787405fa7c20b54152805b800a1b6400693e10702000414f812c80af161c04d92f1040901461b3940e8083161c0d980850762016483d92f1282e5082015c587036e02141d882ed05ba0e8404a8032802f005c16583b1000a001c1ac9151005647bc19b8041238601440d9805705da0b741cf8f771ff1015e2c3844f01420942028c3b100a2089c9cf40519fee02a2020c017059645441d8844d1c92364c020858103763a745d380328083001400b82cb000e00ac31f815480570ec4301860502923c3479f8f770caa0ea4949867505da1e4200bc017001a001c020802b095a4e4c923402b802e001c0068041089a4e4c258800522a216046c9805100363a0c14482870ada15cc32a93eb0cee1b1402b812b1eae096402d82050e12001436f83090c8e031c015405b8d8a1b641c0800106b24de405593d3200a36f418480f323e20e6455d4057a6021c2462b872d01920c7a028cd9310b20a641b580510d6e15b42b9822718d901068a88581076e36fc034826f089a0a542208b670e360dac32a865310f230948a740178db200340028057002e01a41a083811e06000412380411c7e21b4432874d0f7a03cc323827523e2196c9e68a0e8083191ca2340178c8e) (ReplayFast.packedGroup 6 0x4bdc7948013034e350a012c8b101e500160aa8091010201dc380807d000a430c8aa87c110720244034800700d601a439b80d7004901ae00993cf01e5009609680690e6e020403b821f0e590016034873702aa020403b8035034e0014003818f025a067c0728069010201dc004800707661cdc035841b07760e4401287c8831f19e47b48ed32839001604080770e0201f443b8eb90009055604080770e0201a401a807d10ee3ae40aa87371d1a03bc0308007034e445c2c5872d077603fa0aac08100ee01f40aa803522aa1f5407988b100f10556034808100ee1c0401a807d00263f4c0d3807902aa1c120c6c5590b7d062e2ac81c8802f15dc00b41858af2005a0c0c57b002d05fe256801682f312c400b41778382005a0b4c4b3002d05762d3801682af070c00b41538376005a0a7c537002d052e29c8016826f160400b41298afa005a083c3ad0679003e8a8800e814b006c0834085810a0292085c22b249903fe3808ffc816b02a40b480608103490403480b5012203941ce801701020fdc0968e570f522cc4149810b047102d607282cc813b2dfc054406980d2027405a82d5073a071418240b5812a027604e8077008601f492080ff0afa46ac05a40ff80d20244021924100fa03cc28a8d3b01510276920801700861bf403e887d105202743308653093249e405440b5831e01e204ec01700fa4904a3580a880d301a401a804301ca0b3403b809d01fe03ca04ec06901ca0b3403b9245006a010c7e9809d00f2052c00b407d81ca054c0e781290cb602441669245016a010c03e814f013a03ca05ac0e502a6073c32d809102520b34922818b002e01842978137016a158c0028499216502d60a981cf0cb6024409480e5059a49140c58137016a01e403b882b02ab1f3c6a140b58cb6024409480e5059a01dc9228153039e3f4c079807d0086062c39b801700c2001c05a87290e56162ca1840b581ca054c0e7865b012204a416692451fa603cc03e80430316005c030813700ee0ecc75f801106c602d43e08737000e4cb45f9866f287209f4096924720360a7c1dd8a5505fe106a0a9c0350252196c0348090829f005c03b865b0252024403e806901e600d47e9807902970f047ac80a8813b160c25691e909524a5c04e407d82520394166807700d2052a011d24100460b8409480770e02491c149807c829b1454048414b806a03fe07f80a8814f3bd401a807b00f209045ec80a726662f82063c07b15510276063809d006503d66e18d010ab6371a002c00501e902e600280b880f7001403d4147800a082209bc00506c904c6002814e81cf0014073412d800a28e2094c0052909048e00289de823f00144ec411b800a495a08ac0051505044e00292aa8217001441340e9800a2a22072c005121503560028904818300144ab40bf800a29d2054c005144d024e0028a5281230014508408b800a293203cc005140501de00289f280c3001450e405f800a278a02ec0051519016e0028a9c808f00145404043800a28f201cc005139d00d600289b4802b343470c855b1c21003653b8016800b00340028a1f002a052a002c035007200141ab83e9017e00349778069089a48341498015039e1b6432386df008e00045c9838500ba059402180f30ff6284c78e89e6808f02fc00692ef0dbe00e414f8043806a00141ab800d017e28ec079809305ca005a01cc035017e0014034844d241a1b641c08001053e00d405f800500d2113490686d90702000400684c905f60bd400a83df148204546da8c1705663784300848908ee375c6ed93ef1bb100d6002800d00720d5c05f80430c8e29a44338823015200543b880170b0e4c9424c83b525de00d483c81a5174e3ddc32a86612836011c92989d08087003404540398c8e003436c80bf14d221b43a688670f6e02a41498d3d0702000401c829f139900560068005015200541d885850e1a0b2c8a8812d1c92364c09181b30086039416e82db1eee524c47d88b5009609842f68153175e2cca021c5850596048c1ab83b1089614844bf923b1ef20bb200ac043002a005a021c0a9000a0b2c0964015817e00141658cbd10ce1f4c00a9165006b02a414980bf143619140f189c4802b017c05f8005059632f443387d300b602a49068035231e126421d80430cae194c9448f651ef23ddc87e84e500964f6400a84bd0972046a02fc12b00be001437f82cb0152048c2c389db00f1017e02f86d9000a02a405f920d0762079c386873f0822000414f8a1a80bf1b6400282cb22a202a41d8805f1c9201848e1844b23c24d3422f945f0e7e3de46f14061800a06dc37f8559059603943c9863f13b63d2202fc0a9000a0b2c1d8805100bd00d609585590db20014165805b01520e2c0e780bf231e10ec021864714d2219c4119079207a069410c811303521e343c780610e7e470c07280351ef207fa01ac2cb076201448e1807701ca0b6c3b2920d22a2073c0fc8e490182096401a8653170a43f40cb8aff01d2024460e403589ca13ec2818baf032e00040748b6d006a228a060d101152a4eea030c0050762014416580bf0c8e29a443280a900c201de025829880c302fc97787650876180c021852f0dfe016c054920d000a0b2c0e786d90d7201dc12d838500022cd4030828102461214239822101aa03a421e8423160501de00283b100a2))) (q (q (ReplayFast.packedGroup 6 0x8141bb842f0866123c4288414807f0ec4028806f0156041c1b4838280570b2c02086570762454401782031752081401580fd01f200fc1fa8057023a01d202bc01d0cae0e6c35b8f650ca618843178a60807f4544020802f0cae0ec41d2836905962ea403a402b859600748a880ab020e1ad418c8906803f007409b802b0112031406780d101a6007c03f83570b7500ae1d881370e1a007401f835700ae0144015805f0d6a052c1d283a900660cb4943405f876204dc01580510596005c0c085e102fe08145d480ab26d624e202bc357076204dc00e80dd02ba0a6c00b403f876204dc386801d008200fc0bc807f0a1a194a020c3b105b64fec1d3403f826e00ac1d88051007e2ea449c890700660ea40068ec7264500fe39f802f849e525a00ec3b1003a054c09b80510e1a00ac017808901c60292017c13702a60ec403f81810e3e2e32015c14f02d2060200ec007059600748a88123238600ac38e871f0caa194c16e90ef00ad00ae72c83b1005e4d741d283a305b60b7401f845f0c120384020809b005500be1b3802f007f11242278938805f0da472c83b10c1200bc1d080fa805f0ec43048587074e2e9c03a401d8596007424c86ff013a04b492088610e9a194c330803f0071007600e82cb02261bfc1d8916f2482001c033887d0b1620a49698563034a0e9c32a871d238600e40798079042e024200ec2cb02261bfc1d8924110fa20a42b181a500be00bc00e807585ba021c47d8ff70c11017e92081130762019c2c586ff10fa20a42b181a5000e021c02f839b120e1cb411387070115017e92081130762019c2c586ff10fa20a42b181a500ae001c969935d074a017c05791c280bf0ec48b782cb02261bfc920887d1052158c0d283a526ba019c2c580570432001c96982dd010e0b140e7838b01ca1c1c394866100ea00cc08781a90f1e024c054858d0b2e030402f824522cd024e0498e3b13f501d637f924110c21d340a4863f01d2039c03a40e9822a456a073d24114fd039638680af9ee2194a02bc00705960ec416e82db010e1944398872907b60e6c38386b7251a015ca0e80af01c72e9c0454057894e038402b809b040a081c12c906a815f3a146129300814b0aac019871f001902769f582db0c9650345a6408d813a37d2045d3150c1101fe0a98137030901d60498b97011500a67cf807b005101ce9208004804304240308357021200d40848357023609a404683ad01c61aec072807f004208c407380e91aaa02bc03a80a480430d5c35d80e30212046c046807f01ca09a41d68551025646c403a80730042355405780a5045a3fdc66f40a5814a0382057cd55025209a4084807d0e7a16b405480431f4a49dc20d40a5875a1cf41e7810a804304241ab811b00ea039407180390e7a09a48908131011a02bc1d6851f091211c409980e1014a03646588637025a190c010407f821203941d6855104d21cf403f85f90bea04cc1dd88b502174c0c0a040e98212038c1ab811b011a02bc39e8269075a04ac118816321ea00b46c98cb10559039e11883ad0e7a147c29388b51262106c19190f5074d02be39e8269224215441ab9207015a2f6473985f9019203340d5818d025102361ab81090e7a046c13491210aa2038c09580e71e3602b45ec80af23624b74046801928c5039e1ab86bb01c6042408d80e704d203a4084807700fa0694085818b00260834021410b8aa21cf41168af90e16042a074c55117c5039e1ab81090069038e35d810906ae001206ac6430259029e66281671a6d02766fc855b1a1101762c983c50449016e074805b0b1a0172046d169082d01fe04e8521013a01fc0128079000a00d403d920701aa004c0468269014e0f5c1e9807703162ef2046c0910012023206ac005013a01ec048850f012e01f40218877233a391491f8fb70259027601280790e7a025c002803500fa03542c185f704d2004404e806081ab01ec06a82691a3e039a06ac061012e01f42fc811b102602a203fc00501aa0244012807900fe010c11b8097007200d403e93a110ee203c722923f025a038c7db919e81c71cf428785f70bf204a4030811b22c90356002802500f201fc04b803500fa21dc722804300fa1b2c38a806b1a4e466403b408d802200e401a84b7011a035403b928307a606ac8ed80a917b205445da40d58022004c01a81a707221f243e08ec1015101fe00982370e7a00e401a807d01ca03540538061000e0f4c1ea83d70e5201dc0d38c770722084c3e587cd0f721e6c414907909e2055c048807b093601fc0ef82c51e0a04d4097941705de09e4071833f04a5055e2c191a6804b001401c8025012e318401283bb014e0f1402140a7800e3d5204bc6fd0dfe004c021406b8cc205fc32940558faa3d8c01c402581e600d403580050482009403b8055012e079401c409787d200e407286fd0dfe010c07780d702fe055c0bb810d069a053c32b8653065e0b74a0b854d0066025c26f4055806a03cc12080050072024402a92ae80d703cc1f480050072069403586ff069a035c048807b0a2a029c5669207154d035e077817f030901ae0028039006a03cc120807d2529009601a8005007201f438091550e0a1f543ce8701071603cc120807d004602449c7834d165e0e349574005806a01f4040806900ee0554048800500f245543ea80250e02) (ReplayFast.packedGroup 6 0x476c0ff803101e6090c4d3401b800a001c080816522323c046af801b1bee153c24593471bf63c0c1578000809b001c0278d37008605949a38b65009a36e2027c06d02ca05b475a8f471909013603692b5056e3bac6af4043800a153c6fb4041800e258c988403f9132286a01cc065000900de2c5858f026e0102015c64f0009002600288a90cfa50740888aff01d60caa003c02b000a001c0238223002204240798a07009e002450980a113520ed485f85930a5a238c02686f102a23f949948eb1101a279c2768819103e206c1e583cd0fa6208c3c3883b02e2030c3c790b5026e3b7c2e48fd50d06054c0788c9a805700140238007140e013c1118011021203cc0048a13217e3fa48344009800a013c0238007140e14b435d88e90446004408480f3009a1cec3688009265e054401580371d62458c40c881d103626a43e9883b076a3b7c2e4812b02da00e458c934316b21cac19986f101b200fc58b8a9f0d1221f201fc0b725be50f201cc005009e011c0038a070a5a088c00880371d62207c3a883bb07a63b044f34037800a00ac1118011009e011c0a8873b0da24cbc004810901e601342c585c316b2328465283fb0d1a327a015c005008e001c368810901e6088c39d804f140e14b4008804d2652162c2c68b5925a60eec4f38ec10f7e1f4c8c481171351001e00282230e76001c368932f000a02c4002804d08f21204111810900564ed463380470012013c00880f302a214546578037056a2c8a015c005021203cc027802b000a193c3018f3f08762042015c005000e1b44111873b265e011c0048011021203cc02680390a2a1bc43018605090211e4015906b06e9001e002804f021203cc0268007143e1454a3c80571435001e00280070212013c079873b0c9e180c21d81170b1a14547674007807e0014027852d0212088c00880f30086001c4db403f800a013c08480f3009a287c4d58593007e14548f186f10dd23c7c04c8a1a809f00141758005009a042407980471412145402a804f00af075c7f44055800a11fc2428a78809f00145128643021203cc0238a090a2a0134148804f051e319c4f5833b1451013e6cc84791b19011e9e18004808708f4082403f800a28541118011021203cc7f48a1b0072437c50f4039800a3fa40f58a1a806f00147f38eb50de22e1c0b58cd6806b5074046402fa41a364c14388fb230d00ae02c92c4805300143698e7524b2119c7eb4025800a118c21a90d108ee08040864021804226544ce40218b320082011c45d190100862c78992803f52646fc401da372521a009c0db1db9001e2c9823e800b00a400380430dfa018401c9241000a01f4054852d003e00d49d08321003a2dfc407812d004200442a08ce10876004ca21401f800a0d5c00ed241003a001c021807d015201dc80a80f2803b02a400380430dfa0184002807d003e0084409400780520184920800500fa001c39b802300ee0eb400e80a9006a00ac07980370049007e02180a90d921bf4030924100fa03cc00e883f0b2634ec01a88890e26007c01b806a805301a400280071d1a49042c38154804b03bc3864013a51e00a2002c061005e00d403c86bb005e01f400280250072162c1a6803f008e02a4296801300aa4aa404b804f01e5015601786bb000a0152023c6bb004a162c03e80430dfa4aa4444922a807f1aec01780250b1601f4054803f03b603ca01fc0971025004e12080f303a24acc009403d82fe46f406b402f805e007403b402f80f20ef4920870100fa21dc07f8f29034a38f4162803f00d2001c6db9197046e3f82015c0070b061cd48494007807a1c04003807d248200bc0488005006a00ac01c402f800e02a4920802f0e6e0244a458116805f00f438080070b8200bc03c400781e61cd4003828b00e5001e02380f300420d5c03d8006808f00f401fc07d007201e41a6835907022b249f44007800e171c05e403d808e01dc048805f007a3e9402b807d0072016c00e80f3226e007c5ec803500f62aac0638e651bca0a4c21d90cd0c8600fa02dc05f0042016a02fc01d06b20e0402f807b0171017e78d80ad23264a3c0659443054e2d8202dc03d003a2f6403d80070179015e19c803d023d011e0408076801f003c023862680a328942cc8f0a808f05a4483404182a6005a01fd443025900c660f8d0903aa3212011c0390716008a017c01f00fa490442f880f016a0354919402b90c2020c3fe829323524ffc3fb401f829a03ca00ec02f0cba00fc1ab80310b0e00ac00e801f00c2069402d849e806300c4020809080630b2c8a8801f0c7e18140a48031053101061658123003e018435d86ff229600bc1a4803f06ae5114079403f80f200bc32e82cb023e018435d929d003a010a018c02d006200cc16e86550cae141ca0e402f859600e200fc153003d00ae16583b100a2007c01580cd005e2ea48d2803f074a0fd4133801d22a2526402d86d7008208a42ab8dfe808300cc35b843108bd00fe8a889070892117a017c01d22a20ec4386802f01ba0104028801f080a096c2088c8d0ca619c428682a300b63322017c0cd05960ec425384af09f6140c8d2840504b60aac98a8f19027900ae1d882cb003a4544020802f040a2ea40158377007e03e400f809b283a03f424c82030256015c1dd805b168a051c0238a19017e145481c40578762)) (q (ReplayFast.packedGroup 6 0x2e03d80068007006450f4001809e000400181970069000e03580730e1201c4001800b00fa0294050800d272e0b5494088c6801b0004040806500d601cc0388007001601f40018709015a064c383809b26e219b414b81d901763cd401980d5008e087475293c701e600340c2400b8176002a006c00d01ea005415e8b76801b0204054858d008a2e2415e8dd0801700040038189000601ac0398709015a05f4126870725b201ac755400380d601cc0388081046e000c062801f20b6002c0068011143e01a4009805d13c1004e37e80690cba0d34960801915950036040806b00e601c400180170016031482d82370d760034009801b12ce19741a68acf2581006e35d86fd264e0f1463089648027004c37e86bb264e0f1463089c6802728a40a88cb913a10036040806b00e601c400180170016007c3848013001a33440a88020802f01c402f87090e0e0222006c08100d601cc38480710006002c009800d00b5004e008801f010e017c02a801b000208dc00983a50d6a056c01b841d19b20082009c1a50abe054a006c23721c60082005c06b00e601c40794003800201ac0398189000601c4384870725b60262001c00103260134001802f0cd9002628a8066800f00d4000c02300f600040af8009004600049958121000d0026000815f0242008c995800900da1ada004c00102c2057c021806b01b600b41518009016e2982004c0010306008a003c06f0d6d000600b8007004a008c03d80f30012008400880570002014c7f280270075002600580091435002e0068a250013009400480f30016004a006c025001a03cc011807b002214b48e98fda801b00940798009001a004e0098001818e01540188000802700240038013007228ec514805318fe009c4fa4013804601ec01c899f00a64104908920d004e025c6ae400d8b260084512800b853e0f1400980008013008c03d8007004a3f7400480b100163a5c05e8103017202dc02681ff11d60be472d400b80461204005804b0c11002e011848700160094780848b08ea032c06480cd01460a9c2de867d0222289466681dd16d10026011848700163f742408007004a01240c3848b08ea3c048c5900924de028c06580cd1d8e043c08c800d054a51440044007804a008c03d802b00be050c01480071916319432180ce80274104908920d1ab9001e011807b00be3484079829f000200c482082a7169e001c699808f0025001e5a783c5000e0f0c034402580f2008e011802b00fd004e00983311bbd008e05a808b004637fc7638013013a01849b6808b1d8e004ca4c913b010a00f2011c0630172008c012800b008e02aa012c50f00563fba011c0630172008c04580d7144a01442c58093004a0c9c6f6912b0a8e2a6c663808d1a72011c2e183ff0015018e011809100c648346b0406381ae008c04882a91b7603447e28f5100c601d2048cdbb00022cd41598e0100c712249b640238116035c51280911b76008c6f6806309ea151c663905900020c441598b351c021224241808d0016379c69c82a101ee084c05940d781ae00ac70040d781ae0364701860f0c2237b43a3800081b3022c82c802306e5035e04580df01720a9c6dd80010d0a184c70180231bd9027600990d2811305cc04e401f8112007a06ac127024a1ada069c01b1d0e0152003c007134d0346003813e819f001c09d40c7800e47c2002d3610009028e00280070145031600393468187051400240c18422001205fc007035902f60038b648173001c7ce40b7800e3d7205ac6f9000902c60038324815f001c91040ad800e4212055c007260902a60038a3e814f001c1f240a5800e3b9a050c007198502760038c6881373ffc0024099800e2e9204bc00706f5024e00392008123001c85b408f800e260a046c00702f5022e73680048113001c9b54087800e2a52041ccff0009020658d800480ff3a4c002407d800e21ea03dc555000901e62a7800480ef154c00240758df60012039c6f3000901c639c800480df1b94002406d8dc60012035c6d3000901a600389f880cf001c4fb4065800e0f7a030c00706bd017e003827080b7001c4c34057800e280202ac0071409013e3268004809b001c1ac40438dea0012020c007138100ee00389e4806b001c1bf403198ce0012010c00713f5007e00390568037001c1e2884e8033001c1e289f8801700143278dfb000e002c6af82b905760abc6dc8b6f23ba0002005c00b002f001432680288017001403280050016193c6fd400b800e002c87a920d00020acc6dc8f5d26ce385a005c005001615546fb400b800a193c005915100362cb4020400b800a0084684803100360da400586d326c2193437a8041003e1c1c7e5814b002e060428286288017001c01682a500420da400c8d090062006c0208fcb1d224dac167835f1e02002a010cd09004200c60028007003622a4736804100aa122c1708b6f007600c469b80ed00e21d5c3b080351b720b1c7e4808f183d00d60028e6d1152122c5b7864d256a0adc84482871abd00c600280071cda22a42458b6f0c9a49949a38b651b724ad415b913d1abd0086003801b06f64cc200fc01b0042007a00dc01b009a2dba00dcdf7000a010c0b2801b0902122c4548031014e3214024918b24de050c7808119019a517c7638035001900c6003804302ca3f7400d8d3702ea) (q (ReplayFast.packedGroup 4 0x1400080f3018201ac004889900ad0026003800101e60014060806b007e1b2c05186050012198485c87148013180c02c920d00e2195432982c502723ddc16a849921a21c34041806505be04a402b89b313e214bc10a4001800a002c00086bb0d3202bc01f834f00d6027a000c00b000a1bf40048001107e1f5444487170042493c4f54001801a002c3028005000e196c8a880470002019c8638a0e801b002c0028899001a1974a1f925f1399003637e883f0faa222479c87170041002600580050dfa003c28a800d008e50fc4e1911300110036051800c801f001400586fd20721b2c0108c61069e271c8af92ca8017001c03d80050c0a028c001c0d300061aec005800d875e003404a400b8776003c0058321078a0102007c0c30e12477c0a48f77074500363028007015a00068c3809b085a35ac03d800080170f1402b4005800e028c02a834f143e1aec489800d0016180c3028059001e39247bb89d10caa1974330801113ea00140798e5f03ca0eec15589b6800b287c35d8055000a28ec3218a7e8023287c35d93e900a9003e302860300aa0d3c9b880bf13ea1f1481782c51476195c0008b0a801b028c38089f50dfe244c00586030c0a02ec02c816f001e28ec78682991eee030c9de8709014d00060358c25000209ec0ce81590039) (ReplayFast.packedGroup 0 0x2b0c0a001400380a3000203cc03b8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32755 : (runProg 6 (evenMask 217) (s32755,get4 s32755 0) p32755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h44 h46 h56 h64 h84 h90 h91 h100 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z700,(R (R Z5347 u26 26) u90 90),Z700,Z700⟩,⟨Z1640,Z6976,Z1640,Z1640⟩,⟨(R u114 Z2602 114),(R (R Z7764 u28 28) u44 44),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z827 1),(R Z5788 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1859 100),Z7126,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u71 Z365 71),(R (R Z4295 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1119,Z6729,Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z7344,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z580,Z4825,Z580,Z580⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6865 u44 44),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2384 126),(R Z7595 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z733 71),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z6997 u28 28) u44 44),Z1659,Z1659⟩,⟨Z2644,(R Z7828 u44 44),Z2644,Z2644⟩⟩,⟨⟨Z291,Z3999,Z291,Z291⟩,⟨(R (R Z964 u84 84) u91 91),Z5979,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1895 u53 53),(R Z7192 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z427 65),Z4425,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),Z6757,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2067 100),Z7412,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3254⟩,⟨⟨Z597,(R (R Z4921 u26 26) u90 90),Z597,Z597⟩,⟨Z1490,Z6893,Z1490,Z1490⟩,⟨Z2425,Z7630,Z2425,Z2425⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z774,Z5516,Z774,Z774⟩,⟨(R Z1734 u36 36),Z7028,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u56 Z2671 56)⟩,⟨⟨(R u7 Z316 7),(R Z4086 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z6411 u28 28),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1937,(R Z7250 u28 28),Z1937,Z1937⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z488 u106 106),(R Z4570 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u20 Z1187 20),Z6793,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2161 u46 46),Z7481,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3317⟩,⟨⟨Z641,(R (R Z5195 u26 26) u90 90),Z641,Z641⟩,⟨Z1557,Z6919,Z1557,Z1557⟩,⟨Z2454,(R Z7696 u28 28),Z2454,Z2454⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,(R Z5717 u107 107),Z799,Z799⟩,⟨(R u100 Z1797 100),Z7068,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2825⟩,⟨⟨(R u71 Z333 71),(R (R Z4263 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z6653,Z1076,Z1076⟩,⟨(R Z1975 u118 118),Z7294,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4768 u26 26) u90 90),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6829 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),(R (R Z7527 u28 28) u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3373⟩,⟨⟨Z679,(R (R Z5268 u106 106) u107 107),Z679,Z679⟩,⟨(R Z1602 u91 91),Z6941,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2490,(R Z7739 u28 28),Z2490,Z2490⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z704,(R (R (R Z5364 u26 26) u90 90) u107 107),Z704,Z704⟩,⟨Z1644,(R Z6982 u28 28),Z1644,Z1644⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7768 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z843 65),(R Z5800 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1863 100),(R Z7134 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u56 Z2890 56)⟩,⟨⟨(R u71 Z369 71),(R (R Z4307 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),Z6734,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),(R Z7357 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z584,(R Z4849 u106 106),Z584,Z584⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6878 u44 44),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2396 u106 106),Z7604,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z742 71),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1669 1),Z7003,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2648,(R Z7844 u44 44),Z2648,Z2648⟩⟩,⟨⟨Z295,Z4022,Z295,Z295⟩,⟨(R Z969 u91 91),Z6081,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1902,(R Z7205 u28 28),Z1902,Z1902⟩,(R u57 Z2945 57)⟩,⟨⟨Z436,Z4439,Z436,Z436⟩,⟨(R u71 Z1165 71),Z6762,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),(R Z7434 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3258 u125 125)⟩,⟨⟨Z620,(R (R Z4941 u26 26) u90 90),Z620,Z620⟩,⟨(R Z1498 u125 125),(R Z6897 u44 44),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2430,(R Z7647 u28 28),Z2430,Z2430⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z782,(R Z5598 u106 106),Z782,Z782⟩,⟨(R u114 Z1744 114),Z7034,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1046 u53 53),(R Z6493 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1949 u46 46),(R Z7254 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4595 u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6801,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2209,(R Z7485 u44 44),Z2209,Z2209⟩,Z3328⟩,⟨⟨Z649,(R (R Z5200 u26 26) u90 90),Z649,Z649⟩,⟨(R u27 Z1566 27),Z6923,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7703,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z803,Z5725,Z803,Z803⟩,⟨(R u100 Z1847 100),(R Z7078 u44 44),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u56 Z2834 56)⟩,⟨⟨(R u7 Z337 7),(R (R Z4272 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,(R Z6695 u44 44),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z7315,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3107⟩,⟨⟨Z548,(R (R Z4785 u26 26) u90 90),Z548,Z548⟩,⟨(R u121 Z1280 121),Z6837,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R Z7578 u28 28),Z2325,Z2325⟩,Z3380⟩,⟨⟨Z683,(R (R (R Z5330 u26 26) u90 90) u106 106),Z683,Z683⟩,⟨Z1606,Z6960,Z1606,Z1606⟩,⟨Z2497,(R Z7745 u28 28),Z2497,Z2497⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z713 7),(R (R Z5371 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1651,Z6989,Z1651,Z1651⟩,⟨Z2620,Z7785,Z2620,Z2620⟩⟩,⟨⟨Z269,Z3886,Z269,Z269⟩,⟨(R u65 Z854 65),Z5821,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1867 100),(R Z7163 u44 44),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4311 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z6739,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2033 56),(R Z7388 u44 44),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3231⟩,⟨⟨Z588,(R Z4868 u107 107),Z588,Z588⟩,⟨(R Z1470 u30 30),Z6885,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2406,Z7615,Z2406,Z2406⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z749 71),(R (R Z5396 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z7016,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z7849 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z302 7),Z4054,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z976 20),Z6099,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u117 Z1911 117),(R Z7223 u44 44),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2956 121)⟩,⟨⟨Z453,(R Z4518 u107 107),Z453,Z453⟩,⟨(R u71 Z1172 71),Z6782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z7443,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3263 u125 125)⟩,⟨⟨Z626,(R (R Z4945 u26 26) u90 90),Z626,Z626⟩,⟨(R u126 Z1536 126),Z6905,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2441,Z7657,Z2441,Z2441⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z788,Z5633,Z788,Z788⟩,⟨Z1765,Z7042,Z1765,Z1765⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z325 71),Z4211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1053 117),Z6521,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R Z7261 u44 44),Z1955,Z1955⟩,(R u121 Z3045 121)⟩,⟨⟨(R u27 Z503 27),Z4621,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z6808 u28 28),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u100 Z2286 100),Z7496,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3339⟩,⟨⟨Z653,(R (R Z5207 u26 26) u90 90),Z653,Z653⟩,⟨Z1582,(R Z6928 u44 44),Z1582,Z1582⟩,⟨Z2481,(R Z7727 u44 44),Z2481,Z2481⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3864,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z807,Z5752,Z807,Z807⟩,⟨(R u100 Z1851 100),Z7096,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1101 u30 30),Z6716,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),Z7332,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3117⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4790 u26 26) u90 90) u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u27 Z1361 27),(R (R Z6844 u28 28) u44 44),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2336,Z7586,Z2336,Z2336⟩,Z3386⟩,⟨⟨Z687,(R (R Z5335 u26 26) u90 90),Z687,Z687⟩,⟨(R (R Z1630 u30 30) u64 64),Z6966,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2501,(R Z7752 u28 28),Z2501,Z2501⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z720 7),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,(R Z6993 u28 28),Z1655,Z1655⟩,⟨Z2634,Z7794,Z2634,Z2634⟩⟩,⟨⟨Z287,(R (R Z3986 u26 26) u90 90),Z287,Z287⟩,⟨(R (R Z911 u84 84) u90 90),Z5837,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z7178 u28 28),Z1871,Z1871⟩,(R u57 Z2933 57)⟩,⟨⟨(R u65 Z418 65),Z4380,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),Z6750,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),(R Z7393 u44 44),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3242⟩,⟨⟨Z592,Z4878,Z592,Z592⟩,⟨Z1479,Z6889,Z1479,Z1479⟩,⟨Z2413,Z7625,Z2413,Z2413⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z762,(R (R Z5410 u26 26) u90 90),Z762,Z762⟩,⟨(R Z1706 u113 113),(R Z7023 u44 44),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R Z2663 u113 113)⟩,⟨⟨(R u7 Z307 7),Z4067,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u20 Z983 20),Z6307,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1925,(R Z7244 u44 44),Z1925,Z1925⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z462,Z4546,Z462,Z462⟩,⟨Z1182,Z6788,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R (R Z7449 u28 28) u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z632,(R Z4982 u107 107),Z632,Z632⟩,⟨(R Z1547 u90 90),Z6914,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2450 u107 107),(R Z7692 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z795,(R Z5709 u106 106),Z795,Z795⟩,⟨(R Z1790 u36 36),Z7051,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z329 71),Z4251,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1062 117),Z6581,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z7287 u44 44),Z1968,Z1968⟩,Z3071⟩,⟨⟨Z520,Z4671,Z520,Z520⟩,⟨(R (R Z1230 u84 84) u120 120),Z6815,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2295,(R Z7518 u44 44),Z2295,Z2295⟩,Z3353⟩,⟨⟨(R Z674 u46 46),Z5245,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1594,Z6932,Z1594,Z1594⟩,⟨Z2486,(R Z7734 u28 28),Z2486,Z2486⟩,Z3617⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z811,(R Z5761 u106 106),Z811,Z811⟩,⟨(R u100 Z1855 100),Z7105,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2868⟩,⟨⟨(R u71 Z361 71),(R (R Z4285 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1107,Z6720,Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z7338,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3121 u122 122)⟩,⟨⟨Z576,(R (R Z4797 u26 26) u90 90),Z576,Z576⟩,⟨(R (R u27 Z1365 27) u28 28),Z6854,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R Z2345 u125 125),(R Z7591 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨Z692,(R (R (R Z5342 u26 26) u90 90) u106 106),Z692,Z692⟩,⟨Z1635,Z6970,Z1635,Z1635⟩,⟨Z2505,(R Z7760 u28 28),Z2505,Z2505⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z701,(R (R Z5350 u26 26) u90 90),Z701,Z701⟩,⟨Z1641,Z6979,Z1641,Z1641⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z7765 u28 28) u44 44),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z828 1),(R Z5791 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1860 100),(R Z7128 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u56 Z2884 56)⟩,⟨⟨(R u71 Z366 71),(R (R Z4296 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u118 118),Z6731,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),Z7347,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3181 62)⟩,⟨⟨Z581,(R Z4829 u107 107),Z581,Z581⟩,⟨(R (R Z1443 u90 90) u91 91),Z6869,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u126 Z2388 126),(R Z7596 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z6998 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z7830,Z2645,Z2645⟩⟩,⟨⟨Z292,Z4006,Z292,Z292⟩,⟨(R Z966 u84 84),Z6017,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),Z7197,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z428 65),Z4427,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),Z6759,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2069 100),(R Z7413 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3255⟩,⟨⟨Z598,(R Z4928 u107 107),Z598,Z598⟩,⟨(R Z1495 u125 125),Z6894,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2426,Z7631,Z2426,Z2426⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z777,(R (R Z5542 u106 106) u107 107),Z777,Z777⟩,⟨(R (R Z1735 u36 36) u50 50),Z7030,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u56 (R u20 Z2673 20) 56)⟩,⟨⟨(R u7 Z317 7),(R Z4087 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z6435 u44 44),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1940,(R Z7251 u28 28),Z1940,Z1940⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4590 u107 107),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z6794,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7482,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3319⟩,⟨⟨Z644,(R (R Z5197 u26 26) u90 90),Z644,Z644⟩,⟨(R u27 Z1558 27),Z6920,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2463,Z7699,Z2463,Z2463⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z800,(R Z5720 u107 107),Z800,Z800⟩,⟨(R Z1817 u107 107),Z7069,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u56 Z2830 56)⟩,⟨⟨Z334,(R (R Z4269 u26 26) u90 90),Z334,Z334⟩,⟨Z1077,Z6661,Z1077,Z1077⟩,⟨(R Z1976 u118 118),Z7295,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3103⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4771,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6830,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2320 u46 46),(R Z7529 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3375⟩,⟨⟨Z680,Z5296,Z680,Z680⟩,⟨Z1603,(R Z6942 u44 44),Z1603,Z1603⟩,⟨Z2491,(R Z7742 u28 28),Z2491,Z2491⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z705,(R (R Z5365 u26 26) u90 90),Z705,Z705⟩,⟨Z1646,Z6986,Z1646,Z1646⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7778 u44 44),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u65 Z845 65),(R Z5810 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1864 100),(R Z7135 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u56 Z2894 56)⟩,⟨⟨(R u71 Z370 71),(R (R Z4308 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),Z6735,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),Z7365,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z585,(R Z4850 u107 107),Z585,Z585⟩,⟨Z1447,(R Z6879 u44 44),Z1447,Z1447⟩,⟨Z2401,Z7609,Z2401,Z2401⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z745 71),(R (R Z5390 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z7004,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,(R Z7845 u44 44),Z2649,Z2649⟩⟩,⟨⟨Z296,Z4030,Z296,Z296⟩,⟨(R u20 Z971 20),Z6083,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1903 117),Z7216,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2946 57)⟩,⟨⟨Z440,Z4443,Z440,Z440⟩,⟨(R u71 Z1167 71),Z6764,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z7439,Z2083,Z2083⟩,(R Z3259 u125 125)⟩,⟨⟨Z621,(R (R (R Z4942 u26 26) u90 90) u106 106),Z621,Z621⟩,⟨(R Z1499 u125 125),Z6898,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2431,(R (R Z7648 u28 28) u44 44),Z2431,Z2431⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z783,Z5603,Z783,Z783⟩,⟨(R u114 (R u100 Z1750 100) 114),Z7035,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,(R u114 (R u100 Z2695 100) 114)⟩,⟨⟨(R u71 Z321 71),(R (R Z4191 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1047 u53 53),Z6497,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1950 u46 46),(R Z7255 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 (R u27 Z3031 27) 57)⟩,⟨⟨Z493,(R Z4602 u107 107),Z493,Z493⟩,⟨Z1196,(R Z6802 u44 44),Z1196,Z1196⟩,⟨(R Z2210 u44 44),Z7488,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3333⟩,⟨⟨Z650,(R (R Z5201 u26 26) u90 90),Z650,Z650⟩,⟨(R u27 Z1571 27),Z6925,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7719 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z804,Z5730,Z804,Z804⟩,⟨(R u100 Z1848 100),Z7080,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2842⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1097 u30 30),Z6705,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),(R Z7322 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3114⟩,⟨⟨Z551,(R (R Z4786 u26 26) u90 90),Z551,Z551⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6839 u28 28),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2330,Z7579,Z2330,Z2330⟩,Z3382⟩,⟨⟨Z684,(R (R (R Z5331 u26 26) u90 90) u107 107),Z684,Z684⟩,⟨Z1614,(R Z6961 u28 28),Z1614,Z1614⟩,⟨Z2498,(R Z7749 u28 28),Z2498,Z2498⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),(R (R Z5372 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,Z6990,Z1652,Z1652⟩,⟨Z2623,Z7789,Z2623,Z2623⟩⟩,⟨⟨Z270,(R (R Z3911 u26 26) u90 90),Z270,Z270⟩,⟨Z864,Z5822,Z864,Z864⟩,⟨(R u100 Z1868 100),(R Z7167 u44 44),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4312 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z6743,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2038 56),Z7389,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3232 u64 64)⟩,⟨⟨Z589,(R Z4869 u107 107),Z589,Z589⟩,⟨(R Z1471 u30 30),Z6886,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2407,(R Z7619 u44 44),Z2407,Z2407⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z751 71),(R (R Z5398 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z7019,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u113 113),(R Z7851 u44 44),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4057 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z977 20),Z6149,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u117 Z1914 117),Z7224,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2957 121)⟩,⟨⟨Z455,(R Z4519 u107 107),Z455,Z455⟩,⟨(R u71 Z1174 71),(R Z6783 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z7444 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3291 126)⟩,⟨⟨Z628,(R (R Z4947 u26 26) u90 90),Z628,Z628⟩,⟨(R u126 Z1541 126),(R Z6907 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2443,(R Z7683 u44 44),Z2443,Z2443⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z790,Z5636,Z790,Z790⟩,⟨Z1779,(R Z7043 u28 28),Z1779,Z1779⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z326 71),(R Z4219 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u117 Z1056 117),Z6527,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z7275,Z1957,Z1957⟩,(R u121 Z3046 121)⟩,⟨⟨(R u27 Z509 27),Z4623,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1210,Z6809,Z1210,Z1210⟩,⟨Z2287,(R Z7497 u44 44),Z2287,Z2287⟩,Z3341⟩,⟨⟨Z654,(R Z5225 u106 106),Z654,Z654⟩,⟨Z1583,Z6929,Z1583,Z1583⟩,⟨Z2482,(R Z7728 u44 44),Z2482,Z2482⟩,Z3614⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3866,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z808,(R (R Z5754 u106 106) u107 107),Z808,Z808⟩,⟨(R u100 Z1852 100),(R Z7097 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z342 7),(R (R Z4282 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1102 u30 30),Z6717,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),(R Z7333 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3118 u122 122)⟩,⟨⟨Z573,(R (R Z4791 u26 26) u90 90),Z573,Z573⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z6845 u28 28),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨Z2339,(R Z7588 u28 28),Z2339,Z2339⟩,Z3388⟩,⟨⟨Z689,(R (R Z5338 u26 26) u90 90),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6967 u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2502,(R Z7753 u28 28),Z2502,Z2502⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),(R (R (R Z5377 u26 26) u90 90) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R Z6994 u28 28),Z1656,Z1656⟩,⟨Z2635,Z7796,Z2635,Z2635⟩⟩,⟨⟨Z288,(R (R Z3987 u26 26) u90 90),Z288,Z288⟩,⟨(R u27 (R u20 Z919 20) 27),Z5846,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1876,Z7186,Z1876,Z1876⟩,(R u57 Z2935 57)⟩,⟨⟨(R u65 Z421 65),(R Z4387 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z6751,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2057 100),Z7396,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3245⟩,⟨⟨Z593,Z4884,Z593,Z593⟩,⟨Z1484,Z6890,Z1484,Z1484⟩,⟨Z2415,Z7626,Z2415,Z2415⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z770,(R (R Z5411 u26 26) u90 90),Z770,Z770⟩,⟨Z1712,Z7024,Z1712,Z1712⟩,Z2664⟩,⟨⟨(R u7 Z308 7),Z4071,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u20 Z986 20),(R Z6311 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1928,Z7246,Z1928,Z1928⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z467,Z4551,Z467,Z467⟩,⟨(R u20 Z1183 20),(R Z6789 u44 44),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7450 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u126 Z3303 126)⟩,⟨⟨Z635,Z4986,Z635,Z635⟩,⟨Z1553,Z6916,Z1553,Z1553⟩,⟨Z2451,(R (R Z7693 u28 28) u44 44),Z2451,Z2451⟩,Z3533⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨Z796,(R Z5712 u106 106),Z796,Z796⟩,⟨Z1791,Z7054,Z1791,Z1791⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z330 71),(R (R Z4258 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1064 117),Z6593,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u118 118),(R Z7288 u44 44),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R Z540 u91 91),(R (R Z4735 u26 26) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6816,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,Z7520,Z2310,Z2310⟩,Z3355⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5258 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1595,Z6933,Z1595,Z1595⟩,⟨Z2487,(R Z7736 u28 28),Z2487,Z2487⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z817 1),(R Z5763 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1856 100),(R Z7108 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2869⟩,⟨⟨(R u71 Z362 71),(R (R Z4286 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,Z6723,Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z7339 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3123 u122 122)⟩,⟨⟨Z577,(R (R Z4798 u26 26) u90 90),Z577,Z577⟩,⟨(R (R u27 Z1366 27) u28 28),Z6857,(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R Z2346 u125 125),(R Z7592 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3422⟩,⟨⟨Z693,(R (R (R Z5343 u26 26) u90 90) u107 107),Z693,Z693⟩,⟨Z1637,(R Z6972 u28 28),Z1637,Z1637⟩,⟨Z2506,(R Z7761 u28 28),Z2506,Z2506⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z702,(R (R Z5351 u26 26) u90 90),Z702,Z702⟩,⟨Z1642,Z6980,Z1642,Z1642⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7766 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z830 1),(R Z5794 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1861 100),(R Z7132 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u71 Z367 71),(R (R Z4305 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1125 u118 118),Z6732,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z7348,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z582,Z4833,Z582,Z582⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6870 u44 44),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2390 126),Z7598,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z739 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z6999 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,Z7831,Z2646,Z2646⟩⟩,⟨⟨Z293,(R Z4014 u107 107),Z293,Z293⟩,⟨(R (R Z967 u84 84) u91 91),Z6023,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1899,(R Z7198 u44 44),Z1899,Z1899⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z430 65),(R Z4434 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z6760 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z7418,Z2071,Z2071⟩,Z3256⟩,⟨⟨Z599,(R (R Z4938 u26 26) u90 90),Z599,Z599⟩,⟨(R Z1496 u125 125),Z6895,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2427,Z7632,Z2427,Z2427⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z779,(R Z5558 u107 107),Z779,Z779⟩,⟨(R u100 Z1739 100),(R Z7032 u44 44),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u20 Z2675 20)⟩,⟨⟨(R u71 Z318 71),Z4091,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,Z6439,Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z7252 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4591 u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u56 Z1191 56),Z6795,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2204,(R Z7483 u44 44),Z2204,Z2204⟩,Z3321⟩,⟨⟨Z646,(R (R (R Z5198 u26 26) u90 90) u106 106),Z646,Z646⟩,⟨(R u27 Z1560 27),Z6921,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7701 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z801,(R Z5723 u107 107),Z801,Z801⟩,⟨(R u100 Z1845 100),(R Z7072 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u56 Z2832 56)⟩,⟨⟨(R u7 Z335 7),(R (R Z4270 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z6677,Z1079,Z1079⟩,⟨Z1977,(R Z7303 u44 44),Z1977,Z1977⟩,Z3105⟩,⟨⟨Z546,(R Z4775 u107 107),Z546,Z546⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z6835 u44 44),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2321,Z7559,Z2321,Z2321⟩,Z3376⟩,⟨⟨Z681,(R (R Z5327 u26 26) u90 90),Z681,Z681⟩,⟨(R Z1604 u91 91),Z6945,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2493,(R Z7743 u28 28),Z2493,Z2493⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),(R (R Z5366 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z6987,Z1649,Z1649⟩,⟨Z2613,Z7780,Z2613,Z2613⟩⟩,⟨⟨Z267,Z3884,Z267,Z267⟩,⟨(R u65 Z849 65),(R Z5816 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1865 100),(R Z7154 u44 44),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u56 Z2897 56)⟩,⟨⟨Z386,(R (R Z4309 u26 26) u90 90),Z386,Z386⟩,⟨Z1129,Z6737,Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z7368,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z586,Z4851,Z586,Z586⟩,⟨Z1461,Z6881,Z1461,Z1461⟩,⟨Z2402,Z7610,Z2402,Z2402⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z746 71),(R (R Z5392 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z7006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z7847,Z2656,Z2656⟩⟩,⟨⟨Z297,Z4042,Z297,Z297⟩,⟨(R u20 Z973 20),Z6089,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1905 117),(R Z7217 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2947 57)⟩,⟨⟨Z444,Z4467,Z444,Z444⟩,⟨(R u71 Z1169 71),Z6779,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z7440 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3260 u125 125)⟩,⟨⟨Z623,(R (R (R Z4943 u26 26) u90 90) u107 107),Z623,Z623⟩,⟨(R u126 Z1530 126),Z6899,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2435,(R Z7650 u28 28),Z2435,Z2435⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z785,Z5606,Z785,Z785⟩,⟨(R u114 (R u100 Z1754 100) 114),Z7036,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,(R u100 Z2700 100)⟩,⟨⟨(R u71 Z322 71),Z4199,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1049 u53 53),Z6515,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1952,(R Z7256 u28 28),Z1952,Z1952⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨(R u27 Z499 27),(R Z4614 u107 107),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u56 Z1197 56),Z6804,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2212 u44 44),Z7490,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3335⟩,⟨⟨Z651,(R (R Z5203 u26 26) u90 90),Z651,Z651⟩,⟨(R u27 Z1572 27),Z6926,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7723 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z805,Z5731,Z805,Z805⟩,⟨(R u100 Z1849 100),Z7082,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1098 u30 30),Z6713,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),Z7326,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3115⟩,⟨⟨Z557,(R (R Z4788 u26 26) u90 90),Z557,Z557⟩,⟨(R u27 Z1353 27),(R Z6841 u28 28),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2332,Z7583,Z2332,Z2332⟩,Z3384⟩,⟨⟨Z685,(R (R Z5332 u26 26) u90 90),Z685,Z685⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6964,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2499,(R (R Z7750 u28 28) u44 44),Z2499,Z2499⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z716 7),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1653,Z6991,Z1653,Z1653⟩,⟨Z2625,(R Z7791 u44 44),Z2625,Z2625⟩⟩,⟨⟨Z271,Z3983,Z271,Z271⟩,⟨(R u114 Z897 114),Z5830,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u100 Z1869 100),(R Z7168 u44 44),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R Z6744 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2044 56),Z7390,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z3233 u64 64)⟩,⟨⟨Z590,(R Z4875 u107 107),Z590,Z590⟩,⟨(R Z1472 u30 30),Z6887,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,Z7621,Z2408,Z2408⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z754,(R (R Z5401 u26 26) u90 90),Z754,Z754⟩,⟨(R u65 Z1700 65),Z7020,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u113 113),Z7852,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4058 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z980 20),Z6245,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1919,Z7225,Z1919,Z1919⟩,(R u121 Z2963 121)⟩,⟨⟨Z458,Z4523,Z458,Z458⟩,⟨(R u71 Z1175 71),Z6784,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R Z7446 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3293 126)⟩,⟨⟨Z629,(R (R Z4950 u26 26) u90 90),Z629,Z629⟩,⟨(R u126 Z1542 126),Z6908,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2448 u107 107),(R Z7688 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z791,Z5646,Z791,Z791⟩,⟨(R Z1787 u36 36),Z7048,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1058 117),(R Z6549 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1959,(R Z7283 u44 44),Z1959,Z1959⟩,(R u121 Z3055 121)⟩,⟨⟨(R u27 Z512 27),Z4647,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1222,Z6813,Z1222,Z1222⟩,⟨(R u100 Z2288 100),Z7499,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3351⟩,⟨⟨Z657,(R Z5238 u107 107),Z657,Z657⟩,⟨Z1588,Z6930,Z1588,Z1588⟩,⟨Z2484,(R Z7729 u44 44),Z2484,Z2484⟩,Z3615⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3868,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z809,(R (R Z5759 u106 106) u107 107),Z809,Z809⟩,⟨(R u100 Z1853 100),(R Z7103 u44 44),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u7 Z343 7),(R (R Z4283 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z6718,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z7334,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3119 u122 122)⟩,⟨⟨Z574,(R (R Z4792 u26 26) u90 90),Z574,Z574⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z6846 u28 28),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R Z2342 u125 125),(R Z7589 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3390⟩,⟨⟨Z690,(R (R Z5339 u26 26) u90 90),Z690,Z690⟩,⟨Z1633,Z6968,Z1633,Z1633⟩,⟨Z2503,(R Z7754 u28 28),Z2503,Z2503⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z723 7),(R (R (R Z5380 u26 26) u90 90) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1657,(R Z6995 u28 28),Z1657,Z1657⟩,⟨Z2637,(R Z7808 u44 44),Z2637,Z2637⟩⟩,⟨⟨Z289,Z3994,Z289,Z289⟩,⟨(R u20 Z924 20),Z5852,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1893,Z7189,Z1893,Z1893⟩,(R u57 Z2936 57)⟩,⟨⟨(R u65 Z422 65),Z4391,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),Z6753,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z7398,Z2058,Z2058⟩,Z3246⟩,⟨⟨Z594,Z4888,Z594,Z594⟩,⟨Z1485,(R Z6891 u28 28),Z1485,Z1485⟩,⟨Z2417,(R Z7627 u44 44),Z2417,Z2417⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z771,(R (R Z5417 u26 26) u90 90),Z771,Z771⟩,⟨Z1717,Z7025,Z1717,Z1717⟩,(R Z2665 u113 113)⟩,⟨⟨(R u7 Z309 7),Z4078,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z989 20),Z6337,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1931,(R Z7248 u28 28),Z1931,Z1931⟩,Z3018⟩,⟨⟨Z477,(R (R Z4554 u106 106) u107 107),Z477,Z477⟩,⟨Z1184,Z6790,Z1184,Z1184⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7451 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R u126 Z3306 126)⟩,⟨⟨Z637,Z5037,Z637,Z637⟩,⟨(R u27 Z1554 27),Z6917,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2452 u107 107),(R Z7694 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z797,(R Z5715 u106 106),Z797,Z797⟩,⟨(R u100 Z1792 100),Z7055,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z4259 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1067 117),Z6633,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1973 u118 118),Z7290,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R Z541 u107 107),(R Z4742 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1232 u120 120),Z6817,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2316 u46 46),(R Z7522 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3359⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5261,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),Z6935,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2488,(R (R Z7737 u28 28) u44 44),Z2488,Z2488⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z823 1),(R Z5766 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),(R Z7118 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 Z363 71),(R (R Z4288 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1113,Z6725,Z1113,Z1113⟩,⟨(R u71 Z2010 71),Z7340,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z578,Z4813,Z578,Z578⟩,⟨Z1439,Z6858,Z1439,Z1439⟩,⟨(R u126 Z2377 126),(R (R Z7593 u28 28) u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨Z695,(R (R Z5344 u26 26) u90 90),Z695,Z695⟩,⟨Z1638,Z6973,Z1638,Z1638⟩,⟨(R u57 Z2521 57),(R Z7762 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z703,(R (R (R Z5363 u26 26) u90 90) u106 106),Z703,Z703⟩,⟨Z1643,Z6981,Z1643,Z1643⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7767 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z840 65),(R Z5797 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),(R (R Z7133 u28 28) u44 44),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z368 71),(R (R Z4306 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),Z6733,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),Z7350,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z583,Z4837,Z583,Z583⟩,⟨(R (R Z1445 u84 84) u91 91),Z6876,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u126 Z2394 126),Z7603,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z740 71),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),Z7002,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,(R Z7838 u44 44),Z2647,Z2647⟩⟩,⟨⟨Z294,Z4018,Z294,Z294⟩,⟨(R (R Z968 u84 84) u91 91),Z6059,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u117 Z1900 117),Z7200,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u65 Z431 65),(R Z4435 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),Z6761,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2074 100),Z7421,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3257⟩,⟨⟨Z609,(R (R Z4939 u26 26) u90 90),Z609,Z609⟩,⟨(R Z1497 u125 125),Z6896,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2429,(R Z7633 u28 28),Z2429,Z2429⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z780,Z5580,Z780,Z780⟩,⟨(R u114 (R u100 Z1741 100) 114),(R Z7033 u44 44),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,(R u56 (R u20 Z2684 20) 56)⟩,⟨⟨(R u71 Z319 71),Z4114,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z6443,Z1044,Z1044⟩,⟨(R Z1948 u46 46),(R (R Z7253 u28 28) u44 44),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4594 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u20 Z1193 20),(R Z6796 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2207,(R Z7484 u44 44),Z2207,Z2207⟩,Z3323⟩,⟨⟨Z647,(R (R (R Z5199 u26 26) u90 90) u107 107),Z647,Z647⟩,⟨(R u27 Z1564 27),(R Z6922 u28 28),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7702,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z802,(R Z5724 u107 107),Z802,Z802⟩,⟨(R u100 Z1846 100),Z7077,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u56 Z2833 56)⟩,⟨⟨(R u7 Z336 7),(R (R Z4271 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z6685,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z7314,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3106⟩,⟨⟨Z547,Z4783,Z547,Z547⟩,⟨(R u121 Z1279 121),Z6836,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,(R Z7568 u28 28),Z2323,Z2323⟩,Z3378⟩,⟨⟨Z682,(R (R Z5329 u26 26) u90 90),Z682,Z682⟩,⟨(R Z1605 u91 91),Z6959,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2495,(R (R Z7744 u28 28) u44 44),Z2495,Z2495⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z710 7),(R (R Z5368 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R Z6988 u44 44),Z1650,Z1650⟩,⟨Z2619,Z7781,Z2619,Z2619⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R u65 Z851 65),Z5818,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1866 100),Z7158,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨Z387,(R (R Z4310 u26 26) u90 90),Z387,Z387⟩,⟨(R u7 Z1132 7),(R Z6738 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z7383,Z2030,Z2030⟩,Z3211⟩,⟨⟨Z587,Z4854,Z587,Z587⟩,⟨(R Z1469 u30 30),Z6884,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,(R Z7614 u44 44),Z2404,Z2404⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z748 71),(R (R Z5395 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z7013,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z7848,Z2657,Z2657⟩⟩,⟨⟨Z298,Z4046,Z298,Z298⟩,⟨(R u20 Z974 20),Z6097,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u117 Z1909 117),Z7222,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2948 57)⟩,⟨⟨Z447,(R Z4514 u106 106),Z447,Z447⟩,⟨(R u71 Z1171 71),Z6780,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z7442,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3261 u125 125)⟩,⟨⟨Z625,(R (R Z4944 u26 26) u90 90),Z625,Z625⟩,⟨(R u126 Z1535 126),Z6900,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2437,Z7654,Z2437,Z2437⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z787,(R Z5624 u107 107),Z787,Z787⟩,⟨(R u114 Z1757 114),Z7040,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u114 (R u100 Z2706 100) 114)⟩,⟨⟨(R u71 Z324 71),Z4203,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1051,(R Z6519 u44 44),Z1051,Z1051⟩,⟨Z1954,Z7258,Z1954,Z1954⟩,(R u57 (R u27 Z3034 27) 57)⟩,⟨⟨Z500,(R Z4619 u107 107),Z500,Z500⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6807,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u100 Z2285 100),(R Z7491 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3337⟩,⟨⟨Z652,(R (R Z5206 u26 26) u90 90),Z652,Z652⟩,⟨Z1581,Z6927,Z1581,Z1581⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7725,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3863,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z806,Z5736,Z806,Z806⟩,⟨(R u100 Z1850 100),Z7084,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1100 u30 30),Z6715,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),(R Z7328 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3116⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4789 u26 26) u90 90) u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u27 Z1358 27),(R Z6843 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2334,(R Z7584 u44 44),Z2334,Z2334⟩,Z3385⟩,⟨⟨Z686,(R (R Z5333 u26 26) u90 90),Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6965,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R Z7751 u28 28),Z2500,Z2500⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z719 7),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R Z6992 u28 28),Z1654,Z1654⟩,⟨Z2632,(R Z7792 u44 44),Z2632,Z2632⟩⟩,⟨⟨Z286,(R (R Z3985 u26 26) u90 90),Z286,Z286⟩,⟨(R u114 Z909 114),Z5831,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u100 Z1870 100),Z7175,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4379,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z6746,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2046 56),Z7391,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z3234 u64 64)⟩,⟨⟨Z591,Z4876,Z591,Z591⟩,⟨Z1473,Z6888,Z1473,Z1473⟩,⟨Z2412,Z7624,Z2412,Z2412⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R (R Z5402 u26 26) u90 90),Z758,Z758⟩,⟨(R u65 Z1703 65),Z7021,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2662 u113 113)⟩,⟨⟨(R u7 Z306 7),(R (R Z4059 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z982 20),Z6273,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,(R Z7238 u28 28),Z1924,Z1924⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R Z461 u26 26),Z4527,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1177,Z6786,Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z7448 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3294 126)⟩,⟨⟨Z631,(R (R Z4951 u26 26) u90 90),Z631,Z631⟩,⟨(R u126 Z1546 126),Z6911,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),(R Z7690 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z794,Z5652,Z794,Z794⟩,⟨(R Z1788 u36 36),(R Z7049 u44 44),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z328 71),Z4227,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,(R (R Z6555 u28 28) u44 44),Z1060,Z1060⟩,⟨Z1963,Z7285,Z1963,Z1963⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨Z515,Z4665,Z515,Z515⟩,⟨(R Z1229 u84 84),(R Z6814 u44 44),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z7512 u28 28),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3352⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨Z1589,Z6931,Z1589,Z1589⟩,⟨Z2485,(R Z7733 u28 28),Z2485,Z2485⟩,Z3616⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3873,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z810,(R (R Z5760 u106 106) u107 107),Z810,Z810⟩,⟨(R u100 Z1854 100),Z7104,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u7 Z344 7),(R (R Z4284 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z6719,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z7337,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u122 122)⟩,⟨⟨Z575,(R (R Z4794 u26 26) u90 90),Z575,Z575⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z6852 u44 44),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R Z2344 u125 125),(R Z7590 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨Z691,(R (R Z5341 u26 26) u90 90),Z691,Z691⟩,⟨Z1634,Z6969,Z1634,Z1634⟩,⟨Z2504,(R (R Z7759 u28 28) u44 44),Z2504,Z2504⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z725 7),(R (R (R Z5381 u26 26) u90 90) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1658,(R Z6996 u28 28),Z1658,Z1658⟩,⟨Z2638,Z7826,Z2638,Z2638⟩⟩,⟨⟨Z290,Z3998,Z290,Z290⟩,⟨(R u27 (R u20 Z926 20) 27),Z5963,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R Z1894 u53 53),Z7191,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z424 65),Z4419,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z6754 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2061 100),Z7400,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3247⟩,⟨⟨Z596,Z4897,Z596,Z596⟩,⟨Z1487,Z6892,Z1487,Z1487⟩,⟨Z2423,(R Z7628 u44 44),Z2423,Z2423⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z773,(R Z5512 u107 107),Z773,Z773⟩,⟨Z1730,Z7026,Z1730,Z1730⟩,Z2666⟩,⟨⟨(R u7 Z314 7),(R Z4082 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z6409 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1936,(R Z7249 u28 28),Z1936,Z1936⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z487 u90 90),(R (R Z4555 u106 106) u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u56 Z1186 56),Z6791,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7479 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R Z3315 u120 120)⟩,⟨⟨Z638,(R (R Z5194 u26 26) u90 90),Z638,Z638⟩,⟨Z1555,Z6918,Z1555,Z1555⟩,⟨(R Z2453 u107 107),(R Z7695 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z798,(R Z5716 u106 106),Z798,Z798⟩,⟨(R u100 Z1794 100),(R Z7064 u44 44),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z4262 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1070,Z6641,Z1070,Z1070⟩,⟨(R Z1974 u118 118),Z7293,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4746,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6818,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),(R Z7526 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3372⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5266,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1601 u91 91),(R Z6936 u28 28),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2489,(R Z7738 u28 28),Z2489,Z2489⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z825 1),(R Z5772 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1858 100),(R Z7124 u44 44),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u56 Z2879 56)⟩,⟨⟨(R u71 Z364 71),(R (R Z4294 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,Z6726,Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z7343 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z579,Z4821,Z579,Z579⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6864,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),(R Z7594 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3425⟩,⟨⟨Z699,(R (R Z5345 u26 26) u90 90),Z699,Z699⟩,⟨Z1639,Z6975,Z1639,Z1639⟩,⟨(R u57 Z2522 57),(R (R Z7763 u28 28) u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32755 ok32755)
