import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 112161729380396) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 1117012562409111638) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 7674638252865355120666) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 15033417824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206735) (lf 7674566185375712411656) (lf 15101206735) (lf 15101206735)) (node (lf 1153058410315186392) (lf 1071957878195994672) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 7674638256168252833928) (lf 8456159243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015911276715) (lf 864793387331960884) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 828750301761896460) (lf 6241755165) (lf 6241755165)) (lf 3195163)) (node (node (lf 51129505521677) (lf 102265050841116) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644392003) (lf 1035947767908483126) (lf 6644392003) (lf 6644392003)) (node (lf 1044961022799544484) (lf 999900282278887444) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3162439))) (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 15435874356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1117012562812010586) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385143260282928) (lf 855785095008075808) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 95118293049477) (lf 94561624227851) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 981879282806997036) (lf 11745452199) (lf 11745452199)) (node (lf 14497235140) (lf 8560145008904202862600) (lf 14497235140) (lf 14497235140)) (node (lf 69826438225983) (lf 1071967774337515594) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3556941843) (lf 1008911876090232843) (lf 3556941843) (lf 3556941843)) (node (lf 1564735) (lf 1026932871938015284) (lf 1564735) (lf 1564735)) (node (lf 15034212558) (lf 8781415867995595816972) (lf 15034212558) (lf 15034212558)) (lf 3211559)) (node (node (lf 846764701413228692) (lf 85765531271196) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13758931139) (lf 8486367067296275890234) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526599) (lf 8560009908611962896406) (lf 131407143526599) (lf 131407143526599)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 85765531074571) (lf 4630585349) (lf 4630585349)) (node (lf 11745452195) (lf 125356808634426) (lf 11745452195) (lf 11745452195)) (node (lf 1062962225558880396) (lf 999887086058979360) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 1071957877390688292) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 105557411659787) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 8412580083304722071596) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769431) (lf 6493920523659648335884) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 8781650085962545086532) (lf 3293443) (lf 3293443))) (node (node (lf 1543675913) (lf 119852807929867) (lf 1543675913) (lf 1543675913)) (node (lf 12886466734) (lf 1117018059967332404) (lf 12886466734) (lf 12886466734)) (node (lf 141302345490593) (lf 8191264172823892541452) (lf 141302345490593) (lf 141302345490593)) (lf 3211569)) (node (node (lf 4362346525) (lf 1116978477548355612) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 918839882871832640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 882806692101259286) (lf 16712016103) (lf 16712016103)) (lf 3342687))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 136353133035596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 7674512142180183867400) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 8781505954281794551846) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 112155286749195) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 8412724198492798189612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357895706) (lf 7453160222693544607756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260685)) (node (node (lf 102814874558611) (lf 1117012563684425818) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171377) (lf 1035933474257109046) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 6493974571253223391252) (lf 15504007331) (lf 15504007331)) (lf 3522875)) (node (node (lf 2617548835) (lf 981870486714236956) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 1008918473160179788) (lf 14564253833) (lf 14564253833)) (node (lf 1941613) (lf 7674755344256643710998) (lf 1941613) (lf 1941613)) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 125355869110316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175256455500821782538) (lf 123153758814294) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7449976937) (lf 999900282681540634) (lf 7449976937) (lf 7449976937))) (node (node (lf 1663115) (lf 15301640203) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 828752500516749320) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058409375531192) (lf 999903583229689918) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1812127763) (lf 102263641784378) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 1116994970222805044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701915) (lf 7453223273088327909388) (lf 69825498701915) (lf 69825498701915)) (lf 3326235)) (node (node (lf 10478164980977407000588) (lf 119857237147676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624729795) (lf 1117015860944044086) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7674755343157132083220) (lf 61029942616135) (lf 61029942616135)) (lf 3293511))) (node (node (node (lf 1597575) (lf 1105931) (lf 1597575) (lf 1597575)) (node (lf 126455515504774) (lf 12885426230) (lf 126455515504774) (lf 126455515504774)) (node (lf 100344827939109294114947140) (lf 1117015861346893920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007735) (lf 999900283084193824) (lf 1007735) (lf 1007735))) (node (node (lf 6346382602072256233604) (lf 94563771711499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1116987273641377836) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 8560181037701221892104) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544365527102) (lf 1044953873154637912) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537312403) (lf 112159246434380) (lf 10537312403) (lf 10537312403)) (node (lf 35738356211743) (lf 123151745466420) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 855785093665898508) (lf 53332690018385) (lf 53332690018385)) (lf 3326247)) (node (node (lf 2214846491) (lf 981870486713958428) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 8412634134196832010298) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 7969732112650693017622) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 112163071557696) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 999910175803162698) (lf 5436465223) (lf 5436465223)) (node (lf 135255098540210) (lf 855785095410728998) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695889) (lf 119855827861556) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 918828887755554860) (lf 3691421747) (lf 3691421747)) (node (lf 1843417) (lf 7305577262904345001996) (lf 1843417) (lf 1843417)) (node (lf 3449251) (lf 8781650092559614853200) (lf 3449251) (lf 3449251))) (node (node (lf 5972877321) (lf 125353386082390) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028272) (lf 102260353220662) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 5682272796012252938260) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424565)) (node (node (lf 6509830161) (lf 9150422815860589019164) (lf 6509830161) (lf 6509830161)) (node (lf 13893165251) (lf 918839885556187200) (lf 13893165251) (lf 13893165251)) (node (lf 16040960203) (lf 999900282413105174) (lf 16040960203) (lf 16040960203)) (lf 3490145))) (node (node (node (lf 581639) (lf 11543085067) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 15301640278) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 5903633718300100444168) (lf 16040714443) (lf 16040714443)) (node (lf 16645021926) (lf 855785095679164458) (lf 16645021926) (lf 16645021926))) (node (node (lf 5436088337) (lf 9328836662) (lf 5436088337) (lf 5436088337)) (node (lf 16644571321) (lf 9150611975841031946284) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 6125012663782550487052) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 837755303000948874) (lf 1026943867054456843) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 141300197695665) (lf 981896874993221686) (lf 141300197695665) (lf 141300197695665)) (node (lf 55531981545509) (lf 8191075026037589147668) (lf 55531981545509) (lf 55531981545509)) (lf 3350935)) (node (node (lf 3422904355) (lf 8412697168098940895260) (lf 3422904355) (lf 3422904355)) (node (lf 14027366537) (lf 8265123241897275113548) (lf 14027366537) (lf 14027366537)) (node (lf 7315693645) (lf 8781623039076013375510) (lf 7315693645) (lf 7315693645)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 442420) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980291) (lf 126452293746774) (lf 13758980291) (lf 13758980291)) (node (lf 7449944113) (lf 8560226083593100328986) (lf 7449944113) (lf 7449944113))) (node (node (lf 80999653353768227677749252) (lf 15436177510) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 837764092583641132) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 7969786148149640167432) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 999906881764573252) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 1026922976333217803) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 1008911876090232884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451415) (lf 7453232280287582666764) (lf 69825364451415) (lf 69825364451415)) (lf 3473693)) (node (node (lf 103914654638235) (lf 136349911810076) (lf 103914654638235) (lf 103914654638235)) (node (lf 55530505150531) (lf 125352782102582) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 828747003898052630) (lf 61029808136231) (lf 61029808136231)) (lf 3244363))) (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 15033172022) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 720650715424620552) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 8781650066171335786528) (lf 1007715) (lf 1007715))) (node (node (lf 7527046286980775231620) (lf 1008900883859898412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 8264979109117012951084) (lf 4362477615) (lf 4362477615)) (node (lf 52232641470535) (lf 8781623031379431981064) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303889002688) (lf 1071984267011932264) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5838659603) (lf 1008918473160097803) (lf 5838659603) (lf 5838659603)) (node (lf 69823216705567) (lf 8456421428) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 7305766414088694906892) (lf 53332287299617) (lf 53332287299617)) (lf 3260715)) (node (node (lf 2080595991) (lf 1116978477548339228) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 102263037804602) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 8560036930209727168534) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539287))) (node (node (node (lf 11074084997) (lf 85767678558219) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 125357211287616) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 6272523563778688778248) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 936849888703545382) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 125351036878859) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 981879282807259180) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 5972959241) (lf 136348502523990) (lf 5972959241) (lf 5972959241)) (node (lf 106115691421873) (lf 1035930175722176566) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 3359031)) (node (node (lf 123705863938193) (lf 8486367050803601473564) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027382981) (lf 105561572687936) (lf 14027382981) (lf 14027382981)) (node (lf 16040878251) (lf 7969849206241004863510) (lf 16040878251) (lf 16040878251)) (lf 3424613))) (node (node (node (lf 1630343) (lf 1105974) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 123159932829786) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 7674521149379438624776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693419988264583256) (lf 855785096081817648) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 123151745204235) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 112155286749236) (lf 16644571321) (lf 16644571321)) (node (lf 122060489244826) (lf 7010456379322219577356) (lf 122060489244826) (lf 122060489244826)) (lf 3326223)) (node (node (lf 1286173) (lf 123154631475296) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 112158642372662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 107598678076771388835266596) (lf 828752501322055700) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473729)) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 15638143185) (lf 9150593979034708475980) (lf 15638143185) (lf 15638143185)) (node (lf 1941709) (lf 828750302701420570) (lf 1941709) (lf 1941709)) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 704564) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 1008926171754922074) (lf 14698504387) (lf 14698504387)) (node (lf 7315529777) (lf 828752502127362080) (lf 7315529777) (lf 7315529777))) (node (node (lf 95117487743109) (lf 1106046) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 94566456131628) (lf 11879702699) (lf 11879702699)) (node (lf 14564352197) (lf 972878683709308936) (lf 14564352197) (lf 14564352197)) (node (lf 2105581) (lf 999907981276201030) (lf 2105581) (lf 2105581))) (node (node (lf 12013756563) (lf 918839882200645643) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 105561572507700) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 7305676342096147333132) (lf 123710025195727) (lf 123710025195727)) (lf 3277089)) (node (node (lf 103914654638229) (lf 6862963500321660567580) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459221259950268420) (lf 7527136375461634375738) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 131407277777095) (lf 7305631311597431685142) (lf 131407277777095) (lf 131407277777095)) (lf 3391821))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1032246) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 999883787524096026) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 7969786163542802956324) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 9060139060) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 7527136367765052981292) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 5903624713299868942348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 8781541996272953114686) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 1117004867103031372) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 1026943867054456884) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944727638820388896) (lf 7453376395475658784780) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440941)) (node (node (lf 6375596055) (lf 918820090991263772) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 9150611983537613340730) (lf 15369543813) (lf 15369543813)) (node (lf 8121032807) (lf 8191120063133374562326) (lf 8121032807) (lf 8121032807)) (lf 3473755))) (node (node (node (lf 13221601413) (lf 1008892084880637963) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 119860458373196) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 5534689829625983565832) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 8456142859) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 8265123224305089069100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 6272568601973985820684) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197744825) (lf 105558888153142) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 8191029990041315360788) (lf 15369789635) (lf 15369789635)) (lf 3359035)) (node (node (lf 123156108116112) (lf 8265060165114212745244) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564335815) (lf 1008911878103760960) (lf 14564335815) (lf 14564335815)) (node (lf 130857723248810) (lf 7969876227838769135638) (lf 130857723248810) (lf 130857723248810)) (lf 3408231))) (node (node (node (lf 1138699) (lf 12886007872) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 14630764634) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 6125039683181291503624) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185305) (lf 936849889374634032) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940553) (lf 125353654517814) (lf 14026940553) (lf 14026940553)) (node (lf 11585104751532957909018) (lf 125351036895284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 8191048000041778364428) (lf 6241869901) (lf 6241869901)) (lf 3293463)) (node (node (lf 15944730714125) (lf 136348771008632) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602263833815416992) (lf 136347495612470) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307766132901) (lf 828759098391920660) (lf 130307766132901) (lf 130307766132901)) (lf 3178821)) (node (node (lf 12013887651) (lf 1116978477951549468) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766020804) (lf 9150621000632472748108) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906480301) (lf 8191102050933888303130) (lf 15906480301) (lf 15906480301)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 29140078338053) (lf 11543429164) (lf 29140078338053) (lf 29140078338053)) (node (lf 43435877294147) (lf 1026943867054456918) (lf 43435877294147) (lf 43435877294147)) (node (lf 16040911055) (lf 891813891624452122) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 15033491552) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 7969714090555602108424) (lf 15101206733) (lf 15101206733)) (node (lf 1153058410315186360) (lf 8560289146082511536176) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1204243) (lf 864793387331960843) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 981886979388424244) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 7453205258689818394636) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 51129237020685) (lf 105563585773596) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277955) (lf 119855223881782) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 7453367392674450538516) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211591))) (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 95668720124038) (lf 16643981364) (lf 95668720124038) (lf 95668720124038)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657384043480219696) (lf 891813892027105312) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 112710479093893) (lf 94567328563244) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 1008900880973873196) (lf 12819226795) (lf 12819226795)) (node (lf 14497235092) (lf 7453367386077380771848) (lf 14497235092) (lf 14497235092)) (node (lf 14093884496544902529118) (lf 972891881070067792) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29139004465171) (lf 1116998269764829248) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356244535) (lf 1117004865827602484) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967062734) (lf 828759097855049740) (lf 14967062734) (lf 14967062734)) (lf 3227943)) (node (node (lf 846764701413228684) (lf 837755296490618908) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907840311491) (lf 9150449853951027707962) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 6272631657866327261206) (lf 135805726941383) (lf 135805726941383)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 85771235541020) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 126456320278586) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027648652) (lf 792723702625468452) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859795) (lf 8191327236412815376420) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 112155286732811) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 8486367059599694495788) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510288983) (lf 828743704692031500) (lf 6510288983) (lf 6510288983)) (node (lf 3318163) (lf 8191327255104513048646) (lf 3318163) (lf 3318163))) (node (node (lf 5972877333) (lf 119856096297046) (lf 5972877333) (lf 5972877333)) (node (lf 12819316910) (lf 125352782102580) (lf 12819316910) (lf 12819316910)) (node (lf 123709622460577) (lf 8560199054298754662412) (lf 123709622460577) (lf 123709622460577)) (lf 3244337)) (node (node (lf 6509830173) (lf 85770363125788) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 8043699256020504772672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 891813891356016662) (lf 16712016101) (lf 16712016101)) (lf 3375457))) (node (node (node (lf 73735) (lf 85770967695388) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 13691240524) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 7969660047360073564168) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 8191327237512327004198) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 112159514787894) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 8486511174787770613804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 7674521151578461880332) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293453)) (node (node (lf 120407060603027) (lf 119855828156506) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171361) (lf 1116998268757737526) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859779) (lf 828750302298767380) (lf 1859779) (lf 1859779)) (lf 3244351)) (node (node (lf 2885984291) (lf 1026906483659030556) (lf 2885984291) (lf 2885984291)) (node (lf 15637995657) (lf 1026932871938097228) (lf 15637995657) (lf 15637995657)) (node (lf 893029) (lf 7969930271034297679894) (lf 893029) (lf 893029)) (lf 3375473)))) (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 126455380754476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175256455500754599946) (lf 1117018059967332438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976913) (lf 7674701303260138422298) (lf 7449976913) (lf 7449976913))) (node (node (lf 1155085) (lf 15301959780) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 15436071014) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7969732104954111623176) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 1044939579503476798) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 102260353220619) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 102263037575220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001999) (lf 7969732107153134878732) (lf 53332690001999) (lf 53332690001999)) (lf 3375389)) (node (node (lf 10478164982626875768844) (lf 123155772080156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161633475) (lf 123153758814262) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 8191327227616722354196) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 1204363) (lf 102263641554955) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 13690830902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 1117018060370149476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974947) (lf 1071957877122252832) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 94567328825388) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 94566456148012) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 7674755336560062316552) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 1071975470918910040) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312389) (lf 112155958018059) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956087) (lf 125351037157428) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 891813890684928012) (lf 53332690018337) (lf 53332690018337)) (lf 3162411)) (node (node (lf 2214846487) (lf 1008892084880834588) (lf 2214846487) (lf 2214846487)) (node (lf 13758931077) (lf 9150503897146556252218) (lf 13758931077) (lf 13758931077)) (node (lf 8781695141208057757862) (lf 828753600967917590) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 918820090991050763) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 12885606464) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 999913474338046032) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 882806693175001126) (lf 991349) (lf 991349))) (node (node (lf 1433739) (lf 119852807651339) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 7453151215494289850380) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 8781695132953935151192) (lf 3482023) (lf 3482023))) (node (node (lf 2214764553) (lf 125351037157387) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028256) (lf 981886979388424246) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564909216) (lf 5903633724897170210836) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473717)) (node (node (lf 6510092321) (lf 837755301054070812) (lf 6510092321) (lf 6510092321)) (node (lf 15503777987) (lf 981890277923536960) (lf 15503777987) (lf 15503777987)) (node (lf 16040960171) (lf 1044936278686892054) (lf 16040960171) (lf 16040960171)) (lf 3514795))) (node (node (node (lf 1122439) (lf 1105972) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 15435874390) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 6493929528659879837704) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 891813892698193962) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 119855827861558) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 1116987274044571692) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 6272586616372495335436) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 981870491076804746) (lf 1117015862219309152) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197695649) (lf 1008918473160097846) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139018789) (lf 8560009907512451268628) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 11208532131) (lf 9150566931048665137180) (lf 11208532131) (lf 11208532131)) (node (lf 15638143173) (lf 8412697194487219961932) (lf 15638143173) (lf 15638143173)) (node (lf 7315693613) (lf 8781650060673777647638) (lf 7315693613) (lf 7315693613)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 12482723892) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698520779) (lf 136347898544214) (lf 14698520779) (lf 14698520779)) (node (lf 7449747505) (lf 8781587012478017601562) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000833945388945089052676) (lf 16644104312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 981879282806980652) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 855785093397463048) (lf 1728659) (lf 1728659)) (node (lf 1007709) (lf 1071964475802632260) (lf 1007709) (lf 1007709))) (node (node (lf 10403111059) (lf 102263642112058) (lf 10403111059) (lf 10403111059)) (node (lf 12953559227) (lf 1026926274868150324) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451407) (lf 8191102043237306908684) (lf 69825364451407) (lf 69825364451407)) (lf 3490077)) (node (node (lf 86322065875085) (lf 10470015004) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459208065340948484) (lf 1117019159478976566) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 108203214782563847118798918) (lf 6125039690877872898070) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260747))) (node (node (node (lf 1597587) (lf 10469212171) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833034) (lf 15301640246) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912724082829) (lf 720658412006014998) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 828753601907441700) (lf 1007667) (lf 1007667))) (node (node (lf 139275) (lf 1026915279751708683) (lf 139275) (lf 139275)) (node (lf 4362477613) (lf 8486340038001930223660) (lf 4362477613) (lf 4362477613)) (node (lf 47834326425623) (lf 8781650052977196253192) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 7969885257028256448574) (lf 3187075) (lf 3187075))) (node (node (lf 3691241495) (lf 1008918476045942860) (lf 3691241495) (lf 3691241495)) (node (lf 96111964126363120197550110) (lf 1008926169741606964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738600517712) (lf 7453340366678639755276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309867)) (node (node (lf 4228112411) (lf 85770363109404) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 981886981804605498) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 6494019608349008805910) (lf 1908841) (lf 1908841)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 85771235803164) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 126456722931776) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 7231754255613330292744) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 972878685722574886) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 136348502523956) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1008900880974135340) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189259) (lf 8559955859918876213260) (lf 52233044189259) (lf 52233044189259)) (lf 3178761)) (node (node (lf 1261056276323024916) (lf 9060728918) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691421857) (lf 1116994970222805046) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (lf 3408183)) (node (node (lf 123708011454621) (lf 9150449837458353291292) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564253893) (lf 8265123235300205346880) (lf 14564253893) (lf 14564253893)) (node (lf 16040681643) (lf 8191210135125922136086) (lf 16040681643) (lf 16040681643)) (lf 3457381))) (node (node (node (lf 1122313) (lf 442379) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 125358956118106) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 7969669054559328321544) (lf 1712209) (lf 1712209)) (node (lf 1693419988130267224) (lf 882806693846089776) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940557) (lf 123154631229494) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 5771804724) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 7305604284502109274124) (lf 122060489179290) (lf 122060489179290)) (lf 3211543)) (node (node (lf 18143888236565) (lf 125353386295396) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595545760) (lf 119852807929910) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678076773038304034852) (lf 7969732111551181389844) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506497)) (node (node (lf 11476983971) (lf 1008892086894460956) (lf 11476983971) (lf 11476983971)) (node (lf 14564335753) (lf 1008918475173527628) (lf 14564335753) (lf 14564335753)) (node (lf 1941677) (lf 7969714100451206758426) (lf 1941677) (lf 1941677)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 14630469684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 8486529214475047567450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047094321) (lf 7969732118148251156512) (lf 7047094321) (lf 7047094321))) (node (node (lf 95118293082253) (lf 1032203) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 837764092583657516) (lf 11879702695) (lf 11879702695)) (node (lf 14564352149) (lf 999900281473581064) (lf 14564352149) (lf 14564352149)) (node (lf 2105533) (lf 1044943977549987910) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 105562176667712) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 112155958018100) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373646) (lf 7453250294686092181516) (lf 123160269373646) (lf 123160269373646)) (lf 3195173)) (node (node (lf 103914654638221) (lf 7084324429206577840156) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931139) (lf 864793388808405050) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 7674566193072293806102) (lf 131407277777063) (lf 131407277777063)) (lf 3457357))) (node (node (node (lf 872488965) (lf 85765396856843) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 105565599039546) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697860) (lf 101165808181280) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111830139851395718072385586) (lf 855785095276511268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385035) (lf 3624304651) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 864785692227010604) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 6051198665889813790732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 8191327250706466537534) (lf 3252619) (lf 3252619))) (node (node (lf 10134634630) (lf 112159246762060) (lf 10134634630) (lf 10134634630)) (node (lf 105565935583406) (lf 1035951066443415604) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025179345) (lf 8191246158425383026700) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)) (node (node (lf 6375858207) (lf 981870486713974812) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1026922978078392378) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 828759098526138390) (lf 8121032805) (lf 8121032805)) (lf 3490139))) (node (node (node (lf 11074183301) (lf 1026906483658555403) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 123158993305676) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 5903624711100845686792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800679) (lf 7305766428382346068006) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 102263641554998) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 8412697176895033917484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 50033349713947) (lf 6493929530858903093260) (lf 50033349713947) (lf 50033349713947)) (lf 3178765)) (node (node (lf 85231410240267290920763402) (lf 1008926172627337306) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 981890277923356726) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 8559964871516177481748) (lf 15369789603) (lf 15369789603)) (lf 3391803)) (node (node (lf 123158188531868) (lf 8412634117704157593628) (lf 123158188531868) (lf 123158188531868)) (node (lf 15638077639) (lf 1026926276613275712) (lf 15638077639) (lf 15638077639)) (node (lf 130857723052202) (lf 7969885235038023893014) (lf 130857723052202) (lf 130857723052202)) (lf 3457383))) (node (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 125359358771296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292496) (lf 6493974564656153624584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303956185273) (lf 972878686393663536) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879587985) (lf 126452897726518) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957843482) (lf 126450682740788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869853) (lf 8559982881516640485388) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 51129237069845) (lf 94568469331996) (lf 51129237069845) (lf 51129237069845)) (node (lf 4765294659) (lf 8456421430) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 855785094202769428) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 15235113123) (lf 11543150636) (lf 15235113123) (lf 15235113123)) (node (lf 972891882010476680) (lf 1117004866230616140) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1957999) (lf 828755800259641370) (lf 1957999) (lf 1957999)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 119858310889516) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1035951066443415638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 936849887898239002) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 15033171979) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 8191075019440519381000) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315055288) (lf 891817192172601406) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1543675923) (lf 918836583665713163) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 1008908577555300404) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 7969714092754625363980) (lf 53332690034775) (lf 53332690034775)) (lf 3277083)) (node (node (lf 10478164982626875818004) (lf 112160655638556) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624713411) (lf 1026943867054456886) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070777794724) (lf 7674728321559367811092) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3227975))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1032244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 1026943868799320160) (lf 51132727140421) (lf 51132727140421)) (node (lf 958547) (lf 936849888300892192) (lf 958547) (lf 958547))) (node (node (lf 112711552835717) (lf 864785690750451723) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 1026915279751790636) (lf 16040452267) (lf 16040452267)) (node (lf 14094467220) (lf 7674728314962298044424) (lf 14094467220) (lf 14094467220)) (node (lf 14093884496544902529086) (lf 999913478834339920) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3557007381) (lf 105562176995392) (lf 3557007381) (lf 3557007381)) (node (lf 69823350956091) (lf 112158642372660) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 846763051944411276) (lf 864776894657495068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369543875) (lf 864793391492759610) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 6493992586751244533782) (lf 131407143297191) (lf 131407143297191)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 837755296490422283) (lf 2483134469) (lf 2483134469)) (node (lf 12550758563) (lf 136351925076026) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 972867687720615972) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 828755801064947750) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 9060401204) (lf 1187975) (lf 1187975)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120901719) (lf 7010429357724455305228) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 8560262136579375169606) (lf 3326211) (lf 3326211))) (node (node (lf 2214780937) (lf 123151745466379) (lf 2214780937) (lf 2214780937)) (node (lf 1581121) (lf 136347898544180) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 8781559983183671934988) (lf 141302345441441) (lf 141302345441441)) (lf 3375413)) (node (node (lf 35736342732817) (lf 7084387479601361141788) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736550504854511622) (lf 8265060184905422045248) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136355080093924) (lf 936849887629803542) (lf 136355080093924) (lf 136355080093924)) (lf 3408225))) (node (node (node (lf 188423) (lf 85770362912779) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 14630469718) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8191020976244990836744) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 8560262118987189125158) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 9060401206) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 9150593961442522431532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825607806998102042) (lf 7969669056758351577100) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326221)) (node (node (lf 120409073885339) (lf 119855223881739) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557105825) (lf 105561572507702) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859747) (lf 7674566191972782178324) (lf 1859747) (lf 1859747)) (lf 3277119)) (node (node (lf 2886000675) (lf 1116978477548617756) (lf 2886000675) (lf 2886000675)) (node (lf 14564335813) (lf 1117004865827684428) (lf 14564335813) (lf 14564335813)) (node (lf 893005) (lf 8191327228716233981974) (lf 893005) (lf 893005)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 125352782102614) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976881) (lf 8191246166121964421146) (lf 7449976881) (lf 7449976881))) (node (node (lf 42333143965709) (lf 15436144742) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154468903) (lf 16644030584) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 828753600028393480) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 1071961177267748926) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 981886979388424203) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 918839882200645684) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701911) (lf 6272640659568023879692) (lf 69825498701911) (lf 69825498701911)) (lf 3391773)) (node (node (lf 88521223397525) (lf 125354795368476) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 1035953265466703926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 8560262109091584475156) (lf 57731273252903) (lf 57731273252903)) (lf 3162443))) (node (node (node (lf 1335435) (lf 9060401163) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 704566) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1117019159881777254) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974931) (lf 7969885240535582031904) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 981879282806915083) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 7084387488397454164012) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7969930263337716285448) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018049) (lf 1044957171689521246) (lf 17249018049) (lf 17249018049))) (node (node (lf 85771907383428) (lf 981896874993221643) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956079) (lf 126450683002932) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332689952801) (lf 936849886958714892) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 4228128799) (lf 1026906483658752028) (lf 4228128799) (lf 4228128799)) (node (lf 1876165) (lf 1008908577555529786) (lf 1876165) (lf 1876165)) (node (lf 9076843046387410583718) (lf 7305658333195195957270) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 918820095219302428) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 119859653066816) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 891813892429758502) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 119856096297012) (lf 1695883) (lf 1695883)) (node (lf 3557187603) (lf 8412634126500250615852) (lf 3557187603) (lf 3557187603)) (node (lf 2040025) (lf 7674512144379207122956) (lf 2040025) (lf 2040025)) (lf 3514795)) (node (node (lf 5972959253) (lf 125353654517846) (lf 5972959253) (lf 5972959253)) (node (lf 175926222913568) (lf 1008908577555300406) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 6272568606372032331796) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506485)) (node (node (lf 87046201075363972919820304) (lf 864776896133988380) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503843527) (lf 1008911876090413120) (lf 15503843527) (lf 15503843527)) (node (lf 15906463915) (lf 1071957876451164182) (lf 15906463915) (lf 15906463915)) (lf 3375461))) (node (node (node (lf 1237127) (lf 425995) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 16643981398) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 828744803935240200) (lf 16040714439) (lf 16040714439)) (node (lf 13872496543863466164312) (lf 972878685991010346) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731940489) (lf 119852807667723) (lf 9731940489) (lf 9731940489)) (node (lf 2031801) (lf 102258474139700) (lf 2031801) (lf 2031801)) (node (lf 120410684874907) (lf 6493947545257412608012) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 981886983818403978) (lf 123154363039840) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 141300197630113) (lf 1026932871938015286) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304280644) (lf 6272631656766815633428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 11476967587) (lf 981870489130188828) (lf 11476967587) (lf 11476967587)) (node (lf 14564237449) (lf 981896877409255500) (lf 14564237449) (lf 14564237449)) (node (lf 7315497005) (lf 8781695096670051434518) (lf 7315497005) (lf 7315497005)) (lf 3539313)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 12885426228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198019) (lf 8412724223781565628506) (lf 13893198019) (lf 13893198019)) (node (lf 7315726417) (lf 8191327230915257237530) (lf 7315726417) (lf 7315726417))) (node (node (lf 81000834017446539126980612) (lf 16643981323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1008900880973856812) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 909835988728627270) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 102263037575179) (lf 12013723795) (lf 12013723795)) (node (lf 12685107373) (lf 1035933474257109044) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 828755799320117260) (lf 69825364418639) (lf 69825364418639)) (lf 3522845)) (node (node (lf 103914386186389) (lf 774704901304713244) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940561512599404548) (lf 126452293746742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608643271) (lf 6493974572352735019030) (lf 128108608643271) (lf 128108608643271)) (lf 3342667))) (node (node (node (lf 1597603) (lf 10470121500) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 15435874358) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 972859991139221526) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 7969759141945038684196) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 1116987274916986924) (lf 253969) (lf 253969)) (node (lf 4362477585) (lf 9150422824656682041388) (lf 4362477585) (lf 4362477585)) (node (lf 52232641372183) (lf 5534689831825006821388) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 8191246185913173721150) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 1026932871938015243) (lf 5838921751) (lf 5838921751)) (node (lf 96114251527134608856825886) (lf 1035947767908483124) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944728738600517664) (lf 8191210129628363997196) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375405)) (node (node (lf 6375596059) (lf 837755296490635292) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 9150593969139103825978) (lf 13758931077) (lf 13758931077)) (node (lf 7047274597) (lf 828755799991205910) (lf 7047274597) (lf 7047274597)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 981870486713761803) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 136352327729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837190414745734) (lf 136348770959412) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 29140480991253) (lf 1116987273641639980) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 8781316788803793485836) (lf 52233044189211) (lf 52233044189211)) (lf 3211529)) (node (node (lf 1269787) (lf 8456421387) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 102263037575222) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7674521155976508391444) (lf 15504023779) (lf 15504023779)) (lf 3424567)) (node (node (lf 123708011454609) (lf 864776898818342940) (lf 123708011454609) (lf 123708011454609)) (node (lf 15637995717) (lf 8486511185782886891584) (lf 15637995717) (lf 15637995717)) (node (lf 15235375275) (lf 7453367393773962166294) (lf 15235375275) (lf 15235375275)) (lf 3539301))) (node (node (node (lf 1188959098322862084) (lf 12482723851) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 126458467762266) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 8191029983444245594120) (lf 5436465229) (lf 5436465229)) (node (lf 136905775456441) (lf 891813893100847152) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 125351036895239) (lf 10805715081) (lf 10805715081)) (node (lf 34638576050203) (lf 119852807667764) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 7453178237092054122508) (lf 120410617757850) (lf 120410617757850)) (lf 3227927)) (node (node (lf 18143888236557) (lf 125352782102539) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595480224) (lf 123151745466422) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425509) (lf 828753600833699860) (lf 128108474425509) (lf 128108474425509)) (lf 3522881)) (node (node (lf 12013854883) (lf 9150611967044938924060) (lf 12013854883) (lf 12013854883)) (node (lf 15638077577) (lf 9150611993433217990732) (lf 15638077577) (lf 15638077577)) (node (lf 15906676941) (lf 828752501724708890) (lf 15906676941) (lf 15906676941)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 15033172020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 1657385143260479568) (lf 828753601639006240) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 112710479126669) (lf 94561490010123) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 864785690750533676) (lf 12819243183) (lf 12819243183)) (node (lf 14161584277) (lf 1071957875511640072) (lf 14161584277) (lf 14161584277)) (node (lf 1941693) (lf 1071965575314260038) (lf 1941693) (lf 1941693))) (node (node (lf 7748434236364146507923) (lf 105558888153099) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 981896874993221684) (lf 12684992669) (lf 12684992669)) (node (lf 15034212570) (lf 7969759128750899150860) (lf 15034212570) (lf 15034212570)) (lf 3227941)) (node (node (lf 103914386137229) (lf 9150359765465805717532) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 8265006138411358617658) (lf 1614019) (lf 1614019)) (node (lf 135805324288167) (lf 7969714098252183502870) (lf 135805324288167) (lf 135805324288167)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 85771235524636) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 112162668904506) (lf 11611234467) (lf 11611234467)) (node (lf 936861435992506508) (lf 936836691275677728) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 891813892295540772) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 9328574516) (lf 647199) (lf 647199)) (node (lf 864788446912544912) (lf 8043645201829859950636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038389123694614) (lf 6124985642184786214924) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260675) (lf 8560262132181328658494) (lf 3260675) (lf 3260675))) (node (node (lf 1237126) (lf 112158642372619) (lf 1237126) (lf 1237126)) (node (lf 12886466746) (lf 123153758814260) (lf 12886466746) (lf 12886466746)) (node (lf 123710025179297) (lf 8781541968785162420236) (lf 123710025179297) (lf 123710025179297)) (lf 3522861)) (node (node (lf 1318945) (lf 1008892084880850972) (lf 1318945) (lf 1318945)) (node (lf 47834057990211) (lf 1035930177333149754) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 7969786155846221561878) (lf 136904835916005) (lf 136904835916005)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 1026906486276390940) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 125358016593996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 6493920521460625080328) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 7969849215037097885734) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 102258474139659) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 8486484153190006341676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961290) (lf 7010438364923710062604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 1026940568519524363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744817) (lf 1008911876090232886) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892579) (lf 828747003763834900) (lf 1892579) (lf 1892579)) (lf 3440955)) (node (node (lf 123158188531856) (lf 9150503880653881835548) (lf 123158188531856) (lf 123158188531856)) (node (lf 14027382921) (lf 1035933475868033088) (lf 14027382921) (lf 14027382921)) (node (lf 129757540335786) (lf 8560181045397803286550) (lf 129757540335786) (lf 129757540335786)) (lf 3285391))) (node (node (node (lf 221195) (lf 1106006) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 126458870415456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448525) (lf 828750301493461000) (lf 14027448525) (lf 14027448525)) (node (lf 141303956054201) (lf 999900284157935664) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14027071633) (lf 136348502523958) (lf 14027071633) (lf 14027071633)) (node (lf 11585104749883086422042) (lf 136347495350324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321741) (lf 8781343810401557757964) (lf 6510321741) (lf 6510321741)) (lf 3490073)) (node (node (lf 18143888187405) (lf 10469408796) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1008926169741606966) (lf 5033730115) (lf 5033730115)) (node (lf 1062977070778040516) (lf 936849887495585812) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3227973)) (node (node (lf 8338730055520019054755) (lf 11543167020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874094915720) (lf 1008926169741606998) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8523735143) (lf 7010528444612839030810) (lf 8523735143) (lf 8523735143)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 123156845821996) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175202411205714526218) (lf 1117015860944044118) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407076245678) (lf 972878684917268506) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1400971) (lf 15301927012) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 15301853284) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 8560009900915381501960) (lf 15101206673) (lf 15101206673)) (node (lf 1121531562716496056) (lf 972881985465417790) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1812111379) (lf 918836587893719098) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 1035930175722176564) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 828752500785184780) (lf 53332690034767) (lf 53332690034767)) (lf 3293467)) (node (node (lf 10478164982626875817996) (lf 10469687324) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 1035951066443415606) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 8191246162823429537812) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 1335431) (lf 85770966892555) (lf 1335431) (lf 1335431)) (node (lf 126455045701766) (lf 12482723894) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1035951068054077536) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 972878685319921696) (lf 958515) (lf 958515))) (node (node (lf 112711552966797) (lf 918828887084204043) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 1035922479140749356) (lf 12819226791) (lf 12819226791)) (node (lf 14497120404) (lf 8191246156226359771144) (lf 14497120404) (lf 14497120404)) (node (lf 14093884496544902398014) (lf 999917876880851032) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3556941829) (lf 105561572507659) (lf 3556941829) (lf 3556941829)) (node (lf 35738356211759) (lf 119852807929908) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690051153) (lf 7969786150348663422988) (lf 53332690051153) (lf 53332690051153)) (lf 3309863)) (node (node (lf 846764701413179532) (lf 918820090991247388) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1679557) (lf 918836584336949306) (lf 1679557) (lf 1679557)) (node (lf 9076870068535266394310) (lf 828752501456273430) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753))) (node (node (node (lf 4630618117) (lf 837755301926486044) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 12483280954) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 999907976779907142) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 828759099599880230) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 5771788299) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 864785694911365164) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 7231790286609372577804) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 8560289163674697580624) (lf 3350935) (lf 3350935))) (node (node (lf 5972959255) (lf 123154631229526) (lf 5972959255) (lf 5972959255)) (node (lf 35738356162593) (lf 864793387331960886) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909264) (lf 8781650055176219508748) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391797)) (node (node (lf 53330676293661) (lf 8043618171436002656284) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 9150503900445091135552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960227) (lf 972878684648833046) (lf 16040960227) (lf 16040960227)) (lf 3440993))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 15033172054) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 8559955857719852957704) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 7969786166841337839658) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 5771804683) (lf 3288604689) (lf 3288604689)) (node (lf 1573049) (lf 1008900882987483180) (lf 1573049) (lf 1573049)) (node (lf 122610245066955) (lf 8781325796003048243212) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 120409073868947) (lf 119856096591962) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 112155958018102) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (lf 3309887)) (node (node (lf 6644097059) (lf 8265123215508996046876) (lf 6644097059) (lf 6644097059)) (node (lf 15638077637) (lf 112158642454604) (lf 15638077637) (lf 15638077637)) (node (lf 892973) (lf 8560262110191096102934) (lf 892973) (lf 892973)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 11543756844) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893214411) (lf 1117019159478976598) (lf 13893214411) (lf 13893214411)) (node (lf 7449944145) (lf 7674755346455666966554) (lf 7449944145) (lf 7449944145))) (node (node (lf 42334217805837) (lf 15435874315) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 94561624293420) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 828759097586614280) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 891820490707484740) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 981886982677020730) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 981890277923356724) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001951) (lf 828753600296828940) (lf 53332690001951) (lf 53332690001951)) (lf 3440925)) (node (node (lf 88521223397517) (lf 126454307012636) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1117018059967332406) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 6125012669280108625942) (lf 56631493189671) (lf 56631493189671)) (lf 3195211))) (node (node (node (lf 1597579) (lf 10469212167) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 14630469686) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 675614719150833672) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 8191327234213792120864) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 981879286095626284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 8043618180232095678508) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 8191327221019652587528) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 1071978769453793374) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 981896878281670732) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 136347495612468) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555735073) (lf 999900281742016524) (lf 53332555735073) (lf 53332555735073)) (lf 3244331)) (node (node (lf 6375612447) (lf 1035913683047710748) (lf 6375612447) (lf 6375612447)) (node (lf 1613957) (lf 1116994970223034426) (lf 1613957) (lf 1613957)) (node (lf 9076870068535266164902) (lf 7969741119849947774998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490135))) (node (node (node (lf 10000343173) (lf 85770967367708) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 123158187999296) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 5534653800828964536328) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 909828290939273254) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 123154631229492) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 7969660049559096819724) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 5972860937) (lf 126452897726550) (lf 5972860937) (lf 5972860937)) (node (lf 106115691421881) (lf 1026922976333217846) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214162190496) (lf 6493929535256949604372) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3522869)) (node (node (lf 106113677893777) (lf 8412580074508629049372) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 1026926274868330560) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878283) (lf 7305766419586253045782) (lf 16040878283) (lf 16040878283)) (lf 3391845))) (node (node (node (lf 1368199) (lf 1138740) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1032278) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 999900283755282474) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715085) (lf 119856096297014) (lf 10805715085) (lf 10805715085)) (node (lf 16644571321) (lf 105557411676212) (lf 16644571321) (lf 16644571321)) (node (lf 122060489244874) (lf 828747003226963980) (lf 122060489244874) (lf 122060489244874)) (lf 3293455)) (node (node (lf 981886983751221386) (lf 123153758814219) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7121298999747529801888) (lf 1117004865827602486) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 107598678076773038304280612) (lf 6493992585651732906004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 12013838499) (lf 8412724189696705167388) (lf 12013838499) (lf 12013838499)) (node (lf 15637979273) (lf 8412724216084984234060) (lf 15637979273) (lf 15637979273)) (node (lf 1941733) (lf 6125039693076896153626) (lf 1941733) (lf 1941733)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 13690830900) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 9150593986731289870426) (lf 14698537163) (lf 14698537163)) (node (lf 7315726385) (lf 8781650062872800903194) (lf 7315726385) (lf 7315726385))) (node (node (lf 81000834017453136398098442) (lf 16644137080) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1116987273641361452) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 936849886690279432) (lf 14698569875) (lf 14698569875)) (node (lf 1711434936395595868) (lf 972886383511928902) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14161207443) (lf 918839882200645639) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 1116998268757737524) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 7010528436916257636364) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178785)) (node (node (lf 88521223348365) (lf 774704901438930972) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 136347898544182) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608643239) (lf 828750302432985110) (lf 128108608643239) (lf 128108608643239)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 774704900767711243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 16643981366) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 765696606900404250) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 828759099465662500) (lf 811059) (lf 811059))) (node (node (lf 90119) (lf 94566456066059) (lf 90119) (lf 90119)) (node (lf 11215908654132681342992) (lf 837764097147093036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 5682263784414951669772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 8560181067388035842110) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 1026932874555457612) (lf 47832447049751) (lf 47832447049751)) (node (lf 96114251522628260181950494) (lf 119855223881780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600452128) (lf 7453367388276404027404) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391789)) (node (node (lf 4228112407) (lf 864776894657511452) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1008908579568877626) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 7969759134248457289750) (lf 66527500755045) (lf 66527500755045)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 981870490002604060) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 12885934144) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 7674476113383164837896) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 1044936279760633894) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 9060728884) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 94566456410156) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133398278171) (lf 6051207673089068548108) (lf 51133398278171) (lf 51133398278171)) (lf 3227913)) (node (node (lf 50031738724379) (lf 9329164374) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389089) (lf 918839882200645686) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876195) (lf 7969669061156398088212) (lf 1876195) (lf 1876195)) (lf 3522871)) (node (node (lf 105563922071696) (lf 8043699236229295472668) (lf 105563922071696) (lf 105563922071696)) (node (lf 13356277897) (lf 9150593972437638709312) (lf 13356277897) (lf 13356277897)) (node (lf 130857723248842) (lf 7674728322658879438870) (lf 130857723248842) (lf 130857723248842)) (lf 3359079))) (node (node (node (lf 79174032212100) (lf 12483387450) (lf 79174032212100) (lf 79174032212100)) (node (lf 6936768500368374268044) (lf 136354072559706) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 8559964864919107715080) (lf 6510223439) (lf 6510223439)) (node (lf 136905775325369) (lf 909828291610361904) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456905) (lf 125351036895243) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 123151745204276) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321755) (lf 7969687071156861091852) (lf 6510321755) (lf 6510321755)) (lf 3277079)) (node (node (lf 51129505521691) (lf 136348502573176) (lf 51129505521691) (lf 51129505521691)) (node (lf 9445602264933327044768) (lf 125351037157430) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307766132933) (lf 6494019607249497178132) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 15235080355) (lf 1026906485403975708) (lf 15235080355) (lf 15235080355)) (node (lf 15638143113) (lf 1026932873683042380) (lf 15638143113) (lf 15638143113)) (node (lf 15906676909) (lf 828753601236353050) (lf 15906676909) (lf 15906676909)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 15301640244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1026940570264436826) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385143260479536) (lf 828759099197227040) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 112711552868493) (lf 94567328546860) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 94563771793452) (lf 16040468655) (lf 16040468655)) (node (lf 14564237461) (lf 7969849198544423469064) (lf 14564237461) (lf 14564237461)) (node (lf 17181802684) (lf 999910180299456586) (lf 17181802684) (lf 17181802684))) (node (node (lf 1220629) (lf 981890277923356683) (lf 1220629) (lf 1220629)) (node (lf 864795044787617948) (lf 1008918473160097844) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123160269373646) (lf 8191120057635816423436) (lf 123160269373646) (lf 123160269373646)) (lf 3162407)) (node (node (lf 720662262378037388) (lf 774704906270769180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543875) (lf 8412580091001303466042) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 8191075027137100775446) (lf 128108608413863) (lf 128108608413863)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 85765531074567) (lf 2483101701) (lf 2483101701)) (node (lf 12550774955) (lf 123157785346106) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697804) (lf 972865488697360416) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023635) (lf 999900283352629284) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 102258474123275) (lf 647215) (lf 647215)) (node (lf 105564995961004) (lf 8265006130714777223212) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 8781695118660283990078) (lf 3285391) (lf 3285391))) (node (node (lf 2214780949) (lf 119855827861590) (lf 2214780949) (lf 2214780949)) (node (lf 105565935583406) (lf 1035953265466703924) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025113761) (lf 7969903243938975268876) (lf 123710025113761) (lf 123710025113761)) (lf 3178801)) (node (node (lf 6509830175) (lf 1026906483658768412) (lf 6509830175) (lf 6509830175)) (node (lf 12027664488512300269574) (lf 1116994970625966138) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257893) (lf 855785094336987158) (lf 15638257893) (lf 15638257893)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 126457528238156) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 828743704423596040) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 8560145025396877279270) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 102263909990454) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 981879285223211052) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 7231799293808627335180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 1026940571136852058) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744801) (lf 1026926274868150326) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007363) (lf 7969687075554907602964) (lf 15504007363) (lf 15504007363)) (lf 3506491)) (node (node (lf 1335331) (lf 918820094346887196) (lf 1335331) (lf 1335331)) (node (lf 15638143175) (lf 1116998269160849472) (lf 15638143175) (lf 15638143175)) (node (lf 130857051963562) (lf 8781541974282720559126) (lf 130857051963562) (lf 130857051963562)) (lf 3309935))) (node (node (node (lf 352267) (lf 1138774) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 136354475212896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 7305631303900850290696) (lf 123709085573325) (lf 123709085573325)) (node (lf 136904835801273) (lf 1044936280431722544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027202705) (lf 9060728886) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 8456159284) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321693) (lf 6272613637970259607564) (lf 6510321693) (lf 6510321693)) (lf 3162395)) (node (node (lf 51129505521685) (lf 10469425180) (lf 51129505521685) (lf 51129505521685)) (node (lf 5033746499) (lf 1026940568519524406) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070778040484) (lf 972878684514615316) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342661)) (node (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020744) (lf 1026940568519524438) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8523735119) (lf 7674611231267590848538) (lf 8523735119) (lf 8523735119)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p29552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352822c0ff2087118406a4077804e007c03b46c78d8e0252820c9b5065627127c0c13b003a3e0281fc29f058540f63508a8aa07701fc37a50398d7e1b4a361c06301021b0c80d47ed8fda1ddc3ba834ca06f1c043c1503586fe102a7d4cfa9018140ce1468f90a06303fc816502f8f061e3e404878ea05b021c14c80d48dcf018c06086e7100e1b4c03a8007043140ae078902980de0a6c06a5025836601f481250278192034c16050258212408e16f86f4a04300ec04a501f81920b0a80ec0e3089e1aea80dc44700c60dfc1e0501980c60f02375c0c10dd61b5c03a46f18de2030235dc0630d75405e37380c08433086410e47818f02201c3bc8392a02b19fc17547f1901e1fc431d5013864a289a808c2f506653ea67d4821e8ecb1f743b242bd84920af235bc01701821adc35a47338f7e1cca805c1b300fa402a3bec7f70ef9403e0f6827c8f171da43c5500d86aa0b0a1ccc7f70efa0e62792c1971e49402e199815b0ece1efc38346c78d8e0302804c05704d6401e0f682108dd31ba406050059fd60d32117c2f5045d400e27b848d0a0a137a800c50518491fa603787e89fff0a7419f4ffd80fe08ba7f1c64b1fc53fee19283489ff30eb42be4ff7903a1d6e407875a9feb1f743984ff380d6013c7c04ff181f60b0a7f7c7a90ed21b92371c7330f7e1b8a7f6c29b05853fae3fe876e84470a6c1114fe98cde3f9e34b87fb101e20327f2c3b30b053e660368f988fd30a6c3f447c78f8e14d27f1c6530cdd3f8640e87b5901e1ed23fec7ff0ff91bbe37780c09e43193c16582d88e571cac79082b69ec30d243accf610eb11a9e32e850d0d4d3f7e16582d69fbb16dc7764fdb859e0cbc17c4f8f81de3e3a40cc81b10323dba7ecc46301a93f5e237851e9fab07ac1084fc78c9e3f1a7e9c06d02753f1e1658fc69fa308c47e7c0c10d6e1cb27e6c8070e553f2e0f2859104413f263fb87228daf1fdc36b413d80da04f237ac06501821bd409c4fc785ae3d3c17c4fc590361d627e1c0fd0a8607727e0c64f05ae3db433746dd90121b727dfc6d10d4d3ef676d87cc9f2b18ec7ca87cc9f6b01fc03381e51f6a08c43908fbb90121cb27d4cfa90e453e9e0e983788e4f019c7da471f835205d406080930d8f1b9c40386da8d871e2c06086c70de11ace38f87270d661b0c36987891f4d1e1637580c08d77030437386eb0d661aec36987851f4f3e9c03a4fb98fee1e127dbc7270f7e1e227dac1e504393ece0cb81d69f630dfc25a83c69f5f024415b86dd1f5b20243a04fab8112117406a46f58dea3ea63fb86ea9f4f00241e04f8f8106065c7c74fa5854e3e8e03782229f431f743824f9f87de0fdc2504f979f2e1c7a7cec8070e3d1c0640487008f27119c29146bf900e1e0235bc8090dd1002e0ae87010e0a1adc35f86e90f260304005840482db02140b64f9b81da01da7ccc10b02751bde37b87dd0e493e5e40386d29f2b206c3f74f938d861c9a10cc72701821b0c37742138426007c10c416f810a05ba7c8c1e5043505be089816e8e7f0adc060873f100e1b9a7c7c05501513e3606383429f1701bc15387e983d6088a365c6cb0fd13e2632b8ad69f0f3b743364f85804200d41084f838d4a1b4640c86d11017202c34b4f8181ea01da7bfc3ad09413df6239843a9dbf02140b747578ca63b7a367c6cf0ead3d3e7a787589ef707d40fb86489e7b0c6c79e4f79899a3dde2e086809eeb13fc0e185349ee702742214f7182ae06127b7c6531ea13db63fd8747901e1d1a7b5c48f1ed30e9c25046c98ffa1b247b3c76f06913d9615683489ec7123c2514f558d2e14dc7aa880c9e233c4401b4f618da21daa7afc65f0d4d3d760e5834a9eb70d2c1718f598ed61d4640d87509eaf034c2904f55901e1f127a9c1c706953d4634586a68e931d241a586c90edd3d3e40d87449e9b0b64789c6971e261d22338c64b0ce11fce09a82e28f671fcc31d46fd8f66206c38546cd8d9a1bf27a5c7bb0f961d7a7a4c81b0f653d1e3d9881b0ff13d160e9854e9e871b243aa82e28f57206c3d54f418e1e3cfe3ff87489e7b073c04e81a29e7719942618f39826a12e279bc2a3048d3cd62fa83b308753cce26586ab0d013cc62f8841308753cbe34586a30c3a206440d87e29e5b14cc3e3c7fd0ffe1f1a795c65f06560b82794c1ef03da0c3a793c06b01ee01da77fc3891dfd3c96085812c9e471aac3444f21900e1cfa78fc315061d3c7618c869e9e3703240ec47878f0e3c663ee86f69e2f033406880369e2b1a5c3e88f138ffe2042788c1ef03e21922787c46f01a9361e6c58d59095e361a786c6670d0d3c2e07a8f0980d601da783c4cf0d113c1607d8f0386ce0b0a780c29f0c0d3bfe044846508353bf6357869e886302241c2843108ba106a77dc69706922034407876c9df3196426386709def17e477ac31d0d3d3bce18d869e9de3137434b87b31036202a777c1f3048d3bb6325866f0ade3bae3fd87cf901e1f3a774c6970e761fac4094ee78bf21a7a772c05d034d3b8e2d2822a9dc313dc26f4edf8cde1a9476ec7f91db7206c40c4ed98c96195c26286709daf046c0b54ed58c9619643384ed38922124c01b4ed18bce0acc3114ecf8d1e0b3c19182f6845707cc150822a9d9b13dc3468505091a1372214c5e509fa10a212ec2b30bce0972336c64b0cd9) (ReplayFast.packedGroup 6 0x3fae7f5834aa1ff074406a50fd8566097a87dc3150d3d43e62648f7ea1ef16ec33650f5847e1762879c7bb09c543c634b86290ce143be40582cb1f8a0bf2876c3130d3d43ae7f3866ca1d308fc18447b98f361ee2873c2cb05f9438e040807b21c543967f38670a1c711e421550e180fa01ec86fc1c7030d437680187b721b71ff433842ff859e0cbc17f50d985460c141a150d780ce1e247dc8f930f0a003c10e50d5810603bc06a50d3803a0842868cf3d0636035404181a2a19f016405550cd80b6085a865c37f20730f0481c8074a19303f4821478780ca12d440787870271431e02090c581c601d2861c55d0bad430614483470dde1d8c19950bf82263f4a85ec5f908811b8e14681e50dc542ee06f8047084e0252843c5ef210d42c60b4816d023613ba7d9c0fb21623eca85cc0ff05813eb62b28faca16f134428d45a388c214822d0c5a10b46192285ac4d10a4542ce24784f4a1633e3c13890ac9f9f01fc14782f51f9d3e5e7cb821ca15f016425350ad86da0d9434f50ab81fe0b0a854c44b0f19429e018812c86c30d8434f50a58be21772851c5f11de5428600e8f08a13f155c2be509d89ee1e7a84dc29f058142662a98570a12f0d6c84ac29d1fe1056e17a81b302b5411614e9044a127181c848c55d0bb9423e298847aa11b0dec1df508b88de41a2844c46b079d3c3e1558f0ea10f155c2ee50858aba16b280cc24f2031420e16582f6a103109c049507f85ae1d1c3b68348a0fb13d4291507b818e0cfa139c27504e61a7a83ccfc510150d661ac869ea0ef1e3437886d30f1601d400483bea0eb17c40f850738ef610741ca5071843a1c84837c77b072d41b625a81389e533ca4108506b82e204b2834c2ab0c0d0e0e1c183cea0cf0bcc19d50658d3e17d410950638b0e0f3a830c6d700e9417e3628744a0bb0144784505b8b1a41661bd83c0a0af17cc13c427b88da035213bc27b0d3a09da0f8c21103e21772823c5e30f9540d6155833ea04b17c434f50219e2a15c231dc7af0c7510de0798437015940762f9827ca03301140f186e381221b8c118472b80fe092c0f1872aa02f1a5c3ba834a9fb706d43c64fcb85560d027e3c04f1e113efe40687c90a653ede1438fb581ba011412a8fa89f631e744064efd80aa065c77e4faf9f6e0f02005c08100151cae142872a9f5301ec7d746c780f61b1a10cc06704313d7e0338fa89dc31a2c7df471f81b61c7a40dc08120391b0e22786c28d6701a4359472380ce1c8a117c07f045d205e072847a902b020481a481385264092408c0691f95203e2288fb08eaf1a2c3ab480980e2411a403c44920311ffe03d90208fef0a347da47f58d1e3f1a3f5c68f1fb51f8602d82108fbf1a2c7af407580c601d2272c68d09c9138634684e089bb1a3426e45718c9a15c20adc07d02b5086e033821a812b01ec04a423180fe08c20aec07d02b9057e03e815e878701a41e143c180d20f02048c07b0121101e0408406877f01a41df43c780d20f1a1e2c069078908860338220843b019c10e421f80ce087a09cc06502711016040840488130204204409380f6024a04bc07b012d10a623c842885b7193c16d42d98c9e0b6216ec64f05b90b5e32782d6846b01fc11a440b8102102a337c64b0cdd1a8e34586a285ef1a3c17b44e38d1a138a26fc68d09bd1f763468ee085ff1a3c17f42fd8d1e0bf217dc68f05f50be634782f88ce7192c33946a58d161a92354c68b0d5108ce03f82328ae719342b9456d8c9a15b22b7c64d0add1ece3ff87b28f5b1ffc3d647558ffe1d523e8c7ff0fa11f2e40787f48f33203c3cc4737901e1cda386c80f0e191ae63fb86b88e3b1fdc38e478d900e405a3bbc8070f191dd63bb87748ec31ddc3b0474f8eee1d3a39ec7770e791c563bb87148f931f2c3e447bb8f961eea3d7c7cb0f5d1e763e5879c8e271f2c389445b8fd6116a3edc7eb0fb51e6e3f5879a8fa71fac3e946c590361b123ebc81b0fad1da63b487e08f831da43e047a98ed21ea23bfc7690efd1efe3df87de8e331f7438c46b590121ad23bdc8090ef51c6e404871a8d2f205c34b480d902a1a5a3fac80d0d2d1fbe40986968f3f204434b463b8fea18ea362c7ef0c75116e3cf845a802f1b1400b46c18d82005a35ec6bd002d1ae635c80168d6b1ad400b505585ea06cc1478332a067019c819422380de088a7efc64f1fbd400e34690028d4f1a2c3534f798cce3de279bc0871e6d106e044841a8163020c05840ad810602b2771c06f1dc5089e0378226844b01bc112422980de08a2123c087048d3bbe0438eee8157020c05540a9810602a2057c083015d3b5e0428ed682d702140b54169810a05a2115c06f04551cae3958230a0a717d434f50118ab20e327d6c563006d1cee3f5873a9dfb03bc04180ab0152075c77e85f9063209e277ec0ef010602ac05481d903ae17e41398efc9f0301b47c0472d9f5a1cb2773c6af06323b9a7fac53d03b50f3e03883ce9f2314f429047679e361482382cff50e091d8e3df876686ef0a4c03381b320220ddc7c84723852606cc17a8f91066e0dde39187f70ec50dbe1bb869b06dd41462868ad08f2b1da43ca46ff900e1bfa827c0f1058504ee037813aa09b03242914fcf9f9e08d2825c0511e4d1bb623585b081831bb40604f9b809a01ac7cd504980a23c2a823c0ff08be)) (q (ReplayFast.packedGroup 6 0x20e443f88b1107a47244ad84c92392213470384c5128521368e48321128647343fc8ed8907b472442b883d21ee1964325868f0112021c2f8884d09f21f2c3fd866f0b76357241ed1c910ae43dc32c8089010620f48e884f9109a11041c783b310ba478e1028eeaa3a343dc16786590c961a3c34b87cb0e9e1fec7ef82d923c219c433781ff023e217425f85b30946190c2bf48df8906153a467cedb0d4922c648788f30cb2243c18d80890106021c04281a5023e233c790874f100a421c8e8487f907222c446f887ea3c308147ef50f78112021c87b48dfa392192c3478089010e237c42b84f71df21fec3e590f78bd63576843885c91bf4724325868f0106021418d81a5023e357427b88df0f961fec77c48df8112020c2f085ed23c2237a6aec64b119a478c77c487f8a4a210c18d887e916320e4325868f09fe22c447c880b23923d244778157200623a2458c8390c9613fc34788b10bd61f2c3fd86970ec20b3c8e48d5d05f2055c76a84c1128535768e488390c9613fc34788b10bd61f2c3fd86591aba055c87b4d5da39220e432584ff0d1e22c42f587cb0ff619646ae90f79286130487b4d5d865e20e427f864b0d1e22c42f5880b1e92400c4ab494d8c0e177a458c65909fe192c3478089010e179c3e587fb0ce21304843894c915f17ec352489f9ac635740ba8cc29073228c42391c3239222bc042889f1072055c6c881351155227e3258083010a0c6c48781a51162047c77c889f23c71fec3a38f20a3c30e9c22051df85b247763a788050ce1476e8e488eea3b3140427d892ea37b020c043827d04ee17dc8de51d7899212828eac56f23a71f4c3a551d18cde16ec76c894ca39f0b2409282d8a38f0b2416c5149810602140d2490f8636020c042890e90ff1a3c32588f9117a23cc43f8f210e9e1a5c8e484f711dd424e8e4812511993c4e325832f0ead354e7898fde9a9b424c2ed4d49819a0224042852109e524de3fd87471fbd211e42382ec921f074c0d148df8112021c2f58936908f1ab4423831b238a074c46f886f063647140e986ad010602148e4869f034a047c2f082c90c9e0b643a78f3f121e1a3434b84f909ee17c4499490f8bc2193c487895b0d1e1e7c27e85f1125d237e46f88bd11e6193c165887f05b21d3c34791c90d3e23bc2f091c690ff020c042811f0349211e4238835024a21ba423c02b003604b48e18087010a21fc4218847107a0b3c16c87450ea2214c16791ce90ff21dc6a6802b003604b48e18083010e02146a4813510fd3536015801b025a030c78491c30106021c04288df117a352416582d90e9a1c4c6a684fb09fe23bc8a388f29a9b35346a981c3028a23cc2658c629aa706140ab914911dd353625f81471ec606140ab88ee9a9335346a483571aa5473e33281351a9a0b8a6a4cd49196a05d46a54d4d9a9a0bd46a451cd859e1d447e282f902ae250c3f9c6650fe5472e4b091c98112021485951c789ee1a5a8e2c083010a068a8e1c02b1fa5470641187c90a6d41e63f786cb0c3930de3478087010a0bf461b9078a37f1fbc3e9856ca197113c86551bd803600b410b51b185c646c433746218fde1b2c3104937a10e24da8ddc68f0f9546ce32c91b29e873d0c40f51b98bca20328dbd1b105c546d63a791aaa3670b8c33891b18d9e201247cc089010e17ac47c4e6d85963d3247cd08711f1381e04380851c0e39b417a8e86a35f1a343e551ad8f9e1f2c318856ea35720143374d0582f234128d2c29b2349096e02c80ac83f7193c3a387cb04b60b720fcc1f903f619228d4c7b50f8a14d28d3c07f050a1bba8d2c1eb0449468e227837f078e40be817840aa34303fc244519f88a60dfc2c883c6a33b0a4c0dd8784a33703c413380aca333196c352519781f603528afc29904ca3b2e0f682469d8b178c8af481990321fe2732cecb1cca16447624eeb8b7615cc775866ea32b108420f8cc6a3270acc77d51918c3e463e3658800a31b333c0a48cb4a3173f8426f51898bbe17c420d51878d560b9c342518581fa03bc6664ddf9bba377c2c58daca307136420251818b4a08928bfc7c9101945f604382a301a945ee2f885d8a2f3046476f46b58d6a1b5204fc2bb063217e404f827c8e5b0a1415b872d1ff945de14281e3049608c28bac4570b120f028b9c305222145c61828f36a2df0c841168308858b09c407880ac857f0b1406382bea2db3cfc3b7516b865e3b5476e8f50a2d3029c0d35167944645962dd8a1ea2c70a741a1516186f241142a7515f8aa615ba8aec53522b71f2441151598d5a1a7a8abc10d02d145561d384a6a2a7178c40551518c8615f28a7c23f19d545361518340a297123c2505149899a3d8a8a3c4cb1ec545162378606a28703cc2445141863a44fe2f9869ea27b193c3f7513b81e602b289cc2c90e9e0b5a89bc4f70a6944d626484a289cb14442725133891e1292898c32505f544be2f2879ea25b0eb4253512b85920cac17151298eba3cfc7905127847e3c7a892c09f087d448e2ab85d6a243074c1b9511f882613ba88ec7c50a65446e1c784a0a233059427851178c1e1a8a270c50909c1445631c82fca227194c338511185460cfa3bdc77b0f45443e3fd8670a21b072c29c510b88f21794215510982561292883c55b0ab200da870c4ff21c1441624784eea2070594880c48f09e1) (ReplayFast.packedGroup 6 0x15360e9854ca4ff07ac7d1527d9dd2097a93dc69924ed49e676d8796a4ef128431f8684a4eb128431f8680a4e70a6c11452718062007410b526f83d6089a936c41b210d49ae2f1856ca4d319142d652678aae17bc2bf5189a312176287bc0e31ab90f0e1bd83c29be703cc0574d5da07243da682c1e51ab933de67b8d051be513a633086570cba30b208dc11b09d1499603580ed1e1d498e0f08293043508560f682149ee313ec7b852618ac200da7c3c6531f0e1a8a92fc37d083e101292ec34306820c4c18744ed823613b476f525b88ce13ac28f52598be2158c20885d6a4af25ec4c6820512f9495611f82788f0318f43218f7b053608923bdc05901510e4e213804708920dec1c9878121190e4e213804701be130c1c9877b08f51ade03e810903621ada929c1d912c2075a83ac5e90ad925c632a855312e219ba38ec59120e9082e36f871d041549463518edd0ce1493e0f091c2a2ff45fc29c524d8a7642da925c4eb02d533de0be817319ed49263e48772a48f047c253524585660d32921c19b0d3d49060be80db012548fe1c79132a47b18fc251523b8afa3ece32184a49dfb3ecc7c7826d1df9025612a8094a47315542be5237900219ca1b4c78f080d0d861b483608b2717f42c952358bfa0cac8cc52338e9e0b72918c6570ce148be3378f6d05b148b60f28218a45717ac10282dd2453474c2b94727851a1c9a913c2b310f1489640c8fe28e831c6c3a04caba36a471a62bccab0846315a911c0d10a4547768ee8f20a44318bc16c521f8e8e471a38fc07d0e3d48763c78720a437154c2b645af8e8e0b722d5c5af0c7a16aa90cc0c503b937be0d58deea42f194c35152158826175a909c5f9014e110a908c3251edd483e18b833ea41b0dfc202520b8ff648263a382d6a40f08142f58572a07300540039038a3cf0c5c8f3520589ee3b82901c5e3109941fe164907ea4033b148ffd1d305ad47f61bd8392991736a464581451c3547e63468f94a3b747dc266806d23f2476c6f251fb828a38ba8fcc87d194f130c4414c7580e201b40358caf18ea12bc65351f781a214828facc99028e31b28f9c13f18d9358e6b18145029635426b1cd630282365a638c2210dee04e2630cc71027e3182642c1451c513196036806b18ea321409f8c649b03326c6e481411b014216038806f0cce42128f8c0711d3147be2fe86a2a3db0cac3ef91eb869247a63ba8824a2d30c748b451e782ca06828e8d1d11e7535560a2814b1aa9479606780c50585478e0a28e22a3b721f409a8870a3b301c403785550b5947463d587c2a39b007c7d151c3850e086287bc6b304393d6e0d881b31eb53d667ac834aa127190c32381fca123078483ac2950439418623d90610f493fe606481dc9fab0a8413482c09f2f10d478ec385083513a62748ede9c0f0c5c34f4dfb89b2057a6fac1b1021204e26ebc06503721bba6dcc0c501860e1402e80369b2313ac77f4d5d851a08826a9c1171fa534be0db813899c70ee402d858299bf072c7f586729873221c102886a986f01bc112802d01a925c63fd87cf0ad91bf637e818692cf195433649618d5e3c724afc4cd1ed1255e329866c928f1a744a1c1a30342015405648f988261102429c55510a523ce2ab82390bb123be27b850909b923a627e8fb10851238e18e85f9014e09f21d8c39f076200da466c32b069522f60448087212122ae3278d5290ff21fc12983190112020c04390870be61774445827d04fe176c2a885e3055a07fc2fd861f0ade1f9e3e887e690ff211c2d988ab117a21fc4668896917b22ac45e88cd8b72224245ec861112d22ae4558667112e22d604480870b76421c44548ab8b66094c45a85bb1156222a45ac8470b6621fc44b48ab8bee15547fc487f8d5a1a0a43bc79f1e7e0b5a1fec3ad07f9215e7cb807484a7094c43b48398f5612e2129c84710721abc129885710c303340658089010e18f4333894c90af132c34242539072243c1298847116a218442b8089010617c4241843e90af020c0428939011e47244b0815719dd214e2df857c9073211c41c887f10a60c6c0668083010e02148e481a31156146c6978e091cde0bd41268e8906b639f2429c87f1072211c8e48853019a02144a1851b10ad21fe8e488391286251c2848956907320e4281887f1163022404284f29147228c671841f19bd228e21084231bad20e641c88472386033406583430a42021c0428e091d120bd409a8db890ff21fc4ad850d12cd21fe282851112e1217609a8dc890af055c704483d805a3e8a41cc83923b623cc45188f90d1e020c04284f7107a210c18d81a311d206f428288bd0986193c426d17f0a6920f60ab88f309ee134445188f90d1e0334042851b11d2400c28287bb1872203241cc84723b6243c4218157107a228a129c847107221fc4588253108647244778157107b0224041801b010e02146fd8cef011e093c47190751be9094e8e18847107221fc4588659107a213412985e723922334044808310ae4764220838f0766478c4af48578c961a3c34b874f21263c82129c64b0196020c043802d010a13ec0ab82cf0d1e37ec6778d9104a61a5c3b082f905be3e8c6fb484d907221fc8e18847116220f4167864b0d1e020c00d80850bc2213427d81570d2e30dc6778d910ec2093c17c8df505be3f546fb484d908e))) (q (q (ReplayFast.packedGroup 6 0x14348f753cba1e24f2602c81a4a78f12342828f3aa78b4eac27a514d861e453418553c38566187a9e0ca07277f0acc52753bd8f96207435146a98f9620743544967a6f6463c4b353bb85923d322aac5550b014ee616482e29e5b3cb433850f18342069407780aca1cb43c43a782d70c6618bc87253b785661b229dac65f0d494ece164865905c11036230840d08754ec6042802327414ebe9cc8308a23b13dc88e53ad8ca6304288ed0030a0a44729d5c4670a414546250869922a14ea69d48b370a0a2cc29d4c50d0a122c9a9d3c4c7098a2ca29d2c31727253f9e3258fe6a74713f427b8b1ca7430c2c186808727314e7e2618ad4a73b0214043830ca737030c0ee91c4a7330b441698036a52713f494953978ce24e5632c865716b13d363278f4ca72706840d280ef03b943c640290f0a72313f427b8b68a71f0e3401b4fbf88f213f47df538d8ca6477a9c5c5bd0d0d4e2628684c125e2485a9c3c1cf06e94e162fe8f2ea70712fc25352e3891618e49715381858e0b5a24cc63f09321a028f5d1eb0d494dfe4028ed8a6fb122c250537b8bfa16e430e43a98bea0ea29bcc5f51c0d4dde96d832b23d53e1e28684c11f0d4b8e97184a4a6eb2df427c8b6aa413482440e537382aa138a9b8c25d0e761dc41a4536f8cb24bea9b6c7cb26d71db41a65357838e4d5c0c5442b88f2023c21553698a1a3dd29b3c25505b94d9610285bb0ca64d729b1c1c310994d863db87ad1e754d7e3d687b6a57b4af4314863323bd4d767f1935b9dda1fec31b9208a3ff18bc8ff535980aa02a20c2c1c303094d5e327870f0e2a3cfc34b93558c660b629a6c5eb26994d4e24684dc97ff14245ff4beb89fa13dc5f5535186561a9a9a7c205140d1d2609281c10e914d361029138a697081450653498a22142460349eb93d6305c27d89f093d713dc27f89eaa68f2c7c27c8b328757028c1d55345832612929a1d343135613ec599534389ee13fc4d452bd8c964af29a0c64b21c92f0e5e18bc509f22f4a5e1c4f709fa2f0a99fc20514094cf627b89889823195432b8c10a50b1d1c94250eb8c9643aa99dc64506114ce63e38670a57b4bec3cf862f257947568ea82dca66f039c9274bf397e613f427f89daa66b14044c54bf397de14044f749df93be2fcc28089f293bf13f427f89dea667309427e8bf6a663071c466532fa65e2c7c28089aaa65f13f427f89a6a65b2c8428089aca657123c994c05f00b6129289cc64f22711b26364866e92af3cb44ab507f865641fa993c5eb0f954c9610289fea6431d3c990510f85921fc488753238a22300a990c62f05ad2b5e555813515ad4c7e07780a890ef193c43b531d8592495c16b531b8a1a1a8a7eec5530caa3f7298cc2c90cc61b1298bc65515f53d961908f64a62b474c16e520ba4163b52989c6630c9a16dc7f452fd8caa4bf2988c5fb25b54c3e102930d85920b5a919d2330d2d4c2e047842ca27344e434b530988d20352983c63f09e14c167748260a607015c05552ff85924bfa16dd1d305b54c0615682788e930cac3a452ff83fe0b5a97ec5b70cdd4bee32790e4a5f30fe402983fea5ef05ac78f4f159e2a15ba905c2c9241516be2d78670a5eb022476984a109460e140948036a5e719742888ee0a5e3456c299529f811200dc096929e97ff14345ff52ef876a442286dc65321b54bb618c9158a5d7192c3268b40a5d30c8c96152e786564b0a953c657254d4926924834ca23b1ed488e52d58bc64b52972c0311dbd4b8e08f82d8a5c3121406a52df8d561a7a802d0050ce14b7631c82d6a5b7197c19586a49cdb1a3c3278e6c9edb3c847b68fe2a5b316e48f792bfa57e207a4b3c5b912cd0ea61d488528e931d248e352d78b76187a95dc68b25754b562dd8fe6a4431f2c3cf87fb1e7e488433752d3838e062a968c5530b6a178c8df52398b7a48e28f7c65b23dd16be2d787faa59f45b41a647c39e921f0a966c021042d4b2e2dd8eeca5930aec1404f4fa1ce3d3c7ef4819903219c22d4c5c10b514b1e02f844287570eac22152c58e9e471a961cfeb1da90ede1db92c1841e160a95fc7fd1fc54af679f82d8a33317f48cc52bb8f961fec7f152b98b1a3e1a955c5b909824aaa95bc3250fe94ad62f18696a5670a6416152b187e20f642d54ff79fee1a92957c5fd1e2543be34790eea55b1a2c32990e49fcf3f9c33952ab8bfa14347c352a98ca6196457f52a789824392900c5b524014186072906099bf131c66f516b8cbe45aa7e7c1b31f9d3ea606e8fa892e316dc4b845938cb6164a8cec06723391e1e0dc87868d87039436152658106499292ac5f324a9025602280949bf706d46fd508181be4202952c29d232d139624684e489c313dc27050e38bca438a117c28f045d2056227881490230a44408480f80d2203a3abc64b0ead497e223925ea483010c9204f05853e3c12479c5f311e53b162da8ec4a3030aa48c052a386561f7a3ffc0d90ffd3c1e3558f069df3192c77c51238bde448a3c0c5970f013bbe1508eeea54313dc27e892ca53f0e14252529d8b22357294dc16509e54a662788647061d4a5e03e807f21cd4a5623782a501a94a4e23c8532830f07040c35291823e1292947c68b0fdd4a36345868d12c94a2e327868f0fdd4a261028260a50f17cc2f788b2a50b047c16e52838992151a940c7fd0cdd) (ReplayFast.packedGroup 6 0x514aa37c8830a1a51a4260886b0c7e48c43fd874728de25ce489868f1e42047c25283a7075a24ec4b984fd0bd24a9aa37d4691106130491887fb0e8e14344b6850310d618fc88c8863024a471c47f46cd898248c440186cd0ff61d1ca37811f024a129443183a7075a446449d8973122613f42f4868f254d51be0a98f210386244c88c8862a573164495c47d190320b7c3e89230a8db01b416f8dc8a8d7143446b496d910625b42868509127d51a6441889323b621f4a33c50d113151964bb850d12a1518e472850d11fd463e8c7866ea8c3050409f8c868d8b1d1c34782cb25c61b12a2fcc8d0b223252a2ec3eb09491ad635a8074a8b70b3c19182e0a1d30c5487454598bee3ecc2c1536ba1ea08fc99d50f58be643d29b3c3ad10a542f605390bc8a9b1abc2a643b78bf20eda7f2c5f51fc9495618a9254812b037404a48f98be223e2871c4fd21c52ece3458bb2a5d7193c97552038c9a480a7adc1a91eb543060d690c09f5f16447d7871ca59f07ec9b34259a59e3c820fdc69104b207ec9b553678f961e7c3b68f3f26ce0d32993c64d264d456e299915b1ea146b632691ac85730aec15c80d4a8af13e43cf4f7181fa3f627a0cf711e823c827f5cfeb0cdd51561659453824a477aa28c29f232d45b68b6942ea89f071c27f85349aff35fc64c81411b8d513628487dea593026c964544b9dde16c2a24c08301121102a23c63f0c8204729d8c31701960d049d853a381da02b29a3d3a3268d51162ac83a50af9510e0a5813f18d513a632984e8a8830c6c0e981a6a87f13f4953543d891e124c76f5401a80200daa1dc0c703b950c6a188bdea87300dc0b093a0a73f140c7a851f3a73e2b926b1cd6318fa47cc62f543785965022a1ac24b06912ece346868f176550ce1d28491094938ee3508e3aa5cb08b48414e67810a021c1874e358d36069a693d2e5048d320e0448c829a17342c7338d27049e38e2685cd0b0496095468e4d0b9a16093471a542986560c9454d5409864a0be29edc5a309e530460b18c10a1a70a6414f85d88aff155c2bf942900be15f2840c047210138c632281ef27b537ae01890d299070e1401b4c639906359c63181451aad320e60b8c730296367260bc13f0282320a1c5c38b083530069a48c010a1a305a274c4e9281132ce7188cb3028a37aa895c65f225550c65df8323172d50be192834aa80304a40b093a4a36f194c8db911296c750045b1542d976a14345d754279472291c1918a56a027509c8098a28a857045c32454298aae1774803857e886f016421b542786560cbc51d5425855208929ecc65327b14946329925096c72e8c1978b6292db25b44b1850512a5508e51785091461508676980370252128aa0fc50323b13fde053843e85f70c947fb82faa1df193c877541d864a0cac5a4541b8a1a1424532540186560c945a9410f821e044432453798ca650029a2c32523314afe27c92f2a42f026c0d14c11892e13c233cc66f1fc63042014c31d0aae17cc11f85d9005219e40b28fcb061919e695f80290aae17cc11f85d90bba11a490b841b07160e142be831d0d3e1ac433c84a0a57f485c2f98557047e17742ec846908360e141c591d6a42f00a42ab85f3047e177404485d9063a029c1db88e3082209fc14f820d0586031407d803702c2068a8fbc48d09c5476695f92168053155c2f9823f0bb21774044941923ee00a411f85570be617742ec8469282e4de43208089076e238c20893991e0216fc8ec4029847e155c2f985dd0bb211a4a0b93790c8e0c74044841b00520e1494c830d01aa0ae49a2827ca5330ce406a51f7a82e0c740b29299061a47dc78754198be625829bcc089063a3c7c184816506720354014841b26f20d744715417863a026c15d827ca82b015c05651d5840a475297cc5bb06561d5a914d22905ad0ffe1ff92f91e114d76102935ca827059427a54118c7e1282a07ce7b1d46184c755540d8922502e1d084a0a813196c6075407818e0d0279cc5111e71501614e8340a8070cac1a44f39891a3ce296ec74f25b94f469e8880aa803197432f8b78a7ff47a43524f778cce1aac2678f76a3171974288848d23161a8a9fec6ab099e237a9fdcf951d89300e2628c02a4c30b24930936ea54f192c953516fa2de0d22930c4bf24c2128a9fcc3212365498608f8f4ca3ff47fc2b7455f8abe49829fbc38f26f94fd61d084a4a46f4fa480148198ca6206286dd2370add20e635390db103d1f4641c87f88a5f0acc768852f069915c63e88f3f05ba0b5c08f86370ae2129286ec4c121b91ece164865f0f654fce0e590169fdf3fbc23d53b78b764eda91bc7d3246d443e32c910ea5ab193496a48cfa70e03523f1c8cf0fc54fc652d84f914e14fbe05181a6a7db1f4476253eb840a283a9f4c155034145768ae8f50a35313dc26191a91d994f9e31687dca2ff11e48bf53e58f964f8e3b692448ae30e3c2b850518a1241429f0c2c927c149f6159927c8fdb1fb431153e19eba45b68b682d88df71d1c37d53df87920e32970c47d25c109ee038827aa167059485953dd859248029b0c48d0a0a4d8480153db8afa017c10853d98ce23b7435250dd8cae43728e8d1d10a654f5e07e81dca6bf4d7c7664f7d88023df29eacedb115d4ab632592aca7a70acc5264621856618829e8cf4909bd4f3e0e5884ca79b)) (q (ReplayFast.packedGroup 6 0x24fe233841a927717f42dc8f129253179c9b249258be24562491ced309411f6e3ed882092371064277491389f61f2a02fc05f19052426219914291f71f1440e91170a6523ae2c8858b1d3523a614390f691af197c7a187de91a717c470346eb80c61baa464c4552119231622484af2119217e07c806b2085213e227837f077d20b6089924a86a70d7c1a9869e904f06e483647d1829605146a744b38aae1762214ce5305be3a1a030c07100da367425a8e2c8093012445c804911060344290806128d210a446b84bf24621fe476d882709651b361d685f710a50126024806128d210a43e886cc904f51a43e8c66b05d91c1e3be83948d9b12fc44192310ff23b6c068852100da1c1c25981351b9225b424786cc8e0f12fc44180d10a4223fc038806f0a1a494474c8e550bf64ae447d855d0b6112ce037850d09661a9a214d46900c212fc4628429023e254c88987fb0e8e471c47246758aba43d2214c06128d2254c06885210cea220c25f8429222606f440187c90a6a13dc27e893f125219de24794748ceb254c329868b110612fc4b6848f094a0e9c1d68929129213f42f49340885301b463284291ad205146ac44298282052c6cf41058cba3d0c3534061820a01840688521085201b40358de5195e05046c541058cea220c08284c300c219da082c10500c2034429087070cef19dc4a84707910601c4036850d18ea37940a08d86820b01840824677a3b610a67b1896c820b254c441806d00d6130c63181bd020a25dc91888030f923d8c4b6913712c504164a9888328ce476a030c0d10a42220c0128019023e018446b89530c9e329c096810512ee476c4b6848f229644148818f69071e1004489893b0d1e04c62f288e8820b254c0688521110601b432b91dd2462244c40191030f9225b44b18c751bca13dc0a2853480c30344290888300c225b48ed8105118a25444728131085112cea368e548853047c7b7921f103904c647284c721cd0416030896d01a2148408291db11250416012801920d604140128019025a220c260806d1bca31d40a2865d110613040378e6300da37940388ec309661f4408f80c51c5e07740c683451c2a06c4084813102ba1c1c40c876323ba0a4c19941318982197427b9338820b31d432e91db110601b446988c9098213dc6f2814526710186068852100c2041463a91db091e13c4441806d085204c442f8ca7031a47ec6f2442998ea130424784f100da37940128019025a06348fd4105a3b6123c08f88c512a204c4082867505964e32098c025003241aa030c0d10a42220c08f802500321434462906b091e1434277840122960e3c08282cb05b21d2c7b4879b085224a2024c8830262012425f86770cd6476c030896d28c63d8c08f84c312a6231442e93e08cef01244498675898e220a285d1e9285d012609880490a16034429091db00c2220c06281dd03960bc4714450b826201240308883019e01c4037850b12a2199c1a09463129e254c19584cd1d0e3acc72e86750b1a3af2285c50b00925194441450b8262012428580608a4f3a5c2c68e528a17220c28688ff018a01b40ee81cb026a365c33b8d9c80c3220c491806123b501260988049105a220c030c91b0a1a2492024c82d12da20b4475863f0a0613c40aa80491106071c44185030ca219c43fd875b28ce18fc28594730209012631f882d0a06220c47586510ce21fec386875b104e04c403080488a1718fc4a98325020b213c88c890880c3220c32880610a1621f2030c8830ce220143ba834d056a149c34a834b051206ec3fd874700e201bc036806101821bc43778f190eca1e2c7c981051e42477c2d782c9059a0cdc931850d12ce34bc1e28dac820b01840dd878d0da6030478c8127037601c4037806d00d601d490c8c6918fe31e416f810520d9012632888830ce220143ba834b069a0a240dd863f0a061fec386875b104e200c3e4864b00d6018429c844b01d61e34369861921ca4bec95e804900ea48646184827a1c2209a475c82d110651ac462486389fa1f2a42ec91b06562392416c131018a077433580d100da01ac29082eb097337246428c9a83933a342c88e84837f0c5c1854131910651a4a3788630262254c4b1848d1db21fe43d58f3b11fd04c64b9886301a21484a37886b110651a4335865100c204c4416893f09ee19c440c925110060a5c3e485350a6606fc0e4844d0de21e2c3348587078a0bb48f841318cd60d143288ed9103249443fc82970f5612e479c8130897301b442e88ea82633b6440187c91eea1fe43d587fb0e8e13dc24690dd0a6a12e4098813f1e42402a4b9c86b28d2220c260863f097e3da44948863127e13dc4a9868b11ca0b2491e811f0bca3d32431c88328d2131c068852128de21ac44194690c7e30e44a98ed90ff6200c3a387c91eea218c88c8972a1cf01bc0368e6305be379261cd4690cd619a4a3786510ce2494440c87fb0bf61d1c3ad8c390642439a61cd4690cd60344290946f00da30e4197890910bb0bb442e4c399872236a873c0d10a4218fc277864100e201bc012801906260c2488c812d094a128c1f585d30b5530e6983815510d618f431f8f211fbe439c08f822d094a0eb461c85d90be6219a983c0d10a424c1aa3ac3a7094920ae0ab9002904f209c94b9119105551ce16582f8a8df51bc43e5471898e) (ReplayFast.packedGroup 6 0x32d20fac1f3197e01fc0fa81df00623314184949b051e05a4374822f196d07de0f981eb18f209da03bc1eb197607dc03b4581997e32ec6608277049628220fbc1f703e632fc0ff80f7198209dc12583e307ae334c2c0947f14111ade22a885f19a10826a578cbd050e01a41fb83ef199e331c1bd8cc320923c2c65d803907ea0784666844901d6231435b87830f1232dc7dd871b1f26086c16f8cc504120d5c8b98cbea95f52ac66a82a90b36089400f8f0aa95717eca498cd501ea0fbc1dd94a91982412c7858cbb003652ac0698ff1295b0d9c66154aba0523402a54c61319a9529e3098ccca94b3e0465a54a387ee333aa50cf03293f186c660549d81ca01d2781ccc3293a0a7c07a8f02a93b183c66a43f98b660eec23984bf07f2014c785549b836e06cc894d129196952661bf837d19920f5c663522d80fe48b2a4bc3f5292b1844669549387ea3332a48c0eb291b0a5487b485f889e11246658ccd0112217aa14c58b0006523242bcccd0b0e0a1c00186e7089211342258cc919aa3344a478cb9028a50a465a40038006003c42b548f8b32334c23585210a7e50c630d8ccca8533f4c6a981150b4144a685f8cb69b4b008c3078611199a330414e8808977b16441bd8457078d08260f1824b04123ff45cad12928e5227e18e809b034d05e60bc889e96c32d845de832317292f6e5c88bdb06462eea5cfcda516be0cbc5cf4da586560c945a74b5196c20cac1928b509b2f365c54e8aad065e2b1a6cbd42915560c8c55b4c7d9c4e31f40a48d9696c72d8ca184d899daa2e425cecb5d065e2e726a5c149029e05446a54cdb9b12093c1258cda9b13335c1268da49b0b46546c24423a91e36242118ccca91f109c20f8cca845f3eec117436986d21e8aa46c2950dcd522e23683ce9c6338c4109548983fe49525a6c32506562d326a4c51f1a9203525e8c11902d12ec65d88b7b06462f42992ca15264a2942a43c5ed04c149260e592490a6952161e8857ca25b13f48bf48b588f214e2188c089010e0214188864709e9008e45a80229abf17d48964cf799ee357a445d4651115520e04180851db144b61d9944892b7132489649338ca63e0a497c95b126613dc497495b89f213f44ad536d8c964db2934c66b05e1359e6b392a28047225c01180cd005e49a41e754798106021c34c869b04fd49a6a3c8f789adf093c1268d6ea3970c4c73351bd89f2472a8c9c5f3117945b67a584e2929b190432285a690ff179c8c9486180763ea241ec2cb22d9008e01188968d070b0c8de402380460b9c2d9883d10c21a0a41ec0cd0196022404386991a99008e43f8023019a030c06585b3107a021c042903724ba1914934894ca90317dc4b052698c8249a2a3fccbb0ad6331aa3ec32f1dc1253606680cb0112021c4a6547b8656324a81bc087010a0c4c186480f901e40dc6fd54798d3222f2a3bc2c304ed51be26691549f670ecc7d98fe4a8db05a427a49d193aa46644e8546b853a0352467c31d119d30664f684ff183151a601b81672741519e2ab8033047e0b4c87a90871e3e11a40b3841aa8cb021c0449086a58317dc1dc92c0a8c708fc18a925504fe03c405553ff8ab608347f242cd864a4ffca174123859a048c16c545189fe1f2a96bc5e325ad510e207843aa7cf0aac2ec53e188d241a29d1c503223d4e3620785d6a6cb17a44b151b58cb246d4986535da69e29ea775c5e31dd54d6e31b82d6919f0ae446753398bc6258a7bdc5eb1ef54c1e0e9854a9f2b3e542b647798d7e1de295ec0fb05013fae32c8feaa5730cbc46b529d8be63a2e2ae85d89b97395c6e582df1d15043e0878036a537455c27a4f7b840a258a2d8c5b11ef63e92931c0550161478679f91e0a43f07fc77652198bea0ecc2be52078d1a1e7a8ffc0f503b147ee1d984a0a3eb11bca2851f188264a6a8eec46f08ce430a561cac723322b0a3a0c0e3050a078c01f824b056e1d04104518f8a5a07328a1c69d034544de01a802d004e007c18b93aea22f194c2f5935c99df01349d142f7865e0b3c17b4ba18be608fc18683090c8a046492585dc82f32e840bc8cee8b0b17d42c2510f821a04442784bdd8b6a17f432d8f2e974305f46774b6197ba2e841978b60a1ef115c94e4faf81b201d27b0cecf06463d826f8c5091db63d249f386a29acf47a44664d5f999e357c0ba8d669a03331c65e8cc908ae07841bd8fae99df34040b98cee82f305e46f850e7a0d62a142da8a88a11b2a149a58a22a0db463c311506b8b7616e4541420b808a09541058094907b20f406a4c91a3ea05440a28dc698d731ac0a881451b7931ae63581471921410e087812c9edf04240ae4f438c0a09042ec4f19a09a035276cc31b03453b0e0fc82469d7b119c2758f1c9cc70c148584e5d88ce3c72716c37f09b2102a70acd53094536b6268816a9b3f07e479b4d8b86fe113c1e04c5d859e0be23e8c7d1288631726c3c07f00fa33aa396c1e304961cb26b4c13f198535661f4854e85b70b6c9034d4f9c9a0b7c7424d2f863a329e2f992de990b1aac2a74c7f83e60a847d14c7981ee3fb263ac0f503b931962328389079d00460088015043130e614f901f1e0112ce2f784b298631164300497380ca019c172496d882613d24b3c2a90451258e4b1862b23fd258e9ad866e929f141489b49498c9e443a41cc4c11071)))) (q (q (q (ReplayFast.packedGroup 6 0x4741549030823b511c4a685a70c860472099d063027a32d4099813d196a418c6388cbd19860b7c66291812852161c2049431079a3304373c35506810f361e68c4d230250a42c3840929aa000c3735431853a0a8c6608cbf29aa48b2638d429006216942cf822329c10f36831813d196a00c41e68c7119890f36a14802500560f341f194b719a60354155829d286146068c094ab198946068c08c4d20c604f465a803118e30b7c65e8fa318e252d2a55d181189a1114012802b296e03541558cd507ba52ea8c0c44520c604f465a8025005600c48c68145295632e466a9181197a0b7c66282ab295e0352822c13d196a00940159044a85300cca1483cea08b411407f8cc520520b7c65e5429827a32d401880d3088a11ac22f846d044a33446668cd5197a06e40728cb5299a31348c6942907be334a831c13d196a10240819063088a11ac232845f08da33446658ccd19aa06e404080e50dea12b466783df298d53b6a768074a18b4314a76c0070435418e09e8cb5004a5334626918d028a0f641ef8cb9199a334ca479063293d533601c83e12999418e09e8cb500ca102401994ed05360a7414c8cbd198a32fc0db807f20c61e140728ccd07b20f748c68c4c8def1bdc68254ed827a32d4012802b29d70354a5980fb20f9538e14d9030a0c73f248318d04a98b1c0c7e481e505be086aa4ac3db2929524e30886132926334a952cccb0b0e3192716c44508da11bc2348cc919a238b466551a5804a00ac06b80e501aa118c6664409850600c47d18408a12b33348c280f920fb531465c503180623e8a6fdcdfb19953cde2918cd0881332f41468cbf0526331479b8305212a0a5466a840919a21c2683e84970a45102665e828d197e0a5466a85d319960a4c6628f37060a32dc1798287198200ac14190952966313401292a5197240c466680bf020613646fd87090f2a102c204837f232a33241e98151199d3cde65e8287198200ac14190950526331401280d5051a32fc0188f370576444284accbd052633141418343052a33542348ccb08da33241bf846f19a20a3465f8293198a02fc08182f3060a32dc26c8dfb0e121e542055031852a335423190308b3b12fc1bec13d23190da622684731996108c2ce837d06d13f6601a83cf18ca522c6658cd508d6334422294c707be0f8c1ea8ccf189a331c8ca852906fa0da440b4df5852a12d42c88df4852f113414b87848f7f526c66246bb82a232e2300c58729c516c62cc8c648b3b03942398ccb0846111c23d433188da0a7ca59802307c6334a148c2ab01ee4032119c29f1fb105660ac81bb035e331465c871b21290566072845700d20a4403f878d0da605641198591197a469465d803f00e908ce03f829108ae039435d415981ca161c35d411b85360b0412485fb0f0211241dd846729ca332c80d87830f123eec3c787bf29d61674a768cbf05222054361860104660bcc1988159198a32dc08d85b0a9db0a6c12484671996406c3c18fbb29d609a48ee54eb8456089465f81df29d30a4411854e58b0e5394a73d273197953962c3859119aa11bc78054e38b2208ac65e54e19982334c3088cd4a9bf0a0c14594b31981534e7c98d0481cb039407494d2a0b70fdc1f68cd320b6331aa6ec3f1199d536e2e98cbea8530a54a1454d98ba6332aa6bc1451971535607380e329a732e401c8c4ca9a3167c11254a3828e528aa67c2c1198147363c591cca957115c2268cc929430f6466651cd896a0f12824cc7f00fe32fa1fcc265058108261e88cc6827703943754077888e0df4203403980ee332401c820919a6528466783f9199a0fa48248f0b28fe007c00e813b196a12bc8e68225284a0a6ca18cf0519a947362aa8a6880ef3e041048cd3007201ac07a807719a2008c23580d5055250c466a4077a39a00e403b9180a39b335401c91cd198a1a8465a94a1199e12b453754a58c1e3332a18d0291e0b184466043c385be40cc394878b095e0f0a01cc20919a603d401c8cd51e0a33048258f091976014c30794b51a013c161049494807332f41048cd31e0a330401c8cc920e30f74a1840398412334ca508ccf07f233341f48cc706f6163414380f51e12412401c8cbb28fe078483854a18412334c1f994a119993c1614f80f5295a0b0a104c3e3199252ac66a8f05041252928e6c2a7239a3c2a782ccc31e0a33028d3c58718e233341508cbf053633041548cd500ca0a0c8d387bf0c02034c3508cd10a4214fc29d94cd9972051c6674c718536330415494a8802706dc03282df001a1e1437a8fc900260882006c00d001e31c2a65c28305360a7465e8cc503ca0b7c6fac2210dee37d2a64d49f199950ae08a942aa98f183c66954c5828a3132a61d08b19a953060a2822ea97f12d411754bd8d7e3b8c1158cc90b0e0f12a5dc44d199941f62e9907ca9733e2c65d54b781f2333407b8cc107c644a2a5ac3dd199952ce03580f701a952c603f828f0f09523e2248447089611346648ccb19a233540448c6523ea523c6605031850e0a346609031197d52be8c280fb0892111c225844d198233246658cd119aa523c63251298c36334a781c0c70192181a63cc1b9036a44a2462c6131981217e07a9185189a07de01f949c83eb07cc0f58277199a1124034824919a63c0c65c80e903ee0c640d381f50e370d54661422f9fa6) (ReplayFast.packedGroup 6 0x332c040821f0a3633541558cc5036e408a28dc11d196e003466884eb199613440f086b7197a04cc66485912345087e06981e1001a334409e8cb5020602d407294d5199a330482281390de61e3c2cb41e18d6e32f40068cd10266332409e8cb5095e333c0f080e529aa056c6668cc101a614ec822829f0532146c66a8cbf0b22341490e859683c304cc664813d196a12bc66786b7197a00346688025005607840d581b71972331401c853d0522313466a821f21923334a488cc1232e0d6c7fc421f81a63e420f0c6b7197a04cc664821f198a078414e82a30556330465f8cd500fe07942c891c283c31b9c35b8cbd043e33140998cc9001a334437a81e084333ff412482be83c31adc65e811d196e04f465a8065081200c49168219197e0784182917122e632ec8af8249068a1cfc66046f58b0e1644a61421f8266332409e8cb5095e333c35b8cbd00ca102416f821f19aa0f1c3c286d71f921bdc2c68cd329da1bd237bc13d196a102403287851f923ee435b8cbd02661d8c66446f587ee313210fc21f0d6e32f40998cc9027a32d403284090b221e1c373c00d19a2047465b802500560204665846709d63c6210fc00d19a2047465b80d3043e020466584eb0a45087e35b8cbd027a32d403284090f0a3f2410f8cd5054a40cc65f421f826633242048591043d1ade0068cd120620a8465f807f08120a6c66094d5027a32d403282a7198a06dc37887950b2e034c2914597823a32dc0998cc909a213ac40a8cca852311bc7c8415b804a00ac06b80e501aa1184666400d8062003465e8fa5198a003465e94e31982535409e8cb5037200c411391a71f45003609e8cb5001a0b7c3738cc4801b056c660813319920a4466a85910d6e04f465a81b9096a10240818597001a1bd2373c15b198204cc664829119aa164435b86e719851ade0998cc9027a32d40818299053a32fc66282df0dee209a19dc013198a330c1aa8ff08523056c660813d196a06e40998cc9096a047465b840902060a7c8d283c70dea0a4416f8cb9198a0d6c07d833b02c2075a148c15b19820a7c8d2813d196a06e40998cc9096a102408186f5028a35a416f8c4d052233120adc13d196a06e40998cc900ca1024a6a815b189a00e465c86b719aa0f1c37881470f161c2682d8cce8d6f535409e8cb5037204cc66484b508120f362c8801082b7535409e8cb5037204cc66484b5081200442c8858d19aa334c0ad83c780fe0204a6c8cbe82b704f465a84090372330c0998cc9096a040c37a8145231a0b7c65c8cc506ae4052008d0d700220f1a08ec133199204f465a8065081201f40d8880f19820f34a6a8587023a334422a91cd0de10476015880f1982253401294d50e12035409e8133199232d408e84490d6e31c208ec11d198a00ac4078cc1129a0094a6a870901aa04f465a81b100fa019420481030dd21c041a182f31e6e057a08ec80f1982047465e813d196a0b7c0ad480f901e335409e8cb5004a00ac14f91a529d61c264078cd5027a32d40d8807d026633240328409088a11a423786f1199633443c58708879b203c66a813d196a06c403e8133199201942048cc129aa38b4378878b079a11a42378ccb19a21c261bf84b5077d0f36660813d196a047465e83cd05be33144a6815500660074012802b1bea04f465a8155101e3354660894d079a047465e82df198a330c3848cd129aa06c4204807d00ca38b4374870102060d0c2e982f31bf51c260158025006600747e58343069e4e64384830e9c5b04f465a811d197a0f3416f8cc5198225344078cd502aa04cc6648033003a0094015844f1996174c6fac343273249721e6ccc1129a04cc664813d196a009401583cd1982056c66294d5101e335409e8cb5036201f40998cc90812040c37a84b51027422c668415b929a53544078cd5023a32f409e8cb5036201f40998cc900ca1024012802b1bea1ba4409815b0f1e12d465f8cd11c5a03542e98ccb06fe102c79bc4d1209937d60998cc9027a32d4012802b079931c68c2907c929b53544078cd5023a32f409e8cb5036204cc66484090206034c15582a5198a32fc16f82f5298a056c0af845509a23cda407c11d197a04f465a81b102663324204859108ae203c6388cc129aa253416f9431198931c640780d30266332408e8cbd0b2204f465a81b102060a6414e8cbf198a0794a6582f505be37d42578811129a3344667872101ca1c04666924d02bd203e0998cc9023a32f42c8813d196a040c012802b18e2035c07294d50b2e03546668cc105be118422e8cc519863344665835520ce203a638c1331992115c08e8cbd0b2204f465a81b100fa019420486ef0de23e4c3c5894d0e3a005409a83c6929b04cc6648457027a32d40d8840900fa0194378878b0dde3e4c08e8cbd0b221d8a3c3c6ef0de23e4c3c58763844200541e045978266332409e8cb50206009401580d701ca0354666846108ba33443c38cca823b04740188226823b00c47d28cc5023a334c2cd85971299056e0998cc9027a32d403e81b10206102437a84af199e12d466880650dde1d8c374870102b60bd482a817121820d147fa8cb8929b04cc6648cd508ae04f465a81b100fa01942048103006600c4a718cc129aa3e8c63f86e901a632fc38082f502be13448c443cd888a112484a80d4823b04f409981550b66)) (q (ReplayFast.packedGroup 6 0x333407286b32072034c66a871d197a046c665846719a2056465f8fd5058607d61b08cc2823711146648133007231340ad8ccd01ca40e43598cd50e3a32f405a8cd30802046c238415b816a078209cc1f5198904ce0998cbd027240fc66a8591199202d46698139207e33541ed83df07aa331c667858718ca33341b485250a62077465c4139826632f40ad909b19aa164466480b519a600e462683df199e054409c415b816a334c10c8cc907be333c01c815a843302d40998cbd03c2333407282490072313400685910892539466a8cd104f632fc2e98265199632ec01f807504321b4a13dccd101ca00e4626806300fe0a340f2871b198a06ec7e8424b8bf6448a099c58724e502d605a85870266539a10cc6bf297e213a099c0b50046162c2c68cd519920a7c13d40b5998604cc05a80cf201902d601c8c4d00de32f40388cc900da02d40068cc5052646346ae84492982330c6668cb906ce3f0a099c21919aa00e4626824b026632f2125c21919aa008c01c8c4d001a40a414d8cc90fd232ec1258fd301690cc63c586d929390a6e14d80230661092e01c8c4d007e111400690cb00ea332c36984670d7e3344a5f83c482670a54125902d197e04cc3938f9d0da60ccc66484571ab90cce01c8c4d00ea010408e8cc707a64632125c295004600e462680d3088a092c6ae8cc906632024a52424b807204ca10cc023053e03540118011199a00e46268469199611b4664901b0f161b647dc808108de334422280e5053e086465e949d0072313401f87e91975086601c8c4d001a467466294c1068207d61ad8cb8807307d42c38333043200e46604219866607d42c3824b1992086466a860119a6008c035800d0662333423183e901aa331c15482a505560f0c65e43318c0244a20fac60119a60cc41258cc90c02334c0fa8cbd0b1a086466a802300d6003401c8cc10c36333423183e901aa331c15282ab078732fc66283f3199e0f0c11740398496332410c8cd50c02334c0118039197201ac008829f0b3a333406a8ccb01ca1124237837f19a20f042968fb90f4a11ec8ca837780a63c220fac24b1992086466a860119a6008c03582a9284a0ccc06a8463199a07d430d94ce86671804669833181ee03e4a64424b843233541988cc10c0241c466942198c02334c10c858919920f74a52421984320ccc66683e904960ddc6808cba86ef0ccc66682191992115c1f48cc706f60f043c48f93049632f407c949719820cdc3938cbe866f0a641fc424b866e08ac65f927324de330413b8cbb0496282a19bc2191992115c3008333199a0fa4663837b07823ee403485fb007232e400685ab066e3f4c65a87e918fe3e2c0d58cc1197e3314a6a94b0866f17ec30082190b560ccc66683e90aaa31fc3008cd3066633341f4947f197608646648457198e0dec1e087831f7603e465f858103c60a6c160824929d1086610c845f199a0cce30094c6843318046698023043232f4a498cc101ee40a210cc60119a63c1410c8cd106663314350860119a6008ca6f806b01ee40b465f87270e521da461843338c02334c011861119820a74a5942198c02334c01c8cb9043206b46d28cc4843318046698f050c02334c01194df00d603dc81694b3197e0a74662821905be10c210cc7270e4a1d94390878f001a0ccc10c872308160cda10cc3450e4e1c847dd81e5064a0862199c00d06ee0ccc205ccb705e63b7c26884eb1996114ca4c840a8c0300e465c811d294632d22cec469053e52ca2cbc44920b1146e6648cbd050e01a40728445001a184c66a846908de332c668808106fe31e43c28fb9297e0efa218c11d196907ce66a8469199611bc668808100d2039422281eb03e632ec65f828518f21bbc399917688133f64a6843c7801a12bc117433b88e6535442b42338aae160a0f0ccd329ba334c1fa8c4d03c21aea10fc2a90b3630da0f0c3f1199e00e40adc59d189904e6a568cb88267313405a811d801a3f4a05ac0e11972535466080e5199a330c1b38fc32319004e1bf84530d7e0f042c88cbd0b0e01a43bb8fcd010200340098cbf102a134405a8cc1053608940ef823505e60bd476f8cb6816b0034a6a878d036e08ba009c37f08a61afc30083c0802303fc119400d806604cc664811d196e00342228455089e11246688ccb199a13ac20d848324b5003600680b5197100360998cc90d6e32f40158025002233540068cd123ea330401c8c4d11d2161c09e8cb5081201940f0801302b60f1c83b81b72116331205ac013002233541e3800d19a2056c35b8cbd0266332409e8cb500ca10240d581450f0a31340a38fb90e11004609e8cb5003a004466080b5197205147938c4c816b004c0068cd1002233040f0813d196a1adc65e815b081204cc6648591067500460998cc90d6e32f42c8800d19a2004c0ad81e1027a32d42048025005600440d58cb90072432462694911999004e0f086b7197a04cc664813d196a102410f80b50a3633542c88013198a0a741518cc1197e184c3938ccd0e521e2c8cf8bbd199610c466340b581a6078435b8cbd001a33440998cc9027a32d408180b501ca53546668cc1208a0a7c14c813919aa32fc37c859129a5146e0f086b7197a04f465a840902060aac1528cc5197e06dc16f903a843f078435b8cbd001a334408e8cb7027a32d4204810309d6) (ReplayFast.packedGroup 6 0x140489744098066008409643f995ca11e456743cd811201bc1549308878f022423380d4878b14148d443c38906110a1d8cdc51afa050464b437d9afe0df46a8814f18d90df60a4814318bd0da6a1285d886c31abc18d9120867732bc65886a1193d0cde2f185b50aa618743f3856c86670a3491642bd992231f214ec2c928a50a6e2f6808f0a024c1214bc63f1efd0a562f7936684f717ec25942658bde09141d8909e845f0b8c25687de843f1c140ae421b865e0b3c10cc135098a46da104c4a307ca12920fac3cb071907ce88c93ab282507862fd84012245056e2f9823f0bb904e620990a4826703cc054411d8bf23fda08dc44b03761e32080c2ab01a9039618d8374817f03a485440bd8c0e11a42ee40b581060c5c05194388073103c009c5f12185003621a825a8007047465a8039189a535c006800301f633041428cbf051633541438cbd017e047465a8013199202d436994bd078e12d4667829119a102d600180fb198200341448cc5050e32f442f94b8802700341428cbf051633541438ee31979003608e8cb5000600e46268013016a00342398003018a00e4a478100816b000c08e8cb5007231340a28cb9230a03ec66080b519860d5c8c69015225102d608e8cb5000600e462680b50006035c01c8c4d00c6047465a8cc5036e03943c28fc90f1a1b4c05e8cbd05be431205ec039189a02f401f8cbb03d6000c0638fa2817b047465a8cc5036e00e462680630006035c072878d0da602f2072c11d196a33148248cbd05be21ca05ec039189a000c06b8074816b3304009c0fb29ad003608e8cb5212a000e00180e5199a00346648071016a047465a81b7036206e46628cb719a2021478794a8800702f40068cc9016a004c65e828700723134a6a811b198e0104375800301024a9208dc133197e021c05e800d199201c405a8013197a0a1c01c8c4d29aa018c08d87850102332c23280d5054a335409c8587000504e60068cc9002632f41ea888f0b16334a099c0bd016a004c65e828700723134a6a806300fe1e1408dc039189a039466686d70236331c0068cc907a60df208dc0412939039605e800d199201c405a8013197a0a1c01c8c4d29aa018c22f80e503c2008c06a82a5197e01fc08d87850dae431c104411b81ca0034664807108be078401180d505561efa072ccd5001a3324a4a80b4817b00e4626811d231a003466494a10072313405e800d199202d40098cbd088e332c19d8c64801b003407280bd023503960098cbd01ca33340998039189a02d414394d51ab9046e7e9811a826716340f0411b81ca333405a8013197a0a1c01c8c4d29aa32d408d8587026633542318d5d08aa334483e853f0a4104ce01c8c4d016a004c65e828729aa43da08dccb5016a004c65e828729aa046c66a859108ae0f3444781351ebd046e0728ccd016a004c65e8287007231340f0858d1036332c2e98cbf0e4e3e7436990c7231a0f9466340e5877602d40098cbd050e00e462694d52922146c2248cd51aba161c0728cbf010e0a9406a806d196a046c41480630f0a1bac83b8fc9000e04d410d411b836e04cc66240e5802632f401c8c4d016a0a1c22494d51aba161ca488cd5001a0394662811b045e04ce0dc88128237004c65e81e500fe112401c8c4d016a0a1ca6a8063001a1e1483b8fc9043604d411740e5802632f40f2807f089200e462680b5050e5354031800d29361e147e4829b0435004e05a80e505523354a5380e5016a0a8465f807f054e33141548cd50506535401c8c4d0c22334c1ed83e71992331c22b804100ea1bac36981bb036606b40098cd1196e32e4665853f24b5039603780e5199a3eac665813302363322099c0e5199a01bc22f80d500460f6c669411b81ca3334037811b19a2118406a802303c1046e0728ccd00de078405a8039189a008c06a846319aa16241458c791035039605a82ad01ca527c66940e5816a03942cd94a881cb039466480b5055a231411281f3186d03962cf8408816b330405a8cd30236039465e859f24e5039609c8ccd01ca330408d8071026607d4816815b088a11ac232846d197633446658cd50102424414a8f93043d07d609c8ccd01ca330408d8071026602d46698cbf00fe0a343938fc91f2608640fa80d5088a11ac668821f827a375c65a41f5811207d44484219997e01fc0728039189a018c14f829d19aa33143df829683eb16542cc85de82b70cdc660413982b6330208dc0b503c2046c6648133199a07d4665821f197e021c8169029197a09ec0368cb50072313409c86c30526086209cc1ab036e04e210fccc90266333415e821f197a0994218421f845a07d408d80b519a61e0410f85de857b07d46658cc9199a0af47f68cbc857b04cc01c8c4d20361e0c7dd81e5051a1b0c81f8cd50f7e53a414e82bc83eb3324666844900723134072811b00c600340449029197a07d413d8cbf058640fc14e8cd5198a1efca588fc910220a6e16f822e84f7479481641f5823602248148cbd199204cc0fa8cd5053e03540368cb529b609962248039189a03940318cc306aa33143df82df29623f2468241f5852a07d210cc71b198907d601c8c4d01ca43da0accc7f0fd209fa08dc133199200e4626815b199a046c84d903f08d2332c80d878b0db2527401f8cbb04de07d208dc445199200e4626813302b6))) (q (q (ReplayFast.packedGroup 6 0x25441fe85c311250ff6038806b07f9373e75f8e610b1a3ae26a7c87900da01ac1598c6b248925de19194351d9d254693482b491ff1a34a2b48fd9bc2374a472c4c10f8d236e1648ee88a7b0c7405385f9050110a629e91e6856b0ad42148977117223f44a88879019e0cac1a08d4e885301b40358429057a22e626480488853033c062806f00da077426488b90682236c2148dc691b7033c45c834110f21314036806b12a651ec19581491b7d22e606281d700da01ac0ee84c906fa06340cc811f037a21e445c88ff0ca620f446d914d058e477c26288e49a9f01b46a78dbf095e3a1a6a7c07100de01b46a748718cce1a1215ac89910e221e483b85c1019e0d040688607018a0b0c195807100de01ac7388e8d1d0a324c72482b1056a43da6a7cd4f1b9d41de78380489ccb01c40378e64a0e31654321911ea0cf37846e850638aa616d42b6505b839e485a82cc245061d415602e93c8a09308fc893830d0c8a3f2c87a50458c9a4b4276bc48f1dad3b0e32483071d8541062eb85dd054a3b0a81fc2cf05962bda81dc5f5076648ea819c5c3075a13348a886809eff18fc2668f7ea06315647c283a50b0540ae21087fe9f5f4d7450e4cf5810a03523bcd3a91f5e2cca1cac427008e0dec2cb87790729139e03d808119e9119e273846707153aee18a83089a03195c6804eb58992129a759ced3094937866f084b5095a3aca6f0ceb5095e3aea451c497092a00da382c8a30e0a33842138de0a05317e41e15023941a0acc52a501580a2085a806c5571ffb37d440a4ff782b611a487a4ff580ae085a7f6c2ad29113fa627e93349fb71a2c3478bbe9bdf079414682309b2703242904d8f9b1e06a40d88d929b1f37bc6c74fd98be6159411e85d89fab0c5411f901c9fa3021c94a4fcd80fa3f6a6e6c30317a1361e6e68d8713953ebe59e851116513e8e9918c24926f24dc3364f9786260c2276eced51dba4b6a087c06b009e043a758d3eb144923ae75888eb1cad35be6b78002985b30b42da8c2a9efb01fc14287849a3301fc03d8d189ebf08fc2594f4b895612b46e7477b887e1dec21d4f438bd2280279dc41300253ce6249812c9e4f47ec3218fe49e330c744c841fd847a15940fe4f118d1a1a3c5814f0f8c9a178c8dd4f05961e26940ab8b0085f31d6c3da82f90c721f7277dcf4b09c13ba632c922e8c4711e43114ee38c964882770c469083531660a38c589c5b17942f18bf69c5707046a58c5a9bf7178c2f28ba89beb18148614dd587b652126e6d0411b0f361c4ea832f136d36ce58087eb15dd3696192868b10163b847e2862f28112ed65da84ff139131761918c5c9b4716ec4b14d87864a0c8c4e14d6b9ad651846d04d7f8bc629726b4c3f3088535762ea864896e319645b84d5185260a3c7224bdb82e650ba5cfcb9f17b5045608a8fd29a4f123428884b68d4f0cbc3534d05865e1f7a680c6590ca62dea66dd3790cca2e5a41cc32f107130866008c2099ab179c9e147db8b6a1f6a669c65d26352e8618a8ba099a30c6c9c34bdd8bc62f72667c31b25911ece34587b2999b13fc86f444f889e4832665c41f00ed33263579306998f020c81545618ac23d0a65bc03b1f5d242622e8908919312ac464402f805e32da35bc1970d6d33160c686ba998717bc84f4cc180f6361a65fc317287132f632790e4885713fc21546218bce18822d4c6670b5132ee32e8f388f67193c3d94cb98bd64a2260bc143182d32de00d93b0996b13f48854cb186264e82657c05b1e213296096805d22950d7618280c71dbe349c086889e86a30d441ae869e9947132c35585468abf04ac094855e854f0a9c1144c9f8a663df426e48b589fa22d263ec50d22b531e63aa82e098e331740aa910098db17f483c4c5f8a1a51f2082c13502091f1e3e392308fc717f43f14c4d899a3daa082c32f059e041261bc1c71acd146e2f2851a98630b3c3f94bbd85662d6632e83251ff647a47a84b318996128a4b8cd531f32128a4a6c6af063645841b048e989f6055c9e848c5a32219ba457c11f27d122462fe875690bf192c95d4857a8b61fdc76746c592e20e3c97e87fb0d8a1fe2414c2052401209e7158dcd028a327240dc08f0a023ba413147db8aa647bc3ed8592902b17742eb8813854a181a3f1c7e30c390cde2fe8336902301fc7e846fb8df6336c66c480f81f60772404c13502a51fa62868f3a8fcf13fc9b147bfa62a3b123cace1d1b56051464647898cb21e1e3258fe8846717bc119456f8c9e1fbc34b87d30e9e15ba3c0c5eb040a1f3c3a3856fa6b615ba3bbc5510c5622bc2ec476982721d8e321896c8e7f131c8894729898248c2393c3250d4d1c86155872108de1c8a392c12b093e4e3a391c52302ca0d0a390c1a31db2483a38ec2cb24511c6e2478413253612922cdc59b12cd1c26652842119451c164518dd48df7022c66d8da304aa36ca057c0ef015d1be635790ec8def11448c146f5834601540d046f380b6015c0d246318f3e18c42b646ef847e519c01492f68dcf17cc97646bb821a05aa35bc0ef00aa02aa0a9c12502a61bec8e346b3a83a2d62300caff167a2cc49b08b368b3f177413f84691f2d16766008c288b2b17c490a4581806a091c15292588aab17cc11f831504fd146e23c861c88e3193c77d4453876a1292222c6311dd910c628086968817) (ReplayFast.packedGroup 6 0x4b2a132c08704c911163488444853b196414e40bf835e02fa188c311210948c62f99462a45b193c98c508f8892423a8c7c1af231d22ae34788aa8aff17bc2bf442b8bda10aa83bd39d20ed26ae0e589aa983313ec58e49f3983213dc27d89f2a45313ec3c349e989ee13fc4f4522785663fea911cd010f0d488626482ed121d300e2638c0297ef2fdc28089f6a42f04d49fc514d942e13e450d48e98d321a6c13c477f82ca45321cbc48d0a2223a200bc0170efe0e5a90ad215242e261290ec4f713b1485e27c8988a42b140427d8a58a41f26342808a5ca41b2db428089bea40b195c32c8b76992736fc0a48c92a4030e9c2214fa3875e016c2534b6197fe3e8a11bc3150066007483b823701a92d465a88b60a3f70f641c651f58cb24c5a782cf051b653fa67f48a5b09fe26125d6c4c5175943fe18990fea3d3263c2808a5ea3cf0c740b08cbf034a3c7c0d0809b0a8a0d7c7fc8e70a2c30ecc8b0519fa33e09e28c2d1851ec50d861768360a3cb140427d8b68a3bf194c35251db9e8a10dca2051cd962213f458651c380ae016c0d3461589fe18528b0c5b30bea40ec2c2812922c11b4627e86d119a546de3578ef2a3533fcc2a784871f8d469e2dc8a20a34b031c0698488a34716cc1acc3ad19850d3e1a78358a2c316cca2280230afa190c31e916086d308ac1b4519fa60609f28cec3b920f910362068520a32f0c949795195873a3e9a8c8c5e910c516de2db8a869f473e8c60a45b78b6e2a2a8c6c6f5015a3b628c2c48f2535460e2868a68a3034cfc50d517d9b8a051464b517184f23fd413e5161995e12928adc4c5098e30223e3c4f70f8d44261d79108903717b440d515189f61e7a897c5e705664db2896c5e511fd44a609480368c2b14343258614a243179489651198d1a13dc95348fb8512046a30ac8fb0c2a1f2a7c1c68b1f05185630a86092711443e28684c124a1442e3e48f74a20f0c549b550ff9f5a41da87bc6170c124dda872c23f061910a6214910285f30cbca26850902ae0be440e50df8832175a46bc135059e0cbc46b87f298e30cbc76d8fc518e21f7a46bc75311ae1d6c638c50318e1435e28492049dbb04d428888d6929b1abc0e980e48667178c42f42e1865e0b3c3298edd1daa4ba43fd87f9100a45ac0d7875b0ea21dd422c82f705c23fec0738332921f074c487894d199143561599402a1a3180c30280d4a19713fc3c347c789821f1a362c5530caa192c36246fd8dfa138a404c1c309862022864c38f023e4e0a6d8c5fb1b6143161569254a183443c6524c578aa249aa012c02518ae107c2138c54a1633b7c0d250a9882642ca84fc4f926813d6619181cb1eb230c267bc31d19ed425685f9392a12350f40d04eb38386480a00cc0191d653f4600c8fd099eb006467a48a38032228a657c019195d32c600c8cb08abf00642af494d80322532392c0190e49099600c8264878f00641e340b5803202d27d5c0191f55017e00c805e80230064008410180320402845c01928d5233e00c88cea10b0064a34507d8032441a6a4c0191a91248e00c8922a0ef00649d742b980320ae27b8c0191ee1412600c91f4997f006465f502d80325002641c01919053eb600c92989f4f0064a104ef780324b82778c01927313ba600c93a09da7006497a4ebf80324a7a75cc01920593a3600c91969ce300648be4e6580324352731c01921fd398600c90d081ab006406a4037803200da715c0191da537b638490f48f8f14143e34de1839622d26efc5530cc24fea6e9d0b109e536c615692d6924b0c6c4924d4f845a176267bc5f9014e09fa654c5e30f0d32862f190ee98d70c548244c53847e4cec0ad495380320c5c0b290b308324e824a8c951060a25b24a8c5f1082604e42ed855d2115226688f91f10c86226248dc46f0a4110a62148f6291731f9466a4899882604e473184f2911b0064451891b006d221e384864890bb0b4c096470980323eb214bc611069109ee116827a82db1a3477840d1831a075a036c019010600dc769940a80d70c140b6404981f64aca013d42b1fa500963848c52803322e4036804900d6009c00c802501a204b40e98c8507ce452c9118cc881a3012445c84a71ec601ac03680d107ce148c651406d80d622e401386ad0d02199c31f8049004a0064251812d03a63324642850308e60a5c446889917ba221a035c02700da01ac012801905da22e41be82bd10ba04b2449c1ff11070eb4119487d8b763dea43cce971ca61644755486b8bd223fa433c6af06363e9a42ec1d3009120c620f84dc87fb0bb41b742b58be61762067c319227d0316346878680e33ccc265923c80c30424030406f89a2106a030c4d102b9009e0248951004e133c449402780c2009c44689510b82224a030c061056a42141744061911a009e1fe8887004e033c2c380d10c0e16d4037806d1cca01840388db10b2237b2038c0cf068201ac0a484af194221744a9406180e201bc036806b195205246ef402792a2224c2d983fd056a21e4062867b110e154c4358867004e3bdc0eb883127fa070444191db10fa130c030486b8bc6033c06282c310f201c4036806b244e353c63587ed0eda11cc3e783fb01570e3c935402790f2033c06282c307fa0ad433d806d00d6009400c802710d6085c92a914102d2075c41880ab025a04947158cf687fb)) (q (ReplayFast.packedGroup 6 0x31ec8998bff244a2cfc8ec4b21944a220c3359167142e3c547a18b20a11f314c883846905713d0e2f4943914393c56a0c8862967f0c842fd91069643220c8b2886311063f8c3fd88010f321b2c590941916720c642f985e50c4611e428d82ad26f617ec1408b3f2186022c2008cb4888b111478a87869637047c1c78eb490c7220c4318b1b163f16ec5434b1b8b762c6c5668c0328b24ab427e8a5c963719ac56692210cd6459c3458a33241e4ec49b74af193b64da45f14863a41a220c3258f43159a4c6c3458fe30ff6218c3458a071402423c4fe47e9963e2bc43f48b1a9e873d0c98d54599f5e2ce49058b84a41b220c98d866b24424832996c66f1ef64aa2431d11710c6287298dca0f150e3dec5124f4394f6297427e8f42a41b2b347f187fb0e8e1a2c906932d0f02285c98d897ca65b25ec4fd91cf13f948367f187fb0e8e217c906932d263b473c98e5457840a282a974d2e90a9d514e3468adea1234244252507d8c8641f42525447803a04ac858518d83a60c6c8c649338c9624ca9c7c3eb271d218e4318a16a883074c357831b06e550e627e885ea3cf3bc47d38037093e479aa1ac5e50f0d50c6122902ca85f28544fd8a13244e2892a15cb0b160e48d4580542987ce0fac2a354258bca188aa10c68f148d374e209859502b620542378dd2a83b0c5411f859ea82748c402c85549373298c47f8a78934f26e48e389a6a50318a494054018826165440a8f0308c61dea985c50126153d0e329868b1fc61e1c3fd9401264e3d0aa05c5b324cd4da62619368a80328242f68a5c99af023c66b53fb9dee110a6b4c3ed1ad11a0e06180cb0d054fe604380830186032ca3b51f3a78a47ca6b4c69d1f3635a2785c3ef088537ce7cd904b04f935668d290aa815f02bc6f9854e80a7014c7858d58a7eb103c06a53f198fe36ba9f6d27301c918ee332863aa7d317945f753bda77a4fc28d8c659059e46c26bfc5e51afd4f261168401210d2eb62638bac981f179c2f18a089727190c2eb463b8c764f1a331c66316f219845c946638cc6199460753c5898e131456953c3898e131453353bd89ee13f452c53b1898a29a29d7c68d0d1e2aba9d4c5b3198530562f385e5159d27a64f48c14a743179c2f28a00a7333b7c9e55021a7da1e7a6aac64d204131866aa8c609b2b0ebc8994d618bb2176c2b1841a98f748c402a85548fa31f446b08c7b028236526b6cd6f1ad916063848581006d437e7d280870e12437c01b4f158c563c529c9c551185949a6934843a971b16e45c6476998ba1da476753918bce178c5604b9d839607044f84b4d871e1c6a2e8c5d1169a2e729bbc5e90bd62b2a3b4c22d02aa1da2382d3770e0a072c4f84705a6ee274a02ec05d00aa4e1a211c34106110096211802502821c12991d0bf03412ba62f385e315d1356e02a813298cf356c9918c66a71f0f9c2a745c78aca1c242e380871f49228e45888a309e13c5e0b28495083213d272dc0d306812ede2c585891cb52ec62b185818b024cea2e8cbb717b20c8c5c545c78e1217442e380cb1e2d1ace3598bb098f3197c3528c79103d1ace359832f283a2e6a9c4c68b27790f26345868d17050e261c483c910294bf61c683c907962052616c5f1214a4bf42eb45b78b6e30b2649cc931d0d4e1e24193838be2110a9bbc1c303822f5a9bac5e50bc62fd29b5c4ff17d13c563268f14a0030f3c1fd4c1fa002307a2d5d0d10b554d8e12393049803147460047e38cb61f8a78bc5631f4a3c5c303533b8822429299ac5cd061d30869e284f0980316747534acd8bce17942f18acc8b3b30042ce8c210a0a304a6c2c7092609360e2f893049ad710448434d5b9ad6052c0a28d5a8847108c6c28d82a647518463b52e1a5c228da98dc501264d3b7619782cf1db94c662f8844090e31ab443853179ca605246d5530982761bac06c8d2ca60f4c1c2c5858d1d394c1e72685891cb14c1605e85d8a5fb0a9412352f79f4a3c0405e85631e2d3e962ec85db01121c22111c2231f4a0dd297ace891b920b7c72a52ed818e0762974c4610a954b8609a8a6ca5a304d45c452cf8a420d0e0698342a2c703f4244437386f2458c1b952cba09a15224f3c4fd09f214044f34c199cc61bd24d3c9a70a023062964c9b309f62cda4ecc4fb09f227628f2c98b09f629c2875c657098243aa5edd43717b63c824dcd1e5137213e44dd49bd937a13ec5be52a5a54a516295dd39126e94ace680866e8c6319bc3fd87fd0f9e18c20bdcc5d02f646ea91fc11f247d4a9e7d983b327fe4a961078018a53f07fc8da492fa39224ba60acc1509f627ba4d3c9a709f226a294dc48d24594a662fb92958d623bd2171c6b11c0d04de194813705c54a261918c5d02e63faa934cc6507f5497618a82d104761aec187479389d61e4a928c035044d012629e804919ed49362e28ea8a43b3ecc7f2907d825604a483e4c839f663f9409581291abe41f208ed21319060472847c4fd0f1126ae0e089aa93af38ac11d9092846f48744eb402b805608da82dc31920b5336e32b8cda9a4f197469344458c521112074c0e9211d463e074918e9e8b1abc7a250638bc6418a629c31518a5139e03e84e6a47712449fa4c9f89ee327a392c49b0e4908be32e822ea117193c967459f8b3e1762318c64d0c611ad603186b4a10b020c84546918bc6) (ReplayFast.packedGroup 6 0x104c0ad8c530c86226204fc23f21d23fdc04f8fac862326f427f83108433104c2f883a7081a4412055c21901560ccc8f284ff26790c4627b89ba8157048c7f187f91db61fec3e7865308260c4424791050806140c2a88f5123b20c842fd910701561c6a188c123062215741de43118246104c2f88fe30ff23b6c3fd87cf0ca6500432185510ac6159488f85031ea20c8419986950ada0e3c38d9319094a0c4c02a8310846b3f8c3fc8edb065a3dec8f78aa6845f2b6455786a715a1086609185f112c21a2c7f187fb0c9a178c3e581230e8e08642ae8235045e13ec22d8391239e0ef4581445b824611147bd83bd1541111657a83bd891e100a117c123045e0e441de44038b2a447c2fd941e877b266449489a287233f8c3fd875b1e260bdc2fd822d22f508663458fe30ff619342f187cb02461abc3a38235043213ec1c891cf1fc61fe41de8b3518e22c1a1decfe30ff23b6c40086cb18bd0e467f187f91db6048c1968f7b154e1b1454d432d95ea2bec8f7848f274508d62f886f8843308bc2b382351ef6086211ac9af255e268a117c9971252268210cc997132a495c8da41238ace048a101c23f0cea181421141c5898e14e20d6c68b0d1a29e2091c5bb024602340ff93388247285c04681ff0bd2368c8b285e9011a07fc2228501136602340ff85e91fc61fec3e78573071e1d1c4b191ad134e4cba046c883011a297410c81ad0246071414e808d11062e420e2c883011a30320d6c123110602345a1412384321404441808d0d7a1794325868b255a202c3c2876f02460b2419583908247220c011808d0bca1404956864b0d161f2c3a9881d0eda1a5c3b0879f1e7e2f6c11781230e7a1fbc47b88f518f62a9404782b3225e21fc87e8263035a071419681e3046a080c3978fbb0d721ba420183bd08ea17fc28a845a845f2e7c5a782c9045d1dbe325868b0f9620743b6885f0ede2dda3c2c64b0d161f2c40e876d10be2be43b7d4030c224b6a10cc883011a1af44d689bf13c61dbc5fb82c9065608623b7c08d110626fc16489e30bca27dc325868b255a0cac1c8880a8d7b008c441808d139e2c4c5af829d179d0e4676d8751045d0ca63fd88050e8e1d6c3ba8bda864f192c3b6876f25021f2a175c631247e2faa16ac1251ed9081e8748f6524a9057e318838f17d6047c8998f7b10be514c0af417b8c622fac8648fe682bf3dec42f8f890f0d02362dd808d145619640118a49130a192c33787fb0eb6057c50b8f7b1956280463d817b1479057e0468a2b0cb2008c524866f0ff61d6c4c28883159a285c6558c7b251228f2046c5bb0bd2220c0af82eb12c60234280897f24ae31ec4c08323130e04d48d8408d82be17a417589630402081c42f863117d60e3c1c8811f05aa0c9c51c86590f1219bc346868f0ff21d444b9808d22663ad4538432792fe44cc3c4868d13110bae011815f1452008c4c185010bd23dec3c489ff0d1e31ec51d415f8046057c280897c82bf17a450a8631071e19ac50887890d1a286c24791d705d5023632c866f100a1dd440187c910021b2c3fd87470e1a048c0e390e11ea61af435c8329064e3e840af8ccd011a109c3c2851b08b214da175c1db05d626ac61d4dfba36a0b2497c912b28060cac9518f2b0bfe06e499b8fea8c63192c318862b0c5246fa4d3c4c91d6a452c08f89a69bbf154c94d4b398d161e7a4f7c9ef1671333e9e28f7b274d27be4f791cf170931f67bd8ae698bf4dec8f784730a064a0a5ffd1ef0956164a14ec4c505392fce0478ce497df0b243458f4c97d73b8c3148633245d08de4f3823693b717bc4ed49d989ee27625f1c56326752eee7bf90328c2b197430a4ba98bca3efa590c64d1f29277e32e8c5e8e4b04a439246fd89f61bf2036c05500d925463268dde8b3f17cc2cf41fb8d2a07ea458c6af23b52236458888c9133254444c49db81a64032431c65d18f90d761ae806a907303c48424623a1823d8a17cc2c90596289a011c6230b76220c4318623163e3c540118b3f14f62904519883914d1008e4418b210cd6218c31180231e2a2fcc3458a7b1482263451982f914e6123c6bf92608047008c92a82bb21ce1e7686886748c47276c53189db17522c8478a886313be0c642f1864b17761a3c54084fd23724a2c3ce86cb0c452eee4ed886313be2cfc52349df9e2a2ea44ed89df0bc62eec523868f150243ac5374bbb98f6218a5d4c9db10c6220c78a8c25266638b45d48bbb0d1e43ac6064ba9967e31ea4edcbff1e2a276c7f188010d961fec3cc87f90ca61a2c43183191752178c5f18623147a1e1c9de8c711455188e2f98ef528f2188c27e851b08f20ab42fd82811fb2022c0508cb5085e38ac200838f0bae1294094870897c72ffc78a8fe30ffa1fe43258a5b147e44b45388c7114612ea65ff8f151fc61fe4329868b1106333c5d48bef17c61e1c5f58c7116d92f8e4418695098e2f8a667c6530d16333c27e9434999f3c544418a7a97c72f8c329850d221e182c7964bff93b6218c59fc5f324aa155466780830142423c7d68ff70c8a1c240b0912693b72c844418f15167e2ffc3298bf310be4fa426385e51bf651544ed4c7ba462504c63d801d004244cc7a1864502d6449a59fcf1510c62cfc5ffc5e317fd3d0e0ad8ff708352ffe7f4885e967f194c345888317e61e1c44193e92826))))) (q (q (q (q (ReplayFast.packedGroup 6 0x361229cc12902561c246c18245060238ac443451f8cd619a419080ab29060ca418d856706864b3c2f88bb1069e41a409b90710a3e14e486c8d9f0342126c926889122b514e68c486430c8a4bbc443812928e9147e3fc87510ff6147c57d8b2d18622c1a28fc75b0e8e1e041938ab2888b3e6499141379fc619cc3378659026d10a68478fd4881b19ac17681cf0be21034214844509ae259c2e28ead26360d4ca1181bf1b95145692c917b048a00da26bd0d1088902d618d86451cce15942b180b5197e3b942b285630c8a17c47cb80b50baa110222dc68b20a215ca222c5f122f6175c12193f4885317c428f8fd7271910362ca891b23e1100e2f884130b2a434440a43c98be224248528c2d0bae090423190d10c0d0ca601181ff06520f2420185e31dda194c5b844038bd2340477643c98c5618dc7e043298652159c0bb9419274d0ca601181ff26720ca2199c03525990cb6a0b8fac8653008c194856702ee02ac18d81ff0ce6178c86d86370c6a1fe43d5856724e20cb43f48b24865b02ac33988030f921fe43d5875110021b2c1999293065a1de2199cb3d15ee2ca410d8cbb0fe62c14599832104690cb62f988b50a3606f42fd91c31fb2437a194c567283205da193cf21115e51ca16acc7d16790b3e29c8cbe846b05944a9812b20aa44ca0dfd0bf1fa60b4c0df421f8852059478b90b302563bc499a420187ce0fc425041ad8a2a2bfa0bbc2130045057e2099184826f2e2c2608b7a82473adc2c88e5e818b3dac2648218815716ec09180ab018a04dc0af8659015619bc3fd8747024646d40ff817b239e05da0bdc315047e49542aa8be3014a41dc72d883882ef3dec32c866f100a1dd43fc87511db623bc4cd415f8cb219bc40287750ff23b6c3fe864d02ee05ec58c85e302be2a641de8b372592481a0afc66f10021b2c3fd87cf0be233540af8ed10bf6104c2398595043e10ea0bdc6590cde20143ba87f91db617c40d6823f0bc6217c27d817b28060cac1568777243e49520d6c6590cde20143ba87f91db6178c42f84fb02f64a8ca0192db0a060acc2fd9071152505ee5878413091e441420185030aba47bc58a4177934a26cca0192db246a0acc2fd89af0cea265209bc0c5024604dc7bd817702f62aac2f183bd07922e0c27d922282f7048c05580c5026e3dec0bb817b0c9a1a2c7f187fb100a1ff43a38775035a08042f1879f12c605fc0ff90c50699080616c82dd058e07fc10341ad82460ccc27d8aa108b6104c24784ef0aba140c11a417b953a2d941de868b0ca6178c9148b5a82ef02ac7bd8123136e265c4e188430bc608fc7f1896317c620140ff87750d7904de091864d25522bfc4d0866f0d16178c3fc87fd0f3e3b6c27d84450aba0cb2062c1ad02ee05ec32c866f0ff61d1c8e780ab0cb219bc40287750ff21d4476d87fb0eb6236c16482490246361c9d98201059e1a3c3b48ecf18ba1fdc2a99199245a04dc26b80c4859f272c42288988403196433787f91db627544e2878513a105ee0bb81ad049205ec3fd92b282f705ec167820105aa0c9c5c184fb1e1d0c9e1948fe285ab2ecc5aa8b4b0bc6194c9144201859e1d6c0558d87136a270c4dd8201244a51cc2f184d5064d0b3e9598747100a1dd410082cf024a3c82167c7cf02462d54247871b0806087e1c78c5684031d6c3a3817b0156361c4da89c3107e0d2c1a492250eae420c7ef80e7056206bc2ff8201102105ee0558b65168e0b544db4177835a09240558123255219bc3fd87f9100a1ff43ad8edb0ea21dd40bd821f081a2ecc35c8ecf18ba0c8ca2d82cf1eb60d2c1a4806703ca0a3407388110ec605dc7874763936617fc96d46b98c9a2c0c4d185e322a11036209876916164be4206942a843f2c645808db30d720e440aa876282f702ac954866f0ff23b6c3fd812315de2bfc576832524221d5c78785030bf641c40bd41ad8156048c0d6866f0ff61fe440287470eb63b6c3a88775043e3dec6cb876f11b61e241a588ef251205fc1998ab691df267c41b8899a46a37ea3c4cac7155a2b0c3c2c55d07211dbe5558997153a2f6c54d421f815606b433788050eea1fec3ad87f90246087c3b786b90f121e1462e83230bc60d2c0bb84748f1302ac6c393b713291dbe3ad876f0ed21e1654890d516151dbe58c8c711601087e5778aff15da489c5474137938e27847678c5d28b604dc6f78107043d1cbe3468dde8d7b155410380a51de11ae67828b188c6308fc2114605954623bc5504539848a41da0d6c6530cb21454954415f8cde3dec3fd92c902bd05ee4d084fb15e9057e7bd93270d1a2cda055c5bb0155004e2f884131bea004c8688ef7224902ae0af81230156506429c8605077a27cc2f181ad02f503164e189ed0cb2178c06246058156057c09194190a72264c2f1860509fe2a02302c17b0c622d345d94539824619344d992a9167a13fc33785e30ff646ec58583bd235e2cda0afc5390c0a02ac7bd8ae7133e178c27f815e8c0b14e405581230c9a2cf44d98a99265a179c27f87fb28a218c4346838f166e23e47988d5b226514e629c8123015617c437c812325522c2c347866f19521fec96487cf091e104c38d946d071e00c49c9926a8ae72b8c5518ad31bbe2b6229cc0ab0a2a4fac8da45159ef62aaa23ac64d0f9646b47888205275d10362fd8012877b) (ReplayFast.packedGroup 6 0x26c95e889e864f06f419349d5855a415a08ec5f91dee0eac08e465f8cbe0cbc86b484d8a0a13dc406884d0f7606f491b4605898618124e8c64f2375272e5b181f9173d23d647a9066938f14349788cd2927f13ac49f467f9bba19fc6ed45958b2a35b200fc01f214d1c869328720938b134428e49c397f247bc5fd49bd839e03524dac12b1c5511162f284449367199c9c549af8d2e4c843c3409f8aae0edc18a823f21ea056c6b590771de24f8404f8202935b17dc2ab8029047e08cca0e81392825142e2858726935704940e18f40934f17bc77948b986663d0a3e1c78111710c7e3e18a508333066418f49a58eea1d3c3b08bda9347083c106803693431a64221499f94a2072c53d40e58d5a03924cec69b0d320afc75c827e93373d8c25184a709264e624ccca171ef6280248dc91b16c23032499c68b1265265e2f1902088b7116c8f74995a24e19140ad4987904a1c9a4c1c3150aae3d7c11f83b717c641dc77882ab0c6125de102909892e71abc829496183fe22aa4abc64f2465254e26491549253009c15e40dd81ba3df2491c447083e205a48dcb61183d23f678181dc91f3318c6a588f9182e053463448f99a96316462d48f59e9623f2477d013284d22d650182b3149522be069901e9133203c0d3484398fe49cc13b483f946204d45334839945204d452547e99aca32040a08d9a88af116422b8e988c0f118c30347d9a8ba128a376c46f0dd90a3672684551ca9019e033828c8f870acc50447898ab61e148eb45bf8b7e31941c4948b22450a360f2828d102115f61d6907d0af9156e2fb855b041a160a3c2c643258238aa3bdc68b21d63e1c260860b12ad1dde2818f2e88ff120c941847f0a451dbe2f791b68ed307fc11947638d1a14145d4471b8bce2832362c55726091ae602b931e8d27467483e436983d60da233bc64f143d18d686992f68c5719348c84605a0061f0c4a746018d1650822cac0031ade09546bb4573824a26722afc4c317510de634c869d06f114f60959055094914e620a839d27bd147e85f8c2088ff17c4064840f08fe1dea1e5c5f10795135e0958d94893b42fc2064485882242f21dad40d1f4e0ed409584a688eb1a2c636413380ae04ca22dcfbd20c5111634585fd0da108de4f38236881b123c6104403985213f45fd43cd88263cc447c8c2d003e04ca11bc23713b24daa1e4c0c9090a4002080cfa50bba11a408043c3847644da1c8c0a1288d0e2e94e85dd0c060e2a1aec7d9103a2ffa1a1d19512450b567b48f3922a90ae62f883a1082210ea117c7470eb60c9a0fcc1f909060ae425f81f90be202ac16a866b016a02ac0fc82b905de17c41d584bf0a9e152434d91c5045e25c48268f0905790ca605192c685c30e9c1e142b983f217c405584c905720b561d39155032e0f0a15cc66b016a0bbc0fc85f1015616ec75484830a9e1a6c15c8f9b1e150ae67138c99028a11146e34241847a33da11cc161061d08be2f884130a3210fc04e80d51ffa190c384816312d907e62dd81f88433104401b41f9816a02ac33581f90be24a52024c0a7063a17c40248cf70a7a45a40d18239047a42ac08682c3087e36e422141f9843202d42f880ab199e19ac17180b50ce61fec2f188050eea07e423a8587285e3dec33987f91db602d411784f705aa2ac455f82e1154508be56f822f154107e6402877510021b2c3fc87fb016a11d40fc8f7b04823f7458a852f1675090640287750ff61d6c12084f715ea2c0c4bb8b0e848320143ba87fb0eb62c4457b8977160907e60fc8a9309ee2a520fcc6930ae613dc56e86c5155d06b62428f72816b16ec05a41378be2103c231843a816b02d4a0c8329074e02ac09b81cf065202d42fc90bd2426512422e8fab057208e4471413786520e9c0558329016a45a4094831b0722520c09b88010d9642f42088037047a3f646d888e2816b02ac05a83290636159c0d685f106a640dc0fc86430ac64bbc16741f983a617c41a99037081906b619483a704a60ca405580b503a6073c18d8567035a129433b8643092642c405180190be20f2421d840f01aa09047d283cd0426424a0d6c253065202ac05a81d3026e1fec0e7811f025204ac0cb85f10e12160498c88f9088610047d581ad048215847d281f90bf6122c1ae43399f1a334205ac66b016a1abc055832911a60bb4a2041ad835a196429c40b581560c6c194839129060ce41a185f1016a0b3c24883a10797104497e438987960e221c8c12b27dd0d763da91d90ef21e04302905107222ac21a1c329074e02ac18d909106520e9c1948bb10156520c0958129006e17c41a18561043217c476f8ef7288639821a1c329176202aca41812b025200dc384811f03f2127419480ab0636047c094812b29061c245d8803703f217c419c866b287a068c79e83c90876103c06a90d307f907e63358669026e1fe43fd85f11a0241040fc84131f4a14e42fd91d90ef21e0422d43398156520c194832106720d0c062855d09ae04dc0648f3d06ba1fec0aa8be3231217ec3ab81ad22b6180416491b30f022b5a1a1c33906423404055948306520c6c1a18f8d0a3e047c2af8403026e1fec3a3875b0a7248943bc8781064e41445584539976606b416a8ca911b613dc59b451f874e424219cc0ab29060ca418d866b0cd2147c2f883390a724fbc0d090d902c2)) (q (ReplayFast.packedGroup 6 0x3954225800501ae06f429681151b5603047258795028e06a2060c4271fde4202030c0dd0206030470e800501da343c030817502fa37dc6ba8bd101d3013c42e406181d2392c5518e5101da343c0818005018238740ae90810db61bfc0d581151b9a41346d580611bed06ae07b8e47020600140608e1d0c8a1904724836f068e27340138dab026a26da081c0e91c9600140608e1d02ba2a8c72880d702e2040c6fb80dd01ee03b47238d0f2286011c21390811ee61b8438c86131cb21c84724836f068e0a2448b81cd0e3e14c42248e5307c23932081c0dd02e203a47258005018238740ae86450c822a8c72880d701ee03b47238d0f008e109c840806b0dc21c643098e590e4239241a38289039a11dc0138ab10d8d03a60748c8d020606a61f68e5282bb06ac089c1151b55040e0608e1d000a19143208147004e36aa074c07301bb0304548400980124c5a060c0c701922a8c72880f5191a030c7468e47000a19143208027262e184c1488e5880d7001432286410c8e031c124824d1d863912004c141093d00160048c8d000a01667299317029e28ea004caa31ca2002472680f71c8e186c1f18e56801303b4687807b01ea387407b8e47000a394c02c8aa31ca2035c0358e4b001210742108e4f070a397449f84d11bee05d40d480c102ba040c0848fd31b55030622480690a623e8437f80c10e2e0ac40e640099546394422480f51c3a03b468780051ca6016407487a50f463ee43c786dd248235d406e8009077e12bc55240dd81da343c07a8e1d248235d406b809301ba05c40ba84d101df1aec6fb406b81ea38740768d0f15463944213804701d21e943be91fc800b01640358e4d0f82343c07781131c962a8c72884270009044e1f680ee800b03d470e8aa31ca2112406b8d93209a1494268847b0f461c043c786dd01ba113c92080051c9e35d42758aad1f3237dc6c7815c81df016406480ef1f223872077c1bd1521037606b92410126113c557406b954639441ef8e5700d6343c078861b1c8d01ae06483df1cae0f4c7258aa31ca2109c06e8e4701f603dc64680ef0c1e39647808e4b15463944213808b00b2035c2d0806b1c9e111c23d85251b2503be70e87a30dba145c54a406ba706119a02ccaa31ca2395402c852d0a52387472980fb1c8e01ac72680dd87be2a8c728861b1cad01ae5518e511caa11e40358e4f018e03245518e510a5a38747328d0f01f6391c06e824d100d037606380c9154639442968e1d1cca343c07a8c8d0ffe0f5436f406b954639442968e1d018e03247328d0f01ea3234225837f15463944210840707aa1e4202cce5500d6393402c8d0f04d6387407a80dd1566393a06ec0f5191a03ec72380ef1546394422580d701ba11ec3d186dd15561ffa06ec0fb1c8e03d4646807b00d22a8c728844b01ae109c2e98e4b1c8a0a1406e8fbb0e661ba46eb81b515350376126828500d208c48bb81df1c66017c1ea80dd036a06e46fb81131b550f5636b8cb684d701ec0348aa31ca2112c06b826b017e1e840fb847b191a109c07b8e4b1c8e186c1f78e5684d703bc5518e51089607dc64680f71c8e0a241428e491c8a09ac3d287a31f721e3c2e98e4f06fe108442786f7080a12d46fb84d11b560c140b7426b9546394406b847b084208562e98e4e83ef01cc0de8a8e81df39640778e4701ee03ec54840ef9546184c728405980d6393472a8aa31ca203c472385b100b2184c72c40599c9e03b46468aa31ca2395407780591c9503be49187a30f1e332a02cce4f01de38740d780f11c8e03b46468aa31ca20164722828507aa1b0a02cc0591c9e03b46468aa31ca22a640fb826b042a15ec2bf41f7991a07dc7194a999546394436986bf07aa406a403c613153116c60778e1d035e03c472380691546394422580d70c36184c72b8e590ba639147be88071f7216c2403c0ef1c3a03b4646837b02a2392c1f58e528b632a8c72880f11c8e184c72c80ed191a201c1eac5871e0501ae72a83d500d6393c2d88c8d01ee391c145828515332a9c72c45b180d6393c2d88e4701f6387428b814b1ae9145e0398ab680d72a8c728844b0a2e1e943d186d70f1e1b740358e4701e203ec07b8d0f1c3a10849208a98956f3e643ca406b9546394414482851c9239143e08d0f00d6392c65b83d7191901ae92f908109a213640b8806b1bed1f0607680ef1521145e5518e5101ae11ec210841f1a1e392c0788ab71c8d0f565518e511caa145c68780ed01e203bc6468e470f82186c2d88e571c9e0f544918e4a8f8332340318aa31ca2112c06b87a11f9a2b0c3ca45b195463944309861b1cb216c472b45179546394472a844b01ae01ec09e8dab00ca06e43c686f10f421f0423d841d084e10847258e4f1dfe134428b84ad07a6394a561d0bf1bed2ade30d83d51cad2ace646803b15463944225842120c12ac60328daa955f35d47278aad82e205d46fb810d24952aae1268aa78ba63912552cf991b552a8e07c8c8d01fa2a3c70e4a9b9bee42fc6d54a9994761e5224fc49f1ae92a569208d74952338746468a8f8f2a052c51dcf991ae927fe326915293e716d43e149ed83fe502a242c2b320fd0ede3b687e50a5d0e8e33386808483279c09483a30aae0edca3289a3048200da1d1c3a30909279ea3292a693c3434c8cf49d982ca31aa44fc699063a) (ReplayFast.packedGroup 6 0x83ca338419006d012e264805d22a9011602a810d032604b201fca8d14aa0b34522403d814209f200dd45f1939005619591ea80170afc1098015007a006c01f80451ef6002c1598a14808b005401e801b0bc600fc4b189fa807f011400a9325007e0acc00d85e3007a4bac02c804d074e4c9401f82b3002a006c8a58a0323021314025404d93f6013450040598cde195c501404d8ff61ff43e788ff2302452c7b18eb1071e047c32990750c6e48ba022c04509923eba025c015007a19cc3fe80451f5e006c2f192eb11fe266426483a712a63da417893870c7e190c7cd8f8f12510116992803f0566006c2f1803d002a280c02291192301011615989fb0bc6031450084fd05d500fe01f801b002a00f450c8f7b140500fe00a82bf008a005401e801b0bc6195c83688c5089a0afc1788e7f0b8a0fdc1f583df0b0e323c7398e75007e0dec19883c0808b0bc42628e7a80370afc18f801b008a17142c3821305e2012c6478149029e0132025c3ef07ea0f8c025404d9af23e646dd404b9c6e39cc73c8e7500960e542cb837b1a461e0c8398cee808b0c7c01e82bf0089006e18f803d057e006c2e2804585e239fa00dc31f007a006c15f858705e239fc73d83eb07be0fc47398e751cf2012c1bd859720de1e0a00dc31f0426006a01ec01505d20afc2dd8a5114660c7c32c8a69098a39ec80284c9133d006e15f800a802b0afc1099023211a002e1788e368013369c64481451c31001600e82d3224e02a2000c015191a01640048e51000a3874000854303b2002472883e51c960f64726837b07e2395c0b880051c3a150c0058d0f002a323465b800b1a1e0054646803b01b2002472880010da61b5435f86dd22ea024c72c841d08c6122200ac0091ca20fcc0028e1d002a3fcc6ba4017825a04442504015801239441f492468017002472880051c3a006c0cb8017001632341f991548017002472880170866393c21c841d00c2001470e801b031e37dc0cb8d75020e05c40a0814f1b56394c7e18045002a0d4c8568e551c92391c22884d90512038c0054017800a387400d81971aea005c64681411b56053c7298061001239447e180151caa0f6404183f11cae00f4008835b1cb24c1c958903d1c9100f60048e51000a387400d81971aea005c646814f1ca60f6472683e51c960dec1f88e57028236ac0308015051a063c6fb8045007a01f408380831c8e038c35a86eb20720a0c7b89306802f01840028e1d0036063c6fb807d032e35d408380091ca2000402683e907ea0f747258e571c9a01a41bd80171c8e122423186111cb101860028e1d0036065c6ba80091ca2150c729814f00c1006e0048e51000a38740008f9b191a07642a18e53262e053c00d8d7480c33e6c6464045836a395400acfd3022e147c28e400980123e6c00a401b80aa3c9200ac009000a387400a8d750d6e3e3c2fc81970002494a00acc8d028204f46d54009803604f46d580151c960024646401b802a392c0008376802b343c213838f08e6001470e8015003601840659097008a3fc2030c0051c3a01846468063084e425c035824921761b943d488170a4a203c0028e1d06ca0db412490bb0db6392403080771aa209a434f40779c92037c03d807680d7001470e90971c920184646806301be01ec000806b02e2420436d82c1050601de3c681b703662a6a035c0051c3a425c7248061191a018c21380df00f6000403587a30f421e3c16082830f1a046c0db81b31caa332c6d58df7105a393a035c8170a4a0762022ce49010a021c04490371bee391421e82f5120d006e00a8c8d1c8e343c00d84270dbe1e443ff8613049a396472285d300ee393a00dc3d5191900566878427008e011400d80511c6601ac72b856b012e391c04a820b0dbe00543834097884e011c0028e1d00c20e6421380df000a387436f87a5210211ec0b8852523fd01ae1fb83e31ca60e4c7264061889a112c72c90491ca9001600081f7191a00146d5813f1f8e35d2022c0011e11005e825919b1c663914025856b03c6005a002c1f7191a00048508fd2800303740308e55000a38745518e510a5a112c06b807b01d211ec3d187a10f4e1b7438c806b231e024c0008045007602fc7198c8d2096391c157809680d703046ba80051c3a01ac0b8817501dd03a65518e51084e03a472540c1954639440308e55000a3874296844b01ae010c0be80c11c9603a47f7809281d301ac5518e51019210742108f1d1c9d00160748d7501ea32340028141022503a603580611caa33146fb81b5000a03a40f780c701923994687807b01ea323401d80fb1c8e2a8c72880611caa112c65b93090daa0a2414582850dba392472c8e450602091c2e982492056393a074c0c701923994687807b01ea323401d80fb1c8e2a8c72880611caa112c7198cb72612095436a828b050a1b7472c8e4520560852035c06109a2440403580dd8f82343a035c00500d605c408c8169060e391403f8dcd1c9235440308e550376037464680f51c3a05f40748d7481bb2a8c72880611caa112c01d813a80d72a8c72880611caa001406b87c11a1e01ec06e8e1d01ea03ec6468e4700c600ec08181151b5606a47b78df700d605740488e4911f61b6a0d4c3d50e05057607a8c8d000a37340c681411ae9040e0308e55036a06e454d40dd8f82343c5518e5100c2))) (q (q (ReplayFast.packedGroup 6 0x28721b8c2f90d5a1a242e18a1e85f30b6c1ec83e5071e0be420283710a060fec1f286ad0d12170c534850d285229ea1b8c2db07f647bc40e874705f20f648e342f98d5a1a242e18a330d5a0b6c1fd8689145a0f942fe868b071e16cc34286510aa6178c831845b0f9a1f3c76d87d70fca46642c9861f064212c41568b2106e20c4c17c4405a0c64b143ea43fb85b61ab434485c314722a1c2a98a6f05920f941c7864f07e604d44878a8109860abc6e3849d14f10fce4c98a87239e474c83143eb812e1efa1f2c6ad24ed0b6e35686850c7e128437383e507b21ab434485b310e2170c505838f146a2a0c164820505b50f964388a2087bf12341cb43dd8bfa16cc28693cd08b620842e186cb0a3629721ecc6ad0d0a047c91e43d58986218a1e8c64d0ced0f361f484a0877f3c8451f43a38636068485f8eb509923d141cfc3e911f10abe9b0811309b60aba17ec5bb17190a866398daf07ae16346ed425f94020acc52441f7947a296c7ac8a2a82bf1a5c6aa874f26b5004e286868b0026157c0e1852502be004c2d1847902e21d9c61e415f8026107423c815f0bfe17f4292850d09fe312c0e18c410a6e458c3e2845f08ba1ed46238c4910560dfc8178d8a82bf13fc26189c680270efc00980c5073d004e0fb83d90b82199c1df85f1117a15741ea84ff02e20bcc34582a10826004c79d81391dde0f342fd822d0b5a0f4c1e88cd30d0210fc40e86ad01161cdc0af939115820c7c12f42a187b2170433383bf0aba0f5427f850d0d16149428e83a302ae20ac8c587b70f7a3d242fd87ad0ec245ec2d485a7045a0a841dd82fd1a4e189c25f880b0d02182c30686090d5a3a0c8558ec68747130c27f850d0cba0e8c5bf832f038645721d1c4ff0a1a1a2c759439f87460e7c1ea84ff0d161ed40af882b18350f661df83d5018a0e8c14684ff0d161ed40af882b18390f565dd83bf07520a341cf8a8882e751cc0b98f20877f0efc27f81710a1a1a2c1ea8d05103a208c0af87c915e10f5627f850d0d16130c0e1920316d90efe5dd828d077e0e7c14a8a88877f0a3427f868b17ea057c1d1c7c526d10a3627f850d0d160a343bd439fa79a208c3e493688733155c15a86c51e0627821cbc4c323a10e560b08be30e1217c483b8fcb0bb1057e326904681f7132c3559025228e123c07d815e8727196479f87fd261a27b433743919e7e4bfa00bc017094d0e26327847111561a5c15681ff0ec24b9413c433789ee1424354421f865e4ed20ccc337068e11cc2818ca2820f1aac7bc8199043e132c90a914d0d2a297c531865b177629742fe85b5020e29243e18d2f14010d1e26586ab08b62f743ed838f08e60eec25391a907f5087e0cc84f914f248548a6869514ca19747bb8a75043e2eec539421f9a5e281426585fd0b6a27cc0838a4c8333132c355914b071e0d1c0cc821f0c46140c7bc845b23d1087e0cc834723921aac10f84cb0d5625c469791472352452c1c4839105ce0cf44778c9287233d140e984371db10e2626586ab22960e3c8a3811f02aa06346428473066e3de451a8a4311ae0cbc5ca8a1883330d1c0cc8bbb241d06668e486ab0332087e7038317043d06662659147023e1aac1c481991482287c5348a511e421974192883d0e8a06f476d939f0a950e263b78a331482235c5344199a28e132c3558f991a5e46a42f7876f0d3e06641bdc2e705790d1e5128a630a02264c1a3836f97762a1a1a3cd2f0996452c1c79147023e4fac50782dd24561d2c2d987d31e660d1c3338a8a86db13e4246851117ba47bc40e87cf0f6a20c48314365a62a0d1a1adc12512fd0d4e32c93b8835351940d4413b8d5604ea049d1cb012500f618e803c868f17ac4bb4331a4de210a183c3ad0f110bd6248853885e30c741c84235862e08d2175c5ed2615037e32a80de85d306c47b742cda75a198a01cc60300710b060439430855f1a3431d42918be6374a146c4c10c290a2ea2493fa85071a341cb427d8d161b42135c5f32839098e2f390fc84af158c1c4424d8aba171a123c55b254908c6118848f19923d1423085228463074c357938f0941085627f825504ae4d5a0c2c12509fe0612106c4b3045a0972105c64b135d07a632c907f065607fc0f441f7838e142a0f4d40b0d91078e18d915883bf49c40b541d9970e309c1958bd4839b055c8b69130837317cc94a41b7936a06920dac3150c6106ce33787fb10021cdc365825d04f633520d5c39f10a5060e34686970ec23694a0491310a2607a440841818c9e179c406417f82fe17ac10282b304c6193c0c082dd02fa060c9f241818e9e1d1c34b876d030249120bfc2050bd6193c39c873d0e763cfc3b882dd05ae4914319817f0d2d06a602689ac80bb0e9c24191d7099201744d0848f26b23e3c96541758566295a0aed29f110504ee35685d0823705446274119840a22aa08bd2d1180d044e9af93c6822304944f841079e8a33242398776820716f41d140fb832a25b207ad0d3209d03be1d6895b099203a602d801681bf196c3308c1281bb15642c140d79c7638fa060cf85200e49b205fcab515d60c9456240a9a60e23aa04bca1113fa081451940959d622a1a049cfad1f2d01de5ef8c29038e27e2035c55d1a9d018e7cc8d530949018690c83b31abe41f202ec4c91ed611fa02cc97119c901362ab815b041a) (ReplayFast.packedGroup 6 0x49400180e5011e297c0708a5c81cb28240708a0a8007000c0c591a9023503862a9805b267e281466b8a5880b71a3494d40598592262c5388a7d14f604948e3868d091a154c82f4053803e0f2c0088bbb07a2130c003848f22963d8c373838f023e3294566810d238e13d43a58f3f08021e6c029898b140e0bac52d40538d5a3de45dd810716720e6a00fc6ad079600447bc8bbb0986001c5188a3506b628cca0c83ea80231b9c02983cb0022385400f8a11024a2eec1ec401f83320f2c0038053002238543568135003e355c092805906ce0d8c6de805b19ca42bc98f405b811e095450b90651b5101666ab8d9d11f205f47cd8058803f04d44fd812501c10046029800703320f2c35680e5003e1f847cc81351b522eec7bc805b0022288202dcf99026a007c7bc82271b5e1f846d48c3508122eec08f80f300b603fc4fd8a091012471c0a9935d0aa61d140de922d271e4df207fc01f0fc204d46d480ff1012054c9ae8205037a4ff452e80af17e503fe2048f7901e6007c3f08da901fe19fc2c88de90242031c0938f9b24c60e9c1e4412799ca023c50b83a70be20a2a090d3592136339412a8dbc81ff319484483db1bca44142a3877881e716342c58ddb291637a2072c6ad1776047c5088a33012e3de43df8a3480a7001c1e5897f026a014c7cc801f0dce1f846d48bbb24ad014e0cc800712fa193c4bf82c907961ab47b1898901ca049c09080f3131625c459884a700e2191c249838f00a616cc47c835706c645640b585e10aee0c2c4c689810e3a17cc92b40f3826a1994419882f278e0abc08987b107021b3c3f982e50526079c3608f93043a154c5dd898c81cb25fc09a80e192e2355a003c3cb000e130c3568bbb1ef20f4402380e109463d8c8aa84a709160e3c24c85b305f235fc53d8a31143a29f453885530ada0b248fc40e18796001c3568f79008e2eec1e884c3063603848d4869f14f628c450e8a7d0bc20b2407f8a8081c3047c07083cb027a001c3568f7909863bcc2f080e5144228d453e82c906e2074c08382311e9903960cc83cb063604ac08f800709860394079835703a606341b68a1d06860b2401a8ee9147e3c843a287510fe60cbc54040f381ca1ab407083cb063604f4779812b023e001c7bc80471776130c8e282a7068600d40798a1d0462078c245848d095229c41178c65211213ba0f1ca7b0bc2078a118cc3302a230ba0f1c5b50592154c095811f03c6446c590422f9b32054463741e38592154c245922d12a21d140ff934f1e42275c51f40ff8b6a154c345835d0f9e1fc49fb921a81e7039435680e1027a3bcc2f0800717760dc4083823101e616d450f8bef150d03ce63b81511b4103961e580071776130c5198a3119923d14281847317ba28e2070c3cb000e1ab47bc8bbb098604d40a48147107e28cc51a81d31e8a121c1d182311f8e16d464340078d5a269c003405b9bce3e646c640478cc2199451a400792e22494003805b0d5a033c52e8a17042628041028da88023515c541400792e209cc02d83dd063605c40cc83cb068a3674008832106aa36f407380e1000e36a40728f9b18e6078c1368db70e5a1d04618822f0ea5001e1a2819900b60d541ee8d9d1b7a039c003824902e23e2c82e8daf18e6078c143827507c9001e1248dbd02e2031c04d8ce501ca36a493f8daf050e3ea415b8007008e00ec3a18dd918e63f241f7821d0542379a072cce51b7a07fc7db93f104ed038602d819900220d546de8171068a084c1348da901c203cc6728fb51f6e0a146d78c7f1b6d038602d826908e6084c6d4801106420f2c0708faf09fa0f5404a40e180b606641098da907ba36741aa8dbd01ce1ab41a292e91ce21cac6db401180b60f7418d80e501c209a407f80111f363f1c0d3401180b60f7407280e10636471413480111bd2249481391a11eee03fc1098da911f2078c1278a0b0bfa283a134c2131b523d146f184791f5d093e75c89471b6e064c1278ce481c30f7407282bb06ee016c1ee80e504de36a46ce8dd102e231cc07081e304e209a46728db7051e4062137c6ad04de3bca139c05b0dce084c04b813d1b51016e18d83dd238a24941e586ad026a28ac19d821300b6031c06488cf07e628c4664872320b5016e19d8333042607fc49283cb026a28ac508812f06360f748e286ad20ba23e4866805b03da3bcc139914304de05541ba832107e61fd45188a2725d243fa19dc3cb07ba0cec2028d2f07f5101635692e91e8a332418d80c701fe03cc1ba872303450cee49283cb026a28ac09783dd107e0fcc072833b01ee0aec04b8c8a86770f741e883cb026a2494515883f07e611e419d8c3f22410cee0a28377195a12242308463067628e21bbc3771f8e129a1fdc135025e025c6458e1b1f8e04fc1ec43f3864213f41e5847910c628e21eec199124a0f2c356834506ae0d9c0e781d3019e0f721f2c86119c90f7609e81bd02e2084c1ee8da91ba236f41448fb519ca065c12d84a687bb084c1e88135107e28ac04b8c4522410f661098d571ae604d404b43cb943228b416486ad1ef22eec5358a690dce20a4501439b87e62a2a1b8c1d327f90a9e15393ec86db4e7442342f98636074c7a281a107ea42fc47c42db87360f2a0ccc2f914320dc416d82f90d5a1a24342863f144a3da450b836d1436452c1c783dd0332)) (q (ReplayFast.packedGroup 6 0x133c64281d10d56151c253869d00f2020403d807f2796096c75e8d1b0d3a4f2c267899b075e0e7418282ce80e3064413486ab090e065429f826f1d6a50a4038426f80fa01ec03f80d181a23bf467585cd09cd065624384cf1eee1aac2a58947032a064c13783f507d249d2137c26f127e00d46c880b300f601fc2e685c918a234646908227291a3432137c08100f634fc681815118a90656267869d04e6069a0c8c2691eee133c35592df04de12040c8854b04e2065485f88f907ea1a04291863d09d62052138c4cf062e3ddc138819d04e733bc89d801d1fa623e2138c88f00fa01ec03f8ceb09ce3bbc2e98ce919fa16442c58cf307b633ea0c8c48100f24b7c355807d00f601fc29f92430322398c67c8ceb09ce0a8c14c85d319e233b467e86a1116e0acc493426fa5be0c5c44786ab00fa01ec03f8c850a8e0744921819119d6139c7e88eef19fa33a42c88c6519e509a62f886ab099e237c92182e084ab44c446c424f80f601fc13142358996000a118cff7045f17cc11f832c843b225410dc4cd0005086627f84fd109507ce11f85f318a63f2c2ed418b8c86124c247849101fe3d0c1788036823308642628219016a07cc0fc80ab02322f0c0c5821d09fa2d7451f821b17b1087608c80b503e607e40558bc303164e5c3fc8edb04322f145ab8b990d4e2f2208cc0b503e64e5c3fd81f9023208745e28ab904622e6458685e313a1087605a81f3272e1fe43a887fb0f6a086405581190bd2087455f8b5d026a28741a989d1064228fc6298235047e10045e9822f091a4dca10ec7f90f5602ac10c81f3016a046410e818b04622a749e38abc846302ac05a818b0ff61ed43fc821903e6079c1188b5a83cf43740f38ecc846302ac33580b505de04f411f818b05e61eac3a8821903e64e5408c822f026a4f1c6da8b0f05920d4c1728321051e37bc62991070e62496c2fd87651b92443c2878334843b17a410c81f3016a50fc956868f1749086605a81f3272a07e4055811915762f345e085e909fa08745e589d917361a3c10c421d8d1a07cc05a8bcd03f22f0427e85e9272a0866263934083e707e405580b5023207cc0c5821d257608645b38b73153e2dd42f4868d098e072c579936d1fda32f210cc21d03f202d405581f303164aec32b821916d62df450e85e90d1a131497d421983f208645b481cb0f8d086632b8218843b02d405581f3031607e408c821d049e08c45658ad926ee0952118c24f046242fc0f980ab043a02d40c5831703f219ac11f82ef143a09a45f4868d091a131409a8949241615442b481ff0b3e3702134ca710bd2095632c868d09f213149a0424f83e602ac10e80b5031607e408c8be117fa2b4c2f4868d09f217cc11f8a1d262649846028643071508c610e8659016a02ac0f9818b062e4e6c0fc8231049e17a413480ff04aa0d0c5fe84bf0d1a427a134c5e9023219ac56c868d09f247cc9a04255847e08bc367937e849f087405581f3062e07e408c8acb17c208fc893830d058e131490b421d815602d40f981f90232087412a82690e521fec3fc87470ea21eac117823f049d09a618b8ac9047e0c3426381cb06424b0a12ac21d03f2095426381cb25ce2f9a12ac1f30156055410e80b5031607e439490dd0ff23b6c9a88bec849f062c18b823121e2047c9e391c7152508c609593a4845f0c5c186830f06420b1c3f9418b862e4e6c0c5421d8cb2086627e85bb08f219bc40187c9098e44320f9c1f3043a08bc51f8b49175a086477c422f843a07cc347822f16ea13f426392d4845f1a3c0f985e90232192c32c822f09fa18ac34b93130ea61d8442b422f94ce08760f985e902320874347943f140e02ac05a866b037108760f98a3f0e52130410cc8030f9237820fbc5670cd6002a0f9c1f90b7607cc5f08b67174e0c8c66f41f383f207da0f3c1550802265208cc1f90231062e26b8f1702ca0b04778830e8233062c08c81e70e5229ba0f3c5bb10021b2c0c581191ef62c94a1282b3016a2c6208cc0b503e6079c0fc8119043228fc27e8b98843307cc0fc8119178647341028fdf0e8a1d3c63888050e7e28c208cc1f303ce17ac10c821d02322bba10ec5eb0c961a2c40581f30ca64d34638832f143a435c58742198d162d1c9a68b0083e716ec329866f100a1dd440086cb0bd61a2c3c391170a5e28720f3c0ab0b7617ac88b8a1d098e078c33592ad268e17c417141e3891e07ca0ccc5f10876110c05180e0831721f450e417d9af236ec0a08c8e82a70efc50e4087810e022406580cd1a99049e63087e880b304ac094804500b20486807828081ff00d42f9856501fd046e04380ae81ff08f405740f3971e308c60e8c2b0cbe2ee2072d329042d03860448218815f176477085dc80b300dc9cd812c80a715cc54b404fa6f2336c609404b83d63fd2023c4a7009e005a00fcfad061500462ca8d0b02861bea003cf9b1fe650f40d1400387961ab4003801109862eec7bc83d1008e000c7b582d50096287402c8a3080071ab41e580111ef22eec26180070006287c50e8a21003e188c2818052803f0f2c00884c3000628743568f7914422eec50f8a1b003e014e1a38a24803f1444512400387961ab40088f79008e2eec1e884c3000e007c029805912e25064109931d015e48543a28003131a263c397898880071d343898745026a) (ReplayFast.packedGroup 6 0x220405b80ba823b047489f418180fa0204246807b02df070437e40b78be6225410e807d010205bc96f8315016e24743af87bb09c905be27d807d00f605bc3de8715030d05be03e808100fe13940b7811d118e32844a5416f994e225208ec3151215040610e891c8177003c05c80bb10b103ee72d8d608177004c007885501a21eec05d40d180fa02042728850817722542f986ab0ebe43ec06840b98026003c10e80b91092219442a80bb108102e610e801300fa020403d80b912ca249c0e386fd091a255205cc01300fa020410e80b921c21c2c7a484e1119613fc0e8870f1e7e1c54009928d001e01e407d809f023a257207dcc7b03fe4c3447640b98026087403e80811182247c27087bd0e2a0612009c89b001e087407d8101109202e41de89030026247205cc101043a03ec007884909fe1a2c48c90e30bca1e6c05c410180fa01fc07d810121c21c2c7e291310e221e6c38a84ff0d16003c040807b196a04740b783bd1222155c1d4829082df24140d48934823b193495a410181f61a2c007808100f604041de81a90432212c42d864d0bd23ec465a4101801e03ec42280d110a21d844c340fb8be62254007821d00fa01ec080884912421aac87d890311824a5c3af8713228e03ec08f89190a020622080c5f30d1622540078101062a0ef40d492df126225a42f488590a02193403e808100f61fbc34b879b0e2a10b491f8188820322540078101108a28fc45f864f0d1601f403d80fb120a1794280880d0e26062408f9146820301f403f91310ec220949a2888f112a3ddc44240d1801e087403e807f108a44c442440b7843a02da05cd13d118102ce03d807f04c602cc7a4873481671a3403e808100be1894271407189920d0a02fc07b00fe0342007c895043a01c4442800f0172017c440928d00f601fc27b80b3017622dc46c864f01a3179c93e40b389ee01f40408901114202cc45d40bb865601f404084e11fc2513202fc1e300bd02e6007805f114a248405d891f215224642f684fd1182193c49380b921c502ee490800f114a230427b868d00fa020449380b383021eec270405f90f601f403f8875113644c4192875b0eda3d7444240599c2e37e42c88e0c801f064c05980d100f6020403f8d1b0202003c699907b1ce1003e04080d100f602cc0078d4500b2040408e81831a81003e059807b0102034408084e7206a34cc0c9805902de338408e8d4100be12d42568d391a7e0f4c69b80bb001e246c2fb9238817701ec040807f1026346a007c07b010201fc68d800f0176161c2d285991a22350c16f856b044234247ce915f0da6349486383e118a9064e02c81010166034408e807b0102034c273816f19c2350419f8d33032611b41388d388327020403d8d4103063512068c11d02020164059807b049a034c2348465067e09a4133816f22f213b42ea86490cce064c447822b032a0342126c11d02020164059824d04d20c74660826d00f601fc81a8d1704e609bc471427380fe01ec660816f19b2347c77f8d1904e312d402f426f9dbe00cc0868ff122d2106a136c29f203909a60598101063a09a47ff901c84d301ec059807f1a42047468f810100b2060c68b424d823a040402c80b300f6174c1348667067a223c632822b04ce03440b7824c84d3040402c85d32222099c8bc84ed1ab9099e08e810100b202cc03e807b19f233f40c18cf0849b064c0cac05f00f6060c69e84b519cd064e03d8d351a62337425a894512aa14244a041838d42017c4b7850512c9047602c851c820302cc03e807b00fe453c08088d3016601ec03f811d060a238c68a880f217e19f467f8cd9028e347208ec3c30202047412188e3053e441a08ec10100f2058408e410181660404a028fd4820302cc02c81010aaa00a488385cf11710406059807b010201fc11f8d1a80bf24744aa8325121501660598079091e10340b1810109de106420b8059091e040427791410be60c742068163018e060c2528899113e048402f4183891e13bc20c85f3063a04ac446824d047a09fc9828667195d01662f9831d03ba03540d3812b00b2093486941018be60c7420681631b26148423781dd1fb2069c09590de81731e6c94740b792064a5c46040b3814e092405980b7017202ec03e808100fe099c0c98101032a24844988959147e179427c913103061d7c31290f2832b01f4040807b00fe4a840e88797196a09a448c419392de065449e41018326026c050831d00f2449c2f9823f0c8a0b4c080830c84cf064c1378273014e01f403f89d904e2099c1368dff2222382a136c07d00fe11e449e890522621d8441287271255099e053826708f224f4192890484cf0c7403e808100fe383c6ff826d04ce174c34f8e011c261844702867b1c2109ce48493da84e301f403f8919120613f42f290ef118109be0c980a113b225bc490807d00fe28fc89883250ec220949a2888f04de228c2818d0511e109be2f9807d00fe08f42b0833f1bf909a6482892d1df644c20e8c07d00fe3f140e8891f12ca44c448641d19f8a3d2403e808100fe138427191151229065603e808100f625944aa8cb50f72400a0c9c193014e01e40c584cd0945064604d80a1014e27640b0823f24aa1e7407f824d0c6901c6697807081a3344c6a385911a7501c610e807d00f601fc2678269032201c464281d101a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c378411d801e1e32081c175141d040627e84790bce18843f780790bf61cec0ff820c81f713f43cf839100f103467458a8881770c4c7188308816f17ac2b740b38b764ce2040c5e5287d01fe2ab8cc324323c7203ed3d3140901362f381c7009901ee756858d1d3101e623c85e50466499c1c785b30262078483c404da8a24f8a009cb231362023c54b400f9136004c439804d001e01ec03c881d25b617ec7af8868801f01ec007801310e601343fd86590cde16e444785bb00f220744598675262225d203dc00f002621cc02687fb0cb219bc2dd876d0566500c4ba800f002621cc03d807f04c61ce41c9886c80f3226c02687fb001e01e47f1807d00fe004c007865305f601343b686111ff501e602687fb001e004c46e8fe3103a4b6c3b686112805013603c81ff020202042aa9255009a003c059808d014202ec33884bf00260d144ec80ff062a08fc07d829f08461914769815a8167004c1a2817a81031d6c009807d0166040a03cc0d1016e04043a3800f00260d1418a8079117623840c082d711ee0b1c9b2820305f901e63a380b7020217cc026800f0cb23b54986866f097e16cc03c80ab11a2155c0d494451e8501e608085f30f6a004c1a280790102276477a818b094203fc0f99329070a479a05bc11d01a204043a38013068a003c03c8983015602da08ec0d1020208fc0098345001e19ac03d807f014e0bbc68a40d18eb61d1c009807d01a2317494b88ba820304040268737001e047445985bb0cde195c45441018e6e004c03d807f110607fc1318747113a4c3445040d1917e4c3446e404d8202059c06887f91db608fc009800f118e236432b804d065622ea040c23f00260d1403e808119ee276446188c7119613e48fb416781a21d6c009807d020701fc12a88be8203034439b801300f601fc131889c81a31d6c94b88750f6a1d1c39b807d010201ec03f81670326040c0c181ff05ba0b5c08f863922660344080826102de24b2068c07d0102229c06888ac8307040c0c98167001e1ff43da87470e6e192c03d807f110602349718195030632e4453886b1159065618b80792266059478b812b02523bc482c80368207064c0b38013001e1ff439b83450c9601e403d807f032a220c0468317020632e445385e911fe22b40b28f1720aa3bc43bf41958e6e07fc0d583ad032906ae3a3930d0e6e01ec03f8cb91141065645981011269064e0b38193032a0ecc10941958e8e064c0ff82dd023e0b5c31c81672266065444087b50e6e01f4040807b00fe138c34a84fb04c220da0cac4a50926190c253923b0be2004c1a28079062e084c03081950a2a3f2c167419587e20ca209bc5f1081e04dc2eb419383260b24441800f03f223da0c9c1670026003c3a383450cd60b6408f8fb30015061e32382c705b2047c91d84531de1059e00988050eea1d1c03c823f02ce2f8c35e83bd002606040ff82dd05ae047c163912721d20c841a581bd22d2077a0b3c7470026003c1a28079030e276404681ff26560b5c163912721d2059c0c4cfcb1bd9061e00988050eea1d1c0c381ff040e191c163864505b209ac94841878e8e003c0c087b505ae18dc31c862f0d22060e03e8081126a03444ae4181935a07fc16e82d7023e0b1c4f381a90ddd05be34a84e2823b093c00941038e6e004c03d807f04c622ca080c07b00fe521a07dc013068a17cc11f910713b203ea068c4f909c502ee05d800e8027003c00980bb8cb2195c4734013801e21ec05a80130cde468c44440b791ee4c34468401390f61fec05b800f016a1fe476d87990eb601e4040807b002623dc4ba865901a2244411f80bb009a0c842149419014e25a465a8934809b1a948cc804c81a301f403f82fe81771fec3da8747001e01f404088d1261a07fca0c808d12d20ef4270895c809b17ec94e888e8027003c05a80b704924a1c18c87f91db601e400985fb009a22ec46c821f117e00a405c809f135a519c0d589a2809b02dc3fd80bb0e8e01e404f89ad009a07fc9c086ee81771d6c94b874711ba224c98640b9847e027c1cc40138aae003c05a80b704921fec943875b0172520400940b980fa01fc45d88d91ebe0bfc45f40138ff61e643ad870d00fa4a5c05c8013030a02ea009d0f5002502ee7af884481733d7c51f40b7801e02d405b88b31142220c3fd874703fe4c3444e40b78bce003c05a87fb0e6e01ec03f826103fe220c44440b38eb64a5c43a4013848246dc48290e3147d003e10e887b001e004c434400f801e01ec03f82b304c61cec3b881c10699017e3ac8ffa801f003c41d800f10ca003c02f885500f608744248013106e01fc13187351e92034202fc00f00f608744248013106e01fc13187391e7e017c44a9147023e471c420405f801e2194059885510b2225402f8c4d0431017e345800f043a2124327801300be20da059c21d001e212442c8013106e13dc0594013816e003c432821d124e004c4b2807d010201ec4aa848d02dd02de05c801300fa020405b895901761c2c7a484e5128902ee05c80b701760874490807d00f6004c4ac84fb030d02de05d8013043a02dc08e891f09f60874009891f112a1aac03e81010996462c08185fd111d047644a80bb00fa020403d807f030613ec0c0811d226207343af848b0e26062408f8b30823b2254355811c8307004c44040b78026) (ReplayFast.packedGroup 6 0x12fc00792eb00da046405787fb10061ff43da87c9014605ec2f08c9e814728740598b8480db4bac0078ae901e601b451f903f022e2e2495c8c2880db1a34426817b165e2ebc8f08ad4805b028c062851d00da00b408f83a700c6011400783a90bea458483e8fe5059a19a40d682ed20ba07bc324849b24d211cc6ea80e10b3a30046e48e99095e29b2070c66f0ff6200c3a387c902a6324427b81c48147031402e851d00da17c41d3806305da372409581ad030e3c2464d81451c52065c2b0828a81070cf4051406d874e020c2f8806c80bb01742ce4083825604a40228083014e1602051c2ef13963a2202ec1191235011602e804501c20e9c2f881ad2892129491d86430926028c11b81750a2a3eb47e540a3874e129432385f1035a0c5c1d580a327de11f40d28cf503ba05ae121809281c30e9c02e85f1289204a40958035076a26d401b841105721c248fd406d825604a40708440806b04ac1d385f1035a512418b8035046e05d412281df1f5a0e52022c05d062e0e9c4a98483270e04a40cc804503bd017606283a702d613244a9805d23ae40a492e849300d905ae2f8816a830f171487382ed1d5905ae13383a72892031408c821921f643b434f816b075208cc2ab8cc3234619a433c81ff0ff6078c3a3818705ba192408f81ae82d705ac4f4891b137e2e145bb8b5f038e239210cc69b02320e9c062813904d60ea41198219198608447d1805707e24802135cd01001e27a448d8c03015e1fec134c7470f6a300c4f78f2d08e610ec20084dd26a618e4595947113c5079e3948f4703cd099e5368a23132229fc4048a3684c32d045c78c23181620244fa425196a62ed49dd421d85da0dca107ca6d023229a20f4c3a71e4e0fc42c241a99d4e326c0a88e2882bb167496a891a827f1d143a68edb0f921a8c7ba89f8825b2cbc4f289ab175d04862ce816c81ff2cbc09289e481d3083c4d1812d286502ce3a3930d0eb630945708a3f05ee1fac8b5825109aa2742057d1131b1101261de81a8801f003c05784cf0006012452640af801e086c53c851d0092003c5e58bd316b614342618135099a04f46f240498092286a03ec68b027d01260578049040a159c1248345042601f415f82e71c6d012607f80b314e203a4059834500920c749cd80af039629e4345864f283629942f184c3279e08749de80a70bf204841da40498166012453c8adb15b214745689051098603fc8c082131c8503fe266800e816702cc50240c1899e461a059c0b3001d02d61928388816734bc07440af94e601265dd800f815e29dc0248a2f149a196450d8393103e29e40f4923525b6003c30891aa809329cc057800b015e02cc07481ff00920c742f980ff0d063bd40c586b100e3442403840b3943602cc53b40af94ee02d450d8a7314ee03a43b78a792346057414a8b7d16e64aac5c0406b9fc61fec3ad8f1300d60bda010c5570bde421c0578385082a00840608232846f11f4a2140d18bf617f4068420b8a0206568d1819481d329e44c48a2f01d2286c3a48a4c81d3086c0748a7680d717ec03540e9846e03a41058a790ca61a2c8d182611abe279c1d9948127fe1e1408f84a1097e099c3b485ae84cf099c53c4261811a07fc3c385e5163a46d45b4423781d2082c1309419046d09864f383b32902047c9d4934311b60c42074c20b14f203a48d1826102ba099e4d48a1d051a2c9a130c6530d1626ec5be8aa10bce432a074c20b12b60eb426480e91105082e0558a7280bb01744a941cd8e9e082a0b5c0150156273c5e7829d162504e62b28031048a077c09c816a802b005458f81cd0cb202ac33787fb0e8e00548e789f6839b02ac5a1801584c20cac05586590cd6099c1348015039a4a8c6b38c371032207440f81bd0e8e1d6c3aa90e7063e29ec12485f304da3a2c1358fcb1742215c520426d845a08fc7678a40839b02ac133801504d2073446681bd2662140c53d832b0cb2098c30893d904d719ac25f8549090602340ff930d22cd073619586590ed64f540e640158cb2500c8f680150bf6073613480ab0a061dd43b6868b0c9643dc10581cc84d302ac4c64267865602ac32c864b0cde1d5c91287fb100a1ff43ba8349131a140c2fd868b0c1a102c0e6c1cd14ba41c4539426186560982131c7450e8e3b6c3b682970d4909862dc889084ab16e412a87f7276631e43aa86111ecd09568418f610ec2184441291de849f184430b8932826306ec22a81311191093689c8a3682631e2c0984221864a405a10ec8af101e148471740b9810e0c5401480b88433021c18a80b8827f193434b874f0f961d4c8e3832b225604fc80b40d781ae3902106d235001d082e2f28430840f193c2f2896100f1080e327930f1e7e05ea0fcc22f0aba3fda0f1d1a723ea28540d989fa83bf0b4482c405b8f561d44164805b026a0b942c784ba81f7179407d4111822228720e8c68d27a107363468912835f129c1f88d531ad20bb46b186b9088506ae2f786f8832b17940b3412391ea29ac0918dce8327070c0ab860481cf0b9c783400fa5b64a8c22c832b05921dd43a786cf06920d2c9868f2b01ce06bc00741838f020edc05b41819126468c8da417b8d1a4272091cbb7024505d618b82ce816f081405b40dd874a03720b7c491202103be3b780ee82cf082c31486331f81003e007924e8263)) (q (ReplayFast.packedGroup 6 0x545bc420b802a2eba0fdc015180d07de00a8b2e83d300545d141e7802a2f5a0f1c01516dd073600a8ace838b005459141c3802a2f920d9c015178d06be00a8bf0835b00544c841a5802a27720cec01513e1065600a8b1683270054584418b802a2bf20c3c01514fd060600a8a8c82fb005444b417b802a2b920bbc01515d505ae00a8b8882cf00545ef415d802a2fea0a9c015177d051600a8c12825b00546144121802a2e5a08dc0151755046600a8ab4822f00545a94113802a2d12088c015155103d600a89d281e700544e440e1802a2912062c01513f1030600a8a608177005456a40b3802a29b2057c015152d023600a8a0c810300544d8407f802a288a035c01514a9017e00a8a3680bb00544f24055802a2702026c64f00990126608800e8047123c007402181a605aa00ac0211472196402480231106017400a864b00be4ea433787fb10021ff43cc86cb0006283c2f38a630a3617ec89184010856264c02a89b880bf0eb4011404980ba00540118049001e079c53780218046017401080490046008402e8015001e14242ab8f5f1fee056c2fd91d90b6601fa010c0030046220c035805d002a00844be8055001e142496c82951441008601188831bd607fc02e80150a4a017c02a8021277a4e8413285b302cd017e0358023002a14947f4897b130a17b402f405582ca0152035c01500d6179c1468a0280d7008c00a84ff00bf468c42f402380be28cc5438003004602340ff801514ba13f43258a1f261a35fc79f8b388047017c543806b00ba0c5c00a805f0006297427e911310061f24040800f02ca460c40c8535015e0c840de8a51061a068c8048022815f01ac88987f91db6017c9518a32810301ac88988030f92017c0018a5d002a1424949406b898e005202ec06b00be2a1c02e805f00d6290404087fb0e8e3f7c0ff87f91db60054001802314d21c9c5284081802a14943358729041d01ae02e80150a4a000c44181ff23464f0c33987fb0e8e3f7c51e84fd032901760018a1714261a3c00a80811431015618b86f31e51005602f801500aa01740358a1d14f628c451f8a81065e0e4c3ae881f05ee09ec8ef406b863619ac35781d304390176057801500aa01740598a11144a284c49d8a210bde468c03540b380ba000c0798022815f005402f9419015d015600a805f017602cc0b8941900aa29ea059c0bb002a017c0578ee70166520401181ff00be192c5198a87131a2974986868b039902ee00a80c1018a0174189864b12e6008c9d081ff01c203cc51289fb12fa1a2c280829b1036217c116824f0b6617bc19080ba81e707fc0708181041625fa070ca17030228aa062c05f015d030600a805f018202be50e80af14f5030633592208167017c50f886f060d01560148835060e262a00ac055002a017c4458307002a2874057c1811461015605980150bde02bc4fe9367275a0152059c015142a060451440af8cb206044fd8055a346220c0ff81b2802b017c3358a1f1466002c164805f14a2005432c8249063a2a1c02a832b20d6098c12a855d05ae29040ff823f014502ae24784910c8617cc08d818a814717cc13c80f504fd017e055800300be16ec18e81190be613240438d01031619bc88491d710020d0c1c786cb1fb208f477585fb03fe275496b4083a266003a031cf9b05010066a24801880bf07dc2b3805d800605da02dc4ef001d015e880800e80ab3f8c3fc8edb041a2012023c04721164d5a023c69503f64b4c38787131e7e1dcc16e82150699011634584f70a12435c405862d1e921f7201ac64f101500b602f9436802f4c945148a51142a4f745294007840a0d92001c017000e1334001895f0c7e030200bc007099a000c1738007099a000c00b802d067a0e9c031946f0256257c31f927b0d0e06b42e08f0924d20f6c15e8c93287623f435985d116a208a42618878805b001ca37812b099a000c4af8491006a00bc8164017800e13341d380470006076c031800306f5001e02283a7000e00b403185f5002e0ea43348557198608cc17683f707e2480402b900920861b149768d62808b00b40228119240a001c06289e91806003c34683a700ba19c49a087fb0bc209a2022c055008a005e2fa8007074e12848aa80170c86338a022c05507522a2416680c5001e0114003802d014612fc04189f11712301c8e7848d00b61d12041c4bf00aa03140078045000e00b405189eb025a141404184011e6a11cc1f881e90a6640ec0ff92850f89020e08983c50386270202ac02d000e09842f1805480db1a34036806080ab17c4062800f008a001c01692eb13d61a3402a84bf02ba203404187af025a1f9c9e389c080ab001c062802d13d60e9c2509155002e122c02a84410802048400740a3943a26c45848193165d01b60888053024a080c4e04061a77628da016c5f112a60b8402a84c905aa001e02283a700c600b4264895309063d149c382ef032e0cf400389cb1c4236fc0a38e86800f254c1d39387033a17c48eb848309920ea40039268805b0e9c0318045018a003c01684a7094a12fc321806d075217d403091611fca0b3417683f707e207fc6b192010762490c28e86b11b0242b42ce877902fa192c33689370c321ff40bd8a3e810728fc5c48c071dba30a2036c0c5008a0e9c01684a50926147402e8083063642c4053848b094e) (ReplayFast.packedGroup 6 0xd7c18581750c8e14f2006c02901360c5c0078087137a068c37a802f1212003404e80ed216e01bc019801f06160d3c11b8fd30971006e4138001003616448f18dc2803f0c5c0148087013626f40d186f5005e242400680ed001e42dc07883fd069e08dc08a84b8801b0c5c0ef800d015a007c1698198805f003c4e2809b062e021c4de81a10dea068c0ef802f013a03b4047834f136a00a404d8d4d06020c8413783170346022c37a81a103be003c04380a1021608dc25c40a185fe00dc38488150bae168411b838d071e017c0c380c103021f7c23c9279085d023e18b8087013626f40d086f503be0c2c0ba86450686095c392402f8052021c056801f0c8e0ae4778400f801e022406180cb019a00bc05891b71a91003e18b869f011e46dc05081df008a003c32382e106160c3c01b82a31831003e18b804503be00a400782f90a820bd40d186f5015a501c65f40a185ca0a32047c3170d3e026c04782f101620be42378b9281370c5c121830f061a19149f3408f808a0c5c0ef808f0dea32fc7788037061e01246c98e70811f26f4358404585c60bac17c403d8052002a01ac3172736059401182f903be14f4175902c806305549b08164805300d4a0c803102c200a48b985f3005e50147e5803c805300d4a0c803100520c5c11f8309226e191c07285f3005e06442aa4031862e439401a9419005e0c5c022853d006200bc0c44031806201c2022c647006a506401783171e3e08ec0db80a11c5500d601a8165062e08fc4ca9141061a0224178822f0d6100d605382ff013600a400a85e3006a1a2c32683170be608fc8938087061a03443228321046201fc19b808e806b061c03f84f7013605543458029014e09b402291070bf600d2022c029014e09b404d8155002a19341908044806b37c401a409b81de026c01182f92756003a077c68d013600a400a80a702ba17a413b80ef062e17cc11f9127061a0b1c19081f9052e01fc0b381ff260211c204dc0a701de00a40b2823f0aba17cc16d8ff70bba026c03783330aa903be0148015014e05742f485f3050204b410780cf0b6e03bc3f287cf1d8a07fc77a8b3f0d6103be11f82390be61874a1285fb055a00f601e8dec814f08fc2f980a711a6238c3588351056d033e23c812c8163059417d408f825a079c03e816a80a7004c44180ef0027004c7738281002a004403f82730f7d004ea0c8011002a0a042a9826d21ce005404691d500fd002600980110d5e0bb40d5821304fe35c47cc8da700a6074c469816510ce002407b82d480a7015409a805c80271be418980110d5e40942f78171053e0bb4109827f1ae2498c6838013016209bc32791c71e7e014c04793bb0d1605da058c111011e078a029cb3902b9009e14c82d88023009ca0c8010804f047c89a86430c7e3ad426483af00a607540138f0906f9014e89a849309923ad4357854f07d23f4c6b14011823e44d424984c91d6a1abc008854f1fa60e7a008c003023e3ad426482cf075e02c411a913500461a3414f86430c7e256c00a838f04da1abc1b18367019e1a7c01380530b9600440ff815f00fd033e11a81d3053e0d5c08f86af01fe0cbc25f8143094e128c00183af073a256c1c7848b0c7e190c0118ed704da0054975868d19620cb432e851113fe41140b687ab0502100406784bc865f074c11a811f01fe0a7c1ab86af00063ad41d7839d12b644d4136838f002a4bac245863f0c86008c76b868d19620cb432e851113fe41140b687ab0502100425b80cf8bbe0eec067944a865b044c09280c482730a7c09c42758bc600520afc64d02bd04e6057827502710ca608f83238046128a18fc0311fa50c4622e806e846f08dc096850502890bfe27b84f9035d02de0e281cd02ba1a2c05b416985ea30b417c803102d10bf6011805a801f13c400742fb89e6003a17cc4f5001d0bd6209800e85e3105c00742eb8832003a172c519001d05960b2800e85c7125400742e1892e003a098c069026107e68c981f8803f0c4c00f42c18aae0b0216fc64d10d50b6e8c9879c85ab50648c642cfa83222c2010c0c7004105be1d2816e859b17cc04342c98ac60bd211cc31704710b062f785be857719344cb42b98ac60b6a15bd0370851027ea32809e855f14440fb40b98bee02e2153c47903890a860c384fd05210936132824d053e13f49108186849b0604345827904990a7e00181ad0a02030214eca4b14de0cac516424d84fe093403f429985960b2408b4139815e4eec08840a5838a08140e64019a60631ea002c315027202240528435006e00640868004852f21dc089423985a608e2149c05f030203844ef80b28523000c060416382c6003a147c4fd13bd0a36881800e808f071c0234015802a2a12036c01500d9018600a806084a30054128413f802a04fa068c01501a1093600a824c81ff005407f4013802a004a145c0152859014e00a8052809f00540274285802a1c1205fc015017d00fe00a803e80ef005403b4281802a2a2213fc015211909ee00a89c284f3005438d4277802a100a13ac0150ae509ce00a934a84e300545ce426f802a3052136c01526e909ae00a8ae884d300549704267802a3f6a132c0152045098e00a8f1884c300541fc4255802a2d8a127c015237908de00a93488467005449c4219802a235210ac01512d5083e00a8978841b))) (q (q (ReplayFast.packedGroup 6 0xa7c3458187007206b204cc0af02f605dc088868b01f5024e14f801504fe024c8d687e5016e061c1269424812703040d680b30302061c046827d0d16184440d408f873a0bac0fa406f85fa477429040598526061a029c15d038606bc0f189df023500ce0fb8113143a064c147818a805f008c2b8401b828a04b406288090241004e00d8013075a0b04661401b8026006c03f9419075a156c001831906b200bca328785110602e40ff82670fb2128408f84bf0066268c0b782eb05fe255c11b809905ba1d143a68edb0f924a4c13d403380fe0eb42ad94650f0a128425f811f0172099c44181ff0bf6000c2fb828101be04a4086829f0732174c4ab82dd05f2026411b813e805f004c00d83ad28ca091c009835900365064009807f0006155c87a912304ce00cc17f89c5046e220c2599009045a07fc1d6855b28ca1e1496085f706d223cc1408f9f005e04a44d182c9137a3b640aa90bf1e9e32cc2fe8152805f047c75f810d12ae179402c802f02ae0692019c88303fe0eb42ad94650f0a000c04182eb0942047c4d184bf0252043414f805712ae0b742818099005e1d348858032804b033c0ae401b80260eb40018281018e00942fd85ef0aae220c25982c122460da47c28deb200e07b4671805112b6020c03780d326c6003c78d82ed1fa6006a012c0530026032c4418f8503fe17bc78183ad00060094108900703e207bc234808f0126020c133811f05420346137895700fd00960018f030026220ca0a8deb1f0a155c2f783ad19c60144041808f13b6181c7e980250181032e00980cb1106402425940cb818e004c0658882819b124425040cb802615d42bc8f85075a000c2599123200e338c4ad8083046e27141888ec91d82351c2138290818f0d64009c18100264bac14080b3030e11141484055818a01540ce403d825a00f40b540c3947e11e408d405580aa017408280f281630c94345869704421d3c3b08326815b02b451f40a385ea448c2ab85dd054a160c05184411d96003409940ad838e03ca053c2b30c6649143f6876d0b661d1c16b81ff040a499c00a409f82aa140c02b40998bca06ba018cc891b4e05046b8402989b2380a00cd17103d623a2002c029006208fc2f98087062a027c32282d30bba006418680a7000a02646d682eb1de1029e168864701ca155200cc23f013e191415a8ff7280e0b6c83440058be6001400c409f847e17cc18a81b521d2031ca0282ab233e3f542ed80058822001203ec07d00fd00c62fb8029062a021c11f809f28ce03a401840a385ea10ea050c29f1cda099c128408b82ee1a2c09c40798006155c4418ce3200e3e14843808f0965017e1278232808b07340e2811b035e06cc0e582b304b100f617b821f045a034201cc7ef00f21e6c0ff842b27920a6a019c19d040e0692018c557014500be2f2811a803f0a9c50e401d83ee292c05d82b308e1003e00685ef00410036010800d03fe037401480870aae160c1dc921d001e0c5c00e90f10252029a00ec021001a07fc04385570b060ee490e80dd0072003a006c0330bce000c00e91b7007a00340aa800f046e007c50e81f70062062a00fc68d0c9e1a5c96e81d0803b003c0198003003a13e40d981c502ba12140f1401d801e1a3400e81132272048200ece07004200a404386b1001e0c5c017801f003900e60b080a6803f193c0ca80210052021c312812b003e40c4778401f801e00cc18b801f02aa00e43de82af09bd00e615987750e7a02b2017ce070d62003c3468033005e047c4ab8195007221fa017ce07001e00840148087062e0076a19801d21e205842ab80a6803b00741dc8693094e160c2a291c28043000c01980150052022c010805f0bd605f40224021804205ac00a8033011608149868021035e085400a80291e7e0b7c017408b804228740fb8003014214140458003054d02860148219005d022e2618021007a00a4045805f072e0f7c245802f0113022417c408b82aa44740b24045840600ba01ec02905fe24bc017402180520084005403983160cac0ca4021807a17c402283170d32074c00980390aba008432082d10446022c2a686ed2169022e0e98029062e14ec1b083030dea0282010c029007a17c405880130aba01140e9808b0042030c2a690b905da0de2061d0b50f2611bc81385df060a253201cc0390a9502c608980150066081401e85f102ba17ac022868d09f2057c58d8956815b45bc12e403da36e00f2053c037048a3e9404ec5dd011f11a4037408b8052011400a808f01160274050c1d31db244ec2a6409d862e0c2c19080330bd61934014809b013a007c0d9409da57e02ca045c3170052022a04dc5eb0c9a081405292bf03ed023e18b830b061e0a8c0148045011e074c1a0408f9e6e250a022c029062e0114733802e808b0c5c0b281df008a00a432382d305f2022401b808b8dea074c0054039a5d242d2019c029011900be18b8165004614f418b8165008a077c89490f0803f0acc187830b045a0c849b8400f82ca003a006c029062e077c00680c9003e068437a8943005e00e4043866902521c2401b8887070e04da017c0870c8a3bc41d08136803f021c18b869f003e0d1404d81df001e05c4179835f215a0dac18581bf0c8a175c301846f044a08dc6e48e7d1d12382497a81090512402a00fc0c900520c5c20784151286) (ReplayFast.packedGroup 6 0x6c52b84c302064922009c00f0036283c5378a2514ae005454081c709fe04942618047002618cc3a682d88037001451280151502007c4c9801b06dd007e0078a6f14ae0054540801f006a291c7ac8a38803f003c00a8a8114de130c52b81cb144a193c34684f70a0a1d8c9018a6304822a1a00ec00f0426025408182bf1c710056002801d002a1a3401184a1071e0c8c08f863300422a1c7bb8a8b20c61f543a782d91449005600280210d562a1c0018a630bd2289400a9141012a3ddc545801f057500865dd8004803f00140018106803b132c0024015801e00144c98501083a049407385c1002a2a2c3df8e6d03fe31ec523401b801e000c531850114ae070409285e90c9e29bc26180130e9a4d544064015801e295c2b38213141e3ac408182bf188605fa009c7130f920614a27894f013d00460208074801f086c002400d9d2e0544711400b895e29aa004c25729150016002800b001a05f41834005800a0024005929900190016004800b001a060436684e90502001414285fd007d003601e800b001e008c87c800d053e00441378013003e0984012864f0d161a5c3ba82712489004e0058013052a0a02009c011001a004c14f81f7143a0204089850d038e47049e6401384de0a7c005864f0026468c23a40138c9e002c004815d02ee04b403b80a70201003600588830016003c00683ad0105003600780230016004c2f7800c80270214044400d8022003413381ff0012047c007802300160b9c13282bf075a43e42be8e73008a080473c842501a10046007800b0bea0ecc051400f84f2003c2d983590015003e007800b0bde01e44ad400f8006006c14080df046e003c3278113003e4e12007c68d0006004c008800f003a123411b8031002900760fb81fb009a017200dc295001500563f786cb02da3354200824b0015004e00580bb015e07340bb848d0c9e13e4288865d003500460c0800b00260054008820b0326197424685110c9e006e9c481e102d900463468009064a00748cb864f0021005600980bb023202bc327919680270024005829f09f2004c05d81cd023202fc057865d0a22320c7a882cb03fe4822009c4f9006e13e414f800b002200cc0ff8c83005a070a008c1f70a222ef2005c015000600f40c0800b00260044010801b09f2029408d80330389006e0c0800b003600440108275007a0054326919701c1006e0098011004209d4005803d0302000c00a81c3003602ec10581f709f2026c455401380fe009c13a800b002600240028254804f002c00180390be6021c05591d700e20e742b28fd9047a0272005c00304da002c00480050046000c013829f00be03840178071037100be0c0803d064a0024002831f067a0bbc1348dbe804f013c0248187007a060400a864d0d16202c76d8027063a02c403f4027804644d40c0803d064a00240029157005e015c2818026809f00f40c080150012001403e811680930024002803d03021a2c00180150c9a149435880490516030c7aa91410159012601e81810d160c9401e80150c9a4fca016c2b3005900f6004806a80370514192820a802700240028267053e0054326803d0026006c0a992f3041500f600a864d0012292c07a8167050607a201cc009037100de001811a80673f7c3a28edb064a4adc0aa80b3005f19747a885030a22015a016cb59005a140c288815500ad0046004800b000a000c14f826d002201fc00980e1002a19341338697134a060200dc6970ec21e7c79f8173202d004e004800504ce0a7c062826301e617cc05a401180120014136829f04ce03d40f4807f059604947a6400b8016002600d803300221be42f98008802301fc009855d005e00cc011801b002200dc0b4826f053e014a01bd221003500ce00d9419011a006c01b86af214600cc060403780060a7c019868d003600441378061038900ce03f801b002217b427c868d00c100c6007829e805f506400d4027828a3414106401b8006004c14a826d004e0bfc00d92eb00b1009e001802f0636008c88480490062006c12980130aba009c04780368063058c09490f0804f000c024801b04de004c14a92eb0066099c018811f009e01840138277007a00e2019c0330389013e34c802f0062013c00d831b0439013e011818d039e015c02782f88063004c14a801b0092094c011802f063604f48848003094a128c3ec83d307da015403681a7039e16ac0f5827f05da00c2036c69904b60b1419c40558046129425183ed005e0c6c02487d90412006c129813d00261a7c037856105e226f406a81271c6a319c078861b0fa10126017831b004604f4884801300aa047c19484a522920fb41ce85f300de0bc402480370ac226f41768d628093058c024905b009d015600d807f0532000c2f9805504ee00e416c803d8e8a3b6c7e2803d09fa070c35381e280ab004c00d80030d9a09b403f80538532099c7a6402f8006006c009802f00fe1b341368055024a0282017c013052a000c137801b053e099c975879f00a600cc017808a809f3d5c1e34039947e13f408d401b800600e403f804f0c9e003c63d82cd002615740ad86750bf601b400d800f053e4e247c182370642008c17590e926523bc2036c6cd04d900be00a829f040a01b40174039802600e42f0936704d500e6001800f002600e414a92ea8073030404981810132)) (q (ReplayFast.packedGroup 6 0xf6c2d9800f002e009423980130002002c00684a10006008c8d280290022134c3038eae801b303c1e88475006d002e2d180068013003c003800900160eec25580190002168c00b8025000a01ec0068e7c80330024007800b095612bc0128229027a3d5c6e4400b802e002c012800708be0222004c02d0c7a011c34c8017004a001453580871cfe006473a8c650012175a00cc017004a16342c4800112ce3a0200bc0050069003650582b30061001e0128013000a0034026802f008a009c31f8017008a151c25184a100aa140c08f838f037a359c50889fd146a001c519400d8036008400c8005006a004c109800d002e0f446078003005638dc8f680968057021c04180810c2609f200cc08908da11ac0328c65000a0064017857e8033003c00280130426035c04b80591f5e0cac2948e88801b0014109800f006a14a47d78e3d006638da005c0030019001609e800500160194029803f062a0af4738803900760df40c68045061e1904013400b800a0094005801900e60af200cc005008a009c32090e900e2324a005c0250016022400580050192006401d82bc803311ac22f805c801700640129107001500160128019000a01d402b80f700fa3ae47cd802b007a002c75d864105a2009c0168079005e405201ec00500ea00941c183e30081002e00080711b7e0724742800b1d0d00ae7cd800501ee01d475c807d003200041248f99217e3e047e9819f02f200ac02f8e691c4235ec69480db00861b8a002c03d07de001403680190942129c31f86430c8e12440fe810e807b001402386990d36018a002c03d005a18fc1e68025007a011c02083d7009a003c016864100320ffc09e8f0300a6364c09180a9000a130c5354041a82200b201ec051005e085c0f6803d0d321a6c6f9403d87de50440134019803231fc01e8049008201bc013804b11d1012611389671fb100f603a8cc6803331fc198804100de009c34c869b02b2006201bc68b14fa00c45108a830306282a008c02500d6168c006802908ae0dfc2c88401002212ac5354011804a168c8d28e7d0c0e3abc00e80010c22004475680e307ea326a00ec22b0039004630885911d5a0f041fa83e70f16326c74886d9002100a601480370b46469474f8fab01f203f40d44037804a00340148037003603ac224803d0092013c04593ab1d41013e7578e9f0b92173c2e980bc8093003c0128049000201a47ab8eaf1d3e174c9f08e6f1d1207947e78e09217e372497a84af145901260248f5705523aba024c025045100f600d80290c2600de73b93ab1cf900a60068025001e12ac53580291cee00dc00d91a508ba181c8b18e811c3e14ac2fe8c0880530094006800f095629ac014801b006f14a45334029804a11cc8d28607045200040549307050e164401783f507ce327474980e3002635fc09887e2801b39d4014801b004a46943038e9d001a184474d400d87ea325403b800c805339d400780eb0c36184c74d8e9d006e166c781808b00023a64225852914b6013c01e8e95083e00a47478e2307de054464a403d8ba64f847358e850376019a014c4010842107c6958e8f219e063c0148e95084234ac35b8322806712ac043400f801e009601b8048801f003c7538d931eae022c01e85a3281d00762ed85df0d3218f4013400f801e29ac009850d14f9003e01280571cf6007403f808d1d52009402b8e7b0b360004009858f00c200cc02d800f010a4f8474340338962143450e8a3100661ecc40f923480c3021c286808280b700fc0308e86803b140c34c85ef0be61724013801d010e18fc288805a804b0094755408d811a023c75585890b163a5c0009251079d023e2d980470d32259c0048526811b16cc023869901a601d41148e7b000218442c68eab00ff002474b400586421a6c002807f061208ac054408b9eae4512044c3cf07060332007c00f0539005e0078016810f003c45a4085801e07ca041c00f27810206007825e800b04ec002407f801e076203ec00f280901e6007899c80ef003c9eb4075801e22ba039c00f11f901c600788ee80df26cc002406d801e4fe2035c00f1ab101960078e5a80c3003c359405f801e361a02ecca300090166007932480af003c61c4055990a0012029c00f280d013e00793be809b3c8c00240499e1a0012023c6890009011635580048083199c002403f801e0cf201ec00f058500ee00781dc8073003c0eb40378b82001201ac00f057d00ce0078a4e8063003c529402f8b860012016c6870009009e3428004804b17f4009401f801e0b9a00dc01b003e325a00dc01b1c4a00547518147029a009c6e2401b800a006c0078c74803f01cc0168e25003e00bc0128d2c805f003c0ed8197033642541d8402d80e6052c8be80279f3235f2012c025027a3712012c00f03b600ec06c8073025e0ec40c68e05001e203c73c81b103b605c47fc8065107e20e415882b301221b6c37f811d05d2141c85b8ea4803f001400dc4cb1d46006c6be8f991b8a051c0a48c971fe6389200dc14d029e050c7128c971f02371200ac4cd0009004e0078a57002a2a04512801b0026264c016801f004e009408f8a470396040c12c402d8d1a00943004027801e006c5078a57144a193c00a8a81003e0c8c25f81cb004e000c531402789fa17b48bf4025801e00d200fc00f14de0054540850509ee) (ReplayFast.packedGroup 1 0x3e00540038001008a013401383e70c7e475a000c009004a00042cd800707ce1284001802309220c4400e4001800a0024017800707ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29552 : (runProg 6 (evenMask 217) (s29552,get4 s29552 0) p29552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h56 h64 h76 h79 h84 h90 h91 h100 h106 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R (R Z5062 u20 20) u84 84),Z873,Z873⟩,⟨Z1871,(R Z5794 u107 107),Z1871,Z1871⟩,⟨(R Z2851 u53 53),Z7348,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4159 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1128,Z1128⟩,⟨(R u100 Z2061 100),Z6788,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z3118 u122 122),(R Z7696 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z386,(R (R Z4367 u91 91) u127 127),Z386,Z386⟩,⟨Z1484,(R Z5327 u90 90),Z1484,Z1484⟩,⟨(R u62 Z2368 62),(R Z6936 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3443⟩,⟨⟨Z667,(R (R Z4907 u20 20) u84 84),Z667,Z667⟩,⟨(R u1 Z1678 1),(R Z5483 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2610 u122 122),(R Z7134 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R (R Z5083 u20 20) u84 84) u90 90),Z943,Z943⟩,⟨Z1928,(R Z5837 u127 127),Z1928,Z1928⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7444 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4195 u91 91),Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5214 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6854,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3231,(R Z7758 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z443 12),Z4443,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1553,(R Z5367 u90 90),Z1553,Z1553⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6981,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3500⟩,⟨⟨(R Z701 u110 110),(R (R Z4937 u90 90) u91 91),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1743 106),Z5516,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2651,Z7200,Z2651,Z2651⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4063 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1062 117),(R (R Z5109 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1975 u110 110),Z6337,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2957 121),(R Z7530 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4263 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5241,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2248,Z6890,Z2248,Z2248⟩,⟨Z3325,Z7816,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z548 12),(R Z4591 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z5406 u90 90),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨Z2490,Z7024,Z2490,Z2490⟩,Z3546⟩,⟨⟨(R u12 Z770 12),(R Z4964 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1788 u36 36),(R Z5599 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2700 100),(R Z7249 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3757⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨(R Z1101 u30 30),(R (R Z5146 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),Z6743,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7604,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4327 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z5292,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2319,Z6911,Z2319,Z2319⟩,Z3376⟩,⟨⟨Z631,Z4644,Z631,Z631⟩,⟨Z1643,(R Z5438 u91 91),Z1643,Z1643⟩,⟨(R u121 Z2548 121),Z7071,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z5021 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R Z5718 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2772,Z7278,Z2772,Z2772⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R (R Z5067 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1895 u53 53),(R (R Z5801 u107 107) u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2879 56),(R Z7359 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4167 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),(R Z6796 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3123 u122 122),(R Z7738 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4386 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),(R Z5338 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2404,Z6953,Z2404,Z2404⟩,Z3449⟩,⟨⟨(R Z677 u30 30),(R (R Z4913 u20 20) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1698 65),(R Z5492 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z7158,Z2619,Z2619⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3903 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5089 u20 20) u84 84) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1945,(R Z5852 u127 127),Z1945,Z1945⟩,⟨(R u57 Z2938 57),(R Z7450 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z294,(R Z4219 u107 107),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z5220 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2191,Z6867,Z2191,Z2191⟩,⟨(R Z3235 u64 64),(R Z7764 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4518 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1559,(R (R Z5383 u90 90) u107 107),Z1559,Z1559⟩,⟨Z2459,(R Z6992 u28 28),Z2459,Z2459⟩,Z3506⟩,⟨⟨(R u7 Z707 7),(R Z4944 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1750 100),Z5536,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2661,Z7211,Z2661,Z2661⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5116 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6661,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7588 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4282 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5259 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6894,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3333,Z7847,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z555 12),(R Z4598 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5422 u91 91) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u110 110),Z7037,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3566⟩,⟨⟨(R u12 Z776 12),Z4977,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u100 Z1792 100),(R Z5607 u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2748 117),(R Z7254 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4123 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z6749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7643 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4336 u91 91) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5301,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2334,Z6919,Z2334,Z2334⟩,Z3384⟩,⟨⟨(R Z646 u79 79),Z4651,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1650,(R Z5456 u91 91),Z1650,Z1650⟩,⟨Z2570,Z7079,Z2570,Z2570⟩,Z3613⟩,⟨⟨(R u1 Z828 1),Z5030,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1857 100),Z5725,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 Z2789 62),Z7289,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1903 117),(R (R Z5810 u107 107) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2885 56),Z7390,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z268,(R (R Z4172 u20 20) u84 84),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5194 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6835,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u62 Z3181 62),(R Z7745 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4399,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u125 125),(R Z5345 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2413,Z6965,Z2413,Z2413⟩,Z3455⟩,⟨⟨Z681,(R (R Z4919 u20 20) u84 84),Z681,Z681⟩,⟨Z1718,(R (R Z5498 u91 91) u127 127),Z1718,Z1718⟩,⟨Z2632,(R Z7178 u28 28),Z2632,Z2632⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4050 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1951,Z5971,Z1951,Z1951⟩,⟨(R u57 Z2942 57),Z7487,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z298,Z4228,Z298,Z298⟩,⟨(R u56 Z1191 56),Z5228,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2200,Z6880,Z2200,Z2200⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7768 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z497 12),Z4527,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1569,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1569,Z1569⟩,⟨Z2472,Z7002,Z2472,Z2472⟩,Z3522⟩,⟨⟨(R u7 Z716 7),(R Z4950 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1754 100),(R (R Z5558 u107 107) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2665,Z7225,Z2665,Z2665⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4087 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1083,(R (R Z5121 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u7 Z1992 7),Z6719,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z7592 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4291 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5277 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u12 Z564 12),(R Z4614 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1634,(R Z5426 u91 91),Z1634,Z1634⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,Z3572⟩,⟨⟨Z799,Z4986,Z799,Z799⟩,⟨(R u100 Z1845 100),(R (R Z5624 u107 107) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2758 117),Z7261,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R (R Z5165 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2024,Z6759,Z2024,Z2024⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7688 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4343 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5316 u90 90) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6923,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3390⟩,⟨⟨Z652,(R Z4672 u127 127),Z652,Z652⟩,⟨Z1654,(R (R Z5463 u91 91) u127 127),Z1654,Z1654⟩,⟨Z2585,(R Z7085 u28 28),Z2585,Z2585⟩,Z3617⟩,⟨⟨(R u65 Z847 65),Z5040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1861 100),Z5736,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7297 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5822 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2894 56),(R Z7401 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z285,(R (R (R Z4186 u20 20) u84 84) u127 127),Z285,Z285⟩,⟨(R u71 Z1158 71),(R (R Z5207 u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2164 106),(R Z6844 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3201 126),(R Z7751 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4427,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z5351 u90 90) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,Z6975,Z2429,Z2429⟩,Z3472⟩,⟨⟨Z690,Z4923,Z690,Z690⟩,⟨(R (R Z1738 u36 36) u42 42),Z5510,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2645,Z7195,Z2645,Z2645⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨(R u117 Z1053 117),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,Z6281,Z1966,Z1966⟩,⟨(R u57 Z2947 57),Z7518,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4254 u90 90) u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,Z5236,Z1210,Z1210⟩,⟨Z2212,Z6886,Z2212,Z2212⟩,⟨Z3321,Z7781,Z3321,Z3321⟩⟩,⟨⟨Z519,Z4548,Z519,Z519⟩,⟨Z1581,(R Z5397 u90 90),Z1581,Z1581⟩,⟨(R Z2480 u64 64),Z7016,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3530⟩,⟨⟨(R u7 Z723 7),(R Z4955 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1758 106),Z5575,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2671 56),Z7235,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,(R (R Z5140 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u7 Z1997 7),Z6731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4311 u90 90) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5285,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,Z6905,Z2310,Z2310⟩,Z3359⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨Z1639,(R (R Z5434 u91 91) u107 107),Z1639,Z1639⟩,⟨(R u121 Z2541 121),Z7050,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5005,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u100 Z1849 100),(R Z5637 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7268,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3786⟩⟩,⟨⟨⟨Z194,(R (R Z4138 u20 20) u84 84),Z194,Z194⟩,⟨Z1124,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1124,Z1124⟩,⟨(R u56 Z2044 56),Z6780,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3114,(R Z7692 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z367 71),(R Z4348 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1470 u30 30),(R (R Z5321 u90 90) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),Z6929,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3428⟩,⟨⟨Z657,(R Z4732 u127 127),Z657,Z657⟩,⟨Z1658,(R (R Z5479 u91 91) u107 107),Z1658,Z1658⟩,⟨Z2599,(R Z7118 u28 28),Z2599,Z2599⟩,Z3632⟩,⟨⟨(R u65 Z854 65),(R Z5056 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1865 100),Z5745,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u126 Z2818 126),Z7329,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z881,(R (R (R Z5064 u20 20) u84 84) u107 107),Z881,Z881⟩,⟨Z1872,(R Z5796 u107 107),Z1872,Z1872⟩,⟨(R u117 Z2863 117),(R Z7355 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4162 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z5178 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u100 Z2067 100),Z6789,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z3119 u122 122),Z7730,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z387,Z4371,Z387,Z387⟩,⟨Z1485,(R Z5332 u90 90),Z1485,Z1485⟩,⟨Z2401,Z6940,Z2401,Z2401⟩,Z3445⟩,⟨⟨Z670,(R (R Z4908 u20 20) u84 84),Z670,Z670⟩,⟨(R u65 Z1689 65),(R (R Z5487 u91 91) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u122 122),Z7146,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7446 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4196 u91 91),Z291,Z291⟩,⟨(R u71 Z1169 71),(R Z5215 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6857,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3232 u64 64),(R Z7759 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z446,Z4462,Z446,Z446⟩,⟨Z1554,(R Z5371 u90 90),Z1554,Z1554⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6982 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3501⟩,⟨⟨(R Z702 u110 110),(R Z4938 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1744,Z5519,Z1744,Z1744⟩,⟨Z2656,Z7203,Z2656,Z2656⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4064 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1064 117),(R (R Z5110 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1976 u110 110),Z6359,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2961 121),Z7561,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4271 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5242,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2249 12),(R Z6891 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3326,Z7827,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z550 12),(R Z4592 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5407 u90 90) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2498,Z7025,Z2498,Z2498⟩,Z3547⟩,⟨⟨(R u12 Z771 12),(R (R Z4965 u91 91) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1789 u36 36),Z5600,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2706 100),(R Z7250 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4118 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),Z6744,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z7627,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4328 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z5293,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,Z6912,Z2320,Z2320⟩,Z3378⟩,⟨⟨Z632,(R Z4646 u127 127),Z632,Z632⟩,⟨Z1644,(R Z5441 u91 91),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7072 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3609⟩,⟨⟨(R u1 Z817 1),(R Z5023 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1854 100),(R Z5719 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7283,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R (R Z5068 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1897 u53 53),(R Z5805 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2881 56),Z7365,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z247,(R (R Z4168 u20 20) u84 84),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6802,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7739 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4387 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),(R (R Z5339 u90 90) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2406,Z6955,Z2406,Z2406⟩,Z3451⟩,⟨⟨(R Z678 u30 30),(R (R Z4914 u20 20) u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5493 u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z7167,Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3919,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1948,(R Z5862 u127 127),Z1948,Z1948⟩,⟨(R u57 Z2939 57),(R Z7452 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4220 u107 107),Z295,Z295⟩,⟨(R u71 Z1175 71),(R (R Z5221 u91 91) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6869,Z2194,Z2194⟩,⟨(R u126 Z3302 126),(R Z7765 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4519 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1560,(R (R Z5384 u90 90) u107 107),Z1560,Z1560⟩,⟨Z2461,(R Z6994 u28 28),Z2461,Z2461⟩,Z3517⟩,⟨⟨(R u7 Z710 7),(R Z4945 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1751 100),Z5540,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2662,(R Z7217 u28 28),Z2662,Z2662⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6677,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4283 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z5261,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2280 106),Z6895,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3335,Z7851,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z557 12),(R Z4599 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5423 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),Z7038,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3568⟩,⟨⟨(R u12 Z777 12),(R Z4978 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1794 100),(R Z5617 u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2749 117),(R Z7255 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6753,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z7645 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),(R Z4338 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5312 u127 127),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2336,Z6920,Z2336,Z2336⟩,Z3385⟩,⟨⟨(R Z647 u79 79),Z4668,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1651,(R Z5457 u91 91),Z1651,Z1651⟩,⟨Z2576,Z7080,Z2576,Z2576⟩,Z3614⟩,⟨⟨(R u65 Z840 65),Z5034,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1858 100),Z5726,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 Z2790 62),Z7291,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),(R (R Z5816 u107 107) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2888 56),Z7391,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z269,(R (R Z4182 u20 20) u84 84),Z269,Z269⟩,⟨(R u7 Z1146 7),(R Z5200 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6839 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 Z3182 62),(R Z7747 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4418 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1530 126),(R Z5346 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2415,Z6968,Z2415,Z2415⟩,Z3456⟩,⟨⟨Z683,(R (R (R Z4920 u20 20) u84 84) u127 127),Z683,Z683⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5501 u91 91),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2634,Z7189,Z2634,Z2634⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4051 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1954,Z6175,Z1954,Z1954⟩,⟨(R u57 Z2944 57),(R Z7491 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4231,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u56 Z1197 56),Z5230,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2204,Z6882,Z2204,Z2204⟩,⟨Z3318,Z7778,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z499 12),Z4528,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1574,(R Z5390 u90 90),Z1574,Z1574⟩,⟨(R Z2475 u64 64),Z7003,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3524⟩,⟨⟨(R u7 Z719 7),(R (R Z4951 u90 90) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1755 106),(R Z5565 u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,Z7227,Z2666,Z2666⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,(R (R Z5122 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u7 Z1993 7),Z6723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z7593 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4306 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5278 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2297,Z6899,Z2297,Z2297⟩,Z3351⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4618 u107 107) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1635,(R Z5429 u91 91),Z1635,Z1635⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩,⟨⟨Z800,Z4989,Z800,Z800⟩,⟨(R u100 Z1846 100),Z5625,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2761 117),Z7262,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R (R (R Z4131 u20 20) u84 84) u91 91),Z141,Z141⟩,⟨Z1119,(R (R Z5166 u20 20) u84 84),Z1119,Z1119⟩,⟨Z2030,Z6760,Z2030,Z2030⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7689 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4344 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1447,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z6925,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3424⟩,⟨⟨Z653,(R Z4690 u127 127),Z653,Z653⟩,⟨Z1655,(R (R Z5473 u91 91) u107 107),Z1655,Z1655⟩,⟨Z2586,Z7091,Z2586,Z2586⟩,Z3618⟩,⟨⟨(R u65 Z849 65),(R Z5041 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1862 100),(R Z5737 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7303,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,Z5823,Z1919,Z1919⟩,⟨(R u56 Z2897 56),Z7407,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z287,(R (R (R Z4187 u20 20) u84 84) u127 127),Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5208 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2166 106),(R Z6845 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3203 126),(R Z7752 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4434 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R (R Z5364 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2449 u79 79) u107 107),Z6976,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3489⟩,⟨⟨Z692,Z4924,Z692,Z692⟩,⟨(R u100 Z1739 100),(R Z5512 u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2646,Z7197,Z2646,Z2646⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4059 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,(R (R Z5102 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1971 u110 110),(R Z6311 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2948 57),(R Z7522 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4255 u90 90) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,(R Z5238 u107 107),Z1222,Z1222⟩,⟨Z2213,Z6887,Z2213,Z2213⟩,⟨Z3322,Z7791,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4550 u127 127),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5398 u90 90),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2485,Z7019,Z2485,Z2485⟩,Z3531⟩,⟨⟨(R u7 Z725 7),(R Z4958 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5576 u127 127),Z1765,Z1765⟩,⟨(R u56 Z2677 56),(R Z7238 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5141 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1998,Z6733,Z1998,Z1998⟩,⟨(R u57 Z3029 57),Z7598,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4314 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),Z5286,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2313,Z6906,Z2313,Z2313⟩,Z3372⟩,⟨⟨Z620,Z4624,Z620,Z620⟩,⟨Z1640,(R Z5435 u91 91),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z7051,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5006,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u100 Z1850 100),(R Z5642 u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7274,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4139 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R (R Z5172 u20 20) u84 84),Z1125,Z1125⟩,⟨(R Z2052 u36 36),Z6782,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3115,(R Z7693 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z368 71),(R Z4350 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1471 u30 30),(R (R Z5322 u90 90) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2358 62),Z6930,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3433⟩,⟨⟨Z659,(R (R Z4904 u20 20) u84 84),Z659,Z659⟩,⟨(R u1 Z1663 1),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z7128 u28 28),Z2602,Z2602⟩,Z3633⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1866 100),(R Z5752 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2825,(R Z7333 u28 28),Z2825,Z2825⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R (R Z5065 u20 20) u84 84),Z882,Z882⟩,⟨Z1893,(R Z5797 u107 107),Z1893,Z1893⟩,⟨(R u117 Z2864 117),(R Z7357 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4163 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),Z6790,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3120 u122 122),(R Z7734 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4379,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z5333 u90 90),Z1487,Z1487⟩,⟨Z2402,Z6942,Z2402,Z2402⟩,Z3446⟩,⟨⟨(R Z675 u30 30),(R (R Z4910 u20 20) u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5488 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u122 122),Z7147,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1935,(R Z5842 u127 127),Z1935,Z1935⟩,⟨(R u57 Z2936 57),(R Z7448 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z292,Z4203,Z292,Z292⟩,⟨(R u71 Z1171 71),(R Z5216 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6858,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3233 u64 64),(R Z7760 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4466 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1557,(R (R Z5372 u90 90) u127 127),Z1557,Z1557⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,Z3503⟩,⟨⟨(R Z703 u110 110),(R Z4939 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1746 106),(R Z5520 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2658,Z7204,Z2658,Z2658⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1067 117),(R (R Z5113 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6387,Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z7568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4278 u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5245,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2252 12),Z6892,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3327,Z7828,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z551 12),(R Z4595 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1606,(R (R Z5417 u90 90) u127 127),Z1606,Z1606⟩,⟨Z2499,Z7026,Z2499,Z2499⟩,Z3563⟩,⟨⟨Z772,Z4966,Z772,Z772⟩,⟨(R Z1790 u36 36),Z5601,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7252 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7628,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4334 u91 91) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z5296,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2321,Z6913,Z2321,Z2321⟩,Z3380⟩,⟨⟨Z635,(R Z4647 u127 127),Z635,Z635⟩,⟨Z1646,(R (R Z5442 u91 91) u127 127),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7077,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3610⟩,⟨⟨(R u1 Z823 1),(R Z5027 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1855 100),(R Z5723 u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7287,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R Z5071 u20 20) u84 84),Z897,Z897⟩,⟨Z1899,(R (R Z5806 u107 107) u127 127),Z1899,Z1899⟩,⟨(R u56 Z2882 56),Z7380,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z262,(R (R Z4170 u20 20) u84 84),Z262,Z262⟩,⟨(R u7 Z1141 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z6808 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7740 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4391,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),(R Z5341 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2407,Z6959,Z2407,Z2407⟩,Z3452⟩,⟨⟨Z679,(R (R Z4915 u20 20) u84 84),Z679,Z679⟩,⟨Z1706,(R Z5494 u91 91),Z1706,Z1706⟩,⟨Z2623,Z7168,Z2623,Z2623⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3939 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1023,Z1023⟩,⟨Z1949,(R Z5868 u127 127),Z1949,Z1949⟩,⟨(R u57 Z2940 57),Z7470,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,Z4223,Z296,Z296⟩,⟨Z1182,Z5222,Z1182,Z1182⟩,⟨Z2196,Z6874,Z2196,Z2196⟩,⟨(R u126 Z3303 126),(R Z7766 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4523,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1562,(R (R Z5385 u90 90) u107 107),Z1562,Z1562⟩,⟨Z2463,(R Z6996 u28 28),Z2463,Z2463⟩,Z3519⟩,⟨⟨(R u7 Z713 7),(R Z4946 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5552 u107 107),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2663,Z7220,Z2663,Z2663⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R Z5119 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4284 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),Z5262,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6896,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3337⟩,⟨⟨(R u12 Z559 12),(R Z4600 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5424 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z7041,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3569⟩,⟨⟨Z782,(R Z4982 u107 107),Z782,Z782⟩,⟨(R u100 Z1797 100),(R Z5618 u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2755 117),(R Z7256 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R Z6754 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3092 u64 64),(R Z7648 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4339 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5313 u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2339,Z6921,Z2339,Z2339⟩,Z3386⟩,⟨⟨(R Z649 u79 79),(R Z4670 u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1652,(R Z5458 u91 91),Z1652,Z1652⟩,⟨Z2581,Z7083,Z2581,Z2581⟩,Z3615⟩,⟨⟨(R u65 Z843 65),(R Z5035 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1859 100),(R Z5731 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2792 62),Z7292,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1909 117),Z5817,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2890 56),Z7392,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z270,(R (R Z4183 u20 20) u84 84),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5201 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),(R Z7748 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4419 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1535 126),(R Z5347 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2418,(R Z6972 u28 28),Z2418,Z2418⟩,Z3458⟩,⟨⟨Z684,(R Z4921 u90 90),Z684,Z684⟩,⟨(R Z1735 u36 36),(R (R Z5502 u91 91) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2642,Z7191,Z2642,Z2642⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4052 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,Z6219,Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z7508,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1202 56),Z5233,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2207,Z6884,Z2207,Z2207⟩,⟨Z3319,Z7779,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z503 12),Z4531,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1577,(R Z5392 u90 90),Z1577,Z1577⟩,⟨(R Z2477 u64 64),Z7006,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3527⟩,⟨⟨(R u7 Z720 7),(R Z4952 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1756 106),Z5570,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 Z2667 56),(R Z7228 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4091,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5125 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4308 u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1296,(R Z5283 u107 107),Z1296,Z1296⟩,⟨Z2299,Z6900,Z2299,Z2299⟩,Z3352⟩,⟨⟨Z599,(R (R Z4619 u107 107) u127 127),Z599,Z599⟩,⟨Z1637,(R (R Z5430 u91 91) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z7048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩,⟨⟨Z804,(R Z4990 u127 127),Z804,Z804⟩,⟨(R u100 Z1847 100),Z5633,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u117 Z2764 117),Z7266,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4135 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1121,(R (R Z5167 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u56 Z2033 56),Z6761,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3106,(R Z7690 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z365 71),(R Z4345 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1461,(R (R Z5319 u90 90) u91 91),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z6926,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3425⟩,⟨⟨Z654,(R Z4691 u127 127),Z654,Z654⟩,⟨Z1656,(R (R Z5474 u91 91) u107 107),Z1656,Z1656⟩,⟨Z2590,(R Z7097 u28 28),Z2590,Z2590⟩,Z3619⟩,⟨⟨(R u65 Z851 65),Z5045,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1863 100),Z5741,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u126 Z2815 126),(R Z7310 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7413 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z288,(R Z4191 u90 90),Z288,Z288⟩,⟨(R u71 Z1163 71),(R Z5209 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u106 Z2171 106),(R Z6847 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3208 126),(R Z7753 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z436,(R Z4435 u107 107),Z436,Z436⟩,⟨(R u126 Z1546 126),(R Z5365 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6978,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3491⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨(R u106 (R u100 Z1740 100) 106),Z5514,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2648,Z7198,Z2648,Z2648⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4060 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),(R (R Z5104 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1972 u110 110),Z6329,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2955 121),(R Z7524 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4256 u90 90) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),Z5239,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2215,Z6888,Z2215,Z2215⟩,⟨Z3323,Z7792,Z3323,Z3323⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R Z4551 u127 127),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R Z5402 u90 90) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2487,Z7021,Z2487,Z2487⟩,Z3534⟩,⟨⟨Z758,(R Z4959 u91 91),Z758,Z758⟩,⟨Z1776,(R Z5580 u127 127),Z1776,Z1776⟩,⟨Z2694,Z7244,Z2694,Z2694⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R Z5142 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),Z6737,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z7601,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4315 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5287,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2316,Z6908,Z2316,Z2316⟩,Z3373⟩,⟨⟨Z621,Z4627,Z621,Z621⟩,⟨Z1641,(R Z5436 u91 91),Z1641,Z1641⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7058 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5010,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u100 Z1851 100),(R Z5646 u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7276,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R (R Z5173 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u100 Z2057 100),(R Z6783 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3116,(R Z7694 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z369 71),(R Z4362 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1472 u30 30),(R (R Z5325 u90 90) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2362 62),Z6931,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3437⟩,⟨⟨Z663,(R (R (R Z4905 u20 20) u84 84) u90 90),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5481 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u122 122),(R Z7132 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3635⟩,⟨⟨Z859,(R (R (R Z5058 u20 20) u84 84) u91 91),Z859,Z859⟩,⟨(R u100 Z1868 100),(R Z5789 u107 107),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2830 56),Z7334,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R (R Z5066 u20 20) u84 84),Z884,Z884⟩,⟨(R Z1894 u53 53),(R Z5800 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7358 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4166 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z6791,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3121 u122 122),(R Z7737 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4380,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,(R Z5335 u90 90),Z1490,Z1490⟩,⟨Z2403,(R Z6949 u28 28),Z2403,Z2403⟩,Z3447⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5489 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7155,Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5088 u20 20) u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1937,(R Z5846 u127 127),Z1937,Z1937⟩,⟨(R u57 Z2937 57),(R Z7449 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z293,Z4211,Z293,Z293⟩,⟨(R u71 Z1172 71),(R Z5217 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6866,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R Z7763 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4467 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1558,(R (R Z5382 u90 90) u107 107),Z1558,Z1558⟩,⟨Z2456,Z6988,Z2456,Z2456⟩,Z3505⟩,⟨⟨(R Z704 u110 110),(R Z4941 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5533 u107 107),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2660,(R Z7205 u28 28),Z2660,Z2660⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z6641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7578 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4279 u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5246 u127 127),Z1235,Z1235⟩,⟨(R u12 Z2261 12),Z6893,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3328,Z7846,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z553 12),(R Z4596 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1614,(R Z5418 u91 91),Z1614,Z1614⟩,⟨(R Z2501 u110 110),Z7035,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3564⟩,⟨⟨Z774,Z4971,Z774,Z774⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨(R u117 Z2746 117),(R Z7253 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4122 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6746,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7639,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4335 u91 91) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5297 u127 127),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2332,Z6916,Z2332,Z2332⟩,Z3382⟩,⟨⟨Z644,(R Z4648 u127 127),Z644,Z644⟩,⟨Z1649,(R (R Z5455 u91 91) u107 107),Z1649,Z1649⟩,⟨Z2560,Z7078,Z2560,Z2560⟩,Z3611⟩,⟨⟨(R u1 Z827 1),Z5029,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1856 100),(R (R Z5724 u107 107) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7288,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R (R Z5072 u20 20) u84 84) u127 127),Z909,Z909⟩,⟨(R u117 Z1900 117),(R Z5809 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2884 56),Z7383,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z267,(R (R Z4171 u20 20) u84 84),Z267,Z267⟩,⟨(R u7 Z1143 7),(R (R Z5193 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6829 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7741 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4392,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R Z5344 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2408,(R Z6961 u28 28),Z2408,Z2408⟩,Z3454⟩,⟨⟨Z680,(R (R Z4916 u20 20) u84 84),Z680,Z680⟩,⟨Z1712,(R Z5497 u91 91),Z1712,Z1712⟩,⟨Z2629,Z7175,Z2629,Z2629⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4049 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1044,Z1044⟩,⟨Z1950,Z5963,Z1950,Z1950⟩,⟨(R u57 Z2941 57),Z7483,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,Z4224,Z297,Z297⟩,⟨Z1184,Z5227,Z1184,Z1184⟩,⟨Z2198,Z6878,Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R Z7767 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,Z4524,Z493,Z493⟩,⟨Z1566,(R (R Z5388 u90 90) u107 107),Z1566,Z1566⟩,⟨Z2469,(R Z6998 u28 28),Z2469,Z2469⟩,Z3521⟩,⟨⟨(R u7 Z714 7),(R Z4947 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5557 u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2664,Z7223,Z2664,Z2664⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5120 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4288 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2285 100),Z6897,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3339⟩,⟨⟨(R u12 Z561 12),(R Z4602 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1633,(R Z5425 u91 91),Z1633,Z1633⟩,⟨(R Z2506 u110 110),Z7042,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3570⟩,⟨⟨Z798,Z4985,Z798,Z798⟩,⟨(R Z1817 u107 107),(R Z5619 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2757 117),Z7258,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7649 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4340 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5314 u90 90) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R Z651 u79 79),(R Z4671 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1653,(R Z5462 u91 91),Z1653,Z1653⟩,⟨Z2582,Z7084,Z2582,Z2582⟩,Z3616⟩,⟨⟨(R u65 Z845 65),Z5036,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1860 100),Z5732,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7294,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),Z5821,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2891 56),Z7396,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z271,(R (R Z4184 u20 20) u84 84),Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z5206 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6843 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7750 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4425,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1536 126),(R Z5350 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2423,Z6973,Z2423,Z2423⟩,Z3469⟩,⟨⟨Z689,(R Z4922 u91 91),Z689,Z689⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5508 u91 91) u127 127),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2643,(R Z7192 u28 28),Z2643,Z2643⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4055,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1051,Z1051⟩,⟨Z1963,Z6245,Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R Z7512 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4251 u127 127),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1203 u20 20),(R Z5234 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2210,Z6885,Z2210,Z2210⟩,⟨Z3320,Z7780,Z3320,Z3320⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨Z1579,(R (R Z5396 u90 90) u127 127),Z1579,Z1579⟩,⟨(R Z2478 u64 64),Z7010,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3528⟩,⟨⟨(R u7 Z722 7),(R Z4953 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5571 u127 127),Z1757,Z1757⟩,⟨Z2668,Z7234,Z2668,Z2668⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1089,Z1089⟩,⟨(R u7 Z1996 7),Z6726,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z7595 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R (R Z4310 u90 90) u127 127),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5284 u107 107) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2302,Z6903,Z2302,Z2302⟩,Z3353⟩,⟨⟨Z609,(R (R Z4620 u107 107) u127 127),Z609,Z609⟩,⟨Z1638,(R Z5432 u91 91),Z1638,Z1638⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7049,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3579⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5004,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u100 Z1848 100),Z5636,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7267,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4136 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1123,(R (R Z5170 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u56 Z2038 56),Z6762,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3107,(R Z7691 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z366 71),(R Z4347 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),(R (R Z5320 u90 90) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2351 62),Z6928,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3427⟩,⟨⟨Z656,(R Z4730 u127 127),Z656,Z656⟩,⟨Z1657,(R (R Z5475 u91 91) u107 107),Z1657,Z1657⟩,⟨Z2598,Z7107,Z2598,Z2598⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R Z5046 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1864 100),(R Z5742 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2816 126),(R Z7322 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,(R Z5827 u127 127),Z1925,Z1925⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7434 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4192 u90 90),Z289,Z289⟩,⟨(R u71 Z1165 71),(R (R Z5213 u91 91) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 Z2177 106),Z6852,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7756 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z440,Z4439,Z440,Z440⟩,⟨(R Z1547 u90 90),(R Z5366 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6979,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3498⟩,⟨⟨(R Z700 u110 110),(R Z4936 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u100 Z1741 100),Z5515,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2649,Z7199,Z2649,Z2649⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4061 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1058 117),(R (R Z5108 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u110 110),Z6335,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2956 121),(R Z7528 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4259 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5240,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,⟨Z3324,Z7796,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z547 12),(R Z4590 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5403 u90 90),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2489,Z7023,Z2489,Z2489⟩,Z3545⟩,⟨⟨(R u12 Z765 12),(R Z4960 u91 91),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1787 u36 36),(R Z5586 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2695 100),(R Z7248 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R (R Z5143 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),(R Z6738 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3031 57),Z7603,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4316 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5291 u127 127),Z1358,Z1358⟩,⟨Z2318,Z6909,Z2318,Z2318⟩,Z3375⟩,⟨⟨Z625,Z4628,Z625,Z625⟩,⟨Z1642,(R Z5437 u91 91),Z1642,Z1642⟩,⟨(R u121 Z2547 121),Z7064,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩,⟨⟨Z811,(R Z5011 u127 127),Z811,Z811⟩,⟨(R u100 Z1852 100),(R Z5652 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7277,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R (R Z5176 u20 20) u84 84),Z1127,Z1127⟩,⟨Z2058,Z6786,Z2058,Z2058⟩,⟨Z3117,(R Z7695 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4366 u91 91) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1473,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1473,Z1473⟩,⟨(R u62 Z2364 62),Z6934,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3441⟩,⟨⟨Z665,(R (R (R Z4906 u20 20) u84 84) u91 91),Z665,Z665⟩,⟨(R u1 Z1672 1),(R Z5482 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u122 122),(R Z7133 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3641⟩,⟨⟨Z864,(R (R Z5060 u20 20) u84 84),Z864,Z864⟩,⟨(R u100 Z1869 100),(R Z5790 u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2833 56),Z7338,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29552 ok29552)
