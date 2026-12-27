import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s31186 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401163) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 900814489246040108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 1103512761730449446) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 958563) (lf 7674737329858134196246) (lf 958563) (lf 958563))) (node (node (lf 1269899) (lf 954873081494143048) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 15435874390) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 891795194289242120) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 882806693846089776) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 136347495612440) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 9371981919621785370682) (lf 136902151184567) (lf 136902151184567)) (node (lf 14161633435) (lf 5682263784414951669772) (lf 14161633435) (lf 14161633435)) (lf 3227941)) (node (node (lf 14832345229) (lf 1116987273641295912) (lf 14832345229) (lf 14832345229)) (node (lf 106115691389105) (lf 9372063008604333998182) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 7305658332095684329492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473749))) (node (node (node (lf 1204359) (lf 94567060045864) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1116987273641803820) (lf 1400875) (lf 1400875)) (node (lf 113263322349706) (lf 134706147819630) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 828755800930730020) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 10469212184) (lf 253963) (lf 253963)) (node (lf 26941055115281) (lf 16643981418) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834291348) (lf 90166262005768) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 936853188446388286) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399583387) (lf 954873077937373256) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305045) (lf 6272568601973985820684) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 12819095703) (lf 1035927976698888232) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 134704133701640) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 7969849205141493235732) (lf 2040039) (lf 2040039)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 11543830572) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 134706147213406) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7969930278730879074340) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 12885426200) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 8412616117599299239990) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603545) (lf 936845484885409800) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 1071975470918910040) (lf 3326217) (lf 3326217))) (node (node (lf 1261056275853246472) (lf 8486367050803601473564) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1564735) (lf 9150611991234194735176) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 7969759128750899150860) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211583)) (node (node (lf 2885984291) (lf 139646433148968) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404162) (lf 134702523645972) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742821) (lf 6493992586751244533782) (lf 7315742821) (lf 7315742821)) (lf 3309935))) (node (node (node (lf 1630343) (lf 15033171979) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 13422477384) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 101165002031112) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161204) (lf 7969849215037097885734) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1712273) (lf 1144019866924613656) (lf 1712273) (lf 1712273)) (node (lf 105015777091751) (lf 9372062982216054931510) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 909834881834975240) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277079) (lf 7674755370644922777670) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 1144000075715493916) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 9150611997831264501844) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 828744804740546580) (lf 1876069) (lf 1876069)) (lf 3408201)) (node (node (lf 10773096719422698307588) (lf 126455380754476) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 927851487757353094) (lf 1103478676735262756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 7674638250666331865110) (lf 16040911023) (lf 16040911023)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 109960223064088) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 954857684774584364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 1103489672657010736) (lf 119310502125765) (lf 119310502125765)) (node (lf 974899) (lf 7969930271034297679894) (lf 974899) (lf 974899))) (node (node (lf 3020136461) (lf 1035937874518523976) (lf 3020136461) (lf 3020136461)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400518164) (lf 738675003700232200) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 972878686393663536) (lf 2089087) (lf 2089087))) (node (node (lf 83418980732527781374738436) (lf 1144050653250650136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 7822320312737077985344) (lf 16644513974) (lf 16644513974)) (node (lf 120960373571738) (lf 6493920523659648335884) (lf 120960373571738) (lf 120960373571738)) (lf 3260711)) (node (node (lf 1302559) (lf 12885426216) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 134700240912392) (lf 12953559225) (lf 12953559225)) (node (lf 15504007335) (lf 6494019607249497178132) (lf 15504007335) (lf 15504007335)) (lf 3490135))) (node (node (node (lf 1335435) (lf 100064618266664) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 116560447045686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5033730061) (lf 1103496271069052996) (lf 5033730061) (lf 5033730061)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1144000075715018776) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 7822257256844736544822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 891803990382395400) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293443) (lf 909834889216999492) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221098) (lf 954873079279550536) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001951) (lf 7305586270103599759372) (lf 53332690001951) (lf 53332690001951)) (lf 3244337)) (node (node (lf 12953297041) (lf 954873077803057192) (lf 12953297041) (lf 12953297041)) (node (lf 8338874188302428700867) (lf 1103463281961631756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876169) (lf 7969876226739257507860) (lf 1876169) (lf 1876169)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 136351925076026) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 765688905285599240) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 828759099599880230) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 15033171992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 8412670160794827784246) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 108863999754248) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 7674737351848366751806) (lf 3293453) (lf 3293453))) (node (node (lf 10404224882845128286218) (lf 900805693153017884) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 69823350956063) (lf 1117002666804592712) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272273) (lf 882806691430170636) (lf 15101272273) (lf 15101272273)) (lf 3408193)) (node (node (lf 6644129827) (lf 1144040757645852712) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276495052932) (lf 134702523662358) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 7969732112650693017622) (lf 7315693613) (lf 7315693613)) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 15435874315) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707655931444491223180) (lf 13422641224) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 936830091722391560) (lf 15101206729) (lf 15101206729)) (node (lf 16712130745) (lf 7969885243834116915238) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 1026930672914726936) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 8412580091001303466042) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 1071964470836232200) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522841) (lf 972886377472131142) (lf 3522841) (lf 3522841))) (node (node (lf 1279072873654419468) (lf 9150593952646429409308) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7084410014100092207262) (lf 1026943867054456918) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 107598678076771388835266596) (lf 675621314274443284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260747)) (node (node (lf 94569074278532) (lf 819749695953223724) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 1103490771363348516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144045712428351662) (lf 891813891356016662) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506557)))) (node (node (node (node (lf 548883) (lf 9328836632) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 1035922479141011500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270279) (lf 134701986332720) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 891813891624452122) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 123154362794070) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 891797393312530440) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902398014) (lf 7305793455477668479024) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954848892909928580) (lf 1008892084880736284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 9371900858127027437632) (lf 34638576050203) (lf 34638576050203)) (node (lf 794717) (lf 7305577262904345001996) (lf 794717) (lf 794717)) (lf 3408169)) (node (node (lf 4228112407) (lf 15033172008) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 134701985955848) (lf 4765294659) (lf 4765294659)) (node (lf 16577781927) (lf 7969786154746709934100) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 1597603) (lf 116553870016523) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 126456051843126) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7315529741) (lf 1103500669249847366) (lf 7315529741) (lf 7315529741)) (node (lf 958549) (lf 891813892295540772) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 11543085080) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 9150422830154240180278) (lf 12953460911) (lf 12953460911)) (node (lf 65427317907479) (lf 792726996127137800) (lf 65427317907479) (lf 65427317907479)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565254) (lf 136349911810076) (lf 100066162565254) (lf 100066162565254)) (node (lf 855786745484361882) (lf 1035937872303800392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913288357932668928030) (lf 6272586616372495335436) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424567)) (node (node (lf 105563720745104) (lf 116554004594728) (lf 105563720745104) (lf 105563720745104)) (node (lf 6778593349) (lf 134702523580428) (lf 6778593349) (lf 6778593349)) (node (lf 61030211084331) (lf 8781541973183208931348) (lf 61030211084331) (lf 61030211084331)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 12885606464) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 891789696731021320) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 882806693175001126) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 16643981336) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1008906378532274230) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 12348801032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 7453376426261984362564) (lf 3244303) (lf 3244303))) (node (node (lf 10671595675) (lf 8265096193911231774748) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405495) (lf 1026937269984608340) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1071957875780075532) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 1103490770423824406) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676909) (lf 7305658333195195957270) (lf 15906676909) (lf 15906676909)) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 16644104312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 693636807732150280) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 828759099868315690) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 1008922871206674456) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 8412616119798322495546) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554312) (lf 1071965570347876360) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277083)) (node (node (lf 14832345243) (lf 1116978477548781596) (lf 14832345243) (lf 14832345243)) (node (lf 9371810785588483047582) (lf 1035953265466703958) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676901) (lf 6493992585651732906004) (lf 15906676901) (lf 15906676901)) (lf 3490125)) (node (node (lf 1026915284114751620) (lf 8486340038001930223660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1103478676869480486) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958097) (lf 1071957876451164182) (lf 1958097) (lf 1958097)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 10470088732) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 1026915280154820652) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564335817) (lf 134703731900490) (lf 14564335817) (lf 14564335817)) (node (lf 2007267) (lf 6272640672762163413028) (lf 2007267) (lf 2007267))) (node (node (lf 774704907479523466) (lf 123152416636939) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 792723697592205320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114775742) (lf 891809489551409200) (lf 17114775742) (lf 17114775742))) (node (node (lf 116558702747780) (lf 7379472334386467536924) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104751532957843482) (lf 9371972915721065496640) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761885) (lf 666609716973174796) (lf 761885) (lf 761885)) (lf 3260715)) (node (node (lf 1302679) (lf 16643981352) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 108859503460360) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 936849887495585812) (lf 131407143297191) (lf 131407143297191)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 126453166161960) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 134704133816400) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 101166076379172) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 1035922479140667416) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 8412580088802280210486) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 972870983906312200) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 972891881070067792) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 7379562406379015110684) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 8486511190180933402696) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 8781388846397831544844) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 123158188507280) (lf 1144030862041055272) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907571876035) (lf 1103496267310956556) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133265261609002) (lf 972858889681436692) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457387))) (node (node (node (lf 319495) (lf 14227767307) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 12885770304) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 738671705165299720) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 972878685722574886) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187981) (lf 1144014369366392856) (lf 1187981) (lf 1187981)) (node (lf 11437512780695877238806) (lf 8486511180285328752694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865689) (lf 936853181466918920) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 8781541999571487998020) (lf 3195157) (lf 3195157))) (node (node (lf 12550660251) (lf 9371900838335818137628) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117047) (lf 1144030862041071700) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789603) (lf 7969885229540465754124) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1103512760656707606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503584176538449985582) (lf 6494019608349008805910) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539321))) (node (node (node (lf 221195) (lf 17046683659) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 792716001010696200) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 1071957877793341482) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14161207443) (lf 1117009263874179096) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1144016568389910586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007624) (lf 1071971067906097160) (lf 136354476007624) (lf 136354476007624)) (lf 3473693)) (node (node (lf 10537312397) (lf 94563771711528) (lf 10537312397) (lf 10537312397)) (node (lf 21475369022) (lf 9150621013826612281444) (lf 21475369022) (lf 21475369022)) (node (lf 56631493189671) (lf 7674584206371291693076) (lf 56631493189671) (lf 56631493189671)) (lf 3342673)) (node (node (lf 88858040197222780681601030) (lf 8412580083304722071596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852101) (lf 1103492970520854566) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941681) (lf 7305793441184017317910) (lf 1941681) (lf 1941681)) (lf 9059893259))))) (node (node (node (node (node (lf 155653) (lf 9060024344) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 900814490588217388) (lf 127005338427555) (lf 127005338427555)) (node (lf 12101460469257547055112) (lf 134702523826218) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1007735) (lf 7969885235038023893014) (lf 1007735) (lf 1007735))) (node (node (lf 1400971) (lf 109960223178824) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 868438) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 936831191234035720) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941693) (lf 891813893100847152) (lf 1941693) (lf 1941693))) (node (node (lf 46730922074131) (lf 1117015860944044056) (lf 46730922074131) (lf 46730922074131)) (node (lf 12886417590) (lf 1116994970223198266) (lf 12886417590) (lf 12886417590)) (node (lf 14765670602) (lf 6051198665889813790732) (lf 14765670602) (lf 14765670602)) (lf 3162407)) (node (node (lf 103914386137229) (lf 1144008871808172072) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575609) (lf 1144050653250650218) (lf 12953575609) (lf 12953575609)) (node (lf 13208400238163494748198) (lf 7674593213570546450452) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490133))) (node (node (node (lf 1335431) (lf 94567328481320) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 102266795671606) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436432453) (lf 1103500668712976446) (lf 5436432453) (lf 5436432453)) (node (lf 2023603) (lf 7305676355290286866468) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 900805692213133336) (lf 385035) (lf 385035)) (node (lf 35737416572945) (lf 17046683754) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 792724797103849480) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 972881985465417790) (lf 3227907) (lf 3227907))) (node (node (lf 84022336846697872777953286) (lf 109961632350236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 8265096218100487585864) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 6493929530858903093260) (lf 15101304989) (lf 15101304989)) (lf 3522861)) (node (node (lf 12953313437) (lf 1116992771199516712) (lf 12953313437) (lf 12953313437)) (node (lf 15235342531) (lf 134704670638088) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 7305793440084505690132) (lf 1892553) (lf 1892553)) (lf 3424613))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 125356808634426) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 666609712007053320) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 828755801064947750) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 13422362648) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 9150485880549023481910) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 972874282441244680) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 130854232637534) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 864776897476165660) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1035937872572366920) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890961617) (lf 828759097855049740) (lf 123709890961617) (lf 123709890961617)) (lf 3277119)) (node (node (lf 2886000675) (lf 1117015860944044072) (lf 2886000675) (lf 2886000675)) (node (lf 954873085387358340) (lf 972858891627593748) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 828752501456273430) (lf 893035) (lf 893035)) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 15301927012) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502259728) (lf 855765297221763080) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583256) (lf 7305793449980110340134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14027202705) (lf 954873077803057176) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 7379562422871689527354) (lf 105015777091735) (lf 105015777091735)) (node (lf 103971162662587912732344344) (lf 936856480001851400) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293463) (lf 7969930297422576746566) (lf 3293463) (lf 3293463))) (node (node (lf 1279072873654468628) (lf 8412724189696705167388) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200551866527) (lf 9150621005030519259220) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134604257418382426180) (lf 7010438369321756573716) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457353)) (node (node (lf 88255274378863047984037892) (lf 11543593004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 134702523777060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718415) (lf 7969786155846221561878) (lf 17114718415) (lf 17114718415)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 109960491499544) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 8412670155297269645356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1103490772168654896) (lf 13490512069) (lf 13490512069)) (node (lf 1007715) (lf 972859989193064470) (lf 1007715) (lf 1007715))) (node (node (lf 80999653353768227677749252) (lf 109960491778120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 747682203089190920) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 1071957878195994672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 774704900767809564) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 9150485886046581620800) (lf 136352328261814) (lf 136352328261814)) (node (lf 14094516378) (lf 828743704692031500) (lf 14094516378) (lf 14094516378)) (lf 3309863)) (node (node (lf 2080595991) (lf 13422362664) (lf 2080595991) (lf 2080595991)) (node (lf 12953559217) (lf 134700509380616) (lf 12953559217) (lf 12953559217)) (node (lf 16040911047) (lf 7969759133148945661972) (lf 16040911047) (lf 16040911047)) (lf 3178841))) (node (node (node (lf 1597579) (lf 100059182333963) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 12214517814) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241738765) (lf 1103500669115629636) (lf 6241738765) (lf 6241738765)) (node (lf 1108019663920054450) (lf 7969786163542802956324) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 327704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 837769592020877366) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641470487) (lf 936839987327189000) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 125354795368476) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221082) (lf 9150539933640156676168) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 7453160222693544607756) (lf 69825498701855) (lf 69825498701855)) (lf 3309873)) (node (node (lf 15100780689) (lf 1026930672914726952) (lf 15100780689) (lf 15100780689)) (node (lf 1613893) (lf 666609718919331852) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 7674737328758622568468) (lf 16711983305) (lf 16711983305)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 12482723851) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 792710503452475400) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 7305703377987562766374) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 15301640216) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 8486457137089800208438) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106505241) (lf 111063023042568) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 7969885257028256448574) (lf 3326221) (lf 3326221))) (node (node (lf 10404224882845061103626) (lf 8265042150715703230492) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148527) (lf 1144024264971468872) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844560) (lf 891813890684928012) (lf 123709823844560) (lf 123709823844560)) (lf 3440961)) (node (node (lf 11208532131) (lf 136347495776296) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404100) (lf 101165137092630) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 892973) (lf 6494001593950499291158) (lf 892973) (lf 892973)) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 1106026) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 136352864600136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399313) (lf 972858889278226440) (lf 14027399313) (lf 14027399313)) (node (lf 16711884985) (lf 891803991993270310) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812127763) (lf 1035937872303685656) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 8486367067296275890234) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 936857579513495560) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 972891875030270032) (lf 3162395) (lf 3162395))) (node (node (lf 10537361557) (lf 9371954881531346681884) (lf 10537361557) (lf 10537361557)) (node (lf 9371810785588751548590) (lf 123152416637014) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 13134604257418382180388) (lf 7305604288900155785236) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342667)) (node (node (lf 125355869642914) (lf 7379535393577343860780) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 1103496268921569316) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 936849887629803542) (lf 1958125) (lf 1958125)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 123154362794008) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 1116987273641639980) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013061) (lf 134702926594110) (lf 119311039013061) (lf 119311039013061)) (node (lf 679987) (lf 936849887898239002) (lf 679987) (lf 679987))) (node (node (lf 6346382602072256233604) (lf 126452897726550) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 972862187813158920) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310388927) (lf 7969876242132420296752) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558702747794) (lf 1116978477548240924) (lf 116558702747794) (lf 116558702747794)) (node (lf 32439015923739) (lf 1144019866924793920) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 7453151215494289850380) (lf 6510321693) (lf 6510321693)) (lf 3457321)) (node (node (lf 6375596055) (lf 15301640232) (lf 6375596055) (lf 6375596055)) (node (lf 6644342851) (lf 16443179016) (lf 6644342851) (lf 6644342851)) (node (lf 15503777959) (lf 855785094202769428) (lf 15503777959) (lf 15503777959)) (lf 3342687))) (node (node (node (lf 7158066364012550996100) (lf 9060401192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 12214681654) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6241689613) (lf 134703462727750) (lf 6241689613) (lf 6241689613)) (node (lf 2040053) (lf 909828290805055524) (lf 2040053) (lf 2040053))) (node (node (lf 1433745) (lf 900814488306286616) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 7379562420672666271798) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 101166478606344) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 108863999950918) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 139648446742556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559227) (lf 109958277021768) (lf 12953559227) (lf 12953559227)) (node (lf 12913288357382309134366) (lf 828752500785184780) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3506487)) (node (node (lf 123155906789520) (lf 1026937269984591912) (lf 123155906789520) (lf 123155906789520)) (node (lf 55531042054213) (lf 1103489670241091596) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930564976683) (lf 7674755343157132083220) (lf 59930564976683) (lf 59930564976683)) (lf 3359083))) (node (node (node (lf 1105927) (lf 13422362635) (lf 1105927) (lf 1105927)) (node (lf 103915460059301) (lf 123158187999296) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 909804095508938760) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 891813892429758502) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 17046683672) (lf 3288473609) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 1035927976699150390) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287332377) (lf 130854232637448) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 8412670146501176623132) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117051) (lf 1035944469373567060) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181492323) (lf 7231979437793722482700) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1103496267982045206) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 16643981323) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 738672804676943880) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 7969786166841337839658) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 1026937269984591896) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9150485882748046737466) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 936859778536783880) (lf 123159866671304) (lf 123159866671304)) (lf 3293467)) (node (node (lf 103914386186389) (lf 11543085096) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371806279240076607646) (lf 126450951569494) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369543845) (lf 828752501322055700) (lf 15369543845) (lf 15369543845)) (lf 3539277)) (node (node (lf 125355869642884) (lf 837764095804915756) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 134702523793446) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958065) (lf 7305766419586253045782) (lf 1958065) (lf 1958065)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 1204357) (lf 1204357)) (node (lf 1333088032240467976) (lf 9150611975841031946284) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 972891882211819716) (lf 134704134553680) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007251) (lf 828753601907441700) (lf 2007251) (lf 2007251))) (node (node (lf 774704907278172292) (lf 1117015861950873696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 15435907174) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 101166075904008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114710206) (lf 7969930285327948841008) (lf 17114710206) (lf 17114710206))) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 9371981922920320254016) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843421) (lf 8781316788803793485836) (lf 1843421) (lf 1843421)) (lf 3309867)) (node (node (lf 1564831) (lf 17046683688) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 134703462531080) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 972878684514615316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 9329000488) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 109963645616186) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103512764549021776) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 1071957877390688292) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 1144008871808172056) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 8486367065097252634678) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 101166881308680) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 114361558089808) (lf 3227913) (lf 3227913))) (node (node (lf 48929945329673) (lf 7822284264148849655836) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 1008916274808094792) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 828753600296828940) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440955)) (node (node (lf 123158188490896) (lf 125351037157416) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377182403) (lf 1103472078591655956) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261412394) (lf 7305604289999667413014) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3162479))) (node (node (node (lf 581639) (lf 1106006) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 747678904554258440) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1144050661371723958) (lf 101166210596902) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 11879456909) (lf 864793387331960856) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 8486529194683838267446) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769417) (lf 972881979022753800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 7969930296323065118788) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 1008892084881113116) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117039) (lf 8486511196778003169364) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007363) (lf 7969930265536739541004) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 15235113123) (lf 11543429164) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 134702523695130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538181550126) (lf 7969759134248457289750) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3187075))) (node (node (node (lf 352267) (lf 900819990092513334) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 139652204838996) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 101165136265224) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 7305793452179133595690) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 123151745466392) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 1026922976736215098) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554312) (lf 118753564753928) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3490077)) (node (node (lf 12684861589) (lf 1008900880973791272) (lf 12684861589) (lf 12684861589)) (node (lf 175926223028272) (lf 1117018059967381604) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7969732111551181389844) (lf 61029808136231) (lf 61029808136231)) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 864785693569187884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1103496269055787046) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906513073) (lf 7453367393773962166294) (lf 15906513073) (lf 15906513073)) (lf 9060024331))))) (node (node (node (node (node (lf 286725) (lf 1105944) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 9150485875051465343020) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460473106039095304) (lf 1103489672254357546) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 974947) (lf 891795195900248086) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 109960491614280) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 16643981398) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 972859988789870600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1810621) (lf 909828291610361904) (lf 1810621) (lf 1810621))) (node (node (lf 46731190542357) (lf 1144040757645852696) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 1144016568390074426) (lf 136352328261814) (lf 136352328261814)) (node (lf 14765670554) (lf 6124985642184786214924) (lf 14765670554) (lf 14765670554)) (lf 3211559)) (node (node (lf 121506572181645) (lf 12214255656) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575601) (lf 134699569741832) (lf 12953575601) (lf 12953575601)) (node (lf 13208400242012120989734) (lf 7969741118750436147220) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359063))) (node (node (node (lf 1597575) (lf 1105960) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 105565330604086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436432397) (lf 1103512763341062206) (lf 5436432397) (lf 5436432397)) (node (lf 1859795) (lf 7969759141945038684196) (lf 1859795) (lf 1859795))) (node (node (lf 385031) (lf 954848888546885656) (lf 385031) (lf 385031)) (node (lf 91880723694654925561987088) (lf 139654620758136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 101166210138120) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 1071961177267748926) (lf 3252619) (lf 3252619))) (node (node (lf 84023517438318590189256710) (lf 116558702215196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 8412670170690432434248) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832803997) (lf 828744804203675660) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 15100797085) (lf 864793387331960872) (lf 15100797085) (lf 15100797085)) (node (lf 14161633475) (lf 16442441736) (lf 14161633475) (lf 14161633475)) (node (lf 16711999689) (lf 7453367392674450538516) (lf 16711999689) (lf 16711999689)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 94567060389932) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292748) (lf 126456320278586) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 738667307118723080) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 7231889380094826070054) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 14227767320) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 9371846809433940754486) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 104465953177608) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7305793463174249873470) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 9371810766343270563868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 9150620998433449492552) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305049) (lf 7969786150348663422988) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 3422871587) (lf 1144039658134208552) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 1103473178237517846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742765) (lf 7305649325995941199894) (lf 7315742765) (lf 7315742765)) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 15301640203) (lf 40133852209157) (lf 40133852209157)) (node (lf 6936768500368374268044) (lf 125357748158536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448521) (lf 882786895388639240) (lf 14027448521) (lf 14027448521)) (node (lf 206716307144792) (lf 7969876236634862157862) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1204243) (lf 109956934729752) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 7822284280641524072506) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048106303450790821912) (lf 972885277557686280) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326231) (lf 936857580453101638) (lf 3326231) (lf 3326231))) (node (node (lf 1279072873654468620) (lf 8486511165991677591580) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200551833775) (lf 1117009263874359380) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134604257418382426148) (lf 7305586274501646270484) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490121)) (node (node (lf 10773348923200854310916) (lf 136350985551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 101166076616740) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718383) (lf 855785094336987158) (lf 17114718383) (lf 17114718383)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 116557292929048) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 954857686116761644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013063) (lf 1103496269726875696) (lf 119311039013063) (lf 119311039013063)) (node (lf 1007699) (lf 828753601236353050) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 1144024265575612488) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 15033253984) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 792718200033984520) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 7305766433879904206896) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108525670533) (lf 10469310492) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 9371846814931498893376) (lf 16644571321) (lf 16644571321)) (node (lf 1810525) (lf 7010429357724455305228) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 4228112411) (lf 14227767336) (lf 4228112411) (lf 4228112411)) (node (lf 12953526449) (lf 134701180551176) (lf 12953526449) (lf 12953526449)) (node (lf 16040911015) (lf 828759098391920660) (lf 16040911015) (lf 16040911015)) (lf 3277145))) (node (node (node (lf 1335443) (lf 102263909990440) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 123157516910646) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436383245) (lf 1103512763743715396) (lf 5436383245) (lf 5436383245)) (node (lf 991349) (lf 855785095276511268) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 5771690008) (lf 1187979) (lf 1187979)) (node (lf 11215908654132547092496) (lf 8412553067204515938358) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 47834326425623) (lf 972868784883023880) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 972885284000301124) (lf 3350935) (lf 3350935))) (node (node (lf 86871553228934) (lf 126454307012636) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844155546) (lf 1008916274136924232) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 7674521151578461880332) (lf 69825364418639) (lf 69825364418639)) (lf 3359031)) (node (node (lf 15101075613) (lf 109958276907048) (lf 15101075613) (lf 15101075613)) (node (lf 6778560579) (lf 1103472078054785036) (lf 6778560579) (lf 6778560579)) (node (lf 2040009) (lf 7969885233938512265236) (lf 2040009) (lf 2040009)) (lf 3408231))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 109964048269376) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 101164465094664) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7969786164642314584102) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 15435874328) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 114361557975048) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 891817186132803646) (lf 3162383) (lf 3162383))) (node (node (lf 87421711769747) (lf 9150485866255372320796) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 9372062992111659581512) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683)) (lf 3473729)) (node (node (lf 11476967587) (lf 139646433312808) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1103486372377247766) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 828753600967917590) (lf 1941733) (lf 1941733)) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 868363) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 139651399532616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 81370168852488) (lf 15101206673) (lf 15101206673)) (node (lf 1121531563521802424) (lf 7969930279830390702118) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 1117002666804314136) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9150449853951027707962) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 972886377069330440) (lf 136903762026697) (lf 136903762026697)) (lf 3195163)) (node (node (lf 10537361549) (lf 9150611967044938924060) (lf 10537361549) (lf 10537361549)) (node (lf 9371810785588751548574) (lf 1117015860944044118) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369789637) (lf 6125057704176870785044) (lf 15369789637) (lf 15369789637)) (lf 3440973)) (node (node (lf 1026915284114751620) (lf 7822257251347178405932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 1103500666968145956) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960209) (lf 972878684648833046) (lf 16040960209) (lf 16040960209)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1144008871808516140) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 134703329247300) (lf 14027399365) (lf 14027399365)) (node (lf 111830139851395718072385586) (lf 7305793443383040573466) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 702640716170477700) (lf 136348502523990) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 15301689444) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 747687700647411720) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114775790) (lf 7674737344151785357360) (lf 17114775790) (lf 17114775790))) (node (node (lf 116558232961156) (lf 1144000075715117084) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 9371954901322555981888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761941) (lf 7674512144379207122956) (lf 761941) (lf 761941)) (lf 3162411)) (node (node (lf 6375858207) (lf 15435874344) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 134702925594632) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 882806691967041556) (lf 131407143526599) (lf 131407143526599)) (lf 3375457))) (node (node (node (lf 1089541) (lf 123154362794024) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 136351656640566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124504285399777292) (lf 1103512763877933126) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007269) (lf 936849888569327652) (lf 2007269) (lf 2007269))) (node (node (lf 1695889) (lf 954857684640038936) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 7822284278442500816950) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 882798990016725000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 9150404801462079504412) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 1117002666804428872) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7305649320498383061004) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 123158188507292) (lf 1035944469373550632) (lf 123158188507292) (lf 123158188507292)) (node (lf 6778691653) (lf 891789699885613068) (lf 6778691653) (lf 6778691653)) (node (lf 61030076604459) (lf 7969930269934786052116) (lf 61030076604459) (lf 61030076604459)) (lf 3391851))) (node (node (node (lf 73735) (lf 13422911560) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 125357211287616) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 936825693675814920) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 909828290939273254) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957257) (lf 837769590141796376) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 1116992771199778870) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 882809985133166600) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 7969885260326791331908) (lf 3293455) (lf 3293455))) (node (node (lf 10537361555) (lf 954848890023739420) (lf 10537361555) (lf 10537361555)) (node (lf 106115691372719) (lf 116555346788436) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 7305793435686459179020) (lf 15504023779) (lf 15504023779)) (lf 3162439)) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1103500666028621846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324327) (lf 7969741119849947774998) (lf 69826438324327) (lf 69826438324327)) (lf 3473785))) (node (node (node (lf 79791760605869320014209030) (lf 16644137080) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 747680004065902600) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 936849888971980842) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 1035944469373550616) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 9371846811632964010042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007636) (lf 972891874627551240) (lf 136354476007636) (lf 136354476007636)) (lf 3391773)) (node (node (lf 103914386186381) (lf 837764092583575592) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 1144040757645852758) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 7231862348601457147924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178833)) (node (node (lf 56628540153895) (lf 9371783753541599313964) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 1103489671985922086) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040730801) (lf 7969849206241004863510) (lf 16040730801) (lf 16040730801)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 85767678558219) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508168) (lf 9371972904725949218860) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1663051) (lf 134704671424600) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 7305658340891777351716) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 125351439925259) (lf 253969) (lf 253969)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (node (lf 9002984002601856041108) (lf 891802890870751240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 882809992917844030) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 100066027552796) (lf 30238650343447) (lf 30238650343447)) (node (lf 105016045559979) (lf 1144019866924957760) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810645) (lf 6051207673089068548108) (lf 1810645) (lf 1810645)) (lf 3326251)) (node (node (lf 10671579287) (lf 837769590141796392) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 108859906113544) (lf 15235326147) (lf 15235326147)) (node (lf 1892581) (lf 101165002637332) (lf 1892581) (lf 1892581)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 116560715481146) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 134704670687320) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 7674737337554715590692) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 12214255640) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 882802288551657480) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 1071971072872398928) (lf 3260681) (lf 3260681))) (node (node (lf 1261056275853262868) (lf 864776896133988380) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12684992669) (lf 9150593976835685220424) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 828755799320117260) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473723)) (node (node (lf 1335331) (lf 7114244136) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1103473178103300116) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288167125515646877738) (lf 6125057705276382412822) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3244399))) (node (node (node (lf 1237127) (lf 704523) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 139650862661696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 765693303332175880) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 1071957877524906022) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 1035930175722176536) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 9371972910223507357750) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287234073) (lf 104459913379848) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211543) (lf 936856480941473860) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 1026906483659030556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117023) (lf 1008922871877861460) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007331) (lf 6051207677487115059220) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1103473179177041956) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114718439) (lf 828759098526138390) (lf 17114718439) (lf 17114718439)) (lf 3219847))) (node (node (node (lf 614411) (lf 100064618528822) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 15033172054) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 855766396733407240) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 7674737340853250474026) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 125351037157400) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9371972912422530613306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832787659) (lf 1071975465952673800) (lf 14832787659) (lf 14832787659)) (lf 3522845)) (node (node (lf 14832345237) (lf 1026915279751708712) (lf 14832345237) (lf 14832345237)) (node (lf 21475369008) (lf 1144039658134257764) (lf 21475369008) (lf 21475369008)) (node (lf 65427854647335) (lf 6494001592850987663380) (lf 65427854647335) (lf 65427854647335)) (lf 3391829)) (node (node (lf 88859811120682653817520134) (lf 9371810775139363586092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1103500667102363686) (lf 48933166948361) (lf 48933166948361)) (node (lf 1712305) (lf 7674728322658879438870) (lf 1712305) (lf 1712305)) (lf 1105931))))) (node (node (node (node (node (lf 548869) (lf 100064618266648) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 9371846803936382615596) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 1103512761998884906) (lf 114912455614661) (lf 114912455614661)) (node (lf 974931) (lf 7674755344256643710998) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 17046683734) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726246480931749908) (lf 82469680496648) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134156258083004) (lf 936849889374634032) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 46730922074117) (lf 136347495776280) (lf 46730922074117) (lf 46730922074117)) (node (lf 136352328261814) (lf 9372062984415078187066) (lf 136352328261814) (lf 136352328261814)) (node (lf 14765605018) (lf 6272559594774731063308) (lf 14765605018) (lf 14765605018)) (lf 3227943)) (node (node (lf 8117414155484147122316) (lf 12482723880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171377) (lf 134700106678280) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007367) (lf 747678908312502292) (lf 15504007367) (lf 15504007367)) (lf 3424599))) (node (node (node (lf 1204363) (lf 327691) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 109963377180726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241738821) (lf 1103490773510832196) (lf 6241738821) (lf 6241738821)) (node (lf 1859763) (lf 828759099465662500) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 85767678558232) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 7379535399074901999670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 882796790993436680) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 891820490707484740) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 10469687324) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911211163) (lf 8486457146985404858440) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 7231799293808627335180) (lf 69825498701911) (lf 69825498701911)) (lf 3211569)) (node (node (lf 15101075615) (lf 102261695397928) (lf 15101075615) (lf 15101075615)) (node (lf 15235375299) (lf 666609718516678668) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 7674728321559367811092) (lf 2040037) (lf 2040037)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 12483117114) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 747674506507681800) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 7969759143044550311974) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 704536) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 8265096208204882935862) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 107764488110088) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244301) (lf 7674728344649111994430) (lf 3244301) (lf 3244301))) (node (node (lf 10404098780955983101962) (lf 7822320292945868685340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956087) (lf 9371981927318366765128) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305041) (lf 855785093665898508) (lf 15101305041) (lf 15101305041)) (lf 3375425)) (node (node (lf 6644097059) (lf 1117019159478976552) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 1103478675795738646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893029) (lf 7674584207470803320854) (lf 893029) (lf 893029)) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 15436144742) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486564) (lf 126457259802696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206735) (lf 891794094777597960) (lf 15101206735) (lf 15101206735)) (node (lf 16712130777) (lf 7674737338654227218470) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675923) (lf 1008916274136809496) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 864793388808405050) (lf 135802102669479) (lf 135802102669479)) (node (lf 103972048137830297584074776) (lf 107758448312328) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3490073) (lf 8781587036667273412678) (lf 3490073) (lf 3490073))) (node (node (lf 10478164980977407000588) (lf 1008892085552283676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 1144030862041235540) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134604253569890156580) (lf 7969669061156398088212) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195211)) (node (node (lf 125905692565667) (lf 139649520484396) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 1103489671851704356) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773452495) (lf 882806692101259286) (lf 140203773452495) (lf 140203773452495)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 9060401176) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 9371900847131911159852) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399367) (lf 1103500667773452336) (lf 14027399367) (lf 14027399367)) (node (lf 811091) (lf 7453250302382673575962) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 116555346771979) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 101165404733448) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 7969849220534656024624) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85771907383428) (lf 900805692213231644) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 954868681233039424) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 7231790286609372577804) (lf 6510321749) (lf 6510321749)) (lf 3375401)) (node (node (lf 6375596059) (lf 704552) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 134701314785288) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781959) (lf 7305703368091958116372) (lf 16577781959) (lf 16577781959)) (lf 3277151))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 125356540198966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241787917) (lf 1103496271203270726) (lf 6241787917) (lf 6241787917)) (node (lf 958565) (lf 882806693040783396) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 136347495235608) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 8486340043499488362550) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 91265773649928) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251))) (node (node (lf 100065692762246) (lf 10469851164) (lf 100065692762246) (lf 100065692762246)) (node (lf 846779546229620890) (lf 1026930672914841672) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393488019486) (lf 7969669056758351577100) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408183)) (node (node (lf 15101075601) (lf 1117002666804314152) (lf 15101075601) (lf 15101075601)) (node (lf 5704851525) (lf 792710508083281932) (lf 5704851525) (lf 5704851525)) (node (lf 136354878750920) (lf 891794096388620308) (lf 136354878750920) (lf 136354878750920)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 882782497342062600) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 855785095410728998) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 868376) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 9371900852629469298742) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 118759604551688) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 972881979425620030) (lf 3211535) (lf 3211535))) (node (node (lf 102815008792731) (lf 9371846795140289593372) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251522628260181950494) (lf 1008922871206690900) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 936849886958714892) (lf 6913040483) (lf 6913040483)) (lf 3506497)) (node (node (lf 12013838499) (lf 1144050653250650152) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 1103489670912180246) (lf 47833655337027) (lf 47833655337027)) (node (lf 1941677) (lf 7231871356900223533078) (lf 1941677) (lf 1941677)) (lf 3408249))) (node (node (node (lf 79790579942186610048679940) (lf 1138794) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488437388) (lf 14227783764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1071938082556772360) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040507) (lf 972868785286086694) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 116554004594712) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 9371810782835944980538) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930377) (lf 108857959956488) (lf 136904298930377) (lf 136904298930377)) (lf 3244315)) (node (node (lf 12684861595) (lf 9371981903129110954012) (lf 12684861595) (lf 12684861595)) (node (lf 9371810785588751483038) (lf 1144037459110920278) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676933) (lf 6272631656766815633428) (lf 15906676933) (lf 15906676933)) (lf 3457357)) (node (node (lf 125355399856260) (lf 837764094462738476) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 134701181026340) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960177) (lf 101165136855062) (lf 16040960177) (lf 16040960177)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 9371954890327439704108) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 134703463465030) (lf 14564270277) (lf 14564270277)) (node (lf 2023669) (lf 7969885237237047148570) (lf 2023669) (lf 2023669))) (node (node (lf 774698310208405636) (lf 1035951068658057312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 765702099425329160) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204243271870) (lf 7969885249331675054128) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957909018) (lf 1026926275271098432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820701) (lf 7969660049559096819724) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 1302683) (lf 868392) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 134703328296968) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 891813891221798932) (lf 135805726941383) (lf 135805726941383)) (lf 3408225))) (node (node (node (lf 872488965) (lf 126452897726504) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 139650191573046) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285802430476) (lf 1103500669920936016) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2007253) (lf 972878685588357156) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 94563771711512) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 864791189785149494) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 891806189405683720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 7379535384781250838556) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 1144024264971305032) (lf 12685107357) (lf 12685107357)) (node (lf 53332690051161) (lf 7969732107153134878732) (lf 53332690051161) (lf 53332690051161)) (lf 3359035)) (node (node (lf 1008911880251736208) (lf 1117009263874179112) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111478853827) (lf 936825696159399948) (lf 117111478853827) (lf 117111478853827)) (node (lf 109412288176133265261609034) (lf 936830092662407188) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441003))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 126456722931776) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 675621309442588680) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 936849888703545382) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 864791188308672536) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 1144014369366655030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972287513) (lf 891817184522125320) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326223) (lf 891820484667686980) (lf 3326223) (lf 3326223))) (node (node (lf 12550643867) (lf 9150539909450900865052) (lf 12550643867) (lf 12550643867)) (node (lf 106115691372703) (lf 1117009263874195540) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789635) (lf 7674737324360576057356) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 134700241502230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 747680007824130070) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506553))) (node (node (node (lf 106507) (lf 17046757502) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 14227947604) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 765694402843820040) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 972878685991010346) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 116555346771992) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9371900854828492554298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204616) (lf 114355518177288) (lf 136354006204616) (lf 136354006204616)) (lf 3440925)) (node (node (lf 121506572230797) (lf 900814488306286632) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 1144037459111002208) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 56628540203047) (lf 8265006130714777223212) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1103490771497566246) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941713) (lf 855766398881218582) (lf 1941713) (lf 1941713)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 85769020735499) (lf 1597573) (lf 1597573)) (node (lf 1333091880732491784) (lf 9371981911925203976236) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12175328513094792527882) (lf 16443179102) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023651) (lf 7969741127546529169444) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 136348770959466) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 139653412798566) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 972867685371379720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 891817192172601406) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 102265050841116) (lf 47830836387863) (lf 47830836387863)) (node (lf 105016045559963) (lf 9372062987713613070400) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810589) (lf 6124994649384040972300) (lf 1810589) (lf 1810589)) (lf 3391789)) (node (node (lf 12819095707) (lf 864791188308672552) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 134703730999304) (lf 13624729795) (lf 13624729795)) (node (lf 16711999717) (lf 1071957876316946452) (lf 16711999717) (lf 16711999717)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 136348770959400) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 12482953274) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103512765085892696) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7969885242734605287460) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 12482723864) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 7822320307239519846454) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 891809487940616200) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 118759604600920) (lf 3293449) (lf 3293449))) (node (node (lf 1261056275853262856) (lf 8265006121918684200988) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864795044787617948) (lf 1026930673317609544) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585320401457315920) (lf 7453250294686092181516) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506491)) (node (node (lf 2617548835) (lf 136347495612456) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1103478675661520916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 6272631657866327261206) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 792714901499052040) (lf 5436465225) (lf 5436465225)) (node (lf 1693419988264583256) (lf 7305766428382346068006) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1450129) (lf 1144016568389681176) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 9371981917422762115126) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 891820483057057800) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 972885277960503364) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 1116978477548617756) (lf 1286173) (lf 1286173)) (node (lf 140200551866551) (lf 9150593983432754987092) (lf 140200551866551) (lf 140200551866551)) (node (lf 1035953273856082082) (lf 6124994653782087483412) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342663)) (node (node (lf 55528357437477) (lf 125355869110316) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486173379) (lf 1103475378200330276) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 7305703369191469744150) (lf 16040911055) (lf 16040911055)) (lf 3375485))) (node (node (node (lf 1155211) (lf 1008906381149601846) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 15301640278) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 882787994900283400) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 855785096081817648) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 126450683002904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9150620990736868098106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832722075) (lf 5534689831825006821388) (lf 14832722075) (lf 14832722075)) (lf 3195173)) (node (node (lf 12684861581) (lf 94565113888808) (lf 12684861581) (lf 12684861581)) (node (lf 12953575613) (lf 1144040757645885542) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012121219142) (lf 828753600833699860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424597)) (node (node (lf 88859811120685952419553286) (lf 7822320301741961707564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 134701315244070) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857723101360) (lf 7969876227838769135638) (lf 130857723101360) (lf 130857723101360)) (lf 100064618266635))))))
set_option maxRecDepth 524288 in
private def p31186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc602f8ef0a05f0a647e1470980ba1c22390c7c50e413ec60698fb0a02f0ce4133471b833204c238bc2270e2e1c6c3ee87910e4e1b24152808b06ea405a04ac07f01b2025204bc07f0472025a1f4c06107d140b633584f8a0571a141c7476b8e8a1daa375c7db0dd540a603b80cf04820104045412b80be0664172812aa04f072c14b901d80be4072812c19901913c1e0418f068da70a4c2f440ab8da602aa811c0e308a20322810c0c9004e04b280fc239054d40762c6820aa0371d5435b46ab80aa01f43559004a0331bb43ab501782be06c2801c05f081e400a7ffc3951ffd3e7e7cf80aa9efb09ec7be4f098a323c223b3c7dd0ecd405604182870191404e06f80c88d9b015405586cd0fb61adc03980051efd404615b80c8a01f01441e24fa581563e94092500d80be0a240645009831a01e4804500b85a21c2a804c0eb05a23eea36ac0ab0daa1e443e085daa00b10ec02a83952009401e02a900587ea0f5a368c0ab0da21aec03950038b260f9a800c54908dd1b5e36b80aa9fff16d420f46a580aa1a927fec6cd01553dfe7bf81fa9ff719ac18347c98fc61f2430a499d868a26727d6c055042a00ec0374f8b8d761ca2385c0551f5a1e4438581f9001e00147c54fad80aa1afc3718fac9f3f3e7c0ff47438f7e1d0a7fcc23905753e4e0418f92825f01740974ff7839a09aa7fac0ed1fe701740cc812c8ebf1d143af4ff1882e13da7f7c0db008e3fb603f817901293cb60bc8f2c8d9f1b3c0554f91862202ac7c881449fd70e34186437d9faa0df27f4c0db05753e6e0e58f9a9fcf19741844fe380aa03347f14fe58cba0c327f1c08b00e23f8635d86c6844b0c441124f7380be3dca7efc28b06dd3f7603d82249f8f18b47e34fdb853e0df239cc7e30e713f662ce81ee9faf19ac18643e180c211441cb83e09fab1f443a54fd3919e29dc7e8c105125d1aa638d80150f221aa27e7c6611f9b19e43e787e30fc11c4e3e287129f970174076812e9ee70a247b94fc99e6e14f27e3c63b0cc11f463e987d09f8b1b54055477d8fc61df2348c6450a4e1a421b9c19f06e53dd606c8f748fdb1fbc3f68f508db31b643ee86b89f87114c06447158fb61c527e0c1c30af60802383c7cb0e0d3efe0d082e302611aee3e586ba826301740984fb180b2085c7d84fbd86ea0aaa7ddc05701563e9409447378fde1cda7dcc0e10a9206e27dbc0c506e53ed603f80969f6300e403746c58fba1b127bccf79054d3c2630a86791e121f1a35ac6b50d213e162b286151f0a1e7a7d1c7dd0e2d3e7e7d187068e0701647d846ad819e090415346ab8ebe02ac35686d68d3f1c0c385869f0d561adc3ae8f9e8eb31b4405546a581561b34368869f0d4a1adc3ac8f9f9f3e01ca7d9c7cb0eb13ec60e181fa9f5f0e5425783da9f5b01bc00181229f57022c15286c50fba1c9a7d4c0851f4f113c0644fa19f4202aa36fc7cb0dbd3e9636f8fa38f961b427d0c6d31e42048a395c6ab0e553e7e00383d69f3b17544f04f7580fe05e47ba46db8fb61b6a7bbc06f01563ddc35b4f9b852a017c17082088de31efc3784f9980fe02527c4cf890e053e5e0c581229f2b1f6c38146ed8fba1bb27c9c1cd046d1d563ed87549f231bb43ee86ce9f1f0e141b74f8d81620aea384c0ed02551b8637087bf0e113e2e091806f0db63e263ed86b69f0f1f7436c4f858fde1f1a0f9c08303e53e0e355870a9f031fc43dac7e30f693dfe38580ab0d561b520f9c291046507ae0f5801d03e53df60e181f89ef70a947bcc0ab0e4a3dde3ed86cc9eeb011c0494f73839608227b8c49502293dbe02f82950396082a7b6c63b0d1e3bf677e865e9ed701841cb83e49ed3007c7b3c03103d13d963218eff8d1e1ad63f686b50fbf1f7c33c436d8c763bfa1b5c36d01860daa7b1c0c506dd1cd62ee86968d671acc39a4f6183aa075c3154f5f8a2614f27aec63d0cbd3d4631d8f509eb703840db44b58c920f4c25a4f598ca618cc180866c9e333c640194f578c8e1a427aac37905ae3d4e3a3872d8fde1cb27a8c66f0d213d3e09082d68eff1f4c3bf4f4d8c9e1a5a373ccc519660c4464746b18d621b9a7a5c06d099632127a4c3d300da33227a3c0df05751cc60908e028d5f1abc39882d69e8b1dec3c2c7ef0f09157e2af862a85630ae415880c89e8717ac343455f805a00bc2af4f418c9a131c09084b69e7f0cec3434f3d852208ba79dc28f04613ce629d8f378fa21f4c3cc4f358c6212f423984829e67006c01783c2839f073c0e6832e9e630cac1978083039a0a441184253839a094c1174f2f86a60caa796c0ed021d3cae19a832e9e530ce43434f27816a03140d94f2580c20f82791c75b1e431efc370458f8b0e163c3154f1f817603040194f1d8c5e15ac78dc6790f461f4c3f24f19839e07443154f1780c211541f04f158cd613ea6b4cdb91ad2129c6d74f13833206ca0ddc0ed022106d60dd80b103693c46319864f0cd93c3e06181b69e1b151c3434f0b8cf20ddc3f087e30e913c263f787de9e0f0a4c1194f058c5a19842b28f038f9e1e863f187a09e0319e439087c50fcd3bfe330868f1dfb1f3477dc7ef0fd9198e316863f099a198a77cc62d09b6199277bc62d0c82198a77ac47708f200ca779c673057e0d0c18a4ef183a60a3c1084eef89861184776465f8c5a197a776c3d30801) (ReplayFast.packedGroup 6 0x153c2b2511588e612ec24251138f561e7a7c2c54f1f0944462908686a21f148424c510d81de0572089c1190036044a885c29106e1442623a8498a20f13ac87d5105873e0f8a881c7a30f6d44062e68686a1ff18cc1e5c33d0b9e1a1a1e0c3c1003e0f2a87ec7830fc943ee28e8475093543e62e090d0a1ef1df43d085630c1e120a87ac475093d43ce1a283188b771f7c3d985baa1e31f1c3dc85bca1df147c876453b8efa149c3cb853aa1db055c28250eb9e6e197a874c63b0cbd439e148836ea1cb15642ab8032a197144c86550e388ea140a808c2af2021438619a8686a1bf17942f181aaa1bb17940644fd59faa0de20d5c1ab034a032286dc4bf219943663dc87c6a1af0d041bc50d5856a17fa869c62f0ce21f7a868c07d00f6431a867c62f0f8d43367e6865ea19701e403b8164a1931f4432f50c78aa216f21b9c291064e0dca862c0590eba3ecc7c18759001607ea861c07d088e1e72860c07f01b2032285fc01b03d142f61cb84091e4942ee0258f98869f0c441a750b9809a07ba85bc3d7203601ca791c057095e1f6c7918128a16b18d40f750b3807a0fc41eb901b00e142c67498e9707fa3a42749c3f107ee3a4a857c19105a2048a856c573078a0f2420b851d093542ae0ae80fd0a0542a635b8072a14f012c7da50a583320e140dc50a38bde1a1a2cbc1a1025916562ca85970c55428629286868747195c34a43a187460e843154f9180f609f47c84f899f1207ea84fc1811f3142761c58686a13705fc343509988a20f8a84bc4a5024942562f18694a11b0a2c06f908c839f073c0f7509383360da2848c1bf1f5a423e7c481f8a11b0e1415d508b80ba06840645089805a043a843c3870d0d42161668130a1070ffc03886c10ef2118a840c5f90d0d41fe0d0828b07020b8c1b4507d86de0dc419b9068a0f70a3415d502580ba409283cc0c3036117ee2fd8686a0ef09fc3ac5075857641ce063846ea0e3005c7cc506f808e3e62832c0db00924192836c5491e2941ae0cd81b0a0d30b041975067867a173c136506584b63ed2831c39107a940be0d0805d205d41862078f24a0bf1144792505d8b160fa282dc6e104014166228846ea0af17dc343426383061a1a130c26304c21a1a0c2c0dd030a3e6282ac1f120a700c41e250518f3a1b5c35b875f00e6001c1ea504f8c661a1a826c4af025140fe81f8368a0970e5c1f45049804607a2823c5191f5d411618783688e2f034c139807b047a00dc38b50438aee0fa2820c0491f3140fe14c8694a07b0e441eb426987060c0a132c2690d06099281dc39708160f1a81cc04901b2098481bc17f012540d678d8568a06703647da5031805a07c2811c573078d40261f5846ea00f012406e8f989fff0c3c1ba83689ffb03747da4fe3872e0f1a7e0c04701353ebe33c875106f13eae0bf839d83021a1a1cdc39d073618aa04ac04901293e7e3f2879b0a753dfe13a82130fd7033c02082410fd53db6070846e9eaf10441f347ef87d640b217ec04702f2025217ac2f50c460bf23f5c0771f551fa602c8f7e8fcf01647cf46b58cde1ad2355c4430d551a7e02d869e844b01ec11247e380fa3ffa3f0c28120111f7602d8fc08fb711147d747d380ee3f8a1b6c66f06d91f2e03090228f8b10f480347c3809a07a23e0c66f1ed91efe3378f5680e70154039406f80aa01ba038c05500e101d602a80748b7719c42dd45bd8ce216f22dcc6710b7116de33885b68acf18bc2b345698c5e15a20a2c079028907e602c81f8844f01ec113414780f2051a0a5c07902950f5e02d83d6811701dc04543d580b60f521edc05b07b50f6602d83d8829301e40a441fd80b207f2100c059040107ee02c81fa83ff01640ff412980ae04a2092c0570249049e02b81268247015c09144898c621222243c631090d12163188484845301ec114441f80fa107a330c62d0cc11a36337868c862b19cc18a431b8ce60c6a18cc67306310c5e33983168ccb18b433244838c62120a347c66f0d1d15ae317856a8ac718bc2b145658c5e15923d7c7d30f5d1e1e3e987868f471f4c3d147bb8fc61f8238fc7e30e3d1bd63f186f48d471f2c35147018f961c023cec7db1ff91a763ed869c8ea71f6c3dd47518ea61d42391c7530e451bf63a986fc8dd31d4c374479b8f3a1e6a3c4c79d0f111e0e3ce87828ee31e743b847658f3a1d9237dc79d0df51ee63e287b88f631f143d8476f8f8a1dba3b1c7c50ec51e963e287a48c2b1fbc30a47b38fde1eca3d5c7ef0f551d163a287c28f271d143c947798e8a1de23c8c7910f811e3e3df878e8f1b1efc3c646a18fba1a8237fc7dd0dfd19e63f586788fcb1fa433c47e18fc219e23e3c7e70cf11a9e3f286788c2b1f1c30a40158d4e0052351c6a300291a8635080148d3b1a7400a4f7d80b23df27cbc0eb00ae3e5a801c45120051a4633786909e77020c79d4f3d81063cf2129c08304a5026e03f809a8413017c1044421810a1082108c05f0421083602f820c8417017c105420f80be083a11bc083046d08be041822e8463020c1184233810608ca11ac0830469126e31b849a87c701841f1413380ba04ca049c07f0125026603f8098825b017409645758c6a15d2250c6370941127631b849c893318dc24c449f8c6e127a336c6330cd90576040815c87cb01841f243e780c20f9a78bc39f1e2d)) (q (ReplayFast.packedGroup 6 0x130c44a524b870606e27a8c3451ea1492606080250841491e0128017248b15bc1e2524387d6201c27c5241a47a332291fc50f0a7946b60098005216d46962e491ac9053018441483f507f6368a414c06118ce0fb46324807a34a20a4335880709da214490f83f519a146968d28828a47b0fd41fd8ea6a4771adc3aa83d4a46f07bc917c5d10d0d20a691d922f1012169c414522f8b562014414d237192a48f4414805f002e008c91781ef247e387c1c682191c9948fe10a8217071a38aa91bd23b246d48f64148cfaa47720a4403806119f60fd477441f79f5a1adc0fb879ca47311cc24152378b5a20ba6dec4a71b7942ce1c890b2a46b018402f8ca91c3b387410c8e4aa463018402f83f307fe32a2910c213042a330a403c807192b02f405781b8912f316409b8c72910f085c09d8d7090ff31e409b8c5e905316b44094807a46a488402f805d002e008c180880710fe32b46ea85a703de387c1c68e4d043220a2441c05f00ba220c63a813b1abd220e02f8139026e316a41bc05f00ba20da43fc85b100a131c42f4837992a04e46de4807a46a0c0441b88130b4a201c9184813902621fc44884dd110521fe26384cb110d204e40988090986203a41bd2350602488402e8017004620dc6428cf5105217f46618213241e327a41bd235244220dc02e8e09060220a410b838d1d3520de91a922100ba20dc2fe8de3042e209241bd20d002e008c2d581ef060220a42fe8217042a38aa40ac3d3106d201e40384c710fe225c0fa8834900f200c40a880699bb018402e8cfb190e129c677487d860221f41c18cdca46b3344910805d00c23afc7598def07ee129c919c5ad110548c6449887d03ea20ca917c05d19a23afc09c8deea45b08043708128a457008400b8114a45304d46f552218cd6488406080af08de3aea913c0bd015e48960dc833b0365337602e8c8705a23372911ccd11bde04d46ce52218cd6106475d521f80c23aca3fbc3770ea21fda40ac1f5102948761a08f4c90c7092c15d481990322012420c8631081486e40a880907a6203a414c80310660484414521980be329472482191c35485e10b82151c4d485610b8802a427018466482171d05484600b802303dd483e2d381eea41b0304057846ea30b19fc8c2520b8d7a1d6c1fa83d5000e01c2904c2750fd11a7e34f81fa9ea73d4c1bc5207846e08c41609205866a0caa901c19d025948061c883ef07a947fe0df91fd850607ea8fdc45907c547e62c9916aa3ef031405a81b8a3eb195c34b51f39ec208228f8c18b01d604a28f7c05703263f128f6c3a70c5547ae13d8200a3cf03e409942a180b615ec03e85b503860a840fd870da3ce1c32150c2a123d3089c38e91e78e8a175a150c2a12327464c2eb51e59faa19928f1c62b23c3115c1d38420a3bf1f1c3dc85b6a2370ccc88d51dd919624ac0828a7290332064082885690c7218c0ef8824a043017481051db80be082c01480c8a3b31f3c3d08562a3af17ac7a651d586661a1a8e9c5dd0caa1a528e5c5c7239547461d991cf8aa2158a8e6c65706b21a628e5c3b10ac547260cd9136a38f1dc43d351c58f8e1dbc21b51c38b92077c14f8248a3830d1c1bc51bf8096026a8decca51ca20fc472951bb9c8639542da8e5c9f133e2403951b98c5a136c28990cca36f108c72851a9a31e46a28dac64f0d3146ce28b81051e8946c61a087358caa1cd28d7c2411a7946b60ef856aa35346a404280810a3e141a693d1ad1a5a108c69351ad884a10a46fe51ab8a4a3d0a8d4c0b7015a06ca8d3d13b0a7946962d684f2a34711841d78eaaa1b718fc86d51a18f9e197a8cfc7830905467608a8186a3371454866518f8a36463a8ccc07f010609ac13285d122f5465e2748498a3070ce403f8083056a460a8cac4470da9464e3c88fc4a32315442b2518f810a0204283518d8a3e1a1a8c4c085010214748c44f4f8c9a3d3a7a2c4730982121225bc5170c9a04842608105096e3d14242518b8a221a9a8c4c4750a11461e00c802903d1461685a826ca307173c13551818b8a088c18d85b90f721cf28bfc7c70f4a158a8bec7b90b7145ee00c802903dd436686c85b8a2f319cc3dd46af8d5e1fca8bbc2d70d671acc3ec4f558c820afc1a18f54a2eb43f424151738f421eec3058564a2e30a3c0e9820aa2df0a248b549a993660ec44d44f658cde17142ea8f6483b307640ed862aa2db01ec1398fc4a2d7072c10551699ffa0cf47cc469d80b206fc34e516781be0e3415d516580fa11143ce5163850206543ac5161842a06fc0f0515f81b6093c7da515d833e0c9c0ae515b8c861a3a8acc0df22af066c064515588b20f9a8a9ce831d3e45460cd828b070a0da23f6c7ed0f99453e7818660a29b15442b4514b884a45262118d0ea28f18b48a2cfcd1ded450e68b813919fd1826181866c85b7038406c8d1485a70b4c30482daa2830ffc1fd8dfea27f013408a4145831603ac0a2513d85160aea89dc79b0fc944e62da85d8a26f020c14880c88db30ff424086d900e144d607380eb1a011b6636c8108a267173c7da4fa580ae3e92898c051225f15cc0f7512d80a200ca895c55b22531964315512784e6070411d8226a24b067407a8132a20b11548825123833e0c9c1488368a2430c9c79e511f81b63ed288ec17d0d0d446e1a882c1065144660fa8e4ea22f) (ReplayFast.packedGroup 6 0x17462b84af0972203c44a81410dd21f643324d659b5e0fac43e81c700c2009400b8e971b6e36ac6b285351e2a489c24892549acb01846338d8f0cd601746b28193087e03541f580531ad61d6436b87070f2614bc27b848b00c2319c02e8d6500be360401280171b0642b403681211aee3bce0df81f89ad702bc030801700ee01e46888d6b1b6305b47cc4d8f80be01846c082750506363c2f98db09b6f36dc43e4e9b84463bca6d7cdaf1d2f0fac43e8e418a92483271fcc611b2e0fd46cc4daf90fa36bc6db8d989b5f36bc43e83f51b6e31826d7c87d00c236dc6cb4d5b804a005c24883c29123224466483fd1d4d22461fb83ef198d21f643e83eb004a008400b88910a4614841e18daf022e356a6dac63f0cbd36be0108017022e01846d78c6707fa368a6d7c3f707de3192448d22b1121356e0308c6b1b5a0fc46d4489190fa36d44488c6f817a02bc0be81b29123008400b85230a42044243ec1c700be0174011887d18de3b946da8d5b112211246d78cc319ea321465680d704ea0fb42578ce5100242e48f78c9f1f0606fc10981f905a2336c2a580bd015e492a6d7c3eb0a96204a448c06100ba33ac6768c810a7212942a588909ab7018402e8d5b1c7e36bc1ff8e011d2a129493b4daf80c238fc0118ee31d2e0fec76a90b91b5e152c7bf4d5b80460fc41fb83f51db63a6c85c8e410a96356a637c3eb00ba31bc93a83f107ee497493d92431acd49ee0e39275095e0fac43e8c6f07e20fdc93d927d24ee364293ec3eb07ee0fc492e9242a4f7497402f92431b0949d6030805f24ea36045fb9242a4eb018402e927517a2490c6b2527590fa31bc1f5806124ea363c858923124ad49d66378217038e49d40308dad1862490a93cc0d3042e09d43ce8fa50d6e000c0375277842e20ca93ac4a5106548ae1f5920c98df31bc9188edd20ad31be0e383eb00c201746338c5718d612bc1f78c6500be316c0308c67004a005c2f883c518de1674915526987121a1a43ec87d0bfa36d603092691b6a36b41ff8daa9b6b0fdc1fa8db4a4d301849348c6690fb48c443e524f895e20ca915c57b11253b96030922b1dca0fdc840c3f51d713b967588ce987fe3aba43ec3eb00c2420465a8ce90bfa21f276fcc3107fa309a43ec83507ea0fc41fb8eda906b30bc29fc3fb184d071e1f581c70a7e20d477283f107ee493c43e8edea49f071c29f88351dca48c4927527383861fa2938c021002e0cf4087524f87d60fc41fb925d20ae493a92eccb51855493e1fb83f107ea0fac0128017186e3b6c92286868e0709ec3814ee5838e14fc7728834a1230854848524d8536085c91a4ee587d601847748c3307fa0ffc76b8ee510fa490e9189056906b14fc41a81c6a463008400b817b021d48ae0308cc9199e0fcc66652098dfe1c9a6dcc2411ef1060e0578017030533de38381fa99d301845d18b9b07de2e5a673c213241132f605f8023047208bc65e8c450476312265ec23d0482325a65ac025002e18dc31a83c6906b0fac0308cfb19a233bc1f78ce7106a21f60128017092e0f0a41ac06119de33ec1f98cf719ba017c6578ba5017a02bc40784e1112a21f40d8817b20ad14fe29f81c7106a32d42a18cd1174a3f5c2fb9264996b20d40e38db919ee0fb46db8ce691370fac44d42a1887a48ac65a827b0bd649242fc8ce919c20a8465e522b817e008c2e782309dbb008400b8edc9ee302fc0578021002e0aec9328edd8c6e0452679ccf308523152749c15705820caa6dcc83500c233ba41ac53f00c220d41fd83f10a923b9241ac1c7106a14fa6dbc4952455226e0128017078520d601080171ee2018441a83f51dad20d62a48edc8a7f490c44d853f038e36e41fa83f7106a36da6dcd23119f536de1f883f500be3b6c73285fd1b723a4a44dd24300c2226c9188cec9137226c1f580c1015e01849188ed507f6497244dc53f100e226c6db81c69eff02f40578061036606e40af817906ea3dfc6ac483580be008c85c924d106948c629f88072462226a6dbcdb7246313244484db787d60304057846f004a005c1e184951c7e01840118ced217236dc6d74e3f80c2017c73492311ccd36be71f83ff1c79360e0308c671052017c6c083eb004a005c1e28573249e35da0e3c061038e36ba636d16920ad071e636853f07d6071c9068d829b73085c41a4d8387e20fd46d38d83242235e26c1c05f1b0636de10a8834838f31b41fb83f51b7215246db41c5838e071430a526f8cbe49b630a87cca4d7129c407526998d60fcc63452678eb63ecc79087590012049229fc5350a7d499601080170d0e0cec08752618aa217042b2453f87d60304057853f08de4982931c7650fad49862308cf6870f17e4343838706193bae010801720ae043c19d830c8a7f490c23083eb0a7e0fdc06080af08de3baa92fc54f0ac539b6140900a9ab7017c7368275042a02f405781b30372057c0bc83750fd6356a85cc573217149369268215043239b42fe8e4ca49b387c72082170bfa38aa29fc807249a1184403806100be3b8c73485fd1d2e085c41e86650fae1e6c29f525d88de3b8a92dceaf24b30fc47555023804a005c8115219a42e48620c1c1830125025e04b82a6a42315cc9085071815e41c292bc025002e49561e291018c6a4402929c7fb0f39494631d868ca49f0854401524d89b6))) (q (q (ReplayFast.packedGroup 6 0x1a1a362c025002e0f1c2d384f08bdf0114034806107d6050401c805d1bd204d41678e411d5e0354073805f1ca61b747908f870d7a04247d6847f204638c222fc05d00c237a402f8e5300a60bd474f828105a21ffc7d042cf808a050402e806100d237a409a8eb1059e3aca034c069101a05041f58101004a005c4094097996a02bc00b909f18d901a61f5880d02820114414803900c2017472092110bde117c09a80691c02377c6e286c51be61fac6949071012e05b40748dba8fd70174030805f026a374401c805300ee09048b08e050e0210fc8b146f3837e09d43f587f906ea1b1c38381f9059a0c1a04bc05d00c2017c6e88275015e005c838887d0de61cac04b487d80ba01840af816d1b7606340a346c580ba018402f8dd1242237140df82750cd632d405e80af004a005c1c18b9903620b340af81f90e0a1b143fc8d29248a20023fcc2410115117e02281411052018440692110bde19ac01c805d10fa035403786b70db6117c90a8ddf01ce42bc7468b99059a3a640c9812288bf0184908866b105200e402f805d1ba2392c073805d00c2017c6e880d50ff2014c2f7806f0d6e1b6c5ce8e5f04ee064422f879c973b0174030805f1ba22e641668123032639aa5ccc383060d21f60a0804507d60184720882900be399c90a8e94901b01140a083eb00c221f4406866b09f20114030814110fa20342a2866b02020fac87a84f6970f0b347fd487d8bee48ac2a38061170e49a443e4b8787d618dc8368ede90fb20a403083eb017e02f402f805d10fa42c476f8b871c0639a409a80e71f621adc36d86eb215e3b2c9068f0d03063ba470b818f1f2e0b341b4830f02952e1e03083eb018202bc02f805d02760ff46fc8e6301ce3ec435b86db08de018402e8df900be398c8578ec51e1a060c76b8e15031e425a43ec549192920a6080838d0bfa3f5c1f58061004a005c4068813a1f60f0a406c80d07fe0ff4769480d9daa0fec7714801817a02bc64a81b10a8a426a3e1c0af002e3ed2374c06100be484c72945efa49a018491a84b1842a38a2255c01720910b3e252880e808b01840a08cc9008a01841678ced00ba320407383eb018202bc25884ab08de33aa255cc9500c20174640838319ae064402f8ca9071a32fc13a82d10956035c2f78fbb0fc201dc648816d18a117be030843f19dd150e3448370896301841678ced00ba320433580e7095606b418644ab80be0184654805d190202f405781b1036633bc1c683830a92064c65f8cd719d609d406b82d1087e20047dd42cf80c201746408137101d0116030805d190201142a14183817a00840b7831f02b9047e01280170a420f0a022c0610dd233ac0c1805d190233245cd80450242047c2a28cef0cd60b3c34385cf087e017c0308ca9096212ac13a8283197e17bc67844ab901a017c0308ca9017e014c01187590e0e12ac3e1480d817e0184011807b0f8708c465b44b1815e018400b80d11f6a3142255c1c304f60fac10085770b9a16ba022c4b900c21ba4675818300ba32042a28cef032612c4255843f0f8601846648b9b102e011430ac687059f0e2418640458ff20fac0308045248e337a022c06119d6050402e8c8101ce017c6548b9d1732014c022865f0bf21f3465f81c504ea035c3ac8fa10d460b3c1c986148f8713ac40683eb00c2009400b83c3075e337a374c18300c2017464085490a8733bc2528cec8543189424f418380c2060c66441c78cbe498c201418380c20fac409902d19d905061f580c1015e060c23786e9028201840e38cc9198e0fb466641c790fa1fbc0c1c6e9028221f40e3806103060a8466f8c670a9233ac17e842d18a10a862a187c300ba20a46328c7f032615246ab82a119c520a62a4839107da11242a187c300a620a44228193095e355c17e8c550bf233045c3875f07b615ec2f58cf8970f01dc13a80cf0dad150e01080170a86148429181111051211602e8c7f07da320a414c82918d11f0e01080170c6e04545c34717895e216a0c1c6e9028221f40e3806100be01740108017171e32a46528c7518b6329c25783ed1956150c38b868324e21f0c08781831ee20cdc4228cbd19451c5e02f8b8f20ad1ba643e83eb00c2017c3748d5507f61c5c7298e6718df1524816471790fa1c5c2a480c10e2e02bc80447178e2e35541fd86e9028221f40308dab106a31ba6abd2310d0d31be91886870a8a31ba3e1c66b0042005c0118115061a1f0c2498f288e2f35541fd86e900c2008c6ab8717038606fc2fb8e7d1aca38f26abc0610bee36aa38bcd5507f61ba403085f90bee3a5410b80bf017a02bc0308017004617dc2e785eb249208c47da8ee11dce39f438b8d569aab1ba40a0887d00c23a9c6d18c270fde48c42a2868700c2017c73185f91d22085c6aa4d6584aa1f0a6aac06100be398c05f80bd015e005c01185f90b9e17ac9248e9104623ed476c8ed11cf635540e187178b6a1c5a62bc4af101d1ba61fa83f1028221f40e383eb00ba1ba476e8c570cd613dc2498d65101e12bc7758dfc9acb0fac43e814107e20fd462b866b09f201746b285491bf93596036924f038d315e1fa814110fa0fac06080af00c2400492d48158bfa3a02374ce411b4d05061f58025002e0f146b2814107d6167490d806d102a20ca0a0c87d1b5e19ac1f58017004a0f0c24a8d65038e) (ReplayFast.packedGroup 6 0x30c0dc4f319e6e15023f6c7ed0cbd3cbe1e9857e96cb18fc5434b5d8a0a186c8704b0f96ba2c3c5b28b5506f218fc26290c90e953c8e2688d9f9faa3bda6cecd931b3e1a2c6ce4f158fa23f1a77ec62d0c6229e2775c19703613b9e0cb80c89dcb1eec3e78fc69dc319c48784edf8f9e43a276cc04510a13b5e31d8f049da3149c5414ebb94e629dc74bc62f1cf93a5626784bb14c13a460e9828f046d3a362ff82931d0716742f44e81898a23ba73ec6710b8215448784e7b8cde399e31d90cc9cbf3f343324e4b952e17045504e418ce619c452345bb8ce216ea71ec3051839387626784d114d5385e33786711545385626290cc9c0b134426988d09c03137c8f24dfd831a3e426fcc67b2309378606a920a9bbf064c791434f84fa0d3a355c0d50d5521f62e0887c9b8f037c8524dc5831e052a6ddc5c123a136de06e91329b5f00ec8b04dab8516456225bc473096d089613e82248fc7110c3f147dd84fe1f723edc05b0fb51f4e01b87d286db18b41b64da38a42465a67cc51f19f132ae28e8caa98af075462b481580a220526c7c5c12299360e07a92028f7f0d1c3df4d818a1e44526bbc0dd22d135ae1998f2e8dd3162437442538522094a0c2c047030935966608d2f1f69356e21084751aaf0e6424f4d55884200c41d290ed046934be00e801f1a5b08c406384209a531a0434a869b0c420c9c282469f8af61a7a67cc1570a0d33c6341868119cf055c2828629065d33463408cb6998302cc05a82310062108265ec623065132de274854a996b1f443304cab82ae2032648c1cb0411321e16082f690db13ac33648618f461592429c5bf10da173443290d10f6e1e8c2a8811f07560ec41da885310b2321c2888861190713a46414c878b9a21942df886d21a21ecc8694c8388ea443a63fc35923e931b60ef85c9222d31a6144820e8437077c2e4821b222e1c463d0871098cf00b400d81ee98cb036481b4c5785be083262ac1cb04193146069869e973b18a417d4b99871a1bca5c0c0dd01311a7e8d6869e9137070c8f5487d876a4532422c521093520ce324863f0c8a2e02414c32f04963cc2410c1bf050207e240ac24b0ae607340f64813921201b44e7480d88ea1412401c55d00651fe631d87f89003162c8fd47ff83a63cea258ce1d042e12c23f7c36f07460da238bc5cf05751bce06f81b103720aec1e5c52307951ba630f86190c4a3d8430ac28904150e1e37f87048307130426384cd16bd050679481b0823f171c2b140c18c7a153c8ec8660812f02f4057816b0365024e2bd91fc808b0304057805d07d601140c18141070e0fdc1fa8e0908de05040c1804501260fac1c383f700ba0fd470483f11bfe491c08f8bd524d2017c6ea85fd1bc6085c04b8d2f017a02bc78692111b9209040d8833d10410e1e02e805f190a31d41f983ef190631fc2fe8c79190e128c9088c73042620ca0a0c05d0306024c02283eb004a005c0a086f3070e2e2472086150dd23c521c3c3eb018202bc012801707e20e1c23787170c291bce0a09226870f017465a8bce828315240c1814100ba011430a8387242231ca1c3c05d030605041f58093008a185465a811f0cd60e1c63c805f18ea12e41098803107a20cc31f865f0fae1ac409f414187d601140c186150126050401c83f50cd6017408f8cb52422371c1c38de1248e034c02e805f1ba6085405e80af0d0e0e240d8880102be1bcc696461580ba21141f883f51bf9060e30a81830282024c08087ef0cd60fac27b852121e91fe677e868c8fd706fc673471787861ba61e284910ade1a1a30ac1830126226c37484eb09220fac65a8025002e0f142b786148dd312441f5922724ad1b1689d854084a70c7412945ef83d215d22a1c2cd2245117e2ed83810a85060e0a08183026a2012167c807102d060e0a08183008a04dc9354183808a1c5c67d40938282024c0c182cf026a04dc66742cf8306011402e8c7b07ee37b20c1c141012601141f5805d030631ec1fa8e412451060e0a08093008a04d40c1885a812701740498c7b008a203c0c1c4af19a1024e04980d3019a01141fa83f107d6060c7438e81012e350a0c1c5fd0126033402283f507d602bc03080171dca496c60d8d4f1ab617e4343825d206d024e02283f500c2017c049818324b6395c7d692111c69060e0a08093008a0fc402f81831ca23ec440a4183828200e4049806f0bfa484490c40938d6e1b6c02283f5028201740498deb01ce01a475d4093808a0fdc1f580c1015e017404990011bd9024e1f5804507ee03040579001008a315c75f4069832612bc092404587d603040578061008a01a41678093247a40047574093859e050402e806100d237a4022813500be394c1f580170046390475780d501261adc7d6912f1c61024e0348045028201740308de9026a039c1f582cf1c823abc06a85ef1d66064c21f845f0682151460b80af002e1b6c3758123059a1b148a9830f248e1a1c0c18337066a3844049814502c2352a362c06100be394c029821704ea494a2f7c04500d201841f5814100ba37a409a82cf1c823abc06a805f1ca6014c7598193087e17bc74186e904ea3ec492986b68bdf01a4022814100ba01846f4813501ce0fac1678e411d5e03547598193087e117c60b80bf017a02bc1c29247036e057c2f78123059a0da419b86c50922)) (q (ReplayFast.packedGroup 6 0x413c28a84fd0862255e28c89569277146449d44fd8a322552218c50d0a322564288863b12a2493431a89530aa2431c3db87d10f46197c8e584b9128e11a42a5437b866a02145ae84fd06f6413c27f832d065e0b1c1608431161e40b42108025003e40449078266961f45147ec8370886302c40628421003e3e64907826c86f710c419a8b5d09fa45141bd8cbd248a0d041b18e67161e29e43168671149e170c7d7437b886229dc5ae8431124a2d74218833509fa3f643388a4f1dfa29ec2e186790ea20dec16091c1145110c619a8b5d09fa45142188cbd245249141a083631cce367c7918aa09b3f0cd427e8b5d228a10c465e83631cce367c922922923a6021476f863521c20c1427f832f0c4642542108025073216a480880c904d6037449491a312453b7e2e18931125648d44964e67810a146c7bf8421004a4044860826a9b3f10c427e8335248a48a48e98b5d228a367c733863521c2083c27f832f0c46425421083990b520c1452b8a25131229340fa83af1ca1399e2e18a5b14a6295452b84d1076a408c7ae4d9f866a32f41a0922923a6107473385a90ce218c46cf8a8f14d638742e1921a9b3f19c43188d9f1516298c31e85c309aa43326cfc67109a2367c5188a270b8618f48dc4e67866a19c43188f311dbe170c26887bb1b3e1f3c7ae8a30886310c47338a8d249a18d43188a9515422a8c84b920a9ccf0cd45ae84fd1fb2399c834924d0c6a296c86484bf14a1399e19a84fd20d2146c926861d0c6a0ca41a086710c62107479890490b86399c25c84bf09aa152c2348a60a09310748245069886219c43188a8f152218ec2e190cd0c8f12fc53e4431866a2d7427e8fd90a6a10c43238b5d066a3f6452c8aa109a20cd431a8aa321da438451984ff20d1191e19a84fd16ba3f6429a864721a224828a2c0b3018e0abc210826b003e3e627ecc2b51ee2099c1358421009200c47cc80b301ba43547ec85e8a1a324c426889330c76197c3e68efb228a24741a390d0a28b0cd416083290682434634889268c8f13f4218864714b629742e1863b09a219c431890cc9def175452b46478c623bdc3388aa50b8619e43ef837b1df60b042ce8a35153a17543234ef789a219c431885c30cf21eec36287cf08c23bdc1bd82c10b52289a1bdc6fd0ea20cd4795832902860d040b2837b010e0a6c135443189fa10742188a8d066a3b7e33886311512170476f443188622a842688631241910c627e841d08620cd4798c6710c622a5c7258edf8fca1f1c1da87710f4a10d47988d8e886313f45ae84d1086224ac76f89328863134421890c994ba295476fc551076a4022218c4d10c620cd420e8edf028613fc870861d06520d04824863b0ce210c2824c6710c622a642e183b50cf248c43a8829b06f53b7e196832f06820b046cf8edf22c628ba804c11f1e0643a2798c1dd010e09b276fc671146e170c8a24e8da1ee3b7a27ec221066a10749098635249a3a348e984fd248a438427f9009068241247988b0ea0934124550904920120d049148f23951a29647918a32a093088420e90c89d1b484c2d38e8d14ee16742d38221083a3cc677e904914e93a36909924b0c6a49345508a8d154613447988a59056a3a32798caa30c7613448688e8d9ee23a3422e8f3121d110c6866865f0f9e1f5c37a879b02ca10c42a0524f9ee21082868c29b21a1493628d90e0a1a31344868524ba42618d4110841d21c2146c8644f71889e3dc2864c5c30c6241242ce8a9d15161344864524788fa056c282524586a63e4434c84ff1ad7188c6b55243889e1082918c5c70fca1dc421a808704de077478e521384420cd420e921309fa48c291ac3b5018148c68e98ebb23be3a5e31892191d2e2a6c915c3b523c7171c06044fd8c66193c8da904f0d2a0c8c27e91e2a4530d7c913c6570d31486654a8a932093170c8244b6989722da425f84d50a36152c2348b32a1fb43f4244521384420cd420e8ebb2432413c28d9212a437118436252138c62385c9098a8d152a2a8c54184bb0a4e171c8d352138c6239f45448a7f0976484a90cc41d04423aec8ef86311c2e485454a8a83212e11cc1da85c722e9485631885c31cfa2dac3dd8a7f0c0a1f3c25f865ea427170c73e8a8914fe2a64908c527234d483654a8aa32417171c73d52038b8616ea8fec3a5084147ae1cf845508412dae2e18ee096d3134425f8b6b1cfa2da28efca971d2e2a828ecc9951336265c2ea915a96bb147c0ab8b5c997b32f434c51d18b821eea8d6c5d322c1465e33885510b82461678d8564a2d30a642ff51638b8239ea8b0c6710aa217048ef51598be21a528a9ce9710c9432631686711dc21a9c30290c89aaf0214019810f1aad45360628370a1d743ac29e512f803e0e64897513b8672413a899c7b70f46473a897c49f222b03bc08750f18c5a18bc54b488d808a2232876c3471b3d385631f8e14a1a700bc00f8114a1a30df432f50c78b82431a85cc30d17c5191e32383470d1d42b63c187a6a14b19542cd509f8d32195c5194f159e2a1fca84dcd9f14653b963378ee4a12f12fc54150718f9e1992836c783090d3d2e0908f4aa093154c7705037897a29f2816c64f21293dfe7bf9094a04743dc3e750098d32188c902500186c63e427d8c01f03dd3e4634c8f7f8c2e1a1a7b8c4570bfd3cee159826e9e6f) (ReplayFast.packedGroup 6 0x3e0625c8f238762402275dce671f021a3274bc5c90f7539f61d98dbb1aab467c3d34d298412166a678c1ad125d33062e38b5d876a3bda4fcc4cf0766120a3a5c7a30e951a362ea86430d19255e1da90f690fb077c78243a5876a41b43c0848286f717144fc4321820a234a0edc1db0b7e19ec34085cf0b9a0c841bd9229074a2d7453b892523a619c45398a75145229e428c8f7e8edb12bc68c437b83b6173c4ab83210b9a16fc20e8e1714ee249453d8a730a320dec53c85cd14e618bc53b841d1e450dee2a8862f0a32197475d86a70f4639f2190c1db0b9a173c20e837b23a62d74190876d125d0c860ed837b10fa0c825aec68119e2355422b8d2886431a0433d83a523a617342e785bf083a0c843388cc116ba2a5a660c67116ba24ac678851504423a5a190c32113c9254692485cf0d06021434d8cbd08ae179466080c8874b193c8da902d0d2a10848f083a50a0a0c94315487d83b60dec20e85170ce2474c2e685bf12a221f428b86311f2240024a8c51723a618c42e685cf0b7e25444f2864f0d2a174c86849518b9e17348e985bf06410dee0ed85cf083a255c1bd892f0b9a173c28b8e1712a10dee8b0837b0ce2076c2e78957083a2d748ce51a38a2a19c443e519d8b9a24ac04485cd0a2a16fc20e919d0ede10d41d785a314c945868b0837b86f6076a8bac5270d19255e340895719e1458633881db0b9a10748ba841d03b6458433885bf0aa616dc3dc919d8c6214543e351618b9a19c48b085d522eb2d7454951618ce22a645aec51510f90dee2e685cf083a277c4f38551076a0dec1da85a10b4627944eb84d520110dee2e785cd13be15442df837b0b6e2d743db514583ea265a876c54f0c7a3c12868d161200143262688a8a9e5f154c2ea8f2ea0d30b0432c82fa9fb312fc26a8b2c9f3b037c83c82ba9def18c48ba4ce78c6647525b4cef714b90dee7ce89e683b70dec0ed906919ce35945b48fd91249431e32786949fb30dec0ed90691aca2da491491d3083a276453b8a7314ea28a42e285190ce218bc7bf8fd914f13dfe325862f1f9d35962f78d6496d30dec0ed8b690c62339c497892b0a2a25c2673c51f066e339c7bf8d5496d3076c1bd8b68a0db1e948e74b69a3a610745b4876ca0d30ccc922476d8a2e278c2dd8a9515360ed4044854f086a2d743b65049a4722a0a5b4d1d3083a3e442e185170c62474c5b490018ce22a4c54b85530f8e193c3dc86950ba616da7ecc64f235a1a527c8c5c30ce2145c31887bb0f9e2da45498edf8c7a1982190c9df246a27820edc1db19ce3b7c190851512493b7e28c8321864229dc190841d1dbe16742d38a7b1d7719c42e18a751dfa3aea76fc3211dbd3cc62e985fe9dbf107476f8a7b14e629e43178f23a2c217542d08a749dbf18b42e1867114f629cc2a891610d4e17543d18a751cfb472c2d18a5e8643076c673837b064218c420e8e171266245c49785c31cfa167475d892c9cfb24bc70b841d125621f61da85c30c621f943538e7d0ee21e8c21a823f10f9339e28f833719cd0c861bd83211dbd3b861d291ec9dbf18c420e8e1713c6172c04489510fca1dc421a83af0b5229a275dc7c70f72399a6b2cd2d084125c62e08d64864318c40ed837b12e217bc21083211dbe1a1427f832d0b4e16741a089e5154a3d9454e43218b8619c4318841d06421f943e387710f7216742d48ebb1cce39ec26a8a669dbf18d48ea8d2c8bdf00c400f85ee9a5b031c05a8d2c9d7710740448435075e16a4536432193ce170c1904e678aa617542db43218c620c844ed4d65876a2dae2a8867122fd25c64b8837b16d534be044843496d7170c3388b6b0aa2170c33886310d4e1e8c5bcc3b5023d2dae318841d152e277c04487e50ee210d41d785ad14c925c62e1897116d30ed42a886710c6245fa5aec7a3023d25c63188a9914fe0c8625f8e7a83b7076c4b885190641255e4ab8d2f1aca3b7a50cc33702ae141430d868692e314540ed432186f6255c6978d65124a147c76f41db883a0dec110895703b63aec1bd895703b61ffc11091eb083a0c845b4897116d624ba4b8c51f02ae475430d850492db0ccc1608351065516ee2e385cb14310c861bd895703b635943ff822123d610741908b6916ba18c42dd897114422e0c5bd851f066e055c0c385cb0cde0ed428281010fca11c483645bb8b8639f477085bb12da15342a985d30a3e055c7338b789dbf0cdc0ab919c96d718c49018b6b1cfa174c2a6892b2432147c0ab8e678b36367e310850496d30dec5ae895703b6088420e8b68864333046cf842100620e941188287052617fc2d6846f0a36413c19085049b3f031c696c2bb1ee12da63188e1723be254473e85a124312d761bd895703b608845ae49518c6225425aece170c62107490a89e315462da4587c5cb1cf5255e016802f1a5925464f18a950b960ed4044893b8fca1dc421a41db9a5e076c01885ef874e0e642f741db88423c7c0ed81cd10f715d42d483c28863011443d437b86f6143419a8b5d08623e4480090e106c2186c28283271cce13f628a85190a222542218cb5d066a0dec286904f083a10c47ec851509fa255c49d8677066a14644ac851112a2493430e86350652254c1a085511f8e1f3c3ec87b50ea216dc1bb85d3053617fc133826b08da4102218cb5d06f6107411083350a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x49e2577caef25822c7a96ac525219b0cf48804b698c6a1a1a576c51116d12af6576834d15792da62308540873b0cf42e6863507392c7672c8e37042a333a58acb691e2a296a577cb1f15de2c5458e862d0ce614442e190cca5a711bc2ff4b6996d2296257fcb030baa2bfa968c21904263292967c5251dea00cc085849a95570d141a38aaaa06f40dc6fa48df8686237a81bc13519b53a5674a9036a59b392490b8cbaa5970b2c1cd4ae5809e045255acae5069a2ad2558c347068a2ac2964c653258d03c607880f30c554b1e16282f6a58b066c1b752c38a3e140a928c46124a14b0631e8b1aa57f017405e836f05e94af623e8504a5770c349264b758c7a2dd2959c34506d9466e31684bf233549461d784cf1db5425e29186869e2b3c5492842b3867a023c159826a91ef425c47b52b1a5664ac426b84c116694ae65348a0989922a0a477ca6d09922a1a45bc4d509c223ba459c8b31402138445b48b38992133445948b5916a12fc26c88b6916b282426688b491ef2d5426688f6a56f4adc26a84bf14014ade50484c913fd4ad625e84d7118d242648484d716994ace5ab88f909962caa958c8ed097a2402957c55123954ab60ab8508a5570c3417a52a9816602c41b852a78a9617b434a52a58aa216da951c1211bd94a860368c9ea50b4a14124529f8762469294ec3610bca1a5a94dd0df0d2938562a985b8900718b470a455b8ab6200a82ac05120a946462e081df232121f62a885c110f91fb631d87eca53317048c8471f8e3e1d22510c5c90b822882899d133250d3c0e7818664a52f035c13c8f78941b17242e08a0ca323197c781cf0323214a561d880c08a5f02ac3c7852ea52717ac863527ba34a265a929c3b50976494a877c33702ae147c877862908ea49ec7c0529182b233e2947c7650f4d4a363d18798a517040409e5289826a378a943c5510b714a1639187a8a2fb1f1c2a8917ca4fb07d42c0413f824204fa86bd0d7236916ee2e185baa32f18bc8cb527b803a00b493d5037a4fa2c8426388e2965b40dc59684c111cd4a0e062846ea5030a4c34d527f81f204ba90ec5d3243949f626184dd11dd14ee267853b1e6949ee08a925ca4ef0d048da5275a4ba012c0c346c588c21b127b3c0511ece0f0a938c2e10651442e197910b06552e0e3378671170549ae1d78f34802b1bc400a52638b86172c4f1525da066061a92dc01d00620f0a92bc6071ded44a631a8555225149562888b2286ef0a7c1bb525388e63bda404c04510113f6616383289c3b3f6470e910f11f2060c5ab4fd9a4aa3f649295255969e2d7c2648b22a4a72cf425e8b6ca49b04b417a524b8c9e441a924c457218d491e320863f1455491627c8498a46b48d446184c714c148d626e84c3118d48c691888c9099a29f2918c4df098a231a90dc33722c6066c19552198c5a397a8efc32b065a020c163510f89be131426d88e48bdf02b405b81b8829f0cdc2f78153029d0b2616484cd09c22cb2164c8e7099223ea0a7c3370bde443c0a7812c858f0b1c16480329ad735ac8835163830e03640dc512f850e08c2887c2c106be195c8b182fea20f0d4c34c4d5787321082668c4c509b62cda362c4dd0d8925462e185cb14411fde3fb868e8bdf0b041af832a886b0b041af832883b7149c7af415983b618dc23a851d225e056427591070a96443c23485ef23bd05660ed86370a3a44bc23a850502b232ac21a8d5723aa16fc2e6895119a247b425c8aa1125e385c551863b0a323c8a90ac5cf21c117be2e6844f084217bc19a905682c7144c0b152138b92030221ac1db086a44bc29084eb0a96113c21084750732443a897c1db08ea14742828159195644bc21080b50365483e1a38690a41719642ae862aa407036c2ff51b98c5a19c42e18fcea35b031405a81b6a2c71ffc1944f81865e0cac14882309e4718b486647e5818a46e221ac67103b618dc20e84750a3a32ac28281431aae47542df85cf0b9a10d4878893113ca14643f2443583b611d428e850502b2355c31b91d512a21734655862d1e4610d449589331f0233444949163098a249a7c0c92b0c5a480c8f644359aae3c8c0ed84750a3a14140ac863723aa25442e685cf0b7e050c338841d086a46b490581db0c6e14748ea85cf0b9a107433884750a0a050c2df8f23086a15447c08cd113ba18ec907849907563e42907c4b921d2276c3eb8527241b1e6c29e4f81a3da3e044eb520b883a076c33884750a3a14140a1863723aa16fc791862d0fc9480e25c9162a35b173c4f3862d232e077c4cd44358c5a46b421a476f9e06197a21ac7c70cf21dbc37e84349e47076c23a851d0a0a056431b91d512a21734655919d233e154466891ed097214644918f23126547b628e8475093243ec8efc3992383013c1e24cd188d233424a8c35312a135962e68d649aaf076c23a851d0a0a05649238cab1aad0dee2e0837a8fcb1f9404486fb0ee210d26abd1b9084200c4012801f1aad46e605a81b0886b10d40b383ab0202127a8d6c08913bd25a628c851112d1258e2888962927f144428c893e9223146448849638a32258a4b5c5110a3225aa8cfc5110a3224a28cec5191255458628e8475229f014486ac04d093d43462e685ee9e170a7c785506d8c660b04329862aa013173c86a4f399e7243a2800c2c106613e462e0914f239d) (ReplayFast.packedGroup 6 0x217c030805d0a4e201c66e8e0b1ad204d440b4e6b82ae0cae314832a9baf008400b8dd7022937be6f78e5a9baf008400b84750a3a14140b5810e9ba310b491c4cef8c46188428286850655203e28887ba812f025c64a42d385a6217a309c05f00ba39bc1688e0a8c23088c2de42d3898a137c407409790b6217c3098097261e131431c865f0faa1f343d8872d19de375c32b88470caa219c31c82d905a618441a0869b0ba61602677c6390caa219c32b8847095e33bc262865f0f9a1cb43ea87b11ba20d041a9884905ab0afc16a4dd18d36174c2c24613812e195c423885b00c2017c02e8dd70c26374409088048c27217c98780971bae195c423885b098a18e432f87cd0e5a39ac30984ad05b139ae42d8639261e217c26280970cae211c32f87cd0f0a3d044024dd78cae211c32a8d8790ce33be0fa8824812f217c42d806100be21dc293809719de39ac90f8825071a085c74c409790be216c43b8527261e131432e86212626217c42d88770a4e017c02e8dd7195e39bc40284f5026a361c24980970a094c4e98888670cb2211c32e87ed061237ba988c57b0ff137be02e82d11bdd4c3e42f887110b6201c327852710ed4c362928f3ea6171ce418a53098a1e1344875530780c2017c982ce53095e396a981c05f00ba189c30f82faa15332942bd8cc88d3b00ec34e90a8a603105c24f52ff857e0d0c16a52fd8b821e843da911725f34a1c0ee822104cd0a861508574a5e316649604de1887a37821a7c18d069d4a962e092a4a55b147c95652878b824a1a8e7c5c1239d055628f8154960b19bc58251098a3a44220fbc05903ed465603e91949f43015c7d0511d86764472933c05724cd221e10a8886a5df0fec01e80709d2f18bc74b52ed8c6243f28b9c62f22e54bae0278f3302214b763278695053246d2966c4f718394b0e1e98eb0a4d7145493552bd809e0f0a7e1c0e11f8549560d791aea4373f5433050dd8bc643728b4c28b22d147662f2869aa35f0d741ad80c8a2ef366c66781351bd93cee0478f3a8a77143c29d513d9d7e12bc75846b5868a1ad283ac345147540de313861f05f1221626684e1110923561a288d49f3f145492a4f37858e3cda7b3c51110053d2629291009e6f149481b803286fb0df473dc33d25dd2c7e0598f3695c32b8458f4cd19c9e08546624b758ab23d9a419c83316e92c56136826f055e08da587c5271f3d1d1e1118242885f3f1c1cec3451fa90df631a85cd06fa147c97890971aca2c521bec37d073a2a946688a90873b43bc978874705920df62ce86350b9a0df44c18b0f154a279c89e92f10c6a17341be8983161e2a946b28e7b0a3e0e747a483ab085d3d9603684029e9311d42848173093d2c3e9788d6525ba0df497885cd0c6a260c58789e51dfa296c524834514f22a7455085151ec939ee31a85cd212e0df2587c37d25e218ec32f87d90ea21f3477d862d0cde18d42e6898324c639ec83a91771e922c3a8bbc9d92336276a4c1c337212d10be33287d50ec61f3c31683bb07ca260c2e58a9f14da292c33987bb085e2a1a4c1c30d130544f677e8a4b0ce6172c72f851514f510be77683d3085e0c346a5507b931a0ebc4c550758a2a28f2587cb0f0a2a293a739c51513b12c16339867116090df6739837d0a3e4b32739c37d1ce64b727a4c34523b139ce97885cd1a5b34b46ab474794b62a3c524834524361d1c77d869115092d7e0cd8f4903710cbe0408083065d25461a2837686fb39cc1be8b8312a22d7c961847114f23bdc1d78a6a96bf14542888b5e9ecf17349754e73a5e23592712ce71235e38826a2c08525d934de69b8e731a8a08fc7154d418b9a17fa69bcd37047609046a04d379a6e08f4712437d86fa147c9778b1582de141a1bec37d15df17347b892fa90f702b405c82ba86fb21ec14d837d0cc905560aa92bc90f74bc497a851f25f6141c97892f525f643bc89e859d20f62bbc97c90751f1a055458a84f12586189423d887b1ece45da43dc5cd10f6007430a92baa5f7434421052f5818e4bd297cc30509e2485a941c0b125054bde14f821e9f1b030c7c6513d9e9244f283ac0e320e941ee968907aa5eb02d415d52f3839a08d2969c0b3018e4b4a85fc02d217d4bc619d92ef8b9a18d48c652ed873200ca975c01d006221ea974c0e702494b9e15a826ea5cb25b418452e3852208da970ca1f13c9089e2da8226a5bf0cec880459785f6165c17b52458a4a4912966c475248940ce6678e89042e3962503c29504150e761ce8a07009240ca503ca070b9a15d4312851f02da14128bbd17714a505360a6819901fd47661bb91d895c32c1c1a18ae0a4a30d141bc521b93ca0ddc4cc52179d463afc3458ec0a2ef149c537925114c140de0858153243536862bd89c6957b18ec8bb90e8938726bc23089c2940f16745034ab1a06e3682553c65925b218aa4d2cab11579267e1a28aa68d8b1444362499d934a26744cf510fa59a326c90b8e1a8593443c16452dd88ea4b0a96dc2fb223f03e43154f49816602c41b74a1f9492088c5504a0780960e7488f92da9307281c4c18a1f11763d2450a52d985864b6295fc05f017e4afa96dc39d1ffa173496d85fe9ffb012c7fe52db873a012c7da92d1816602d42f452cda5a24b3296cc2c5006526961a3834d13494b5e022882ea5830a5c105527980b2)) (q (ReplayFast.packedGroup 6 0x3d40cc8021004e404421c82b50c660c345ed936f0bfa306c06a805501ca19f430b867f056e0abc35081b890634dbc15a8633061a4dcc2fe8c1b01aa01540728021004e19f430b867f056e0abc09a8bc901ea40940cc8bdb087247dc350c1b102be4a6c0c3824f180641f46fe8c128a7f10e431a8633053617cc2d786a10a7e1adc98a8fad25de0fd45fa8593184d14fe31986350b5e15dc21c86db0ea620c45e2853f08aa164c5fc842317e914fe2bb86190c2e34a41668123014e064c0c885db0fda4cec1fa853e978b15dc6168c012166164c61a48319f2a1b6c10a90af03fa47fc38182cd184a448c60346a18aee2f645e7934b25de164c35b8bc51f2a08548ff43ada6de00ec21c80e5005e006c01686350c6e0abc14d823907d6104403886b70d721b6c7ca83c90be6168c10583ad17b22f445e2857b26950eb61d68bf700d22ffa1d6c6ff0076015431b8215037e078c6208c27076a0eb441886a0988301a40498c409c7b18cc71e53738c660c345e053718bfa4d1625c867d0a963812841c0d5210538169a28e04a6df0ad49b453458c6618dc9a284bb098a29e29a2c633268a12fc547536da2e245bc136536b878230a29b4c633061a2e4a933c031003e37e289ccfe309ee30aa5d9c3c117653f8e0258fe2962709fc89c4b119f4a499c46bc01107a9235646a88d686430c844994af981f605724cfc347133d2bde5678af706862c4256bcaf915ae0d0c58953678242289a9b2c51114c5466e31f919a890b11cc25f8484a0cf01fc0419066a6c713a44225361847e08f46b8535f811210da7d7c5131f5d312e09a8d9298930b041974c4598924d7c622823b18954d7e11e823f19314d76015801907890cb6041808106660cb280cc7db20323712658c83b0ec2088c4164c499892325c1208cb0859700c401782caa6b7173c82753598a4a4b7a9abc6710b8614643dd476f8ede473a9aac5130f754d1e31a9346a6a70ed48e75351876a29e29a7c6330c6e13da9a6c3f518614d2e9a58bd1179e03548594e058c6618dc7028a6e981b03540698c0c9f173e2c155534b97a617f45e341fd837e08540fe4e059c0a29f29a4c9911512077c4ee534784b607aa3c5c7550f154d1631b8a70a037406c1c949078baa241a9a1c54f22fd4d0606a92eea67f18cc542533d839a219a99dc63314d52dae2e08b6aa437190490d4fe38c6a18dc7f14b5b96b6137c47a48fd89b223f218dc223063549f6325927ca673065c6b5408f811e09ba99bc637067a428299ac1df24c14cce1b3812ca6630bdc17d81a125b604b2904c353071d43de87b91a0a0a700748294e8d875e14542e38e8c85ab07d416a4c818c6a3eac2e890a6854b015402b805b190107860698273038200ec11d8219054a48240f04fd9806200a4011801d066e3f62997d2f904324c3a996c6370a3a1a1a995c6810d0a09aa66ec52519b94ca631d8f909b7736ec26a876ea64f013c24c5325869a0afc18a4b1b809e043a079c0ef01e61412575c525093d2aee58d8aeb069a2aea34fc44b0d3d4c8e1498236a5ff192c0fa92fea64311441f3531fa35e1a6298ec0e10a954c6e31885170f754c660ef8a96a62f28bc0ef89d0911716d444552f980764be298ac03b00e104960758124a62703ac0a3422f83b208ba988c1d320394c3e7c582a4a5f3086403752cba3da14221f0c40707c148ce01b8070a43f113c6ab520182ba45f600d917c9a6301ec03c8d30a2fb00bc1e2505b806200bc965504d8882090494b501780f609cc11d8f7a9fcf074c14782089f4f194410780c302613e3e22a839f07d13ba600680130fd13a66374916f0ae939be2e790169cbf146c2824def852e083a6ebc05103e1361e2908469196d122628b8105091135a6312850499bb3bd424c452d8a5a02aa628c62d0a323b9244ac5510f4a1ee497c856490ef18b428c8e5e90cf01446a2485f8c5e45f2411c5cf23a9205e13a8c50901b065c04080e11f4d201e0cb815c8ffb066c7c746d180aa1b423e4cf6104191d86041807f04ca208a36cc5932095184e22492008727110c1ca83d4862f00e436c42d786fe1a1a167c1932099072628e880c820f1df43b04015802a216a081c51f209d025e72c82d11d45005600a8613059a217c02f805d1db2201426381211baa37b418485a51b0d0056309864d059a0b3c04b885f017e02f402984b9102e201c29486990682201409087fd1db213b442b86310a1e11cc433836910920b5c33982bf0e5e1f2439c877d1b0248e4083810502060e4c18b8315028e072400a4867812e02f405791070371205e40286130c9a0b3c04b8121192a21c433187cd0e5a0b5e34c91070682212415f82d68d5f0d0434c469d81a601ca346c2150d39184e16780bd015e211c8e681b8859f025c42f806100be017416784b90c26216c6da87cd1df621dc29386910ff20d042e986af108e0bfc313859b10ce1a3443546af90be0b3c309885b10ee12e46da87cd1df61abc30982cd1fcd1abe02f85271bde1a42309c85b10be21c443b8527100d0b4e32286af0d210b3e6eb885f00c2017c02e88770cde0b3c316863b05a643a43e68efb10b6149c3488cdd1dd239bc7058d690c260a04256931101ce064409a8123038a416a169c2d3059f217c43b8817112a149c26382ce902f21dc6eb8817112b22540229232902f) (ReplayFast.packedGroup 6 0x346497885771a220b3c25784490dca1d7c1ec4127818608240e5800d18861d1488f8d1a80d717f4684400d8312030c621800d22d645c41078d03223e341c16682191a52346c03d827f1a1233fc2fe8d151f1203540cb91351f4100360068011833233fa006c58d1a36164c688844b188600440068d188023030c10481cb1a06342c00885a1060900466218d0b04320e34684400d9a2212bc68d857703120b3409386e50ebe49cc1ed806b001a00447d0828504fe30b468652cd8186407288fcd030432447a3a2c7451eaf06648a14745a62201540cc8197033633fc6808d191a1a1d0c68292cd050a1a2c03c8189018a1b5c3f08745095e176c68885771ead4c462268d18a2db0b948b65307889611042238d111a2a344c974c40d1e2d1d0e02b8743259b034c06a92671a1149ce25783d88e87066c68682851a321a2c22681971a0201e40c480c301561b5c3a187450bb615dc1079171059a0d3c68352678bfa3452916cfe700f6341a8f8c2cd041147a606f8d08985b30b4683516d841200b4097512d851245bc1078d291a05449e06f9024a23f17cc68450b98aee0a3c68382891a120a5c68d805704e245b43c890b38bb642be3458d18a0fb0024005922ca017080437091f09fff099411d821912ed3fb667f82ed1a193f76139823b054d3eb607b911e9f1310ec21e8f819a263e3c6884f3d84e608ec9978fff1fb93bae2578c3a9db7103c68a4db380f609f43ac4daf85b610f46d3c43b088234446898d1b0b163e3a694c2151a160b94682439b873644b2691c1911a160b9467f4d1d8be6346a67accff1b06340263bc27104e609d413c8d071a0a4c4468d4ae18326063c5708cfe8a5314a42314c5d85b6310c393821900761ef2620c3811a1530ee0998cfe986f112468c4c3583361bca589c38d1a151ef606a80728ea7035c231472787ea310a27fc29308ae108401884ff046e4854118471d980234140e580d70ea61dd43de8fb30f22112c02d83f508c614a42bb917122d6341c14a916d1a1a064467f820d0bb30b94685452987ea112c3e283d90bb214a468c43498b6a09cc03d912704761c747d187450e4e1b3c58983490551306613f91e893930a1c15d824b02b230646828d030c4a18848fe80c508ae115468d8d110b36346484a857b06de343434589c9042a310a616cfe7184b0b846854c19a2e216841868d0a982701ec9394c07a2463402601c217188530066218b1981ae0a0c10b87eb87ea1a7a191c27500b21fa43f58f79037a070c68182391a0e094c8908f3d06463e02580c1951a312ba6000800b1f1124ee67f914320151766003800d04f2035c21e805b0dae1de43a284631276175c2ec85770af6341468c80d704f21a2c6868295188645ac36882191a0524ee288839507222e9c5d585c312752b868928d0095bf06240984add8816200255dd09501912ae655c8ce507ea3b6a55cc3ed07e233d2557cabb16020d0c56f4aad95ba2c641a18afc91c3238455c834d15d123861a383451559237e55d8347068a2aba46cc8d511be238246ac8d511b126964d28ae0975b2fac5f3842d17592fe662e813718ed2fd65fa823f0476348a5facd1d047a37025edc8b1122e04144ec4bd9a296369a37fc6cb1b6610a468a46cb885a14fe2118d1284b70ad412d9368875b1164978859900620fa212dc633056a0c3429f824f00fe096c1d68637056a1bfc9b98c031fe61b2c5e44bd189ea3072365c5fd026a306c06a86ca978b4d3461b46cb80aa307c21f8bc50d6e1b2a5e2cc1f0326039c03d86db0f3a4ba4034827d04f609fc9838c171826308422c8daa8dff05e45e246cb8c6a18dc98a92ef07d60f0460a453f856a2f44365853f056e0ad411c87d302be18cc31b830d02261bfc9b9453f8a7e035436585cf0cfe096c01d86330c6e0adc15a8239061a2f445ec808b0d8e3ecc35d8073042a2fcc2f9936d0b2630842bb85a3182e110499d83d9099a4b325ecc633061a18dc0af81b102264dcc09a8199179114fe31982b5061a14fa5e7c44d0f391bfe0b08eeb17b51b2e12d86350c6618dc11c83eb0bfa17cc2d785770d9630ec37f8bfb0b2620c6617882187e24daa37fc21523fe1c1437f8dae8d9718cc1f58637056a0ffc18692cc84b7096c15a8bd11042096c365824b24ce0ad4418842d0c662f62410c25b0d96092c93386350c6e208412d82b5179e2f46319830d17612f3e12d86cb0496499c31982b5179e2f442148bd9861a30525e8c633061a30625e7c63324860c3460d4bc5808e045a418c6350c6e208602883c88fbb0b343ee46cb856a1a8212dc2b504b61a8631990b8875b18cc15a830d075a4dbc00d82b70d4203347f68bb08d43008401386a120220eb49b7863518ce2f8c01d82b7056a08e4017801b087218d431b81131fde06e40af8bb10a6a119c0458c1b0d961de423183eb07f60f1c60a46a1a6de18d46338be300760eb40768bc90042009c01686170c3a18dc1578239018a044c0af8dab02f20be46098bb1041203340458bf30d8e08541688707104114fe2fe8c1a875b0084013802d0c2e1874319861b056e0abc15a830d10621a8407f8bc9075a03240cf82f91826082445e82d117e50eb630e861b0d4203fc418936f056a18cc186863518ce2f8c9b88c1d0bfa306c06a80e5005e006c0168637055e0eb41e3853e8d43))) (q (q (ReplayFast.packedGroup 6 0x340414c8d0d0526341c188831301ca0e4c38240598626029407a8d0100f203e407b80a317520c746848289083e019c02c858f1a210166682805908961b3c3f0926680cf107c38280a5063a34241448d0500b203d4680828b1a1a0a1c6838311038603dc198831300f2028c22386cf095234442bd80931886019c46e44a9814a031c01783e8883f03d468080a5063a34241458d0d050e341c188831301ca0e4e376814a863b0c746828d0b05ca075218ecc03005e0c74220844b1a2a417c688431d8e86310c18980f51a0201e405180a5018e00bc006831d1a2215ec84287e6863b0fa4792857707d61b32189c0f504531c6468040ab9a2615dc7c740a5863a009c010800d0626032406582291a1a0294682805901ea340403c80a301ca00bc0168d19031e1084689844522ca02ac7e287250de23e0c6e2830f046e341c7be82cd06d20dd415882ab1a110c760138021062608a468680a51a0a300c6d58d08862708a468680a51a0a03d407b80b50aaa0c741898c031a12342c83f83811e560aea189c0f501f20c4c68884550a150c4e3778d15014a34142aa831d1a0e070c21c805901ea340403c80a301ca2e9c5d585951a36115c68c8d13031e1c9c1ca80ab0eb21b5c3f486f11f661dac2bc857d1b8a051c1c9841f062612a42d98f088b2b10e407a8d010146165238cc18f1a311bbe2aa831d1a0e10e405a82291a1a029468280f51a02028c0138451205e344468d85959a3215ec0c78c128aab1f8468a916d18850c761148d0d063a342c1718ade863b03d46808079014610e40528d0500b202ac37880e5005a346418e8dc4845303d468080f704521bc41a080e5005a34646e283110aa908a601780f701f208a407a8d01031a01e405180a51a0a016429880ab1a322ea421f84491a22165476d91fa8a630084013800d01961f8406484531a2908a607a8d01031a0d0407b80e50042009c016800d1a3608a406587e101923454228844f1a223464689868b0a621da43f185558bb2341a298cd19013e1bc43c781470a62057c29a8f268453346c11480f51a0201e4051818d014a341402c84471f8a3e0c01785550af634447c783e520be344c20591491a2915561a080a51a0a03dc07a802d001a176468390851135111e22584471f0108a600682290cb204c2114c5771a3603d4680818d0682029468280f901ee028c00d802d175218ac2aa85d91a0e0cc40e183110dde089411482390b6a344c38c8c1303da340c0ef8d190d2e1a2c57e4719805e10e421046ef81ca1c64378814a8bb308dc9028230814b1764052431d861e08da0eac00d0261029601682088147028c138802d0412028c0528d1b050a0752052c0a304e200b480e40a384e20084013802d001a341413a827b1a12341c05190110461028e682827b1a0e09c401682370506346c22b8d1308b234441ca8d19004209ec68382751a120a0468680a501460394017801b004e0c3c1638327063a34046e286ef1052340c0df86a30076310a67ac19515be0b8c686452f8326063c67a439f80aa018425c843f0fc200345d487590d764bbc3659143010a0e7c22a83e90a5e04c42c3801b08fa2a9a297c0550a721f84006852f094a44b60968cfea25300c47c783e51a26102c8a5505f881e417a805c283095e15ec805511f8882112c2238d151a22344c04287ca9eaf110414287589b4f2c046864d29801a04b234ec2170d3931066208d050bfa300c6844c41807a0e4422583ef0aee0f5c3af86c11f66016c25c8c411a12034c10c80711a06450c7cd82e51a1a3f9c56f8db31a0d31060068ba905122e623eec7dd032a3434620828b001a2ea437947dd87ea1f84225805b04fe01ec055879d0dae3c8435b875f1a521f742bd8d0522de31a468182cd007601cc8968cff095e235c16747dd80f609fc2258d2900b61f847e28f830dae1d7c1fa800d0d4a49cc67f912d1a0a1f740984d2980b61f8436b875f07ea00342bb86a524e633fc0968131058a03e4694912918ce340a113c27f044d1d168b88d04802301ec11d8f78801b310c00692cd1a2a004468880c507fe0fec88f8d16833b4bbc687400da59a345400680111b4d00369668d150fc206740068d05031206640cb819b188633fc68091351a1a01e414082d10d9a3e8410b87451a3a34223f0c0d5188506766218577002234449668d15018a1f840ce83e3220a0e5c616d14b1a251f860068d0505024be20cec5770022344406287e1033a412c687419d9eae4b3468a800d1a0a01640c4803d25de30b435b81f50db61e7403c80091a02048c0ce8cfe8fc300442088d1080231f84008531187da418a3f0d2cd1a2a10f40068d05032e066c6218d011a32343406a84af0fc14b3662192cd25f3066c68652cd80224b343a292f18be2346a966c00d1a0a4b3410b806aa59b003468281891cda45b6069806aa23f42f46874c2d9eae0034682805903123ddc03c8d01033a067c6164f8983b208da616c93b1a1925d620693208e87034c62143d981a64be2006c00d018645b468541d5984a3432093c593041500360068d1b19fe1d0c621400da59a072c0e98d0703aa00340cb819b1a020cc468683110be6341c6818d0904ca08ec4ba400d801a310c0938cff01861d1468d8d0b223e0b9464841278186049c1668c43001a1d140368d1b223e065c0e5916b226a) (ReplayFast.packedGroup 6 0x440fecae103ab064c0ca8fec838b44a409341538fc20a5414782971a1a341c68d819100f63d5a099c21704ea1d0c009800d0d761c1c03a857d22860b34099414b99fe064449d40fd8896345c13c874307ee03f4683807b01fe3414601869e81ff345c1fb8f9b18aa34341728cff2286129c0c88b1081fb09e43a180fd22e2300c68240fd87ee1a7c3a240a3852e16348ed409f872e2b72049c0131a51016616f8d0a8027027c6888c371a3200b40498d0501fe0a548f880931a0a03fc14a805919fe064c04f8d11095e004c68080a301ca03f47dd807b1a0e0c9c74840fd805a03f207fc0931a0a00b4686814b01fe1d0c684828901fb03f42bb820a81ff343404f8d1101ca016467f814b059e1b7c0498d05032612bc02b80a31f7636cc683828f01fd052e0498d0503aa34243a182cd00b233fc0c9802d041a42e4104409380b233fc04982d1038a3432049c0931a12027c688814b1a3615ec0a9805919fe064c25780a301ca03f483e8fba838b024c684809f1a22052c68d857b02a600341668d0b07020dc4863830a82a7027c688805919fe0394143828b1a0e34341688331059d052e0498d0900b233fc0c9809f1a2212bc0098d0101460394006828d0a6203fc7dd82cd05a234341c280df06d2054c0d840ff80263404016807b01fe341a049c0931885019e2bd8c0300cd024e3a1805919fe064c04f8d11095e004c68080a3005a085c033857b1a36024c03d8d07052603fe0ad82368127016467f80a30326342c04f8d11095e03947d28fbb22860b341688d0d07063fea033d0c51dd20f6a009c09f1a22016467f8057014601e40c580671a0a024c68480ff0e8615dc68c84af08921b5c3af83db0026300c3f440938126346c0108027001a0a3429890130126346c02c8cff031601e404f8d1100ae028c21c845708a61b5c6898d191a2a1d7c0a540ff8126346c02c8cff031601e404f8d1100ae028c684874303fe1b5c3af80ff08ae114c6898d191a2a052e1ca84af0e4e0f5207fc09f1a22016467f800d0126346c68480ff1a3212bc013802101921d0c0c580a300f2015c0ff86d70f264b44344853281ff1d0c0498d1b00ce341402c8cff013e344414c8d0d05a230dc0fe409380ce341402c8cff0316027c68880a30af6112c04980ff1a121d0c0a58c4305a20c4c68640ff8126027c68880671a0a016467f82870516341c68681c305a2402c68c4093813e34440338d050af6016467f80e50042009c00680ff0126032c3f0874301fa032468a8d0905a2113c6868d0b1a32344c1c090452031024e04f8d110896019c682857b00b233fc0c5807900ae028c7e286d71f061d7c0a581c51a12300c0498c43002600141ed81211eed071602c8cff00ce34140a58d0b05a2343404f8d110896062c051807900ae3f143c880ff0af6003422f414b813e052c68840ff813e344422580671a0a15ec02c814319fe062c03c8057014603945d38bab059a0b1407f847101fa3f1436b8fa11f761f9c7c1875f0966300c1008013037e07141eb870f00da087a07ec09f1a22016467f80e50042009c00680cb0fc2032468a844f1a32377c6894067805a03f403387430c2a3422033c0fd03fe00b403381fc83ff027c61b8d1081fb00b407e8295184a082207ec5551a1a163407e809f1a22346c0a5c44b029507f604f8d110297016467f807903160394051876d1f7503f604f8d111a36112c02c8cff031601e402b80a301ca0b340ea8d090e863f9c3678d070dda0c440a540a588a2345204fc05919fe111c02c8cff013e07fc6828d0b05a2343462181fd014a15dc1668057014600bc00d8021004e00345d48313063a34243e583811a2a0dc41b487e10d12195416385870b1618ac68d80fd1a0201e436a431d81461d0c0fe80a50aee310c10b8c131a0e016467f809f05a234341668323063a01e41ba8c06863b1d0c19182ab001633dc394431385160a446848d070e86085c60941ff8b2602920fec0a503fa3454220858b1a3507f6017843920c1067668691371a0d029601783e900b233fc05180e5005e10e422a84511a32344c68a819300fa1f840528fa507260f92052c4511a2a1f8402c8cff00ae10e468c819301461154689807d0f3a1adc04f802f024212941f28d170812343c9778c42813f016467f80a301ca00bc04f843908aa114468c8d131a2a064c03e87e11f76129468b80a507ca10248a440a5813e346402c8cff0872064c2288d150fc2039405184551a2601f47dd84a51a2e015c7e28f830aee0f746218d0b0b2619ac68284f909ee226c0ff81fd0a8a11e468382171a06127c40a8d08813f00bc7928059083e3c8435e8c43013e34140528d09081e345418e874325de1b6468740a5805a003405282890625027e621841f1e421af43718f8307d6028c2be819d1a12027c052419d80b21044207840b2286067468a44a9895201ca2bec2170d3a12a600281f8883f016467f841f088f064c68c441f80b233fc07281230727310c18ec4112285029602c8cff00ae028c017831d05120a2c1438d051a1a341c0c8807b014a1d643f090611a290cc6370889a863b0084013800d20250c4e88f8d1b0b32082a0eac289005a47c2052c7072086226a033c2cd0419016605280591a360a5c68280670526341c1468d0918063df416681d480cf029402c8d1b01ea)) (q (ReplayFast.packedGroup 6 0xfd40398d030536001c220807b1a1603fc3358d410b5d00d600380a31a2a004406386d90b26343c882853e800f004414b8d1b00b2028c68a828f1a0e01ec14a8d0d04e202e43a18c4307d601cc68180fd000e04ac688400787d611043a18c43000e15dc62a80a50396017c6218013006a00f40198d0f077207ba003c06b000d03f602c801104e20a3c68380a31a2a01ec0958d11038a03f2095c2cf1a3103f66878c4300b2342c3a18011052e346c1478d0707d601cc68180a31a2a110402a839101fa31541728cff02a63ecc3b683d481fb310c02a8013001a15dc3e2812d1f66054c67f40a380220a3c68382971a3601643a18c4301460fac0398d030256342c2078419082a344468b8d0f188203f2095c271051e341c14a8d0d07d61d0c6218013001a07540fe86b70e4a01d41558d0b06ea3ee4095914283fb01ec3a18c4300aa2c043ce41d5852e346c22580a9881e3442039c03b043201cc35f872b1fb9028e05190031a21028e05180a9243e344a054c011051e341c14b8d1b0146112c14a8d0d00b21d0c621805501520d2468141c59886086468180a9839644c2051cc431a1e0fc40518011051e341c02c829b015231547ff8d028153310c68783f1007a028c00882971a36112c1478d0700f60a54686827100b202a410c8d031a1631bc07e40a98e86310c052cd230da1028e00882971a36112c1478d0700f60a54686827100b21d0c621857704060294689921f1a1e00f41c883f1014642da052cd1b1a0e01ec14d8c430b6a0e5405189ad07e2343c8988d0304ca08ec4bf40a38aee112c3a18c4300aa004c00682191a0644c468783f107ae3ecc0968759032233fa008c05f00b21d0c6218055001a004468a8fa91a2601f40528d110146110c10c85f11a06342c68d916b1f36324417282790aee343467f81910eb23ecc3ed8d18814b004468a805f001a1144064802b0b26103c84c40a39a32004468a80591886004c00680a507ee17c468b8d1b014609e43a18c4300aa430c392800d04f23ef47dc40a5888601f40088d1500b21d0c62185f11a3609e40fe86a50da215dc01d916b1a05028e0ea81931875004602c8c43014a344421e80110aee163468d827900d6001c10c8d031a161c747cd85db215e3432003c74318860c4c01a8007007a00ec3e28d0f1a061d742b981cb0e56407c0f6406b887a310c1fa87430d6e1b043aa87790a5100460528d1100b2310c006916b1a060864105801123b50166684805900d634540518d05051202962c981c4814701ac68a8d0900b20184006824b0146110421d8d1b1a260a3404280c88147342468e8d09014a028c683827b00d634543f08c4300aa02a403d87590e0e226c166824b00b20184009800d044e344c04280c905160c7468642279a1202940518d0704f601ac68a87e11886015411380a98496028c68381c31a16342402c8061014a00340548da705160e0406485f30576021468d82391a2616d460c424b8146341c13d8c431a1601ac68a87e11a12016405280550872115422c8d191a26346c1138cf5032633fa113c5b500f6464a051cc430146342c10a8d031a120e3412540a380d634543f08d0900b20184052800d1a16089c80a80a30872115422c8d031a32344c68d81bf00fa47fc1418f83058e1fa2113cd0b00d634543f08d0900b201840528c4300aa0034683807b04f61c0c3838f8304da089c06484391f8a3464163ccf523de33fa113cd07010a20e41138d1284db341c03d87e118860154146828b1a3634346d38f56844f162c68d85b51075028e0358d151a120164030800d202a205422a8c2c80b317f402c8d111886003468a826d1a26028c6838083201a34142f98d1b22960a0c1c98815042a340a051cd11014a310c68a826d1a2640143ae8f83044e028c682827b11360b1c35582cd15be33fa051cd11014a310c68a826d1a2640143ab876700b2003405187e31a35089e1368d131a22310c68a83f500b200341138d050512476c051900d0b46222c68d4227814a310c80287571f46070c13d86ab0be6346c6d3822705163fe218ec2d118750b1e21e8c430fc2015468583811a1a369c1688db30e0e226a136c059001a02148068d051a2a344462185f31a360a0c1c982151a0609b415a84ab056109b662185f31a3634541418393042a340c163824b850e218a02ccd11014a310c5d48439063a1a043428327066217cc2fe8d1b1a2a092c68286e926da09b42c885a30b3a0e7c6898d190fba341c4e480590c550e7e62183f50fc200348028fb30eee118c21185351a1e0f0429281b68497310c1418393042a340c12582c68727310c3f087ea86630ad4193426d9fce3dcc136432796264bd218ecd1117520c9c97a85f906390c9e2fc8c43175217cc2fe8d1b1a2a1a1c12682c7858e341a18ed0871a150c4e1fa87bc814b499c2f98d1b014a34142bd8d110aee0c4c8828d1308463dac6874313881e102c68785771f1e1b2c68a42cf8816343c2088d17188614bc1cf40a5a4ce15dc8b88d07001a17cc68d828923b602946888c43058f1f7468c40a585120714052421f9ec2082a0ffc43d07da40f20e9cd111a0a09d402d87e10872004c0068c011a36115c6898d1900fa0e54393852f1f8a1e743ac8f830d6e3ecc1ea8eeb059a12a462140119a32016c3f084390396074c6818d0704e6) (q (ReplayFast.packedGroup 6 0x60c2698b56815337ac6cc813519990286050890311f212ec48040a5a2ee02946b0813b18f5029609c813718c10286050864711e102862688e808127188431482f880eb0ad41c7407399f633f43458cda80df2ae41fd8cec80d711d431d90fb093e12e41d5876e80cf17442ba4059869a0afc09084cd157900d61119324802712fc007401189f2126a007c473076a1454241400d8b9e4cb2005c3370c6e4282004c6270c3e0bda003c43f032a1e72002c29922ad000e46a88d9068e0d3446d40018002001c06f8c771a1100060038daf000234140018d0b05c209a2000c0031a160e0c621800d0002340c0df8007019602cc0018011000a1adc7ca81f9059a002c38a80091a123cf468381fb012633fc01a912303ee062c680400b8002340c0df8011000a1adc7ca81f91a16000c00380cb18860154039879d0706002a002c0011a06310c01d80110126001c06580b500de450c16d80ff0626003c68740018022001c0578c4300260b6c02c86b701fe343c0008f83000a01ec03e8d07267a344a002c007012633fc06591ef1a31000600880070126310c00082db00b21adc07f8d0f00a200140018d0b0706450c5c381f8800b310c07f8d0f000e02bc0568013037a00140198313072e344202cc0031886024c67f80011a160e0c0088007019601540098ba91f2a002c3ce8073031607e47be8d01037a341c8ae912104a605c412a8686801701ec03c800b1a0e34042a181f88003004400380cb0012342403583751f16004400380cb188601bc033800100b101ae0088003012633fc01a844700b300246848011012633fc00380cb016a310c02a879d0eb23ddc93c86b70e0e001403a81fb07d60f4c2bb83e71a2100d60498cff000e032c621807b00f202846838d010a861c2a008c0071886085c8f4400fa17a3442001c00723d2000c621800f0432085c0528d0303963412007c0070196310c02a809319fe34340c8800f0eb21c1c3ce86b7016a01ac68780111a0a0b4473687e70afa01642bb8065062600d2008c003012633fc68681911886015400380cb001e1e7435b806b1a1e02cc64880111a05003e0018d0d012633fc00380b3015e004c03d807d0016341c689800f1a0607344338d0f014a01ac35b8f950152324468240a985a207e2052c0070166310c10b82091a0901ae0038c4301fe0b6a007c003012633fc6868c430432003c68282d11055003e91680039a1a000c0078d048023001c05a8010801f003c03c8d0100fa344c03d8d07175245c468585890cb20b7c280862a801f024c67f8191000e032c0598c4300aa1e743ac86b71f660164004800f1a12343c07f82191a0647e48b58d110aee07fa02cc2db000d003e0498cff0322310c02a800701961e7435b80b5015e02b40098ba90012342468582df05ce003c681801198ba1b64688400f83960e6a004c0df000d000e166809319fe34340c88007019602d46218055002239b484882171a0634240718d1500121e743ac8fa10d6e1c1c001800f25de01c41008d0f07ea15dc01ad04b1a21002600380e31a2a024c67f80cb188601ec0048d07024620547908d0f0d7a4bba008c2cd012633fc6868191000e032c05a8c4322860b6c06f8d09042e004468790bd1a220fd403580010016423c34e4011807a03fc1fd86d10d6e002c7ca81f8800f019c0548d15014a00d46888059000e341413a8c43042e1d0c0088d0f007a0fec3688ae900fa02aa008c0a5006a344402c80071a0a09d462182170e8601541cb80110eb201f4689811d0aee2ba4095c3eb1e2d047601a8d1100fa344c22a904a802300d4688811d1e4a047405280351a22310c02c80071a0a085c3a184551a2601f41f2857700220c8c686411d988601640038d05042e02a468a86bb01fe343c01a8d1107d6102409940ff807a0fec3de40a98be202a401a8d11023a03fc6898d1b006a3444228800d00c204ac6d391371a0e16d40038d05014a016413a8c43042e1c34381412b81fe344c03e80351a221144052806100b2001c68282751886085c3a1800d0256304c008819c825700d468880a9023b15dc9904011814a01640038d0504ea310c10b87430026003400887e6815300d405440ff806a344407ec40f1e2d029668c8059000e341413a87431886085c04980a50296343401a8d1100c2003421f844d088a345468d8d1305323ea2052c0351a22018400693071a36346421f84451a2a344c2068fa90bc24412051c58b22a901ce1668013001a047461d4035806a019e009800d025a111c67f40358026003409680351a2a4bc402c80071a0a33fc13a874308961db40334035879a01640038d0504ea310c10b8743001a2c640e983f5087a346c01a8d0701060a4c064805d19fe111c3fd806b80aa1e743ac86d120a21adc383800500ea04840fc4035800e34146218059042e2c6468d83cd03a600d4686829900d6111c67f908b010208a2035c0071a0a070c03d843d18860fd402c8275042e1d0c02a8013001a1e743ac90510d6e1c1c03a81f9024244b201ac0071a0a070c03d843d1886016413a82170e860154009800d16021d6438381f900230b44896400780b21d0c621801104e20a5c14782951a36341c68680a31a2a110401a8d1107ea01cc681871d000e15dc8594007988601643a1801104e20a5c68d828f1a0e028c68a80351a22) (ReplayFast.packedGroup 6 0x12d22d9c5a1153639042c385ad0aba29a22ccc4730b310d662c3800b151a0cec1ac8a8308be149c55191d3239a147c54d8a332202192c54a85db0b9e278c8778e410b664a4c55045db8a9e18bc325851f02064cb450c8aa114ee39045238473057e49b47ae435986b22a0a2ebc5dd18fd162e55185898b0e002c546863b21d50d660058a8d08be16241a083591542162c1a98e410bae16fc93193370b2229da2ebc00b151a161c40145b38b923c8a2c5c7ed15450d6619d83590b9e040a169c12105a50d66005845f21de291c2c483410b0e2a341ac8aa30b161a421acc58906b228cc15f88cf0b120d64519834100162a347a7872f0e661e843c48f410c1e11cc53b93590b5a2a548e58a688b13117c2c3800b151a16cc03a89e321de39042c485d7154116260058a8d0b1214f22d9c45f0b0e002c54685d70b662a822ebcfc91b6916ce46781a308be0c045198131024219ac7054599801a29da2cac5cf056a0a4c97345338a6648e210ec1f50439164631f93088b17278c5518e170fe21fcc74b87d1152a43a42d38aa08b131e5c74b844485a70d3415f82d28b0f002c2888a8c8aab31b43a58fda89a7134c91f4543857e3d3a29fc4eb093514be275812d01da03e44224501a3ce1c2424d44df8a2a255a255c62d1dc911c6884921f21c510162a7927c873b18d4917400588a600120e3c4cd2545002e00581c7073a2a8486385f10a510e760e3800b0a5e29a4238851b14b2152c54184c90be21a5434d86570682426a0e3c00b23a62a6c2978a690972233c1ce8a7709d62a0c55083d308e2198c3ea8763038e265c186806d1992101488284231995071e1ce8a7709d62a84467800b1506474c54d852f14d20f4c31f84b90956071a1cec8cf0972002c8e98a9b0a5e29a41d78a8324d60f4c3c087631eca265a005c8cf1c2e14bc53484df0a860e7453b800b125e1464280853f1541140670b84df0a860e7453b800b0a5e1404534439d954614bc53484d70aaa2a84746839d06fa2a522aac52f14d2135c28a83af0c62385c26f85430c66260c497810521fa498c28d92148a8705642978a690b7e1a042e685cf152a0ec48718a770a2a135c97690ef1fa1137e52384df14b215542a1457d8b9e3ca22aac51919e1150e26f8a5908e22a8470b852f14d214fe2d385a1152a157454d44df9546385c1a284df153614fc55085430aaa24ba2aec62f0a9e171c78d91ca8aab169c54a862f0b8e411a2a1ca9b0a7e2a842918a9b1c2e169c2978a69152a18bc2a785c723961e943e3851514ee438c27591ec8a7f2a8c2978a690cba1384874839d0f9e0df43d08a950a63153c8e5450189c20e7226fc52f09be168455044df95460d1453484e123c9112e3c885d6873b24bc551863b1c2e14642258aa308e2296426f8a4715060e7446744718a5e29a429f85010a4229dc26a84708a03140429792b88a0306b4497853f1546385c280862d21d21f44298453f8a3621bc435852f0a0229a48e98a9b239a28cc0d3853f119e152c2708a83264204c41e987308a7f15240d781a721ba4d3c84e85fe8a63146435392630b8e3ca431a8a948a0314bc53485cd0b9e2a544f183b10a6214043e787a124f514c62978a690b9a2a541d8868123a62a6c2a791cb0f4e1d94298854b08ba2a0c2648eec8a63173454a852f14d2474c54d854f23961e943ea84b91eb914be298852e8a6742b42b1452f954616b455085330f4a1f5487484b90a5d14ce2d18a9b0b522a542a7852f09d22de453b45318b5a2a842978a830c7e13a453b84b923a62a6c2d48a950a9e197c3e787a116f114be23485298a36152a280caa30c76282432f44df8b9e0cd42388a77096718dc8884471954643a43e7877d0a2a11c4824439d873a198a255c06d132d11c61d783b508e229a2254c45f150511c62d48a9488bf107c55084cd119d112e9318f22888f153c2bf441f8b5a29a420f84458b4e2a5220fca830b422a6c1e9854f0762472c3d38765132e233c1f4c4cb1ec90f7626a8e8c87b70484692406f80de3b8a03ac33900e90f5e73c8d51047a3a2a07dc2c101f6201a1e6c5c10b9227ea124c0890a323c0412442f78cae0bdc99982fa877318bc3188b24873f157411b439b89ea11a427b43958b964d521c9c393099222da1c9c393099a1364590439391c612fc47243819d2a2cb459188f109962d3a1a4c5491ed9095612a8bf51a410cc606f81b8864f0b2c1d0432383ea048416c431d809e12547998114862f0be417d8295043d0b9e14a821085cb153c5bc42df8c820b6e3168fce859f0ccc90442c7873a43a215dc5d51c290aae25d800e852707ac0f785cf1fed0a3e2c68dee84f719542f3869484db338c2128ce084d3349c6fd4255810e2fd46df82411bb1092e043823d1c4908a61d08f24844f02cc83c420994ca080e1da8a5e840326a410083af135508061da89a883ff090411e8e1883fb24b453a8105119907ee06c809883f340fc34c41f786860d3458641d5881e41620e9c0e9062d0716189843d2475070e05680b7036d0676353860b0ac5003619c800c83230e841f2418395562ada0a9c4d11e45052e9428564827b170442f413392da446c1a880f522e20bfa091c60b1e090476332813d0d621f5a07fc02f003e043a055c1830156136426f8b4e81c743245ad40cb8d060e3a055c18316da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c5fe8e1f0de617ac7264053900a198c05f80bd0b56212476e86f300a6211c10b8219106d014e05f8663017a16ac4248edd0de6017c02e805318f2018663a821318e5014e05f8663017a16ac4248edd0de602bc0d8817902d6057c402884d00be014c0308ca31916311c41b82a3053a01e40c590290d8620bc3ce4061817e198c05e85ab10923b7437980af036205ac0af8ed9008a01844288213197e32342538129059a07d418585a5112504a6075818b0252051e36e86ed028d214605f8663017a16ac4248edd0de6011405781b102d63b644268061193a326464484a705460a7403c818b01d616b418582cd1f7611246504849900a198c05f80bd00ba220c42893690de62124109889690a304ec09c82151ab9212602e887e8b57008c76c801703de01142d5830c908f2014331805f108e04e471582151c99211e02f805d1b82202610a8dca900b20242d68804907b0cdc749469d9f2a1adc34e482f80c2017c65784491951201618680448cc7198c41e85ad25ad198e7f280448bd7017c10c8213195916ce19e8266869f0d3c6fb43598b8e0d6208ac5c705b501164028045109a02f405785b3192a06c4438866300ba005c010847f022a02942a2885b02422f2c5e48f5510920cdc34385bf233516ce42b85b31db2213402e85eb0cc6071c42d466380be0174423885b05ea198c1a08fd48bd713a400a45b3808a21c204bc0971bd910c624a8ae4808b0114428843100ba017c2d9930320da4afc78884ef192910c642680bf017a16b42f58371086216844178347111920be022805f1112446441744318b5a10c246dc6510cd917ae00a864f0c6602f405790c70bd606c44c181f891b311a42ff48d588e649ba467c521196d22de290854a91370864656488b869e37d2437c63d0c822682435d171190d100e2a784028943149425048678a2e04142424863a2064a9242fc5b51d0920ee0408ee68e831d046a780d71a851d0606780d11d0d1c3e391870e865308ec69940ab866a0ca2050c0ab01410d3e1a784af094a3b2a1a7cecd094e3b3a0c6c18d069e0c443a086ed0291159e315847d08f600ca134cd2704d234ac2168e06800b1a64002854a88071e943b187b10ace100c10a8582809301240f748398a222442419c46d0bfd20ae3378673160d20a66258cc4902f115c2104815894a0492192c19f064a2be23fec3f5102d1fee066869e8fdb0ccc19447eb82b21bba3f4c99b0fcf077c4f347e38a3214544a347e1950e12fc53d47dda6c200023edc07b04e61d623e5c2c9167a131c476414b8b920a7c0ef814a8f8b0b244808b3509ba2db23ccc4a3094a37ca200ca21143617145bd4107897a3cd408384008f270cf449847918452166a3c7c62f16d51e264cf8af48f0f066c0fc4777842e08023b7cc630272358a3b6d16906dd0c861908a7a8ed700bc00f81168ed3024c14a85b28ecf01442b9903a837f07040df8e468ebb4c740d84757867a1a1433f8683263a065c0a0474b91a224c40828a788e8f3bec8ad47458c4e0c5a3a1caf90abe0572140c6850d0635a42ba427d850209f47214733a3c2140a398c8e115591c9e0a185048e4b188c30e86291f1111c628e847089bf171c26f400581c20012099c2c502651c7628789f88e3319148ba47158ca63e9a387c5c50e8d1c3619d8f3a8a7f148429f45898c321622385c43d26211c1e06692328e0b0ad4737470385161ff2309c4a30c251b3632e86cc8d97173c36546ef8a3a438a374c0771a611b8e06e90ba8dc318c486d46df858a4b6a1d2c5c10749110622092968db31a0495346d586b64a02367cedd24c91b3631d88328d970ce497346ab87264ac2352c5c122651a46161920a8d17036485d464d880e416230ac0d91b610e860268f1885e7043c089804f221104960c5812485d700bc09782eb05e60e822f3c04b07320f122edc0cf1b7116ce3108b9c8b33065434586d480df01bc55c83f707e60fbc671406f80de16641fe83f919d5166676983ff19bd01be0378ed48b17490475745898c3e189c0c84587821a042c2ad4541852a083a299c54f097e14ca1acc511076a134487b400b883e2a840058a8d150613141ac8aa30a4e16221acc587083e2a84541800b151a13141ac8a590a82291c8f2835914b20d041a1909e8a83002c546835914b2107c5508a83098a18fc32f87d70f3615043e7877d0dea48a40ac8a3319f2486c49783410d3218846778503028614740b28dd114ed162620f858915410a4e149826e8b0b408c33244b5a51e3bba254c5cf266d117e1a18542888b19341e9854f03ea160a08ec12102390b5632582d486b3002c5468359152a16a45348461088a2a8c1ac8a950b4e2a840058a8d0b5229a426d85871da23ce2222c359152a167454d84450b4e31fc5508a33132e18f433087cd0e5a1a6c1a0835305aa291a222c359152a16a41ac8a950b3a2a6c541864908be174c53483d3088a2a847ae87d50f6216148e691451465111622283598952002c54684b515422a0c1ac8aa30a4e162a1acc4b51542002c5468359125e161c8e691d314662a6c2a78f5d0f9e1f543eb87b10f36150422e859913c640242e9927d132d166637a8e971c8235ac0a1808902c912d6541800b151a0d6449785a1153616cc31785872496385c55185270b5a469c7af8a690b921e644f187870b32) (ReplayFast.packedGroup 6 0x24e63378efe923319bc3388b7c912b19c457d435786ae032242ac8890c551f2e28c89388f13146448c4743805e201a20fc5c111290d0e1108704855700145364209828607220fbc209156608240fb8ae284131e241a1899f1589001600291cd0f96001492582090f96001432782ab131646a484a8855056211d420f81eb0c6e1d0c2d087c9221d1d0e32788550a3a11d431b85a10cd61d0c96548e98a4213ac78883891e22413c1c191d6883f082400680048557082425490ef041218dc3e5864f095207ac23a88550262275c0ec88e91316077c513841f1476298415588c291d3082431b87cb0c9e12a423a81d903d6275c42a813115e226ac56088e9167e2cbc4bb82ab8242088c6df41d983b208d2002c00524520aaa500c62f22fd0aae00287cb0c9e082430484eb195606d2002c7cb000a29942d08a4d1476262c4eb81df053e15543878b42800b08243e584a914ca00144918a4d14c618bc2ca85c7055521568da819f0391001629084eb10aa00124ffc637261927e6111928693c70d0470049c98b8e29924d6c79f0f664a1a289c5131005252e28c8511129526a65798b0b06862b0a4cbc0b31e1d25fe34d819b0fdd25de0ef8a6492e325c44bb8425084635224bbcea9085a3532057c0af19e6108c2168c5292e3353c75b84291d55255e1d584a0928f29ac46184cd14c100163278005218d20ee1a18f530a851e46781800a84530b2c11446078c4a18a43c8429d848225da104c209053a0d4c8da883a85730ae4303483b853a08241a987c58e6a16ba3d1c353065a06a40d1860791c21a6a1dcc63f05b50aae93b8fae8413297c3e2860714ca3e7c1dc85950b8e1a9c3d1877f0412168415542098412497a00ac0151075159e00a8566800b005400243a1802a0e822c3c0150b0d156e00a855a927700547d4492f802a2aea488c015154d23c600a90e491db005466e48eb802a46ba472c01524a9238e00a8fc2901b005440648e1802a437246ec0151e6d225e00a8d4491270054967488d802a4a6a444c01525b1220e00a91de910300548e44871802a36aa42dc0152021213600a90c0835700540d54847802a437a158c0150561032600a80c880670054019482f802a3bd2303c6070f8b20bc14e87c514ca171c1da92290bda145c32785950c1212e4976482f853a1f14417892290831eb493e482f8c6620961e590ee8f8b29948e987c511da48ac47547c594ca29ac26c8a670c7a20622f6c10511850a7652f829d0a1a29941dc88250772299414e850d0a3617b4417453383ba465a14ec3b9053a14cc53287c5108220bc2f6882592e22cca2f6c5c70bd91f1632790950c661a648e986e1033e057423e87428dc3397c8fe85068a6714cc52f45ed897611cc2ca8b5c8a670ee414e85330a3e2994531850f21fe16542d085c70bda1a9c3d1877f055631b4100925e8bdb171c287859524a62802299c0150c9e463c94d429d94760ee42998b250b8e0a7437087e3108e0054440851b23a647344128b27157e11b4233854f057e46bc98f869b0c42185c59485d30bda397c7948143230227fa370c29d0b8e06b4426429d8b8e2cac37087e322f21f3c14e8e1d0f890a762ca851b23a62c9c7bf8f5d157e12e432b829c8dc32cac58485c716521b84426cf9f108f2c8c595859510062c82370c881108e474c42483cb164e2afc4ff82bf06863b7c111884c8c0f0ee470e85150c0e1b8459a8b4908e60e9242bcb8124060262428c5cb1ecd213698587ce8dc3171c37042ab96720aac598453394ca171c28a91d30a65212600a86572535211e00a918f0c2e4a6a303cb41167e14542e186069083145c287894a906f42ac283482f876a2dac59d482589ee152a1bcc34306f11b862ca86a71e461e8c3028b788c0f165437043598a2a0ed41ac86050c0e355408f481989be46823e1c4d90f851f162ca86a70fa23d743e24805846e4c8c14886968dc31b84597470f8e1e49823fdcc6d03be0a7c387c70f0f511f2e8e985ae8f8b474c59347c389be41c2367c63d05b514ce5358a5f14ce0824532853314c1198e04d91bf008e127a2f5c3371cd64ab22d5cb2b076a2d022cac671001513fe327851d09d60a72151c4af14c10a7600a918f000a1a52007cb79215a003a136c7cb0f8907b688386170c420d4c34d8333197a35ac28d84ff0a0507a60cb816b036104a61c28c34823b3eb409640af84da313a02fc2830ff50116266811c802b005441240259d6239642bd8ec080470ce41ce4015802a3b62010c213171d005e7908de0802b0054022802106720ad42e784b3002e0a74367805f035a206200bc0450b520ce405780170a463e642ca40218b5207a423485210a461f0c00b80250792008c0f68021022220644208d751af210b4000405f80be04a41518c5b0426317a151c215043235f20f4c2a30b56005c010810f004607a402285a90bf221042f588191776421c6b945eb808a18dc84e45ab802e0084151810f004607a423485a9108204a44678818854706b4022429d808a0ce400b8023216a48da094c05f1ada316410b8d70817f35f462f82151ae1014e1e58fb4808b01147eb8052817b147487a40538b56014a02ed2891b21014e0298663008a02fc05e805d26d2327c2f58b991985017602e8663008a02fc05e8217042a211c3508b9880bb014c33180bf017a)) (q (ReplayFast.packedGroup 6 0x1c4e31d8a86833b19843e787d10f42067216fc67305bd1ac625f88188c8f171490c44c58aa6175493e408fa0ce216c04780c885431a1434182a088bf332c66985b51965058e393816286f314444ad43258c8e29bc2628a7086472bcc16d430b8caa071e192862a827f19c431691d08027002c009813f1179004e009813f099a28aa09fc13f1356004a09fc13f038e004c25c830b077a442209fc1c70026232c320813e838f004c270865d128e361c0e3430b91860ade26488c6843b229c26488a2838f48c4009413f89723e441d591088027002c09f8013144a19943ec8751130a3f6c4e8413f802604fc33287cf0c5a4d5c48e413f8b86004c09f872525aa2b1c59c413f802612a451786650f9e137c5144013856e004c320865f0f9e18b41bc81c7027e117c320865f0f9e0c2c3ea87130c5a4d5c48b8923053e01b410e859d12590c2e39c867112e62af448685c526361fac4c6413f93122934460806d0c82197c3eb86b1027e29420e3c1b50c82197c3e7865d061618b419181c708bf4d5c45041c78c82197c3e7862d26ae197427b81c7124d0c8e2e686350c82197c3e6872d0f9e18b429090e126ae2c9215bc013056e18d42e689830e4a16a42ce86410cbe1f3439687d50f621c4c3e7873906462bd422f829f1d362c6451d8a4500da087222fc9eb117227c422f8a1093d7154c0fa92ff0b0627ac1e989ee95eb0adc00986350b9a260c392859d0646190432f87cf0e722af64b98e9b130d24fe6348def0bfd0c8e320865f0f9a1cb43e787391312230451c8af514ae0afc19147258c6a0f2a15bc6410cbe1f3c39c8013056e43bc3928b1921de190432f87cf0e7219742d48af509f224fa51fc10d021623c2495cc69041e37bc96947258ce2170c55e921886f316a400942b78026433428686710b86451a0a9c1f514ad016610b8e7e808b173c05982b70e4a099a009c6410c5a197c3e780451256011400986410cbe1f343968a7f25222ca2022c01300b201142e0867115e24862022c6410cbe1f3c3d091cf0756498431b81b50a42054c90a8379008a219e45581df11610de64ed9191131d011602281010179054e320865f0f9e1e848e783ab0fb21d443eb86b106f228fc45f80bd02424a2a02cc0130c82197c3e6872d0f9e1ce402c8afd02a62c9c8778866964f197c3ea865d067a173c59a839b0796096c798841e82a7190432f87cf15fa1704338865d09ea24fc464815311892bf626f8a6e927f197418581c690cf2c6422f89d32322261a02cc0130c82197c3e787d90ea21f343968739095243bc5938b1908be274c7ed898680272954320865f0f9e004c528877d00b224844608867149d0166320865f0f9e1e845998637127e148490a86410cbe29443e6872d0faa1ec457e8a4d1312230451c844500b2150c52b91b114b924fe009893f0b822ce633892188027190432f87cf0f42004c5994b359c7a0f2a599ca5524c22cc64c481df13a9004e3208b3114aa173c19e865f0f9e1df42598a510026293a598ca550c8219c42e08abd05b52cbe11185d5250d07161c881c492574d5c4954b2d844e21320e3c71b038d2bf632e830715fa2302594c8cb08be290a593d0ef15e90536097813101ee05324f9c5cb13e52c9649389211142117c48f435989a20d62091c60302450c963118324892705f42498112964719c486c419d8c5e0672590c0551eed054e2878152838b0fd40e2413d8ce204f2091c6750245092e14d824a83a704ec0e9469f81b23202141c2830d3d0e9628a83a4963322c474d88be962f1bbc21080c5221a0722192c629064a397a541c0c515052c4e28c8942928b14644a245db80ee176a588cb0524311e1e3c3869892cf14644b34b0d869a28fa57ec4e915fa071a584c51912b92c0628a8a7495fb04bc7e5847910892bee017842092ab146428a895495f3379409c8cc495b7190431e8ada955f056428348df91be2aba57ac00b14a228fc4ed8e9b1455269e3398671134d254e28a895295a718f456949538a32254a56cc5d500152b2e56c84d115952bce288851514e12b1e2888515158d2566184838e8b33146428a8958879b11342cc437b879a0dec58b45698c1e15a24b3c51112cd2bc628a851912492ba646584cd14fd2b4e31f864115a51cce28d873291fb23f413347338c3e1cca571c0d904d5280e2e585c314050c96192869895c326744cd4adf8c761a3a0a8c15103f12b760898000958718342414ac18a36140a55ec51114a52aee339867113e51cce31287330d292ae631f863d15012ab68b88aac956f18fc53749fb8b96170c4fd4ab386ca17948fa43178a463cfa004c61f0c4e189431a831701da04b406181a100112ab6105828904cd00262ac820b00112a9e0598f988c8f13443234aa38b86002a4b2c5110a32259247fd2831eb523f6820826a91eb195c1b3869891e723cc47e8b5089b313645a984cd11e9136626c84bf11fd2a861db88929537171c4074a958a361a1a44ac67311292a36049821e950702f490081c894ef14742814a698c6e11d43154a5988ca11ac064439f85220e7a523c47b08fa10844038506915b132427088ac94671494312858709352886133804904d5286e12d8f8c94334c9c24d49ab935623142668a6e935712fc26c88c68b23149c2c842498b960922479c4cd097e23ca4cfc35f1079) (ReplayFast.packedGroup 6 0x8c40f0804103ee079458284fd24c6038a118c041045b0e2c31a85cd152907962f98c7e83c301040fb911b225e033e92d8b188083167402040678cb21ffc1198f0703b2031c303404180824d6402081f700ce4734046c0cf0ba20232067c5d10c6a2bf2004cb3b00120a82046c93d1e4e3db457c406780822bbc3774041808207dc32e91cd06f901060f081f70082174419c826704de0794046861f0d16019a020c65d03ee010411681e109e24734067422d86660d441c7404183c207dc02082c106660d4488d896d12de360c17f861f1676496c49e823083cb2dd4099c93d046d033e5ba82350b9a033a020c5cd0cba07840fb84fb06ea2dd411a80cf00822acc63f91bf1702026c105801f11362004037898a819f0dd44b080418226158469b8bdb000235ec6c58d910082070413980cf05521ca438081e4811b446c11685d102660ccc6248351058218d455682ff0ace023478941e19596173436a86350aea156451181e10672099c79493230a8e17fa0f0c6d50c6a07dc2ba8559144608d42ab86250e4e146c595896103c11b5636a8acb86762e7236ac5cd0daa46fc975925b0b9a18d40f082351447146c8ea41e186ea197427b8d3717b636446358d7b03c2362a4a4c519043b087427084cd12911b5619c868b04dd0c8e28884aa83ef2ea436a81f706463d2419b833d10a3288c4e88a2d145619cc42846d583ee004c32e8b7515961c1436a8b7a864707dc00983230ba218d479481810d950c8e0fb801326b22ea40fb90ef0c82498c191431b8c82198416d87cf0e7214444ee831b14810c8e7208322975719745bd4ba983ee2e7419d80128dab1b543d18236959716740fb801306762e745799263001619c45654b9d8b9a18d484b41f7973a07dc5d3c5a90725196e32e865a973b07dc578800b0b862e620fbc5a903ed196e184910e83ef07dc006801283ef196c5ce92630b3a07dc31e919f16d52e66316866517321f3a5cec62d0cb6498c33287cf233e2e662ca87ba96d7165416d465b8b52148400980230cb6004c46fc5cd0c6a148484e465b8b3a196c290865d0612440458c82a1167608347e0858911bd196e32d8b6a971f38dc66782191d112dae45b921f0ddd196e1dd91bf0026197418485cd0c6a2dac1f2865b11bf443c5c7485f834e217a32dc7c911be196a5c7c98b12e62654486898f01120f4c6a548df841e37bc1ad869a89b703fc58b41f794ce136c5454183830607dc1e988de970f16544a5921895872b0c3dd4b7d8a3234ba5bdc5a906f925be8b8927092c30264968885691532584454896f07a63d925b8c63b0cde0b6c4bec5c712f927ce2e189f283b7131c0ed497d8b9625f25b6ccd11c591d862fc8d3681c7038c90c46cf80fe226c367456791e2159a367cd370ec1038e36780e296d718942ba848b1fe1114e229869a96c7244c044898096c3428c34d471f896232a41098cbe8487090c38f8376935b26b4930431b857e0c6a047c5cf011d1cbe3dd872f25fd2b2e90c8acb05b50c2e23a873306152d760ef8b3c9083154497e884096b70d6c1ae8a5920112d5e0448a1296a70d740ae46118aa218425a8c1b101be1a2c1324b2b8a061084062910d0a092ad65ab8b6307a62caa541ca83158116ae55a85aa850318bc81a40818d060a042ba808111e12d3e22b869495f72bec4034b038ce619c458141f39e0e07cc34b431380760c4a5a1c7dd1add28762e38a1c968318fc31e8b70967f181459e45818a9e1602565c63d0c822b2a583c5c70cf12bfe9688832943b172c50e46ff8c5e4d0a134c515198102be37f80af026a09a255ec49515790846063821084ab095409a8c4495f317a42ff4abd8ed62af257bc1990a012b9e09780a495af152457c4a839506356a555c0c72299283657f8b0683072b5c0c1834d15562b9a505ca0d14152ad61d883af16c1282e2e58a0a95532bdc55a8345068e2aa257ccaf91d452cf63179184967717342ba4b39810a01fc4b848299052379222fc45f23752cd62b985ae93e32cd44f883f107f63b2259acec719aa0fd47624b33889210fc67546ff8dfe2f646d24b2998b2084c62d4b279c1245046424b258a4a0f024d1d05f0b350a0e10a8282928b22bc4a289a2963317342ac8574958f146474b49f199ae0fb466c490393e22b1a359c6b31949240609a8de884db240413648ad915a240a480c2c912012bf62908f289173396409c8dcc9123224445c4af599520fbc6534ac79d62420466746b39ca60fd472b45438cbe1acc2a1489b9136488464f82171c55226e726889b1c3d2af602783c690bf06bc470405d90be085c02e485f9b0a04d46ea445f90be085c22f485f9ce2217c7454a11942232b2537d0b1042e284673283f11cd124f605980c30365218e4319260920722bc26589be8b17162c49e92591999240648184dd09862402481c90309962db24f8c9f1199a0fcc66449f187ee33a24f5c4af1d69256e8aa90c6928b04844df48b991723ab24a0c7ab0ef51b8628d86e0927b48f41f68cc69237031c7db48b9999e0fc475848858c621f1c3d283b30ac6183c77b4107875e041a408c3af07a6041a405c8851022132440548a7877e043405e47cb928a1f2c28c893d1e5e2502451c51912351c9e47a86570a3648a434a883708ae1084370802f02b91c965a8851712b9156e895855b1221))) (q (q (ReplayFast.packedGroup 6 0x4a61458128856310f43fe41d587e230aa08ac2b1239a002415881150cba07542e782b523061c34118835d06b623844978b5b0caa16ba0eac2b103aa04548d481a3035223820eac2b1001204540ea851f21de07dc0a18e41001616ec18d885083ef367c34a41d5835a045615891cd056207dc38286cb0cba002415e82cf10720cb415c81d50bba269c437811483ab197415e8fe70572460c80480dd03aa0b7c2d78b5b0d350cb600482cf13250b7e39a839f21490b3e0fb82b50e0a3f9c32d42bda306217c8c182b50b9e4024419846708d223ac3e242b986a608ac99c884d0bc6114c80441f7856247341588009057207dc15e919f059e25f44c382df13090af62dd800b0ce20af44c8890d0a26263a15ec3530cba002c39a8ad3057a21f44ee835913b107de16781f7130e0cb44c286410682263c45584cd0a850cb619682b0859f491c15c82cf00150cb68d4885f0d350b3e316866110fa1f3c9ab891683ef19740fb82b085730ac400482b9059e175c4b185bb16822daa167c00905720ac4167800912c6277c5178a430b960b7a167c35312c61cd42dd8adb16d50af631b8353066614749968b610612032a15cc2b1239a0ac48e9865d00120ac40fb82bd0012197415881f7148628bc15f800b1526154c56d889514e629fc31684bf11a907de1a9832d239a0b3c15c80c503ed0b3e18482ce89ab12e44ab441f9746303c10c8bec857b148423a8d8709b62a0a158c2bd0562002454c841f09aa2a441ac84a914f513560d6841e890b0ed453d441f857a24cc28c80091532171c70b838b96ca0b6a191c3b50b090af615882bd1f8e1f3c3d087d50672173c15a800b239e003420f85d5070e168c957935314bd0af6158800d001229cc15e8a890b2229fa15ec1ad001229cc28a8fc70f9e1df48ee848514fd0ac60048323056228744cd87e7057a2a44288831582462cfc16d42bd835a0af2164d26100150af600483230562266c3f3812313ce287431689330a323c6c88b929f153e168c53642b186460ac416485c91f8e1f3c337862d05960af2164c1ad05910b2e7e387cf0f424cd400542c986460b241588fc70f9e1e843378ac7121a469494f83ab1906248a158cfc70fa219bc31685c70562462c4ee42b1835a0ac2164c32300120b241658314870f0ed453a42cb9f8e1f3c3d085c903be0b2c636866f1d2e168c580432380122a6400483870b7606b41918a88870f00244ef863b0cde172c8ce82da86db29ec1ac8a90862b3f1c3e787a1062a26349a9800a862b26cc28a8b7085ef17e44ff42cb8f420b2c2b542b18b8e0ac2165d29f04050b262e38e7309550af64078990856312ac28c891684630cec4ac41f7a352069c15841e388420b2c77041bf86764632040d18908ea2442020c51509aa0ebc16440098b3a16a40fb8231057a0024020865d010212a470e84a916ea0cf411c85cd0cae0b342b08aad09f60c346678b1d09fa38dc72c803b100a06fc73b81e3070e3df2040c1f70462195c00482f71e9205548c488a711e2020453483bb11110bde15e800921de197470e8af324c6390490c42318462002215ec5a906da07dc32b8009057a202c44642bd80120db40fb865d008219943e78739156618d42e689830a46433447a830d109200a4013887b04160bdc95d910f057a0d044168cb106290de68c7888c86db2eac004c041001206d2150c4750a3a43ec0718a1902b6043a046c3d31ab100260fb8041054202342e686350cba23d4888800924520cfc1b6808316a10db61dd83bf0cae425447a8521156603241b6846d0916152a1b6c6570c6a22242b6862a811b02342d488ef0b52023455189490955023615085a90cba02341b683790756181a1bcc6cd0cbe1f5c3cd855912d61f543b191b916fe2d2c7778b7686db023415085a90b9a01040fb865d06da0de400484b286f32a8c1d58b050d9a197c3ea876310ee253c454891486db1fac1504009861a0022046c08d0d9a197c3ea87b10b522a8c2558b8712ce259428c8f2f06f10236150808d008216a431a8521242a2a8c25586cd0cbe1f543d885190d9a0e2c0058927125a1754797836d068a24da1c5c7cb128502360fb80410d9a197c3ea87b1054216a432e8567231216c4046838b0c0f13e4884438b8cbe1f3c39c83bf11e2181c28e8d6902b6050c1c589f2811b187c31a865d0a4235a46c1808c8c0f467c25545b1854217342ba80411a5a1bba0adc15b0391159e36689fb09561f2c589408d861a02322accb6f15da2cda27ec657066a0d7c4358434859318b416487cf0cbe180c92b42c98efa2b0a150c1f705420b2439384fc85932a8c2ca82c885432e9c3668af105410e2e1a290f30f8216c400542a195460a821a8c1130ce23f4c5e142c995720b6a150ce171e4509ce0638f62843b189451f8aea811b18943a240418b5207dc8e68041011a0b22071c6ef21f644241cc8b16811b038c46f808c83cb18d42e6909c811b19741be80e303ca167404641e580820b242ce804103ee038c25c81e51166087404485cb0a322c1429086350c5a17345b4926900120eac2a5845d23890796290896d08ea211450c911481c71974355804183ee038c0f2804081c7038c118c65d06f9038e2ce8041056a01040fb81e500821734071863503c208c4286909c8463498c58841e186664cb2071c041056a) (ReplayFast.packedGroup 6 0xea626592a0874f05ec19f43798b86399a174c6611f8e0ba2197d02525550ba631e8b4685670c244d78b630e89081e88788ae840b41d452641e79c6a333472b8eaf1d7a08546d04127840a0e641d385cd0aea081c0f392270d3605642f893230be639ec2e685a705be0c1400981590b52049c159858b13510b7e19c8648856717342ba859d18aa169c2d4812713e2262c53382b303ea289a159c3091c9d08161028420840f4bec102c4570d3506765a28b4d0baa2d22093c59d0b524412086c27504263bca085cb3114a901ae7478e61042e336a015c7ff0cb200aa022c05100962c52015c4a90ac216ec01580450ac2002c338810b0a224d2403583790fd1042e0ce84d5243101162b085bb005619742d18045075615ac3d287d505be1992022c4a109721e42015c17b021604343ff85250c6e1584015848f024e1a4444b85a320ae01141e283df08b50116015848f0c6e1ffc32e8561008a0c34093810d092a0eac29285a320ae4d741e28a33072e166c4818207139206740d59364824f18dc8d54045821618dc159402b8ffe158432e802b079a0112049c4a903d50116292849908ee18a4085810d0c6e0c342c88205040e224c78f80ad016e17bc1979021212e1b64049402b8ffe158432e880b101e0c3401585a3008900ae0158808808b04342b0848d0c6e1ffc405865d101e0c3434881ef0216156425c85250b0e00cc2ad9057024e02cc05880450b760ba42c987ef25750ba61d4858b083a19943e787b5001628ec30889d6824f04343ff880b0cba1584246880f061a042c31b855b0d22161c2ac84b90a4a415c40882e9040e049c39a858b160a272433292190f9e1e849b2800b13160f2c3069260902318dc292865d061a415c086859b23d649141e58fb512e1203e086811522f607ac11881ef0b0e402410289a2901718dc3ff810b091a158432e82b310151566624855890170c3424688090056177c2f081ab0b464912404c48d101217bc2a48b389013043431b858712210ace08a917b0565201687782328fff073400947f58c1a262a02fce4f198a3a7c6a3805f1d491c6687792f28a1f12ec293850f0e3248343fa422984523c922c1c54f0b051e6605980b106d11c7e36d8755095e112446b806889631e6425887ff04261c7c2538c748fff32742538c72896312c410c82171b791ff60cd91b48f4704ec44381391abd1e663d184a71b82202463c434f8f320d3a3f3c8071cbd1f766c58cb9026a376a121c29f04851dbe558876f027604dc63e47cb9fce31a413247c5816641ca3d1c71f1c511da62a08def1e991d8e0fa81211abd1d1e6478e1307ea38423a2cd4b189a0fd46a7473380aa016c6644729a2aa1a522afc2c50abd164631085908e1b4c0424d47019ca6112472d445f810a020c41f845f113d1bd68738fdf04d51b560d680a0811b26bc4e389bf16c622b40464249929a281414f82488d4b1184408465b909a09ba324cae311f9024e3b480928c4b195c31a856d0c491906329886c843b15b410e41f183e2375c86a4625877e122c1dd88548c3f18bc54d460f8cde19cc4fa460d83be275a303cef70c1e28021aec62905860b1450c849b06ba043a302c6530c662a3417a400180021f741208d888c0719bc90845b1a5924932223c3b3088d16463128629266112d61d884b50a61161623984bd1cf9158e3378b0e888f0f4c32492390f021ec422386948a9b158c306854d0f4d14ee230853a8acf18bc7c244478ba6111a2acc2c10ab515363c1871c8a87030c06285e881270dbc049436d84421a921aecaa111d90ace11883a083ab0754618423180623ec20e6c30b0cba15841b6811509fa45ec15a82310f460d6c1ae81cd0caa1a4c5ad85ae839b173c49782b3039a20121b6c30b0ac20db41e6c4a909f90db608a81dd0a860db41e68fc68a8706b418545138ac213f60f5811489c317245ae44c9923e145c51e44bf861201d224fc1a7106d121e03a85a32306066c49e8f2714b217a48044453a22e1d1c3cf43cd8f9e0b263d082c88717127c0268359a062043a185c30b0a32171c0b181dd06290c2e1ac8933123a19042e3838b02c60774091830b073f467c16d430b8c6e058c0ee90ed061624b21c5c9250d62249a1acc16303ba171c7e387cf0f4215ac1d883ab0d1245cc1e689231906467a0b1c16300124674004816306b22a8c2558a7f0c7e0b6c3398a992452290a1c3c3b5090d0b3e2e0800a838f02248e14163859e0d640b18387233e195c0e3438782c6171c1ac839f06be002c33882db0e6a2ae2167caf1073e0d640b1835f0b8e0674005867105b618f439a838682c70d641cf82c102c62bc428c85c71266467c7e384750f9e1e841c580c10ac60b3c2a6865914d10e2e1d583b11b46248a0b1c009079a171c2558933033a0eac1d882ab0716180c330851d08ea02f43e78da302021bd40b18a90873f0d640058e41073e114c25f8727233d12fe2e3878f24320eac242c4b92211114e2e38af10f1e0b6c1da8ab6873f002c2e3839f079a114c28c893309b601aa0e3c63708ea1ccc0e344538ce612ac1c543cd8b8e2bc4255848503390e7e48f8c5114950d6608a8012833b18b40ce86050c0645fa196c67316790c6e28a851911490b7e4a384c909c2231a167c51912590af628a88a28563085c15842b9850a0f32035c51d00d5)) (q (ReplayFast.packedGroup 6 0x27640481e90139029e2348f16813b029c3ad809d1ca610a48f58e54814f022c790812502d6383204ec6131cb5005e0aa815f002e05241f5808b013a34ec2fe8ca51c92029c3e9409d82aa005c0238db7030a2fcc13140179cb6027400b8dcd01da04445728e50802f005c72c84a502f2395a088ce5b002e396472b81111b9a12940bcc539011623ea088c80b0332061c0d940179cae05241f5809d01160624728804f081232947298179022206ec72d80e51b9a12bc00b806882f33294729808b02f234ec38386b70862373438f8e5a83130274089818782f21bc20aac09d022505260a4809d070239620a4c4f3013b022c04e8e57029239640c3818902aa239a0f4c4a51cb5055604e8e570292055472c418987fe32920c3c14922120fac0a48e59013a395c23f840b194a394c07bc0f70232022c38386bd0f1a0554271417d887e14e484141558a72396a0a4c09d1cae12547288141885a03da04ec6ef1016113c237809d0832396204ec09d090904662518e5a813b105404e40f785fa34ea075c78b09c90276405864d1ca6125472c8497009e022c5f992830f8a24ec72d8e550946415c6bb8d3b194a0fdc04e409f87ee129c04ed01b0e0d022e6528851013e34ec65280cd00aa01dc04e8e571016152404581b30312066c0cc8e5b1c9e373407583eb081a104c72987011ca212bc1c883d51f661d6414282771cba17d472440eb9016027472b854901164a0c0d9408b82be027c69d8ca5006e033402a8077013a395c2f885fd1cba392413c80a701161b0c364872b05520dd47dc8189179e396a053c239047a090472187191c35027e0aa809d1cae202c652809f0366152472c88b9027604646bf409f994a06646e6813501ed0276652809d02fa027c40580a70366151472c906f0fdd029e04e817d013e066c0cc82331b9a06d409a902b1fde35fa04ec17d013e061c1198ca503d2202c0be8187046606c40a4809d014e0dd45f9809f01d6394c11c814104c2097c724910f261e0c4a119c0eb1ca606646e68e5b095e05f422e8ca50d6622e409a8d7f022613a45304149830e05f404f81a7194a05240f4cf75013635fc00d8135025a37320a4cbf31016027c0be8187034e329406a837501d6394c21e805b04c2050470d825704be05220c3c80b02fa06cc0cc8dcd033606d404f8ca5026a35fc03a8f7482fb027c0aac1791afe329409a8dcd0332055409641499c92443c80b8e428233011c79640eb813e03ac07bc2fd1afd03ae652813b1cb203ac72884111e2e108c72a40eb813e2fcc17e8d7f026a04ec6e68e590332211420481310b22163c7b5409f8de2394407b809f018a329445c90bd0de2394407b8ca51172373472d845d1ca61acc257841714c1027e07b809f1172329204fc6f11ca2027c07b8dcd00ae34ec068880b17e6329409a8d7f009e04a47278119036207a40af817b02fa38343438e5b01d610fc2128dfd1caa390c1cc828704a2220c11941198de2394407b8dcd194a04d46bf8495009e05240d681188293027c07b8dcd17e6202c65281351afe04a472780571a7603440d9815f02d6447470680eb1cb610fc6fe8e43050e094440240f7813e1bc47288d3b01a211744058bf303323fd4098812d1b0635fc166802d004e03dc7068161053a394c02d8ca50d6604ec2208a611cb20f1c27b84f90a42396c212818f1caa0a340c382f11c9e052414385d8830f4b1c34a83850e0606c419b8186878f0664096802f003604c433385b10dbe371c2b6852f078d11067fa8d7f0de2394409d84171cb10a767fa8d7f1a761bc4728844108120a7472c44419e2e203a14ec13b19490a3614684572049027e65288510de2394422e8bf3013e37340cc829d07d61acc1cb884507ca04c4156c5910b1d0a76156815f1a76329401b8e49053a386c88790291fc21ef214ec6f11ca2204472a83991059027e15686f11ca2329409a8d7f02d605ec706818b092a34ec22e8417013e1acc14e83c0813f329402a8e4900ee027c3b38e5d1c36443c826429d9c9234ec2b9856f1c36443c137829c886303b421842ad8de2394465282ad082e1102156c6f11ca2329415684419cb222e409d8d7f01da2c6a156c80b0de239446528bf3055a443c2b98abd1afe04d46e68199036606c42a2857d03d50ab672d843f0de2394465280551c9234ec03b845d055a1acc04f8e5d04f21d4c22085db0472386c2b990548ea7063c3c842ad806e03443de890f0d7e1b0439587790ea614d404481b506ea0ab2428ce59117204ec7fa8d7e8a53151429446f1885a34ea296cff31b9909f621f8e5a831b072408941499c8609f4188807902920634378852c908b03dc7f9482d8ae6105c8074811884a34ea405c0e11cae036469d880b101f109472a480b81c2395c05a842d1aae3942404cff51b991e460c987908627329488783131c351fbe09d8d7e8f2338346c18dcc86c70d8c34d422b845609aa121c34504851b6676189eb1be11a4631685a90b3a0ba4308ca031f9917b649185ed14bd17be2b983c0896312c444d434f869e222a103c0a5040d16ce1f58f6b07ca4c84017812f164d161e2e785b284ab0954000c0011685156e00e90888ab301ec83b44d58226485c1908d9a891f38ec74582411aa111de4cc931913c9116e0ee811487bf0b0405543cd86be1a5a1e2c62f14c9) (ReplayFast.packedGroup 6 0x242ce81790bc6179401c8875035500e62e6817f08da036418680390aea47844b840398b3a05e40bf846d0a5202c405685e5061a16a43ae863509ee122c312803902f905fe2ce8179036223d4183828f02fb443c4cc41798b5217341be8aff0a8606c20a6c14d135d055628c85cb0d4d05362ca8a05129a2c2c044829f175e09220a4c30d1121051e88782b280b3016466241458056058a0a0ca9d137e0f4c4d7412ba62e2612092c7e91531046623b8be2822f219c465411185de087a084c1dd135903f67e5927f029903de19d893c81eb18c451440ef8e962b72076c105145103ae7c8800a81d3174c4d640d18d5e4792066c1f5002d029e462859d1196231c4618473097a0e94005409f8c9e4ad4223409d8c7e231a048c3a30025022e33087cf0f6a002c2a885c11f22004c32b867111623a5c04585d3012216f411183cd117d02460058f910cc21f3c4588671084e3a5a045c5510b82109c2db408595be4acc2dc8341117e08841ef4071812209aa034d0a919a501462058f6a8097263c0ef89da808f148c0b1403f83561a5414c86988073083c32a91f2806f35cc6c6821918c1005e0348e51007e01442038e57006e39542128d3b0d160e5c025808b194a0fac00b8d7f0072035403886b91f0e057c30a8e0d01d2042423f804680d3014401f80371caa108c2078e5680a3027472b803f00d23c9400f80511ca200dc72a880b17e610a40428d3a813b00dc72a8051236d01a60288e51007e00dc72a84510846395a028c03f072e3c944008f6b17e603bc0288845055a1c6a028c03f1cb632941f08e5701aa397421c8577002e35fc01c8055006e395403e808b1b9a064c04e80691c9209e415c919516423e847278689221e0b3448d83730ae6014412981ce813b329406a8e5d006e395403e8e43237609fc22591ee80d3397472d8ca501aa15dc02a80371caa01f440580690572393a034c0c5018e0e148468717049a093c8e986f520d22aaa01fc03f006e3fcc6c180f90a15011e34f83c8807f005c6bf8dcd01ce00dc72a8e530886022c01f8e51237a034472d403f9b9a027472b8e5300d234ec65280371caa022c01f809f1cb100fe06680171afe039c01b8e55088601f404584130a92011c72d8193007e3e92034c0691b99027601b8e55084a108c69d8e5100d3012c345861502be38340c580171afe039c0a380171afe039c729808b00d102166db90591f3235dc84b403f8bfa17c40a44037814e03b40538e57006e022c01f8e51194a4d0435d80d500aa03ac69d80f51b9a3fcc6c181990036383403c809d087a0214405875904e2032422b8e5d0ab209e4721915f1c9103d6077808b007e394465293410d6e1b6c034c0691cb503be00b8d7f01ca039c29640eb807e03bc03b80171afe022c6c18dcd01ce396c0c980eb101a09c407a8e530e0212bc0888fa481eb4ba405340eb814e360c6e68e5b002e35fc073803f1ca2022c72b80eb006f00dc72940eb87da10f4068c069095e1b943af9062807f034469d803f014e113c209834881a3029c20b804b10163e64853839907864b542f340a79cb6034469d8e59083a2fcc65280a701ea034c72b8e4901fa419472983f701d606040bf85fa81d7128c00b8d7f01161b8c0b18e51090203ac30940f5994a035405340d1883a396c65280cd014f396472a80171afe329401c808b014e05f472b40a7802e35fc65280390116202c22780a708de0fac03886b70eaa105472c8e510c2647ac72940a7994a034472c80171afe00e40458e5107fa01c435b87550c26029c72940d1994a034470d808b101617f42f88e49221e3974069827907b21afc39586ad054e34ec11c90a681a3105400b880b00a215cc233805307824d74829882f0692126a029c46f0a420f0201fc0531cb2395c00b8d7f007e022c72d8539087e420c65240539cae022c652842d1ca203dc38386b70d8210943bc8e55022e394c72d80d1087a118c045871f1b9a3fcc07a8052822f102478b40f79cae1acc095880e81df005c6bf8e0d02c232940668e51085a074c72b8e5901db113c20c8348813b063c72d4053802e35fc7068161011614d42308ca50fa608e40cc8017101604b491281b30036147c92e404790164164982403788223c5a00bc01700a6011c8848112802f00dc72980531cb232941fb8053013a395c65280470dc634ec01b8e53009e396404587070d6e1af436d878d002e11fc08b80ed01de373470684a70249005e0298e59002e14d4045811909c5027601b8e5301ee05040298e5907e6013c02380170a6a022c652809d1a761c1c1e486bd0f1a15cc0b1811909cd0506023876a81ef11fc7298ca500a639641f980f6806f329401b83e11cad00de04e8d3b006e014c72c80170a6a022c13e9082813b202c023906e80a7014c04e8e570282394424a81411ca2011c40590bb257a34ec1cc880e813b152400b4053802e011c2748112808f2fcc00b809d1a76202c0238052813b0274728815f002e05ac0d281ad1c1a2024045818b028a152472d8e59102a1b743769312828b3294066805500ee395c0aa8145087a10ec7298e5508163c5a0aace57194a022c35b84250e0e39541f58f170d6505160c5808b0db61bac3ce8f97028a09c41a582cd061e0da472741499cba09e47244111819a329204ec09d1cb2005c21685491cad)))) (q (q (q (ReplayFast.packedGroup 6 0xda40638307036204a41e586d907ae284a0a4d18f0a361a6434d86210bc617942818e5f0356056457d41478e960c2c8ee412982da2cb2093cd8d18c2358410b89448133463c04c81a711ca06bc8ec80c8813309ec06280b5024e47340f6851b035a20dc04c844f08ae11549248b4f0d3618843f38383070a00b41738129217e058c0a34129919e42fc0b1910f16c603ba093c1ed0a360ce41ce8127035a04a42818149018a115c0ae869b005a006c30a838525c6319c1324149835a146c0f6812702522bec28141298c4211f45a98698824f146c72f850703ee11ec40b40a78aa20a0204ec61f0f9d024682d91c0811702744658091010a234404588c90b4216b446681271185027600a88c90a22169c46885a911863be43e8862d001619c42e186a68123029c04e88c9002a232c042809111a1027646988c3013a232c09485a711a104a646182b7010a232c00a88c921d21f5c05dc79b15d9029e2d688d1010a16a4465409f9192027628885610cde029c46580850b422342048c5ad0b422334465808b11a6231c32288c30a621e7c3d58f2f0015022e04e809e810b197404288cd0176022c04888d2817719743ff8085119a002c2a885c10bae234c22d8ed6813f053404f88c30b5a027c46188d123c60ed46c388c4813f14c43d287d5025218cc04f88b1079602ea094cedf11a1049e25a88c6813f193c84a8633013e1b84093882502a102762b0809c817716b42d088c3119a027e05d84ff118e027c4624127802a002c46088cb047222ac08b829f0e1e053c45f40bb89fe0c6a053c55d119902462ee80908117234404288cd001615447e387cf0f42168c8e588c2810b002c2a885c111a21ffc05d88c11dbe1f3c3e687b51df6022c46980a70baa0212045c00b0aa2170431e8f0503ba03ac0458163076a12a446240bb91a218f400585510b821ffc7828edf03ba1f3c3da80bb11a631fc2e985b90442446c45f89f90e0a22c205dc8d11dbe1f3c3da800b0aa2170431e8f0503ba029c2ea83430b71029e45888d10c7617243378fc705b6029c3e788cd158e1454450802b1189029e4688fc70f9e18ec45885c90cde0b6c90983ab11a2187c28a92951192231464188c2813b027409388ca813b232c2e3809d0252077408b8339014e23142d688c307624d6c47486cb0a1a16844648087119a118421b91c70a61029e32780a70176168c4664129825205220b0c9f90015052646585c711860ec42b5879f0f56027445591cd117a05240a6c5a11199052622288c6814f193c23f80bb014e2332094c09d117e19cc45588cb0b8e47342d288bd119a0afc32581f5222e159c3cf872d0f560b642c184ad118d027646585c711a204540ee800b0aa202747824127824e195c8834127917a073446888ab024e0ec42d688c2824f0d4c7a685d30b8e049c2ee88cc824f1014889925e8177153c2e383390a2a0ed45bc879f0f4a1eac05d88bf06a61a5c2e98127117a10144554127886a0db400540bb8ce6433a05cc5a716f502b62f9869a80d317b40fe83d3118d017e1118242802b005401cc5470a5100562e6803903ca00540d680231ed2493c31a91d5093d00e603480b90be217f42a4846d08ce00542d485730b3a169c0ee8039015a3da484c80bb029217f42ca847100bd02ee1b1869b06be3dbc1b083050026117c06440ad8c6a173403480150b5200e478685f10bfa15242b985a7067e2dec0d2817b09420c3485f897f0d3604b43558295014a40cc455403980d218d490a8039015902e600a900720722e7201cd2431cf61d0c01c40ad8c6a01a42e68f0d00d215243ab850680d316742d385cd00d217fc0bc85a7002a02b431a92150b9a01a42ff85e504c20f2c05c830d002a15cc4b840b9824e1c9c84940ad802a173403485ff0ae6169c31a80ad0bc61a1c97d9039016f0c344b840ad8b9a01a42ff859d0b4e05e202fcb7b0b52017c0a64069802a169c2f9910104b2423434d8b7b1f39017e3f18690802b169c00a40478aae15d201cc54708ce2abc5238e5e802b00e47f580150bfa00e200ac0ad0072037c31a80b9025202ec3f2822703623e7400a819900be00e431a80b90252037c05680bb03621a6c0cc85cd0b521a1c2598545008e044c3a584d5014a367448488f880bf1a6c05b85cd0b521674342825d066a152c1f38009153a1e4c02f832f1d320c740348a61033a1b62034c7450e8e058471f405f98d226940f3806916da3a7c1fa805e817700e431a81290d362dea05cc5f3007102b61168039807202e400480ac8173173431a8389152902b62d48039035a167454e81a70b9a18d405680b90bfe119c2a391d500460b5c42b92fb017642ac887917102fa28340ce86e7102601b4483417d9d1638ec10c8cd28177272c4e789810baa123a05cc0b9052e05f205cc039034e167405680b911c618d42e6852923aa17a47b881ad093d02e605c80bb0bd102b605691a910bd02b62e686350bfe1a6c2a382d6807316a42e68635007217fc2a48009015a260c5ce837d067a0e9c186869b0d2a25fc32b82950e36081a056c5cd007217fc004854708ce20cc2d4859d0c6a089c0d880150336066434d830d015a258434592150aea40dc10789a5221e2b5c45740ad844e15241868f0d015a05f41079171200102b619f83e704ca3a4488782f5137e273c4ce834e8073) (ReplayFast.packedGroup 6 0x173c00585d5108100de2d680f3013e236c7ac8037130a262c0a8808a806f16b42d380f3013e236c7ac808b01ee01040d6812703d600dc0668a27262e0ea201bc20d0ab600da07bc8db1eb214d407b80f31eb203340a2415182420f4c26585b31c063f2c6d6403798aa31a401b40f782a203dc107421186724d6a0e8ca1115ea0ff41fb8e6283770f941f380310421049e31980390af903ce46d822d11b607440dd8f591462049c53a89950cda188429f8f5901e6022a0ddc8db0376169c549422d8b5a299a0ddc8db03a23c4454f85c70c5e0614288808b098e180a093c8db15023d6446d866d0c42027c7888a9f1462049c4968a3108fe022c0898121096e13046b38527224a397c020412788e6027c0d681850a4e36043bd87851e82022a04fc09f11b6049c0fe88db013e16b4533812714ea3c4454f822d035a06ec0c2422d813e074646d8a80824f169c2d6866d020218847ac81270939027e33681010c423d6404f849d0b5a169c093d17d15ce022a04fc127013e19b431188db1e223d640e889b903ea005c778854118aa083463481510fda007419c8a4b18ca283c712822316cd0746093809f0cda188c46d8f5903a2005c0fa898c83a30a3c778854118aa083463481510fda007419c8c6500161754752848f069a27b20a8c54118d20e3a093c127013e3c445438151030a266c23985ad0b4e29b454c844512821c720a8c1271e2211fc0d68320824f027c336812702a2074404584c10242033438a8dec83a306b4082890c82a3049c0d68927020b0414045412788fe2bcc09385ad0b4e298453f83b314fe19bc2e386fe824f061425d85271d7d027e0e8866d020218e446d8f590b5a169c5158a31130a289c51783d3013e28a40a88473097a0ecc28b8483024e1e0204fc5a70b5a19b43108f590a7e127404f917d15cd07467888f59146d054646d8f591456247451881ad030a05162d685a7144e12d451740e39eb2168415a817b1135030662a83e5056a29bc6428cfb095e33b2042c0150b5d013e3178992806748c4027800b0b8219c44d5803305b60c5431f863d03ba051454040818a2a2d62019c033044e020400a88f28103089c01f87e11f8e1f3c3da863b0cba1aac47b8f91084e0de42d184d88067089c019804f802a2ba2019c4b922120eac113803f0cee1ffc060804f00661c4c7c840338066089c23a9189097228245b98a6114660542027c4cd010900ce4a484b9006618fc027910907560ef40058f912339013e113804f002a254a027c227007e0202019c227007e12e4019804f0e4a020633b816312aa16640ee85511dad013e00a8226806718dc8c490fb08ea4424071804f07560edc1de816302b600cc1d081d10c722c2433b830b1f2202040608b72844f144402040c991c2032434b828b0bfd018605f87a3044e04dc030422b9bc604d466140bf817e2ca410c82171ad9089e3d1887e840f05ac08941f792b6162a0f6c5cf03d507a6261856282a3148431b865902a1017e2e2805e83cf2634082890c81e3013c07f810f238215b407841e5802a264a038c33d00e1074e62a87ca83770ebc29d419d8a2a0e1a0c0c519030106362e58b7c831718fc6dd418989ba2bb20c3c0830d9d020631b8080811f0cf404741818b964d7a086c03b0d3a04320bdcc551de21c120b7c541002d055624883c08083002c0c08a63030a2a3c2e18155008229c20aac17b151605540c28a8f001605ec545802b02dd06160bd85a1151506060bd85a3151505fe1a083de82f705ec2d685a714c626445448a7d0a9e472c3d3876507620f4c1f4808a82f72a3c316863d02f62bcc33087cf001619c42e187ba82fb0d9c42d417b829212a44948a8f0c5a3b7c3e79357001505562ce8a888293052454581550b422a3a0a4c155151e169c0058a89269205248cb817b148105264ee82230ac2154c0aa8a8f13224d2463687fb135a1e7c52985d30baa1cb43d58a91029231fc516417998da444c262415593ba002c2e2867102aa05f4545863d073d05564ee85cb02fa2a2c0bc817f0a1a05540be8a8b0c7a277400590ef0aa6198452087cf0fb2088c3da87510b72174c96f8a53002647d41a08377132105fe0be8a8b0c7a2daa0aaca910cde05f4545863d13ba05fc0aa8a890b920e7a0aac5a902a905fe4ee865d0b9605f45458b7b02f305e4544417d8b3a2a243ff859d151227744c8934902fa175c39a8a5306be0a7c520870f001505f62ce899113ba2a241658a9082f743bc8cf415593ba2a4431d866f0cba18b41be8929196a05520bcd34921d905be8cf853302c505461ae862a829b0cd4157822a829349f490e82d4825319ac65d41278766100a079cfcb1e9500fe8e9803e81332d5c4af403fa31e146c093809902d6397c2838621169e00fa04cc51b024e03cc04c812902921e1c31087e68293049c3f581128253049c47a9229221a0632093c127231e212439341278132146c09386330c9e40b486391b50ffa07e4370831f1e85049e04c80130a362a740a4819b024e1a540a686210c2e140c72f81591f1e1e641b480c7052a06c4094830702de005c82b857b1aae3abc6a5842d1d4d049e0a4819b0132004c8c7851b0bc60a64423887106d20c1c3f58aaf041e005c3a58d83024d05360cd80990026146c34a86210c2e140c72f81591f1e4494891879922a2)) (q (ReplayFast.packedGroup 6 0xac0ad4185830a158400282e90f9e1ed4536800b14ce1704733841d0ddd06163e18a5e82f7077416481798f9e01e2048c091153905de2bb8541012105d615a88810b9e19220adc3b104050546335858a826f13cc0008608826319ac00b412f8766182c33a854c825313ac00040f78252330a071ce25049608fc71340ad8cae193c18480ad071d03760fa8a3481232b5406689be80fb24c404489e480f7171415d4077801601ec03b90f90f6e1f4403c407b80fa01ec04887cf0f6a0374434800b0aa6170c2de40dd8b3a2192048c07700f300cc332407781ba213c0488843104e03dc03c807700f60a7c07182450cee059437d874f1fb5038e390874d1fb50246048887910e6038c06e803f1036213c0c290cb0df61d3c86b40fd807e0102073c62f160d024600580e701ba024403c807b109643cc42740918e7a1cfc3dc86fb21f2038c0488865002a010207bc0e31035039e19a866f10e6038c073881f0a324d6c28d851d1132223c86586310dfa19e42e385a71139039e19a80e710e64d6c28d818481cf038c288866f10e601f42e180e7103a149c75d80f681cf01f403d90cb0df21bf43dc80fc81c721cc06e80e7066e038a073c84f01ce01e403d884b10f243cc39c81278e92494207ec5bd0c0219e2073c0db0c66193c073924901fa46d496e81f303c60d9c42686e881fb193c06d81f301ce03f4924864f0c6601dc03d91b525ba067c1b48d3d05ba3b8421040e781b6193c03c807d00f6039c0f98e0e81cf036c07380fd8c6605d40bb88530d0d039e327807700fa01ec0f98d3e81bb039c439800109d6216431980dd10a60c5c40d40dd81ba1bdc3bf808b2366217206ec51700f201dc06e40f78b4221a2073c0e710e503ce0fa81e70115039e0c285a70a2201f403d91530015038e319885323190376082816681b7147c87f40c18c7e1ac205fc2c70a6e3d42057c0410a2248c42e48b98812b36346ee81351975024e1aa835680cb0624946853080c70194031898a8123432c40d40738b9e0ad4324406b9fee09ba030c5cf056a0b7a02ed14f03dd01262a784e08087045c8ee8bdb03be079a01bcbc10d0d007e0e58048800316842d3801f01ee007c000809100863d6403080930b5a0e043e29283041e025401b8c6703d645ec89f82b5011603cc02e88e300d63d340398c85195a03041688ac4806f3d6401b80430002018404985ad26421f141078091071a12c204ac037003e0244869823102f5024e09885ad250501867ac871b0086000400f85ad070202447ac808b00c2315463381eb0462039c89f812700ba01bc9b38c8480c3022c0218001003e0e040488f5901c605e46e48c9f024201b4513401fa2120a8400f856f13fd007e7ac8037003e19a403085a518ae08340eb8a6880c33d6400f905302a1007e2d0801f05423d6402180fd0122014417b84b0803f007c150857113fd007e04982a0800300dc00085210c66152c1c49056800306b47ac871b0b4216b40008f1707ce3dac1f29321016a007c7cc808b022602ba000c1130b5a010c7ac800103fa022c53384cb1ace04845184001811600dc000863307123c3404f8037022600041c1876f071a02540488f5900c23f9c09b876903a604ba04ac037022602447ac900701ba3e6400e820d02f5000601b81130b5a02440218f590002036c03785ed071a025405f81fa81b7496c85d820d01b617bc2584001822616b47ac800124b608340458037012217bc03040018b5a022c0ad8000825f0954097415b806e044c04880431eb2315403781bd0ec60e3455f84c102b5000601b8113011616b40488f5900de01842f68fe718d2074c00089d6837b03b40fe81f50242373c68f842d1ba505ee030808a82f34c5c7a5897713ad056e04585ed00ba31aa0a8c5a10419024604890fb02a1024604880ff02a21474179847502b62caa0a8c08b0122079c08980431eb205444c281210e36359a0a8c08b008613044c640918086022c04884c7035a0612048c5a702a2024407bc5ad07810246319852521f600dc7ac86690b5a03dc048415182a23d6438d8dff221216b410041519eb2010c04581211309010e4c785a1008501861c68060808716b402140bf817e083410781d3003a2a9a09bcef118ae15043f640ed917a03b448e412f93a2274c1a689e681cf0ad40f5409f8ae207b2021c08b14c22a0404f8f5900da054451581f50202298401b8f59070605e47788c57041a31541078c6903761fb401681bd01860574097876f054a0e2449e851b209e04dc6768c8504561f7464f8c9307a2039c03d823b00861aa41124137820204dc5fc887f18e231cc11d83110b9e27ba0bcccad026e1c6c63a415194c22a0404f80371eb205440bc80ff07ca156c106817b03ea28aa0bdca610c66074433480f082f301b463584dd15a207d462d893d041d054654080371eb228ac0fa8a6100da0e0c0a88c5b18c61da47788c57150e1fb4586415194c201b47ac8a81145607d404f815113b6086c00a8a7e82a3044c2908210813f027c2d08a8080c3018444d404b809629fa0a2caf31679049e4009099201103de87f90ee81e70e0c01b409f9eb228ac0fa808b0aee0cec31985ad0b4e298453f806d0436276c2e7817b195a48d484b8040806f03cc2d3803714fe263c7ac8a2b1e222a1c04f89db02f2002a04fc339056a) (ReplayFast.packedGroup 6 0x7ac01483c1175a11dc08a80b6806f006400286350c6e17f401b83c1106900de2fe8019000a18d431b83f51041008e31a823903d608e401185fd006e006431a86330be616bc30c8617170a2e3423b80490b360a2427e8fe880932e8400c8f171fc62e7c2118b96806f006400286350c6e00a45dc83fb176500a600c86350c6616bc31b802917d600dc2c98fe317f630a410a8200806f006400286350c6e20c2014c019000a18cc31b83f507f60ffc01484f7186100a600c86330c6e44e2011c0290472008c14391670206006431b8393183900a600c934e8047006431a86370782008c00c86350c6618dc2d58033047216ec09f80790f9e080c48c84332431008e5f3823f18090066011807f0032020c0148df910f60e3400c8083005201fc6fc887b0c6a45ec08a8102804719f431a86170c3a19fc31986370cf604f4089806101860e341c28049006e0be43a580230259018606f8a1b036100ee01d83eb0822106420b8061182e306c60a8c1f095e03541c88bc903c603947f9413d827a0fac319830d26d217cc610814b17624d1c3508147183a104420c8c171836035414180170512096c7a3414b8c660c340a58c1d028f051c045414b8832105c60d842d1829051e33e867f0cf604e409d8bc91fea00da09ec6330c6e0e340d686d517a1030e06280c30c2e18741c68385224e068c17c804882331d7c0eb41038c6a18cc0f58118809319f431a867f0c6618dc33d81130091018620c84170822305c60d81c5182901260a38036800b06142d08a67030a169c00581030436175402480050296299409e822100c1040e005817f13161eb4081821b098a289a0bfc1850b4e2994317814b0b2a0682081c21b0c8601240a581850b4e29941e2854f0206002c2e08b23037e24e4110817e82072b6410d400580920614002833d020506fe1028938809306142d3814b0b2a29944c5804913ad052e10d814b0a1a00140c289d72276052c4c58185149a169c0df8a65040a2b6432181f78cee456c22987f70fe6084c3d78580837f143400281850c66485482783370f11052e2868005030a169c532898b0296339c2aa8a4c829706142d38a65131631b43cf87b3030a169c5328a3b165e002a002c1850b4e0aac00581bf14ce17542a98005149a173c4eb8a650b2a262c3fa804910c610ac0a541bf8b420612002c005001500d63358e2e800b07dc34085bf030a06fc2d38211000a29943fa855114da275c513803510c21cea0dfc18500021a042d3821114ca07ac3fa8a3b21de08940df82aa844b29940c284eb078217b4089815b1ae906fe0c28681042216fc5308185000206fc0c285a7078a000425c86030291086e0c285a7055507de0fb8683030a1a049ad41f7830a0c042d085a70bf217dc4c581eb14ca032c3068e35221e281c17690531b8638bc2118e3323d638c41518e38837f06143f184eb129506165358185002a4d9453581bf0c5a16543088078837f06fc0a08a64837f29ac03c87cf0ac218b42ca89c926ca1eea0c2ca65030a022a098c1311cd104fe005803f037e01e43e78af3027d06fe0df81cd8026050405241bf807e041c0e6804109a206fa0e6c009020e293c01980d0837f00240688a5483430b3c3dd4187957602bc44a417795461eea083c03f020e195c009c0090025041e0838af30c9e29e43278a850082195454e8177152e05f62a7800e82ef16a43528a6a820f193c05040e38b42038c2d385ad236a0e0c86385f103ee0012071d1b500020dfc86386330b4e105c1e084911e8502b671280e30652350a011cc67022900268e681cd0012004444a803f00821444551880314fd00461a98333015a1a62004c635001200442b881be8023004401f865d09ea008c0088107022619748e683091b35008e0088107007e01cc0114107807e0c92011c35115e62f6c3238fd2802314740118010817302e408340b1816226220a9d1f502fa17fa0a0ce7b020f005403981b481bb03744cc40f191fa4c8c067c01d1f3201aa039c5a91cf6174403982b5002a3c9c49e8f6d1d0617fa039d1cd00e6169c25f407386a639ec006835b0b520ce403992e31f26033a064c00b0ce200cc90c40b58952026a059c6292215024618280908163054c51240a58b4e02c455980150cae026c2d48e1d0b3a23d406480b3239a02d405240c98052461c10591cd10f6061a059cab30cae24ba058c015013613d2052c59d0136173400a85a90b4e1ca42788e1d014a11bc064869906ce068400983051bda2a7489e8176814b026c2d480150b4e13c405880b3217e022c89f812d061a0292059c0b3013616a400a85a70b3a2dd4004820b01e23874278830d163903c6579898b136e26fc4e18141020d011e1dd8046813700446b286ee811b022c12a8972802311d42d38225011602340088491239a0c2438d80a48023089400a85a7077a0044046c225077a16742d38b3500123dac2e689ff077e026c00a8635092a086c2ad80f10416195c136808d06122c72112c5cd13fe18d428e8475017a475428190d1162d086e1ad91d884071e840ad85c70ad646944c5812507ba26320f7c1eb02c504be267812f110901de03b82b8800f01dc00341ed80ee1b420f1c0770d19075e03b86d683a301dc3ce41bd80ee1a8a0cfc0771ef1062603b8f7a830b05ec2b08005030a29b431d80eb02c6))) (q (q (ReplayFast.packedGroup 6 0x2bca019c02b233e0322015c015002700ac00981ee80570024019802b153100ce00580330b9e004c004802b123202fc0b1809d04b208c49278475158102767e387cf005602744a98aa3077102fe2e78119006502be2e7833502310276015895d0c5a4d5a019c5c3002600ac4b184aa8027004c06f80790fb21d440198009013a00ac27e80bf015e2a6205fc02b148502be01580af12a2277a057c02b14a900ce009852302ae2aba009c0410012144403c87cf005624643168176801307340198013001200ac52a865701a1027605780bf013a0294009409d933602bc0a0809c817f0504057409d815e1a2432e8b7b017e027429a88391216172c25540bf9f8e1f3c04e866f0c5a0e544b940af8056264a04ec04103ca00ae0bd802b02c600f619e817e8057144c0158079007a1f3c04e86730c3d02760158079007a14d405f87ce8057048c0608b0500f21f3477d81790056027405780be805700ac060c179018219cc30f80fc818305e401f80bf824615840c3861f148102be057862d13ce171c0a480bf0f75027609180af13ee01e4307809c8057030401580eb13ce2a7c01b921281d7361c31d8005076203aa060c5c70182065452783dd076a00148f185a314ad030653d80c1150d065609184ab0a2a10bc51e403d807a0102091c123044e171c09187ff015e12ac18a81dd02c6267c41e88bb142e278c4fe4123a1de00f609184750ac2058c8b0803d06b24d8a091c19d0b92058c0ee80790f9e048c3168194833b058c0ee812300f21f3c2b088b5057a137c5059218832b2bc43dd4193833621c432d413187d6193c1e984c30e5204c20c8c4ef0001063e25e80048317057c0c2405b8b9e016c29441858f2605fe2e781148297169c1e0406f80de106c00240b5816a2dea003c007064d04460038110828f001c114413f800e164209ec0070abd0476003821e80cf001c033411b800e064208cc00715290456003918c821b001c0ec4103800e047206fc0070795035e00382ea81ab001c11740d3800e3eaa061c007104502de00387c88147001c4c14083800e1bca040c0071e5101fe003909c80ef001c82b405b800e3c3202bc0070d0d012e003862a807b11d428e816320aa0e2a01dc58b000900de1d88d87000900a6003921480470ecc1e08da880430ed42b4819c8033077c97b400f87f20012003c6350c6e00840118005006e001c1e081d507fa0fdc6134007803200dc0118021000e003c31a8637078230ac801877717f9006601b8023000a006431a8637181e0f040144023800e18cc31b839b000e008c2348e048047001c2f88c3d009630c4224803b1846065400c8c0f04ee008406983eb00aa001c61f85a300ee015c2bd803d17fa07b48b8802300fd00ee025800708d20fac01d802100aa006402d85f11c0a30f46078c31187e1134069827901022f5425781930232418a040c67d0c360b8c030d1250a09016e31b800708d218cc0508057882a30aa025c40f000d00ee003800f000e18cc31b839b183900de00386330c6e0e6a010c0070c6618dc007839b1745003e3198637014211a43554007801e4d1433e861b000e2f546c18504800f00640258c0d00aa00dc1f5800f0c6618dc27a853500422f245e38bd317ae0c3421f838308c62f343ba8277000d0086319863709ea00642d183eb0cf617fc31a871b1fea3fcc166802d18ce4b04010808b00ae079c0d6830d0d4200ec00b405780322eec5df810d1779012e00c803707d6003c9a286330c6e2e445d08ba517122e8c030843f08222e6c02d84f51b062e4c29a8b8b1f7e118c0c78b950eea09dc0e84037a68a006433d85ff0c6618dc0518037000a18cc31b84f71789003e9a2804b03ba003c99f863514fe18dc02b863b253220645aa40578b8e18dc09f8b5901020c8a007c0190cf617fc31a804b0462030c0f58239204e4d142e986330c6e015c61c8ba5182230cc5ff82170562020c2bc80b7001e26da041c6350c6e04fc31f865f0f9e1e8478a89b905ca271202bc057032612bc04140c388b24172041c019185e302c5cd8bf700c210fc13a8217033d012e9a280190cf617fc2e986350cfe18cc31b804b010600842c69171075a099c0618477027e04943fc84af181608645cd40c397de12bc5f44083823618cc31b8083016e030c4db817d1539030e00c867b0bfe174c08d8083016e18dc09f86cd0cbe1f543d880c3136a26e42a787f9095e15fa061c637027e046c04186cd0d6202de31a89928107006433d85ff0ba618d42ee85df0b4617842c68005132618cc31b8083136e20fc4e5858515e6145c0d589128107185c30e86370ffe0bfc1a087c11372062c4e6404b803219ec2ff86350c6618dc02585dd0b4616340028021137626fc4d889bd13820ecc994404b8c664d1431a8637009626ec4df89b1027e1b3440c404b803218cc31a85af00ae4d1433d85ff0cfe00848b883ad04ce01fc20b804b171a2fac5f78be117be2fa45f38c0d032610fc3ed8fb30e15012e31a804a80ff006420f40618032303406b8b90804301840108b8d042e2f72010c2190041018600c8b9117c208545f84023803218d433f867b0396008a024c0e1110100a600c8b9107fa3022011ca2103d500660148023003218d4319863704b607ac5c68477256e00de27b8ba2805317f400c80371e2e18d4319863704b6) (ReplayFast.packedGroup 6 0x1e6038807901a2016c0648011002a03ac004866f01ce1c8c0e380c080f301e433780e3802203aa03cc07101a203240208aa326aa1d2403c4005879e001206ec3ed0009036e1f9800481a70fc400240cf87ea001205dc3f7000902e61fd8004816b0ff4002406d80da0012057c4d7000902ae1f78004814b0ffc002404587a60012010c5c70041007600e80448127169c04940918122150204dc5a70169024614a811080e30044024c0490046058c0758149017243c43378aa300e21eec09340718472016c06f807115e501e67ed80c080eb008c2e580d080bf08e406081bf00bd01c625480d080cb00441be40498092016c0a08009001643c42e086710f8e1e943f58070809301240ac85ea80b71464064401180ea004404d85a70b75004604d85ad0c9e004401f805b00f232ac09b405b807e0104052809b0b5a169c00891d300b612a453980050116019453a405b812219cc04d85ad000a169c02d804f0155016e04d85a7015e016c2d6800513be022c26e8fdb01761d3a057c62f012219cc04d85ad000a02ae362808a8123016c04d85a723a601d40488a4313a629142aa8986814b026c00880db013616b4002803f00b6169c23f8af30122010409786311486033c4ef867324ee3c2a04dc09b00f202ac0528195033e026c03c80ab014a474c0e2803f0012153c0df8227167902ae0c58010813700440af818521de004202dc05b02c6004401190ef239a01e202dc05b00eb173c008833d0229016e8e980110b4e16b402d8ab30122473404d80ab021607ac402837b14aa445c3cf87a90f661c8c51c89d50016088c4fc870f1c42091c14d82e1010e07fc4ad857b00e902ae02d91cd0b4e295402d8091239a169c1bd91f50ba6026c08591170f3e1ecc51c816113a9026e8e98a568123053c008405b802243bc03c40118156034c00280af00f2004402d91d3007e07142d783050136041c94e820f01221ca42788e1d258502ae06e80d3000a02ac05791d3007e169c3b48041145e2a4c0fa813114fd03760698005007e467c1d880d98f1e002a069c0af00b600448e9803f0b5216b40ca81eb038a05e400481bf060a153c5f28b3c8157033c05580050b5a0302067c0c10b4e264a055c03f008202ac25a898e8157474c4ca406f87620012008c0af002201e202dd1d300de188c32b864f00f201240e2802301563bc402d406f815e01e488380af00f2033c2d69159000a474c4ad8029028201bc0aa8608819f012434c40af807e47340da40938b5a414a040c00707c501e604080790c9e1ff40fc408181c601e2037c15100dd01e68e9803f010217342d4892b012602040a085a9000a026c08381f323a6071401f8079075e03740d88e450ae6386203cc107038a01e407e81f50e5206ac2788e1d1cd1024e8e981c50102050404d81dd16ea08342d4810703e600fc06e81b11c3a13c47234081a3a6071400490f10b8e024c0df802301020304091814902c619cc39740938012171c8e981c50a9e00fc02081490a220cb2047c30909f209b471b4081807e2bcc254817880eb388c69a823d1c5101c60d191ce80d71184002405b860a037400b4049833601241578023010501260a085cf0046066c035805b00e2012403a8081132e070c8d6836f02a61a4c2ee808f02ba0722047c4790279020625480758092008c02d8b5f0012173c011819b00d6016c038804906ca17fc005819f0066178c03a81dd011e06d203ac551028901c61b583690bca17fa02dc06b0092066c01185cf066a466402d8997036e46b403a405b866a173c0408291029a161c038814100b5020619a919900d601240cd80230b9e06e48fb807581b2064c13581dd0442002c0a085ff01d20022039c5cf052501ae024819b004603840dc405b82da073a024c02301be0124236906a8093173c011819b015e00fc3b64023804600e62e780390101008e0068049000a01cc004808b09f6387402d8187022631ac036802300f1016e19c85cf001a012470e84fb00ae022c0028073164a0684672806d01810126005805b00d64024235846506720ad42e7807502ea0124069826a80d7016c2e782b511b24024232846b06120ce48c182b50b9e024c0c588fd036624f40cb80cf240d016e078819b0706173c15a85a30ba601cc0048339230601ac470805700b6121c069932b0d960884084406b867206bc96881a901b20044324806b026503c62d1807501e24b448e6830881e301d42e782b50b460ce407880c7018a015c02d81b30672015c0698171265601ac972823681e30ad42e7818b067203c447e80110da507360f48004839705dc07580410292191428885270d6900260048a96831700240c541858012061206ec00901b90246004809080fb002403e409980120262077c00901dd07160048a9c837f002423b41b180124b820d5c0091569068e0049350834300242d5419f80122c0a0cec009105506560048400830f00243a5417f8012287a0bdc009170505e6004896882ef002454241638012296a0a4c0091491048e0048a348233002453c40fd80122b32075c0091549034600489e48193002449840c18012266205fc00912bd0276004893480f300244db40338012392a015c2c10095004e7f3820d0a823f62004c0130012050493140098cba002401580130066027403c87cf0c5a385c3dd409d816a)) (q (ReplayFast.packedGroup 6 0x19ac004406f8cda0022035c4eb0011018e0008a3880ab00242d385c71591012e0008a5080730cdc0ab8084805f0004291836b066e055c28281a50165009e006847501ce43ea00dc011133500160458015000a02a405f801b1e2e0c7401c401b8012001405480bf0926006c27582070a0d006e00a8005015202fc08b84f2800b00040048199199a0054031806d00aa360c7fa812d0e3636640168027003600bc07280f9058a194c09d804b1d7201ac27581b523ee2c7c198815f0a4a2374792884d1d0e458c7578d4f067a08740f880d51c6a03f473a902912f207043638005037901ae00a84f30a8a1412033c06d011501960008a5c80bf0004181403580a225d46ca80b91b3100761f1803a800300242d68009000219ac004801d00be044c00084f3006a022c0328d9500ce01b46304067803a41ea032c009003a017c089800109e600d404583c118c2167c03689951ed6263c0228d9680bf002400e8001035a13ca02dcc61019e365a00ec009000219ac00e805f00b61a2a00ec0650012000402f84910672169c2e782b500e6030c00e40658042002402f800100ca12442d381eb0cce17dc2fe80770012000402f849119ce019424a848b00b604a449e80e1244a047406a819901190196032800900be000427685a11ed61ccc2d381eb0022124424a848b02520dd433380b70e36005c08880670e82443c04581152446042404a9349024a2ccc2958c4d04ea09040c440678bf201fa032c0090b42017c000865309da122c02d81290b4e24f408e80650c4e45f42cb40658012194c02580fb0391017e05e800900b604a40008f2709da168407f83e50cd63db401d405b93fe17dc004800109da19ac02d803b1e2e1bba02dc0090a4a0cec8278009000212542458525067613b4094866b0b4215bc2fb935b195617e4049809f046a49d406581071b0602440568111221e01ac4bd40498b3e0022023cf6b26423a7405c8ea0806f331475180bb016a3a7c7b58e9c8067331471682191cfd008e0a580088043168400440158b5a0022006c0090002149429081b48017169c004c0710012005400880eb001600cc010851d08ea198c02d800d154605dc020807d00d6008c47f8bb6806716a4004400b8012026c010400980660084023800b0092022401b8011001218bc0e5404988ea4d8c0b581c88017002c07180090c5e19bc02d87bb0f2e038c064804102ee076c04540478016011c038808901c60104004806f032a18bc0358064808f01c40ca8011033a008423a800b0012011c92283ab0142002c1134047832a00440ce800900b601bc05040438b8e011a005c0370022010c075804900160342021c14900e2022402d8195001203c406880a7018100de0068162804701ac0e6400b80be002a006c023001a00dc0108475001a010c01180670cb204340108d87018200540df81eb011601b40d88c9680cf00340108023006a0c2400a81ad03d606fc26d8d7280cb016c33781cd01324712026cccf1d5a034c758400d8086168c0328021001a023c044807b03d606fc005800900ea013402192610f521c8c0d88247010e019c01084f904da1d844ff408f80ca002403780d880f70194010800d037e07ac04740658b3a010a026c021001a0342023c06f0dfd010e0118043004201ec02390bf009a026c0874047808600842d480650b9a011c1f2807b002203a400a81c51f8205dc022826d01a2016c2e5804100fa01ac5da8b0f01d501ee0108043002a16a427c90fa808700840068195037e00242d78021001a00440e2854f0aca1e7c3d980210016147423a85050e1a050c080804301d60344064807b011205fa010c01100422bcc77e8aa30139008608c8efd00220082053c1df0022029a08bc48d14ed045664d8dc3026a35ca088c1eb0152045c71a4109819e24046cb41078bce05b4284408da21e023206ec0dd198e033c75340dd81ba02e466440a7801605ec05340ef9d3a034c74f40d980b6036400440e983c20672073d1c1093102fe6f58eb902723332050c1bf1e3901e60528cc880733aac66680d31d5d008602480d101d6145455180e70d4e1dfc3e387a50fbe1cdc00a8021001203bc29180890292002c0bf91a30632107401c4021802a002403c8163006a06fc010407980f20d140448148813b03ac02081770142180a044c07121dd02161958504806f00dc0d38084806f00dc4b681570191021601b8035061200540f581bf1ae61c246e181ad0116027409080be806f002c01b896d028600d400a8009037e010c0788d8e8087057c02d87a70df601f40b3403782be01f4091815f01160c2401b912503f60f6c0bb40398286141a01bc1c901d100d60d68037010a00e40d68037002a061c000804303d647740c383c102b600d2042c191030d00de0d68d870252021400a8129004607ac0df8009006e03440ca81090ad61e9c3d487710e4604a400a8009006e008c0ca81fb0016041c044818d048e16d469c41098202177c2908d5b0ddd041e09480c881fb353c74382411c6903c600a8009006e068a077c07101de1174068805b01920054234800900fa01bc0c087730dfa05a40b28209030d03be03c816300e201f40778521119e22dc0fd8015001200dc07883831aa645f424581c9100e056428140f19a9241540df8d3281df01f4074c1fb01dd039e337803f01d5) (q (ReplayFast.packedGroup 6 0x360028003001629cc04584c114fd000e0028011004200540018a7b153e0ed4007808b015e00343c087a505c90036002801114f61224006400f800a0054008800314f60ed400389e700ce005a001c005002a0084003808b00da003c00189d914ea004c6364003801e0054001808b00da008400383b5015e005c4f0854f0c862b6408f808b000e1e7c3d38efb0f061a3c2448341068a245c41e89d2802f4694009c7110031003e00280150042003c5808005011629d41da80af0cde171c303400f802a19bc0218ad90c86001c007834503ed003e002850d005200f4264400d807a24ca003c00b000e008403d4007802a00140458089015e001c0254005802a147423a80011432126487d81c90dde44540b98399000a009a003c17d00e900060388000800b15bc02b400380be00060088003001a0264005800101a200141e0800e800b000c006809900420f9c1f28589000a035c003400f801a000c04c8549007500160008003001a0264010809307ce001408d40078002024c003802b018a038400740038042000a007c10305e9001e09f8000800b0b0400080c701c20322001c01500064a0c001809b0019000e000800d09e6024c06a8003005a00c416183e50b2e00ec245811c8007082c00684f30006360c0e440038002024c05f40018e36008400f80010082000c0258073011601dc03d8017019a0b4c009806280070004003800f008200340468af30006261400684b90a7a1e5477d87bf0035000e0008007001e0104006808d15e6001400e800314e90076006808d097203d4011866f00aa469a002c01d150228ac001c005000500760008007001e0104006808d15e6022c26987970efa3d140809222801f0004020800f0036000e00180178162019406580168007007c00e800300222a7c54380cd1076004c525400380222414066854118d2315400980030065008e0088ace803b004451b400f8a4e012c540898f145600160fa8347000a005a003c01f00020044005801d009e266c3378023004a25f4017800715e608043dd8e2f0fe24d2409580b3241e263a003c01119560214069800f000d00be0058011003e00341e08cab092a022c04280d310510096005800d095202f41e082010926379c6638d95026a022a011c01f0016008a00ec01f00160074011c03d03d50076000801f001600748878023164a02f404f80c28047000400f800b003a443c2fe800d012a00ec011803d0141008e8828cf901010076107820d018e1f1401890530039007e000807c800b15046348c55006500060108005001a026401f800107ce0304007c04719890006006806b0002007c07681fd000a026400780691d3e03cc0b7400f801a01ac0008113007e003c414401f801a01ac0008113000a364c01f800f813a0362002c00d00d600040898099007e003c6308035007e00340358001001e044c04c805b0a920012007c32101da0d1c043810501110006000800f0146003403580990ade0f02007c001001a0264007803b1e2e33e2007c0010bee028a003c0ef198900060068549001e00140038021007e021400680991ed6007c66480011989007e01f8085001a026403680cf00063a7a003c00d0132001406e803f010a01ac04a8007028e0f9406380c50092164c041801700b202a4001806d198d003e0078005003e00340458099007e008c0698cc5105202e418e8e9c8047007c2918038803f00fc017400f8a92003600a800d003e003c2fe80212642008c0128037008a002c0f5804d0782414c05a820d0962265201bc01f001e17f4037862100424c84011800b03d601347fe8036804b007c00785fd00de1884010932100463ac40288025001607ac01bc037131d0096007802126423acc758806f0c42008c2528de90a8e0182007c021000a0054007401f80460054010801f014e003c0029321009a002c2fe85cf0be201bc00688330c42119c02983c120a600a402e8085221e02da00fc0250046038c7f3800b002a00842e7801f037624fc2c386e300990096011802503a5014602680e501750136055804c804b023c0374023812601ba006c02500160084037800f0c42001499080ab0046414c8be800d1432225c28140378096029c88791710122074c056803713d20d1c50a40258042005403c80250be2014203cc0150bfa01460078004804b00540078005264201342fb806f01260144053892b0f8a008c9418025001a140403f8097134101468198c55171d003e00780db00a201e4758400f81ce003c0528cc681cf3ab405c8cce81b7036c0678cce81773ff400240b5801a2bda055c0ab199202d475340ab815602ec66340bf85f60bd416080be81cb029406d8cc8816f034c01b40a981520ed405b40e3804231a2000c001030502c600080b0801303dc00440e1800209ca06cc00120d503560008b1e81a7000457040d18c820022065c7690011032630280088187000419840c180022aaa05fc001258902f687f8008816f000439840038002000a059c001021502a60008aa8814f3c4400440a180024bd204fc0011f19027600092a8813700047dc40838002020a04cc4ef0011025633380088127194c004408f8ca20022046c4ed001102260008a4e810f0004490408580020daa03fc00106e101f600081b480f7000452b40778002262203ac00114a901ce0008a2480e3) (ReplayFast.packedGroup 2 0x50022002c00a8001131a264c4cd866f131e063c239826880030004001800b00422a4a000c001002a00140038009053e003c020800d0006002c4ef808b00da037c8ee811318d500260078041007e0034001800b15322b64045806d001217cc67e400f800a000c0058a7300222a6453f8ad90a1d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31186 : (runProg 6 (evenMask 217) (s31186,get4 s31186 0) p31186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31186 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3939 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5249 u107 107),Z943,Z943⟩,⟨(R Z1839 u52 52),Z6446,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2935 57),Z7273,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4476,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z6757 u68 68),Z2151,Z2151⟩,⟨(R u126 Z3207 126),(R Z7689 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R Z4874 u76 76) u107 107),Z440,Z440⟩,⟨Z1427,Z5580,Z1427,Z1427⟩,⟨(R u109 Z2339 109),Z6885,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3491⟩,⟨⟨(R u80 Z693 80),(R Z5071 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1637,Z5868,Z1637,Z1637⟩,⟨(R Z2635 u52 52),Z7100,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4122 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5308 u117 117),Z1023,Z1023⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6566 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2956 121),(R Z7502 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1194,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1194,Z1194⟩,⟨Z2188,(R (R Z6803 u68 68) u111 111),Z2188,Z2188⟩,⟨Z3319,(R Z7736 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z503,(R (R Z4939 u26 26) u90 90),Z503,Z503⟩,⟨Z1481,(R Z5663 u107 107),Z1481,Z1481⟩,⟨(R u126 Z2386 126),Z6905,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3531⟩,⟨⟨(R u71 Z748 71),(R Z5097 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z6010 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7141,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4190 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5333 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z6706 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z7557,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),Z5448,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2246,(R Z6834 u68 68),Z2246,Z2246⟩,⟨Z3359,(R Z7765 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4986,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1553,Z5696,Z1553,Z1553⟩,⟨(R (R Z2480 u16 16) u64 64),Z6978,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3608⟩,⟨⟨(R u1 Z817 1),(R (R Z5164 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u102 102),(R Z6130 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2777 62),Z7204,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4287 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1119,Z1119⟩,⟨(R u38 Z2041 38),(R (R Z6738 u28 28) u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7601,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4837 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1372,Z5508,Z1372,Z1372⟩,⟨Z2262,(R Z6857 u68 68),Z2262,Z2262⟩,⟨Z3427,Z7818,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z5028 u107 107),Z657,Z657⟩,⟨Z1594,Z5777,Z1594,Z1594⟩,⟨Z2560,(R Z7043 u28 28),Z2560,Z2560⟩,Z3653⟩,⟨⟨(R Z885 u26 26),(R (R Z5203 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1813 u107 107),Z6358,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2858 120),Z7243,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4002 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z5268 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,Z6502,Z1846,Z1846⟩,⟨(R u57 Z2941 57),Z7283,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u38 Z267 38),Z4494,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1161 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2162,(R Z6765 u68 68),Z2162,Z2162⟩,⟨Z3211,(R Z7693 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z462,(R Z4903 u76 76),Z462,Z462⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5588,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6890,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3503⟩,⟨⟨Z705,(R (R (R Z5075 u26 26) u84 84) u90 90),Z705,Z705⟩,⟨(R u80 Z1644 80),(R Z5962 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2643 116),Z7107,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4130 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,(R (R Z5317 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u38 Z1931 38),Z6610,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2963 121),Z7515,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4750 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),Z5421,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,(R Z6811 u68 68),Z2200,Z2200⟩,⟨Z3325,(R Z7742 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z519,(R (R Z4945 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1495 u125 125),(R Z5668 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2408,Z6910,Z2408,Z2408⟩,Z3547⟩,⟨⟨(R u80 Z798 80),(R Z5128 u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1706,Z6030,Z1706,Z1706⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7148,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4258 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R Z5338 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6719 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z7578 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),Z5467,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R (R Z6841 u28 28) u68 68),Z2250,Z2250⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩,⟨⟨(R Z623 u45 45),(R Z4993 u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1563,(R Z5703 u117 117),Z1563,Z1563⟩,⟨(R u80 Z2498 80),(R Z6993 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3615⟩,⟨⟨(R u1 Z830 1),(R Z5186 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1763 u102 102),(R Z6194 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),Z7211,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩⟩,⟨⟨⟨Z159,(R (R Z4295 u26 26) u90 90),Z159,Z159⟩,⟨Z1125,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1125,Z1125⟩,⟨(R u120 Z2073 120),(R Z6743 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u116 Z3106 116),Z7614,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4843 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z5515,Z1378,Z1378⟩,⟨Z2279,(R Z6862 u68 68),Z2279,Z2279⟩,⟨Z3439,(R Z7827 u111 111),Z3439,Z3439⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5040,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1600,(R Z5796 u107 107),Z1600,Z1600⟩,⟨Z2585,(R Z7050 u111 111),Z2585,Z2585⟩,Z3666⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5213 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z6374,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2877 u117 117),(R Z7250 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4016 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R Z5280 u107 107),Z969,Z969⟩,⟨(R u116 Z1852 116),(R Z6522 u111 111),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2946 57),(R Z7355 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R Z4594 u107 107),Z290,Z290⟩,⟨(R u71 Z1169 71),(R (R Z5402 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,(R Z6772 u68 68),Z2173,Z2173⟩,⟨(R Z3234 u64 64),Z7705,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4914 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,Z5616,Z1461,Z1461⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6894,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3509⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5986 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2648 116),Z7124,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4151 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R Z5322 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1940 38),Z6638,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7524 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),Z5429,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2208,(R Z6818 u68 68),Z2208,Z2208⟩,⟨Z3337,(R Z7750 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4950 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5675 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2425 u45 45),Z6920,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3575⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5148 u84 84) u107 107),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u38 Z1724 38),(R Z6062 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2723,Z7157,Z2723,Z2723⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4266 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1106,Z1106⟩,⟨(R u71 Z2010 71),(R Z6724 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z7589 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5474 u107 107),Z1358,Z1358⟩,⟨Z2254,(R (R (R Z6845 u28 28) u68 68) u111 111),Z2254,Z2254⟩,⟨Z3385,Z7797,Z3385,Z3385⟩⟩,⟨⟨(R u109 Z629 109),Z5014,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1580,(R Z5755 u107 107),Z1580,Z1580⟩,⟨(R u57 Z2512 57),(R Z7000 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨(R u65 Z847 65),(R (R Z5193 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z6206,Z1768,Z1768⟩,⟨(R u126 Z2816 126),Z7220,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩⟩,⟨⟨⟨Z163,(R (R Z4306 u26 26) u90 90),Z163,Z163⟩,⟨Z1129,(R (R Z5375 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2083,(R Z6748 u68 68),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4861 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z5526,Z1386,Z1386⟩,⟨(R Z2289 u107 107),(R Z6868 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3446⟩,⟨⟨(R u80 Z682 80),(R Z5052 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1604,(R Z5802 u107 107),Z1604,Z1604⟩,⟨(R u116 Z2599 116),Z7084,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3677⟩,⟨⟨(R Z915 u90 90),Z5230,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z6406,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7256 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4058 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R Z5299 u117 117),Z982,Z982⟩,⟨(R u116 Z1861 116),(R Z6546 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2951 121),Z7489,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4659 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z5407 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,(R Z6795 u68 68),Z2183,Z2183⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7715 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4925,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),Z5642,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6898 u111 111),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),(R Z6001 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z7132 u28 28),Z2658,Z2658⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z5327 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1977,(R Z6678 u111 111),Z1977,Z1977⟩,⟨Z3018,(R (R Z7528 u28 28) u111 111),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4779 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),Z5437,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2242,(R Z6825 u68 68),Z2242,Z2242⟩,⟨Z3352,(R Z7759 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z555,Z4979,Z555,Z555⟩,⟨(R u126 Z1541 126),Z5688,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,Z6958,Z2459,Z2459⟩,Z3591⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5156 u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1741,Z6082,Z1741,Z1741⟩,⟨Z2741,(R Z7167 u111 111),Z2741,Z2741⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R Z6734 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R Z7593 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4812 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1365 u28 28),Z5489,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2258,(R Z6851 u68 68),Z2258,Z2258⟩,⟨Z3413,Z7802,Z3413,Z3413⟩⟩,⟨⟨(R u109 Z641 109),Z5020,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1586,(R Z5760 u107 107),Z1586,Z1586⟩,⟨(R u121 Z2542 121),Z7018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨(R u65 Z854 65),(R (R Z5198 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z6230,Z1790,Z1790⟩,⟨(R Z2849 u56 56),Z7227,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4311 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z6753 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7651 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4866 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z5558 u107 107),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6877 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3455⟩,⟨⟨(R u80 Z689 80),(R (R Z5064 u84 84) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5855,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7090,Z2629,Z2629⟩,Z3696⟩,⟨⟨Z938,Z5241,Z938,Z938⟩,⟨Z1829,Z6426,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7265,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3978 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,(R Z5254 u117 117),Z956,Z956⟩,⟨(R Z1842 u52 52),(R Z6454 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2938 57),Z7274,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,(R Z6759 u68 68),Z2157,Z2157⟩,⟨(R u126 Z3208 126),(R Z7690 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z444,(R Z4887 u76 76),Z444,Z444⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5582 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6887,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3498⟩,⟨⟨Z695,(R Z5072 u84 84),Z695,Z695⟩,⟨(R u80 Z1638 80),(R Z5871 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2637 u52 52),Z7102,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R (R Z5313 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u38 Z1925 38),Z6586,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2957 121),Z7505,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4739 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1199,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1199,Z1199⟩,⟨Z2194,(R Z6807 u68 68),Z2194,Z2194⟩,⟨Z3321,(R Z7737 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z514,(R (R Z4940 u26 26) u90 90),Z514,Z514⟩,⟨Z1484,Z5665,Z1484,Z1484⟩,⟨(R u126 Z2390 126),Z6906,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3534⟩,⟨⟨(R u80 Z787 80),(R Z5100 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1701 65),(R Z6014 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7145,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4191 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),(R (R Z5334 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6713 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z7568 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z6835 u68 68),Z2247,Z2247⟩,⟨Z3372,(R (R Z7767 u28 28) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4987 u117 117),Z599,Z599⟩,⟨Z1554,(R Z5698 u117 117),Z1554,Z1554⟩,⟨Z2491,(R Z6982 u28 28),Z2491,Z2491⟩,Z3610⟩,⟨⟨(R u1 Z823 1),(R Z5176 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u102 102),Z6155,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7205 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3825⟩⟩,⟨⟨⟨Z155,(R (R Z4290 u26 26) u90 90),Z155,Z155⟩,⟨Z1121,(R (R Z5356 u26 26) u90 90),Z1121,Z1121⟩,⟨(R Z2055 u56 56),(R Z6739 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7605,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4839 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z5509,Z1373,Z1373⟩,⟨Z2264,(R Z6858 u68 68),Z2264,Z2264⟩,⟨Z3428,Z7823,Z3428,Z3428⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z5036,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1595,Z5781,Z1595,Z1595⟩,⟨(R Z2581 u52 52),Z7044,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3656⟩,⟨⟨Z887,(R (R (R Z5204 u26 26) u90 90) u117 117),Z887,Z887⟩,⟨Z1814,(R Z6362 u28 28),Z1814,Z1814⟩,⟨(R u120 Z2859 120),Z7244,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4004 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),Z5271,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1847 116),Z6506,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2942 57),(R Z7287 u111 111),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z268,(R Z4500 u117 117),Z268,Z268⟩,⟨(R u71 Z1163 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,(R Z6766 u68 68),Z2164,Z2164⟩,⟨Z3231,(R Z7696 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z473,(R Z4904 u84 84),Z473,Z473⟩,⟨(R (R Z1445 u76 76) u84 84),Z5596,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6891 u28 28),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1646 80),(R Z5966 u68 68),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2645 116),Z7114,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4131 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1051,Z1051⟩,⟨(R u38 Z1933 38),Z6614,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7518,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),(R Z5422 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2202,(R Z6813 u68 68),Z2202,Z2202⟩,⟨Z3326,(R Z7743 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4946 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1496 u125 125),Z5670,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2411,Z6911,Z2411,Z2411⟩,Z3550⟩,⟨⟨(R u80 Z799 80),(R Z5132 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1712,Z6031,Z1712,Z1712⟩,⟨(R u116 Z2706 116),Z7153,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4259 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z5339 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z6720 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z7581,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R (R (R Z4793 u26 26) u76 76) u90 90),Z334,Z334⟩,⟨(R Z1282 u90 90),Z5468,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2251,(R (R Z6842 u28 28) u68 68),Z2251,Z2251⟩,⟨Z3380,Z7778,Z3380,Z3380⟩⟩,⟨⟨(R Z625 u45 45),Z4995,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1564,(R Z5704 u117 117),Z1564,Z1564⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6994 u28 28),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3616⟩,⟨⟨(R u65 Z840 65),(R (R Z5188 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u102 102),(R Z6195 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7216,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3854⟩⟩,⟨⟨⟨Z160,(R (R (R Z4298 u26 26) u90 90) u117 117),Z160,Z160⟩,⟨Z1126,(R (R Z5361 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u120 Z2075 120),(R Z6744 u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u116 Z3117 116),(R Z7615 u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4844 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z5516,Z1381,Z1381⟩,⟨Z2280,(R Z6864 u68 68),Z2280,Z2280⟩,⟨Z3441,(R Z7843 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z679 80),Z5041,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1601,(R (R Z5798 u107 107) u117 117),Z1601,Z1601⟩,⟨(R Z2586 u52 52),Z7061,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3670⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5223,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7252 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4022 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R Z5283 u107 107),Z971,Z971⟩,⟨Z1855,(R Z6534 u28 28),Z1855,Z1855⟩,⟨(R u57 Z2947 57),(R Z7357 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z294,(R Z4602 u107 107),Z294,Z294⟩,⟨(R u71 Z1171 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,(R Z6775 u68 68),Z2175,Z2175⟩,⟨Z3255,Z7708,Z3255,Z3255⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4919 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1464,(R Z5624 u107 107),Z1464,Z1464⟩,⟨(R u62 Z2364 62),Z6895,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3512⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1669 1),(R (R Z5990 u28 28) u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 Z2649 116),(R Z7128 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4154 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z1942 38),(R Z6642 u111 111),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7525 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4772 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z5431,Z1222,Z1222⟩,⟨Z2209,(R (R Z6819 u28 28) u68 68),Z2209,Z2209⟩,⟨Z3339,(R (R Z7751 u28 28) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4951 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1530 126),(R (R Z5676 u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2427 u45 45),(R Z6949 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3578⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5151 u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1726,Z6070,Z1726,Z1726⟩,⟨Z2729,Z7158,Z2729,Z2729⟩,Z3801⟩⟩,⟨⟨⟨Z88,(R (R Z4267 u26 26) u90 90),Z88,Z88⟩,⟨Z1107,(R (R Z5345 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u71 Z2013 71),(R Z6725 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),(R Z7590 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),(R Z5476 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2255,(R (R Z6847 u28 28) u68 68),Z2255,Z2255⟩,⟨Z3386,Z7798,Z3386,Z3386⟩⟩,⟨⟨Z631,Z5015,Z631,Z631⟩,⟨Z1583,(R Z5756 u107 107),Z1583,Z1583⟩,⟨(R u57 Z2518 57),Z7001,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R u65 Z849 65),(R (R Z5194 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6214,Z1773,Z1773⟩,⟨Z2825,Z7222,Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨Z164,(R (R Z4307 u26 26) u90 90),Z164,Z164⟩,⟨(R u7 Z1132 7),(R (R Z5376 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z6750 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7639,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4862 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5530,Z1387,Z1387⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6869 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3447⟩,⟨⟨Z684,(R (R (R Z5057 u26 26) u84 84) u90 90),Z684,Z684⟩,⟨Z1605,(R (R Z5807 u107 107) u117 117),Z1605,Z1605⟩,⟨(R u116 Z2602 116),(R Z7085 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3679⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5231 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,(R Z6410 u28 28),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7258,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4059 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5301,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1866 u68 68),(R Z6550 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z2952 121),(R Z7491 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4666,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1182,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1182,Z1182⟩,⟨Z2185,(R (R Z6796 u28 28) u68 68),Z2185,Z2185⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7723,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z493,Z4927,Z493,Z493⟩,⟨(R Z1472 u30 30),Z5646,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6900,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3524⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),(R Z6002 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7133 u28 28),Z2665,Z2665⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4176 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5328 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6686,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z7530 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4783 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),Z5438,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,(R (R Z6829 u28 28) u68 68),Z2243,Z2243⟩,⟨Z3353,(R (R Z7760 u28 28) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z561,Z4981,Z561,Z561⟩,⟨(R u126 Z1542 126),(R Z5689 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2475 u64 64),(R Z6961 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3593⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5159 u84 84) u107 107),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1746,Z6114,Z1746,Z1746⟩,⟨Z2743,Z7181,Z2743,Z2743⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5350 u26 26) u90 90),Z1114,Z1114⟩,⟨(R Z2024 u111 111),(R Z6735 u68 68),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3069 u107 107),(R (R Z7594 u28 28) u111 111),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4813 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),Z5494,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2259,(R Z6852 u68 68),Z2259,Z2259⟩,⟨Z3422,Z7808,Z3422,Z3422⟩⟩,⟨⟨(R u109 Z644 109),(R Z5022 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1588,Z5769,Z1588,Z1588⟩,⟨(R u121 Z2547 121),Z7027,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z6254 u28 28),Z1791,Z1791⟩,⟨(R Z2850 u56 56),Z7234,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4322,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6754 u28 28) u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3204 126),Z7660,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4869 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z5573 u117 117),Z1391,Z1391⟩,⟨(R Z2294 u76 76),(R (R Z6878 u68 68) u111 111),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3456⟩,⟨⟨(R u80 Z690 80),(R Z5066 u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5858 u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2632,Z7091,Z2632,Z2632⟩,Z3707⟩,⟨⟨Z940,(R Z5243 u117 117),Z940,Z940⟩,⟨Z1831,Z6430,Z1831,Z1831⟩,⟨(R u120 Z2920 120),Z7266,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,Z5256,Z958,Z958⟩,⟨(R Z1843 u52 52),Z6462,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2939 57),(R Z7275 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,(R Z6760 u68 68),Z2159,Z2159⟩,⟨(R u126 Z3209 126),(R Z7691 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z453,(R Z4897 u76 76),Z453,Z453⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5583 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6888,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3500⟩,⟨⟨Z696,(R (R (R Z5073 u26 26) u84 84) u90 90),Z696,Z696⟩,⟨(R u80 Z1640 80),(R Z5954 u68 68),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2638 u52 52),Z7103,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5314 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u38 Z1928 38),Z6598,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2961 121),Z7508,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4741 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1203,(R (R Z5417 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2196,(R (R Z6808 u28 28) u68 68),Z2196,Z2196⟩,⟨Z3322,(R Z7740 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z515,(R (R Z4942 u26 26) u90 90),Z515,Z515⟩,⟨Z1485,Z5666,Z1485,Z1485⟩,⟨(R u126 Z2393 126),(R Z6907 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨(R u80 Z788 80),(R Z5102 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1703 65),(R (R Z6018 u68 68) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2700 116),Z7146,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4218 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1100 u30 30),(R (R Z5335 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),(R Z6717 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z7570,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5453,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R (R Z6839 u28 28) u68 68),Z2248,Z2248⟩,⟨Z3373,Z7769,Z3373,Z3373⟩⟩,⟨⟨Z620,Z4990,Z620,Z620⟩,⟨Z1557,Z5700,Z1557,Z1557⟩,⟨(R u80 Z2493 80),Z6988,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3613⟩,⟨⟨(R u1 Z825 1),(R Z5182 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1761 u102 102),Z6182,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2781 62),Z7208,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3830⟩⟩,⟨⟨⟨Z156,(R (R Z4291 u26 26) u90 90),Z156,Z156⟩,⟨Z1123,(R (R Z5357 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u120 Z2062 120),(R Z6740 u68 68),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7608,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4840 u76 76) u107 107),Z387,Z387⟩,⟨Z1375,Z5511,Z1375,Z1375⟩,⟨Z2266,(R Z6859 u68 68),Z2266,Z2266⟩,⟨Z3430,(R Z7824 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5037,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1597,(R Z5784 u117 117),Z1597,Z1597⟩,⟨(R Z2582 u52 52),Z7046,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3658⟩,⟨⟨(R Z889 u26 26),(R (R Z5206 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1815 u107 107),(R Z6363 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2860 120),(R Z7248 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4010 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R Z5273 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1849,Z6514,Z1849,Z1849⟩,⟨(R u57 Z2943 57),(R Z7322 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z285,Z4510,Z285,Z285⟩,⟨(R u71 Z1165 71),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R Z6768 u68 68),Z2166,Z2166⟩,⟨(R Z3232 u64 64),Z7698,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z484,(R (R (R Z4905 u26 26) u84 84) u90 90),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5597,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2348,Z6892,Z2348,Z2348⟩,Z3506⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1649 80),(R Z5974 u68 68),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2646 116),(R Z7118 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4136 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z5320 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u38 Z1937 38),Z6626,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7522 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1208 u56 56),Z5425,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2204,(R Z6814 u68 68),Z2204,Z2204⟩,⟨Z3328,(R Z7744 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4947 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u125 125),(R Z5673 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,Z6912,Z2418,Z2418⟩,Z3572⟩,⟨⟨(R u80 Z800 80),(R (R Z5134 u84 84) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u38 Z1718 38),Z6046,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7154,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4262 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z5340 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u7 Z1997 7),(R (R Z6721 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z7584,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨Z2252,(R (R Z6843 u28 28) u68 68),Z2252,Z2252⟩,⟨Z3382,(R Z7779 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z626,Z5000,Z626,Z626⟩,⟨Z1566,Z5707,Z1566,Z1566⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩,Z3617⟩,⟨⟨(R u65 Z843 65),(R (R Z5189 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3858⟩⟩,⟨⟨⟨Z161,(R (R (R Z4299 u26 26) u90 90) u117 117),Z161,Z161⟩,⟨Z1127,(R (R Z5362 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u120 Z2076 120),(R (R Z6745 u68 68) u111 111),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3120 u128 128),Z7623,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4847 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5519,Z1384,Z1384⟩,⟨Z2282,(R Z6865 u68 68),Z2282,Z2282⟩,Z3443⟩,⟨⟨(R u80 Z680 80),Z5045,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1602,(R Z5800 u107 107),Z1602,Z1602⟩,⟨(R u116 Z2589 116),Z7082,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3674⟩,⟨⟨(R Z913 u84 84),Z5225,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,Z6386,Z1819,Z1819⟩,⟨(R u120 Z2907 120),(R Z7253 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5284 u107 107),Z973,Z973⟩,⟨(R u116 Z1856 116),(R Z6538 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2948 57),Z7370,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4614 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1172 71),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R Z6793 u68 68),Z2177,Z2177⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7713,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4920 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),Z5637,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6896,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3517⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5994 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z7129 u28 28),Z2651,Z2651⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R Z4162 u84 84),Z35,Z35⟩,⟨(R Z1074 u117 117),(R (R Z5325 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z1949 38),Z6650,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7526 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4774 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),Z5433,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2210,(R Z6821 u68 68),Z2210,Z2210⟩,⟨Z3341,(R Z7753 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z548,Z4964,Z548,Z548⟩,⟨(R u126 Z1535 126),(R Z5678 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6952,Z2454,Z2454⟩,Z3579⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5152 u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u38 Z1729 38),Z6073,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2735,Z7163,Z2735,Z2735⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4268 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R (R Z5346 u26 26) u90 90),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R Z6726 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),(R Z7591 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4799 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R Z5479 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R Z6848 u68 68),Z2256,Z2256⟩,⟨Z3388,Z7799,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z632 109),(R Z5017 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1584,(R (R Z5757 u107 107) u117 117),Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z7009,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R (R Z5195 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6218,Z1787,Z1787⟩,⟨Z2836,Z7223,Z2836,Z2836⟩,Z3862⟩⟩,⟨⟨⟨Z166,(R (R Z4308 u26 26) u90 90),Z166,Z166⟩,⟨(R u7 Z1135 7),(R (R Z5377 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6751 u68 68),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 Z3181 62),(R Z7647 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4863 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z5531,Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6874 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3452⟩,⟨⟨Z686,(R Z5059 u84 84),Z686,Z686⟩,⟨Z1606,(R Z5810 u107 107),Z1606,Z1606⟩,⟨Z2611,Z7087,Z2611,Z2611⟩,Z3689⟩,⟨⟨Z926,Z5234,Z926,Z926⟩,⟨Z1825,Z6418,Z1825,Z1825⟩,⟨(R u120 Z2914 120),Z7261,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4087 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5302,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1871,(R Z6554 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z7494,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4679 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1187,(R (R Z5410 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2186,(R Z6799 u68 68),Z2186,Z2186⟩,⟨Z3317,(R Z7733 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z499,(R (R Z4937 u26 26) u90 90),Z499,Z499⟩,⟨Z1475,(R Z5649 u117 117),Z1475,Z1475⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6903,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3525⟩,⟨⟨(R u71 Z742 71),(R Z5088 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z6003 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7134 u28 28) u111 111),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5330 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6690 u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z7547,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨Z2244,(R Z6831 u68 68),Z2244,Z2244⟩,⟨Z3355,(R Z7762 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4982 u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u126 Z1546 126),Z5691,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6972 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3594⟩,⟨⟨Z811,(R (R (R Z5161 u84 84) u107 107) u117 117),Z811,Z811⟩,⟨Z1752,Z6118,Z1752,Z1752⟩,⟨Z2744,Z7202,Z2744,Z2744⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R (R Z5351 u26 26) u90 90),Z1116,Z1116⟩,⟨Z2030,(R Z6736 u68 68),Z2030,Z2030⟩,⟨Z3071,(R Z7596 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),(R Z4821 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨Z2260,(R (R Z6853 u68 68) u111 111),Z2260,Z2260⟩,⟨Z3424,(R Z7809 u111 111),Z3424,Z3424⟩⟩,⟨⟨Z646,(R Z5023 u107 107),Z646,Z646⟩,⟨Z1589,(R Z5770 u117 117),Z1589,Z1589⟩,⟨(R u121 Z2548 121),Z7039,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨Z864,(R (R Z5201 u26 26) u90 90),Z864,Z864⟩,⟨Z1797,Z6350,Z1797,Z1797⟩,⟨(R u120 Z2856 120),(R Z7238 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6755 u68 68),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3205 126),Z7668,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4870 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z5576,Z1392,Z1392⟩,⟨(R u109 Z2326 109),(R Z6880 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458⟩,⟨⟨(R u80 Z691 80),(R Z5067 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5859 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2633,Z7096,Z2633,Z2633⟩,Z3708⟩,⟨⟨Z941,Z5246,Z941,Z941⟩,⟨Z1833,Z6434,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7267,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z3911 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3990 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,Z5257,Z961,Z961⟩,⟨Z1845,Z6490,Z1845,Z1845⟩,⟨(R u57 Z2940 57),Z7278,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,Z4486,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2161,(R (R Z6761 u68 68) u111 111),Z2161,Z2161⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7692 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z455,(R (R Z4899 u76 76) u117 117),Z455,Z455⟩,⟨(R (R Z1443 u76 76) u90 90),Z5586,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6889,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3501⟩,⟨⟨Z703,(R (R (R Z5074 u26 26) u84 84) u90 90),Z703,Z703⟩,⟨Z1643,(R Z5958 u68 68),Z1643,Z1643⟩,⟨(R u116 Z2642 116),(R Z7104 u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5315 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u38 Z1929 38),Z6602,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z2962 121),(R Z7512 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4742 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),Z5419,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,(R Z6810 u68 68),Z2198,Z2198⟩,⟨Z3323,(R Z7741 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z518,(R (R (R Z4943 u26 26) u90 90) u107 107),Z518,Z518⟩,⟨Z1487,Z5667,Z1487,Z1487⟩,⟨Z2407,Z6909,Z2407,Z2407⟩,Z3546⟩,⟨⟨(R u80 Z794 80),(R (R Z5111 u84 84) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1704 65),Z6029,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7147,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4254 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6718 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z7574,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),Z5466,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,(R (R Z6840 u28 28) u68 68),Z2249,Z2249⟩,⟨Z3375,Z7771,Z3375,Z3375⟩⟩,⟨⟨(R Z621 u45 45),Z4992,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1560,Z5701,Z1560,Z1560⟩,⟨(R u80 Z2495 80),(R Z6992 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3614⟩,⟨⟨(R u1 Z827 1),(R Z5185 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,Z6190,Z1762,Z1762⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7210,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3833⟩⟩,⟨⟨⟨Z158,(R (R Z4294 u26 26) u90 90),Z158,Z158⟩,⟨Z1124,(R (R Z5358 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u120 Z2064 120),(R Z6741 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u116 Z3105 116),Z7613,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4842 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z5512 u107 107),Z1376,Z1376⟩,⟨Z2267,(R (R Z6860 u68 68) u111 111),Z2267,Z2267⟩,⟨Z3437,Z7826,Z3437,Z3437⟩⟩,⟨⟨(R Z677 u30 30),(R Z5038 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1598,(R Z5785 u117 117),Z1598,Z1598⟩,⟨(R Z2584 u52 52),Z7049,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3663⟩,⟨⟨Z897,(R (R Z5207 u26 26) u90 90),Z897,Z897⟩,⟨(R Z1816 u107 107),Z6370,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2868,(R Z7249 u28 28),Z2868,Z2868⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4014 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z5276,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1850 116),Z6518,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2945 57),Z7337,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,(R Z4575 u117 117),Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5401 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R (R Z6769 u28 28) u68 68),Z2171,Z2171⟩,⟨(R Z3233 u64 64),Z7701,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4909 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1447,(R Z5613 u117 117),Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z6893,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3508⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),(R Z5978 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2647 116),Z7121,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5321 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u38 Z1939 38),Z6634,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7523 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4766 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),Z5426,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,(R (R Z6815 u68 68) u111 111),Z2207,Z2207⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1498 u125 125),(R Z5674 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2423 u45 45),Z6913,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3574⟩,⟨⟨(R u80 Z804 80),(R Z5136 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u38 Z1723 38),Z6057,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7155 u111 111),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4263 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5342 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z6723 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),(R Z7588 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,Z5472,Z1355,Z1355⟩,⟨Z2253,(R (R Z6844 u28 28) u68 68),Z2253,Z2253⟩,⟨Z3384,(R Z7791 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z628,Z5001,Z628,Z628⟩,⟨Z1579,(R Z5754 u107 107),Z1579,Z1579⟩,⟨(R u57 Z2509 57),(R Z6996 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩,⟨⟨(R u65 Z845 65),(R Z5192 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,Z6202,Z1767,Z1767⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7219,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3859⟩⟩,⟨⟨⟨Z162,(R (R (R Z4300 u26 26) u90 90) u117 117),Z162,Z162⟩,⟨Z1128,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1128,Z1128⟩,⟨(R Z2078 u102 102),(R Z6747 u68 68),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7627 u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4859 u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5520,Z1385,Z1385⟩,⟨Z2285,(R (R Z6866 u68 68) u111 111),Z2285,Z2285⟩,Z3445⟩,⟨⟨(R u80 Z681 80),Z5050,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1603,(R Z5801 u107 107),Z1603,Z1603⟩,⟨(R u116 Z2598 116),Z7083,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3675⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5226 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,(R Z6390 u111 111),Z1820,Z1820⟩,⟨(R u120 Z2908 120),(R (R Z7254 u28 28) u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z5297,Z976,Z976⟩,⟨(R u116 Z1858 116),(R Z6542 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2949 121),Z7379,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4654,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z6794 u68 68),Z2180,Z2180⟩,⟨(R (R Z3259 u125 125) u128 128),Z7714,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4921 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1470 u30 30),(R Z5639 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2367 62),Z6897,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3519⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5998 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z7130 u28 28),Z2656,Z2656⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4170 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),(R (R Z5326 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z1950 38),Z6674,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7527 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4775 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5434 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,(R Z6822 u68 68),Z2212,Z2212⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z550,Z4967,Z550,Z550⟩,⟨(R u126 Z1536 126),(R Z5679 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2455,Z6955,Z2455,Z2455⟩,Z3589⟩,⟨⟨(R u80 Z808 80),(R Z5155 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1740,Z6081,Z1740,Z1740⟩,⟨Z2740,(R Z7164 u111 111),Z2740,Z2740⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z5347 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z6731 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),(R Z7592 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4800 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R Z5480 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2257,(R Z6849 u68 68),Z2257,Z2257⟩,⟨Z3390,(R Z7800 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u109 Z635 109),Z5019,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1585,(R Z5759 u107 107),Z1585,Z1585⟩,⟨(R u121 Z2541 121),Z7017,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨(R u65 Z853 65),(R (R Z5196 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z6222 u111 111),Z1788,Z1788⟩,⟨(R Z2848 u56 56),(R Z7224 u111 111),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4310 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z6752 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7648 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4864 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5550,Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6875 u68 68) u111 111),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3454⟩,⟨⟨Z687,(R Z5061 u84 84),Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5849 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7088,Z2613,Z2613⟩,Z3691⟩,⟨⟨Z935,Z5240,Z935,Z935⟩,⟨Z1827,Z6422,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7262 u111 111),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4107 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5306,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1897 u45 45),(R (R Z6558 u28 28) u111 111),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2955 121),Z7497,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4716 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R (R Z5411 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2187,(R Z6802 u68 68),Z2187,Z2187⟩,⟨Z3318,(R Z7734 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z500,(R (R Z4938 u26 26) u90 90),Z500,Z500⟩,⟨Z1476,Z5652,Z1476,Z1476⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6904,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3528⟩,⟨⟨(R u71 Z745 71),(R Z5089 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z6006 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2694 116),(R Z7136 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6698,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z7548,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z5444,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z6832 u68 68),Z2245,Z2245⟩,⟨Z3357,(R (R Z7763 u28 28) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4984,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1547 u90 90),(R Z5694 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6976,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R (R Z5163 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z6126,Z1758,Z1758⟩,⟨Z2772,Z7203,Z2772,Z2772⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4286 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z5353 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u38 Z2031 38),(R Z6737 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7598,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4825 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1369,Z5502,Z1369,Z1369⟩,⟨Z2261,(R Z6856 u68 68),Z2261,Z2261⟩,⟨Z3425,(R Z7812 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z652,(R Z5027 u107 107),Z652,Z652⟩,⟨Z1592,Z5772,Z1592,Z1592⟩,⟨(R Z2556 u117 117),Z7040,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3651⟩,⟨⟨Z877,(R (R Z5202 u26 26) u90 90),Z877,Z877⟩,⟨Z1803,Z6354,Z1803,Z1803⟩,⟨(R u120 Z2857 120),Z7241,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z6756 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R Z7688 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R (R Z4871 u76 76) u107 107),Z436,Z436⟩,⟨Z1393,Z5579,Z1393,Z1393⟩,⟨(R u109 Z2330 109),Z6884,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3489⟩,⟨⟨(R u80 Z692 80),(R (R Z5069 u84 84) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1635 80),(R Z5865 u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2634 u52 52),(R Z7097 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3710⟩,⟨⟨Z942,Z5248,Z942,Z942⟩,⟨Z1836,(R Z6438 u111 111),Z1836,Z1836⟩,⟨(R (R u120 Z2928 120) u128 128),Z7268,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31186 ok31186)
