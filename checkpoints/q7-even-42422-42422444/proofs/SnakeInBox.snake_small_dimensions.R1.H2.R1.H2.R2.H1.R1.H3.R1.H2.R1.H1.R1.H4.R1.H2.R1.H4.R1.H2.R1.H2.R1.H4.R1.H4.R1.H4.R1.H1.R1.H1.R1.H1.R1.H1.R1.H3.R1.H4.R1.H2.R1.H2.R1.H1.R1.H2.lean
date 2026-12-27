import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27343 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138746) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 136347495612474) (lf 2886000675) (lf 2886000675)) (node (lf 99135754491495030974873608) (lf 891817188951375880) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16040943791)) (node (node (lf 1138699) (lf 1035913683047710748) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 1130525561388253192) (lf 103915728511141) (lf 103915728511141)) (node (lf 981901281160872082) (lf 855768601528057876) (lf 981901281160872082) (lf 981901281160872082)) (lf 2007229)) (node (node (lf 1204243) (lf 15435874362) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 138001461280800) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 828753601639006240) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 1116987273641639980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 138001998397510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777123) (lf 8191264192615101841456) (lf 131407277777123) (lf 131407277777123)) (lf 3391835))) (node (node (node (lf 1597573) (lf 16644104312) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 8412697187890150195264) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698537163) (lf 999873890375827464) (lf 14698537163) (lf 14698537163)) (lf 13651122103079349665842)) (node (node (lf 10537279629) (lf 8412616103305648078876) (lf 10537279629) (lf 10537279629)) (node (lf 11879702699) (lf 137998105182220) (lf 11879702699) (lf 11879702699)) (node (lf 7986667591) (lf 792714903646765076) (lf 7986667591) (lf 7986667591)) (lf 3293443)) (node (node (lf 1220629) (lf 128656283091016) (lf 1220629) (lf 1220629)) (node (lf 172627285393434) (lf 1130511269615927332) (lf 172627285393434) (lf 172627285393434)) (node (lf 6376005665) (lf 747687703466000420) (lf 6376005665) (lf 6376005665)) (lf 3326257)) (node (node (lf 88521223397525) (lf 954873077803057204) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853765) (lf 138002265931850) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076843046387410583718) (lf 122058139484240) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457387))) (node (node (node (lf 4630585349) (lf 119856096297018) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 1026937269984608340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 8781316788803793485836) (lf 5436465227) (lf 5436465227)) (lf 958565)) (node (node (lf 1187975) (lf 11543199788) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 1130496975025029142) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 855775198732140566) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 10256777031044682629126) (lf 126459138850916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 21475368992) (lf 1130514568285077542) (lf 21475368992) (lf 21475368992)) (node (lf 15504007363) (lf 828755801064947750) (lf 15504007363) (lf 15504007363)) (lf 3506491)) (node (node (lf 1302559) (lf 1117012562409111604) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 6272568599774962565128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 8191246189211708604484) (lf 16712016101) (lf 16712016101)) (lf 3473785))) (node (node (node (lf 73735) (lf 10469408796) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 138004682154094) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 855777397084340236) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 2214731789) (lf 15301640244) (lf 2214731789) (lf 2214731789)) (node (lf 100067571941522) (lf 1130496975293464602) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869853) (lf 828753601236353050) (lf 6241869853) (lf 6241869853)) (lf 3326231)) (node (node (lf 828750302433935496) (lf 8633895976193365557292) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1597507) (lf 138001461411888) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 7453376409769309945894) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293511)) (node (node (lf 14966841503) (lf 9150539923744552026166) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 7305658325498614562824) (lf 40136939708425) (lf 40136939708425)) (lf 1126030764498567338) (lf 3539327)))) (node (node (node (node (lf 286727) (lf 14228217940) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 1117018059967332410) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 1044939576282251272) (lf 128106595131529) (lf 128106595131529)) (lf 1076488969238724782)) (node (node (lf 614411) (lf 8043600157037493141532) (lf 614411) (lf 614411)) (node (lf 846773498580123812) (lf 1130484879725854732) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5704818709) (lf 7453205263087864905748) (lf 5704818709) (lf 5704818709)) (lf 25636552814)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1130514567882424352) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087631) (lf 909828290536620064) (lf 6376087631) (lf 6376087631)) (lf 3326247)) (node (node (lf 711654513434574986) (lf 100059450884148) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11953868501719538221060) (lf 16845881424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777063) (lf 111063426596938) (lf 131407277777063) (lf 131407277777063)) (lf 3514795))) (node (node (node (lf 1597575) (lf 94567328825388) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 8412670170690432434248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772377291) (lf 6051198665889813790732) (lf 15772377291) (lf 15772377291)) (lf 2056439)) (node (node (lf 11611119757) (lf 8412670146501176623132) (lf 11611119757) (lf 11611119757)) (node (lf 11745452199) (lf 1130488178797658132) (lf 11745452199) (lf 11745452199)) (node (lf 712789) (lf 891794095449096212) (lf 712789) (lf 712789)) (lf 3383707)) (node (node (lf 10182836931262867980292) (lf 125358553464916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12684992669) (lf 137999715794980) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 792723699739787300) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 86322065875085) (lf 1117002666804314164) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 1130534361910591562) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 107764890861636) (lf 66527500755045) (lf 66527500755045)) (lf 3342703))) (node (node (node (lf 2483200005) (lf 116557292945492) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8634103163766457532500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 6493947545257412608012) (lf 5302214727) (lf 5302214727)) (lf 2007269)) (node (node (lf 1302667) (lf 119858310889516) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 1130511268676403222) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350171) (lf 909828289865531414) (lf 122610379350171) (lf 122610379350171)) (lf 3260687)) (node (node (lf 12282224791) (lf 136354877866086) (lf 12282224791) (lf 12282224791)) (node (lf 106115691421857) (lf 1130500274902138922) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 7453277330577507614758) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 2080595991) (lf 100061329965110) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 6125012661583527231496) (lf 127007083520195) (lf 127007083520195)) (node (lf 1117020816129425608) (lf 8560289158177139441734) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375485))) (node (node (node (lf 1122439) (lf 10469687324) (lf 1122439) (lf 1122439)) (node (lf 1053937981793255562) (lf 1130491476527284232) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839167571) (lf 7453277316283856453644) (lf 5839167571) (lf 5839167571)) (lf 136905775456441)) (node (node (lf 3288473609) (lf 12214288438) (lf 3288473609) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 1130511268944838682) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810651) (lf 855777398023864346) (lf 1810651) (lf 1810651)) (lf 3277083)) (node (node (lf 101165808402568) (lf 1116987273641410604) (lf 101165808402568) (lf 101165808402568)) (node (lf 5033746499) (lf 1130525564072607792) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004452) (lf 8781559997477323096102) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195211)) (node (node (lf 4362346525) (lf 8486484158687564480566) (lf 4362346525) (lf 4362346525)) (node (lf 7047028807) (lf 855777396815904776) (lf 7047028807) (lf 7047028807)) (lf 7315742765) (lf 900805696709787676)))) (node (node (node (node (lf 548875) (lf 14630871130) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 954868679890862144) (lf 15235113123) (lf 15235113123)) (node (lf 1044945627757707400) (lf 882780299124572168) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1949872)) (node (node (lf 1663115) (lf 981870486714007580) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 1130493675819008012) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364884) (lf 738671708118220820) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162371)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1130534359092019232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062686) (lf 999903581619077152) (lf 14967062686) (lf 14967062686)) (lf 3260715)) (node (node (lf 981871590588432522) (lf 105557411708980) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571876035) (lf 138001863278660) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 130854635896942) (lf 131407143526567) (lf 131407143526567)) (lf 3457381))) (node (node (node (lf 1335443) (lf 136348770959412) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1053952271081717832) (lf 56628540137507) (lf 56628540137507)) (node (lf 14832722061) (lf 828743704692031500) (lf 14832722061) (lf 14832722061)) (lf 2056419)) (node (node (lf 385041) (lf 981870486714236956) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 1103492969312894996) (lf 16040452263) (lf 16040452263)) (node (lf 991319) (lf 999880487445594132) (lf 991319) (lf 991319)) (lf 3260681)) (node (node (lf 14295408787) (lf 14630469718) (lf 14295408787) (lf 14295408787)) (node (lf 864796144030826654) (lf 1130500274633703462) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 909831589339938852) (lf 7181492323) (lf 7181492323)) (lf 3408183)) (node (node (lf 103914386137229) (lf 1035944469373550644) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655337027) (lf 1130531064717836382) (lf 47833655337027) (lf 47833655337027)) (node (lf 1621353597059760200) (lf 999907981678854214) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424627))) (node (node (node (lf 11074084997) (lf 125353654517846) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 1053962166686400598) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 855771899526119436) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 1433735) (lf 136350985551916) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 137998776270870) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 8560181045397803286550) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 12416376981) (lf 900814488306352172) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171377) (lf 1130512369530224682) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162520101) (lf 909828290939273254) (lf 59930162520101) (lf 59930162520101)) (lf 3178821)) (node (node (lf 10805829783) (lf 1116992771199549494) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 7305631303900850290696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13355938164705535475786) (lf 3473789))) (node (node (node (lf 1122313) (lf 128653330300956) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 1130500272620437512) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839151171) (lf 7453367388276404027404) (lf 5839151171) (lf 5839151171)) (lf 136905574121656)) (node (node (lf 5436219409) (lf 119858981978166) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 137999044706330) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810589) (lf 909828290133966874) (lf 1810589) (lf 1810589)) (lf 3490077)) (node (node (lf 50029859676187) (lf 7822320301741961707564) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624713411) (lf 138001998348358) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482279) (lf 7453376411968333201450) (lf 57731273482279) (lf 57731273482279)) (lf 3342667)) (node (node (lf 106113677910173) (lf 954873077803057210) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 104465953783816) (lf 44535120437257) (lf 44535120437257)) (lf 61030076833871) (lf 1026906486276390940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436144742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1026926274868330560) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 8781541966586139164680) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 974931)) (node (node (lf 9887652990688889487364) (lf 8486367050803601473564) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 138001058463756) (lf 7449485359) (lf 7449485359)) (node (lf 5839151175) (lf 855777397621211156) (lf 5839151175) (lf 5839151175)) (lf 3227907)) (node (node (lf 14161207443) (lf 13422477384) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1130500274499485732) (lf 16711688377) (lf 16711688377)) (node (lf 778333) (lf 8781559994178788212768) (lf 778333) (lf 778333)) (lf 3211569)) (node (node (lf 15944730714125) (lf 136347495383092) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295834821) (lf 1130525565549002822) (lf 14295834821) (lf 14295834821)) (node (lf 135805189808295) (lf 999907981276201030) (lf 135805189808295) (lf 135805189808295)) (lf 3539303))) (node (node (node (lf 1089541) (lf 1026920779927552054) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 9150611991234194735176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14765605004) (lf 7453151215494289850380) (lf 14765605004) (lf 14765605004)) (lf 1859763)) (node (node (lf 647199) (lf 9150566931048665137180) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 1130534358286712852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120868937) (lf 7305649325995941199894) (lf 8120868937) (lf 8120868937)) (lf 3195149)) (node (node (lf 117108525670533) (lf 16643981398) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 138001461329958) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772459235) (lf 7453376408669798318116) (lf 15772459235) (lf 15772459235)) (lf 3359035)) (node (node (lf 8117414157133615939732) (lf 126450683002932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834057990211) (lf 7453115184498247565320) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108608659657) (lf 1071967774740168778) (lf 128108608659657) (lf 128108608659657)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 1117012563684425818) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 8634103167064992415834) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 7453223273088327909388) (lf 14966972619) (lf 14966972619)) (lf 974903)) (node (node (lf 1695919) (lf 13422362676) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 1103469879971020826) (lf 3959840803) (lf 3959840803)) (node (lf 9224371956382669815962) (lf 7453205266386399789082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543)) (node (node (lf 10805747849) (lf 7379517379178834346028) (lf 10805747849) (lf 10805747849)) (node (lf 869299194305118368) (lf 1130525563669954602) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076773038304280644) (lf 1071957877524906022) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439)) (node (node (lf 12819095707) (lf 9150485880549023481910) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 7305649318299359805448) (lf 1646665) (lf 1646665)) (lf 131407411962027) (lf 3408255))) (node (node (node (lf 1188989885118226438) (lf 8633850931400998748188) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 59926672416805) (lf 1130512367248523272) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 8560199054298754662412) (lf 14295916739) (lf 14295916739)) (lf 893021)) (node (node (lf 10805715081) (lf 136351656640566) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 1130494776672829472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778331) (lf 8191264180520473935898) (lf 778331) (lf 778331)) (lf 3293473)) (node (node (lf 50029859659795) (lf 8043735273822407524396) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161600707) (lf 16845832272) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 909828291610361904) (lf 61029808365607) (lf 61029808365607)) (lf 3244369)) (node (node (lf 864779649745649808) (lf 981901273039798330) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7047094345) (lf 101164197216264) (lf 7047094345) (lf 7047094345)) (lf 7449927727) (lf 11543863340))))) (node (node (node (node (node (lf 155653) (lf 12886040640) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 1026940568519524410) (lf 3422904355) (lf 3422904355)) (node (lf 128106595147973) (lf 909831587460890632) (lf 128106595147973) (lf 128106595147973)) (lf 16040911055)) (node (node (lf 106507) (lf 1116978477548339228) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 1130531058946473992) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 7453178241490100633620) (lf 1744981) (lf 1744981)) (lf 1810621)) (node (node (lf 1543675923) (lf 15704342586) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1130512368859136032) (lf 105015642841255) (lf 105015642841255)) (node (lf 778271) (lf 7453232291282698944544) (lf 778271) (lf 778271)) (lf 3227943)) (node (node (lf 85232590957989897477251082) (lf 8634058105779951190060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 111063426048074) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 8781560002974881234992) (lf 128108608643271) (lf 128108608643271)) (lf 3490139))) (node (node (node (lf 1138823) (lf 16644137080) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 8634058116775067467840) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772278987) (lf 5534689831825006821388) (lf 15772278987) (lf 15772278987)) (lf 2023669)) (node (node (lf 11611021453) (lf 8633977032190565351452) (lf 11611021453) (lf 11611021453)) (node (lf 11879702695) (lf 1130525561656688652) (lf 11879702695) (lf 11879702695)) (node (lf 5839052823) (lf 909828289731313684) (lf 5839052823) (lf 5839052823)) (lf 3318163)) (node (node (lf 46732801122323) (lf 136352864600136) (lf 46732801122323) (lf 46732801122323)) (node (lf 172627285327898) (lf 1130512369127571492) (lf 172627285327898) (lf 172627285327898)) (node (lf 761889) (lf 855777398694952996) (lf 761889) (lf 761889)) (lf 3375413)) (node (node (lf 88521223397517) (lf 109956934729780) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571875973) (lf 1103503968053215306) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 127555697705040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 136348770959418) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1117009263874195540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 7453160222693544607756) (lf 5436465223) (lf 5436465223)) (lf 958549)) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 1130500273559961622) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955625001034) (lf 7453232285785140805654) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162383)) (node (node (lf 10256777044238822162438) (lf 128658162139236) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926222913568) (lf 137999850012710) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 855777398829170726) (lf 15504007331) (lf 15504007331)) (lf 3522875)) (node (node (lf 2214846491) (lf 1117018059967332404) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 855766401699463176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241481) (lf 909834882237677636) (lf 15638241481) (lf 15638241481)) (lf 3539321))) (node (node (node (lf 188423) (lf 10469457948) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 1130480481410842632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465225) (lf 7453250294686092181516) (lf 5436465225) (lf 5436465225)) (lf 136356019617974)) (node (node (lf 3288473613) (lf 15435874356) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 1130500273828397082) (lf 29140480991253) (lf 29140480991253)) (node (lf 761941) (lf 855775199000576026) (lf 761941) (lf 761941)) (lf 3162395)) (node (node (lf 87970997764232) (lf 954857684640153644) (lf 87970997764232) (lf 87970997764232)) (node (lf 4765294659) (lf 1130512369932877872) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 909818389563260966) (lf 128108474425509) (lf 128108474425509)) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 1026920777310191670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436416071) (lf 7453232278088559411208) (lf 5436416071) (lf 5436416071)) (lf 1126029114627145898) (lf 1105931)))) (node (node (node (node (lf 548871) (lf 704519) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 1117021358502264890) (lf 15235063971) (lf 15235063971)) (node (lf 127556839325892) (lf 1071961174046523400) (lf 127556839325892) (lf 127556839325892)) (lf 16040927409)) (node (node (lf 1155211) (lf 8486322014807327686684) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1103466580496564236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 720657309608706068) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 25636552798)) (node (node (lf 5570224147) (lf 12885606464) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 137999447359520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087583) (lf 999900283084193824) (lf 6376087583) (lf 6376087583)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 954863182198259764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910847266820) (lf 138003609010270) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 135805324288199) (lf 12752191568) (lf 135805324288199) (lf 135805324288199)) (lf 3375461))) (node (node (node (lf 1204363) (lf 981879282806915079) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 9150539933640156676168) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 6124985642184786214924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023651)) (node (node (lf 6346382602072256233604) (lf 8486457122796149047324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 1130491477332590612) (lf 12819226795) (lf 12819226795)) (node (lf 5839167561) (lf 909808493958610964) (lf 5839167561) (lf 5839167561)) (lf 3178761)) (node (node (lf 10182981046450943836164) (lf 126458065109076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565801250972) (lf 1130525563267301412) (lf 105565801250972) (lf 105565801250972)) (node (lf 6913040483) (lf 909828290805055524) (lf 6913040483) (lf 6913040483)) (lf 3506485)) (node (node (lf 88521223348365) (lf 116554004594740) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 138003608223824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 999906882167226436) (lf 57731273498697) (lf 57731273498697)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 116557561380948) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 9150611997831264501844) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 855768600991186956) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 1433739) (lf 125355869110316) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 1130512368188047382) (lf 11879686289) (lf 11879686289)) (node (lf 121510733373595) (lf 891817189890899990) (lf 121510733373595) (lf 121510733373595)) (lf 3293455)) (node (node (lf 819742003734659206) (lf 136355146301546) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 138001058709546) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430972003) (lf 104465954029606) (lf 59930430972003) (lf 59930430972003)) (lf 3440961)) (node (node (lf 6375596059) (lf 981884780365168694) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 6272586614173472079880) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 999910174259544138) (lf 1925227) (lf 1925227)) (lf 3391869))) (node (node (node (lf 1237127) (lf 119857237147676) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1130493675550572552) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 909828289194442764) (lf 6107603027) (lf 6107603027)) (lf 136905708437736)) (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461588500) (lf 1130512368456482842) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853149) (lf 7453250302382673575962) (lf 14832853149) (lf 14832853149)) (lf 3293467)) (node (node (lf 101165808386184) (lf 7822284272944942678060) (lf 101165808386184) (lf 101165808386184)) (node (lf 5570650179) (lf 1130531061630828592) (lf 5570650179) (lf 5570650179)) (node (lf 1099004218327990436) (lf 7453277332776530870314) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244363)) (node (node (lf 4362346513) (lf 8634058111277509328950) (lf 4362346513) (lf 4362346513)) (node (lf 4899528713) (lf 7453250292487068925960) (lf 4899528713) (lf 4899528713)) (lf 7315693613) (lf 954848892238331932)))) (node (node (node (node (lf 286739) (lf 15301640199) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 8043735284817523802176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127556839325832) (lf 7453376393276635529224) (lf 127556839325832) (lf 127556839325832)) (lf 15973810352)) (node (node (lf 1155085) (lf 1035913683047759900) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1130494775330652172) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 828753600833699860) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3187075)) (node (node (lf 14161191059) (lf 128655746220096) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1130494776941264932) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 7453376406470775062560) (lf 122610177917086) (lf 122610177917086)) (lf 3309867)) (node (node (lf 1286173) (lf 109955995090996) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 1130525565414785092) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 891820490707484740) (lf 127008828350631) (lf 127008828350631)) (lf 3539301))) (node (node (node (lf 1597587) (lf 954863185889493046) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1117002666804428872) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832672909) (lf 855765302456254476) (lf 14832672909) (lf 14832672909)) (lf 2056403)) (node (node (lf 647185) (lf 1035913683047989276) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 1130514567077117972) (lf 16040583343) (lf 16040583343)) (node (lf 8120885321) (lf 1044916484390387732) (lf 8120885321) (lf 8120885321)) (lf 3293449)) (node (node (lf 117108525670547) (lf 15301640278) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935550638) (lf 101166210785318) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913024067) (lf 999903581887512612) (lf 6913024067) (lf 6913024067)) (lf 3424567)) (node (node (lf 121506572181645) (lf 1117009263874179124) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 1130534363252768862) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598295112) (lf 1044943977952641094) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3473779))) (node (node (node (lf 13221568645) (lf 128652189450326) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 1117012562409111638) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 7453205258689818394636) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 1695879) (lf 12214255668) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1130525562327777302) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 909809593470238742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227925)) (node (node (lf 10805764233) (lf 981879282806980652) (lf 10805764233) (lf 10805764233)) (node (lf 106115557171361) (lf 909820591069544490) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971941) (lf 101166210482214) (lf 59930430971941) (lf 59930430971941)) (lf 3195205)) (node (node (lf 12819112095) (lf 8043645207327418089526) (lf 12819112095) (lf 12819112095)) (node (lf 1035937878814244998) (lf 7453205256490795139080) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13355938164705535475754) (lf 3539325))) (node (node (node (lf 1188959098322862084) (lf 136349911810076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 138001058430984) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 7453376395475658784780) (lf 5839151123) (lf 5839151123)) (lf 2056427)) (node (node (lf 9731940489) (lf 125356540198966) (lf 9731940489) (lf 9731940489)) (node (lf 1396146124410372118) (lf 1130525562596212762) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1826911) (lf 999900282681540634) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 32437539397651) (lf 900814489246040108) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 111063023394890) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 909820588586516522) (lf 61029942616135) (lf 61029942616135)) (lf 3440975)) (node (node (lf 12953329823) (lf 109956934729786) (lf 12953329823) (lf 12953329823)) (node (lf 7047028805) (lf 882806691161735176) (lf 7047028805) (lf 7047028805)) (lf 7449960527) (lf 1053928084040663068)))) (node (node (node (node (lf 1138821) (lf 15435874315) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 1035933474257289280) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328513094792527882) (lf 909801896888844296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 974899)) (node (node (lf 9887652997286160605194) (lf 8633941003393546321948) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 138001461116940) (lf 3154468903) (lf 3154468903)) (node (lf 5839151127) (lf 7453250299084138692628) (lf 5839151127) (lf 5839151127)) (lf 3252619)) (node (node (lf 12013756563) (lf 119860189937736) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 134702523777060) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376103969) (lf 828753601907441700) (lf 6376103969) (lf 6376103969)) (lf 3244337)) (node (node (lf 18143888187405) (lf 954868679756480564) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369576645) (lf 1130534361642156102) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 1044943977549987910) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3228009))) (node (node (node (lf 872488965) (lf 1035927979182309430) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 9150620998433449492552) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120959836651660) (lf 666609716033650700) (lf 120959836651660) (lf 120959836651660)) (lf 1728691)) (node (node (lf 647215) (lf 9150611967044938924060) (lf 647215) (lf 647215)) (node (lf 1369121227842879504) (lf 1130488178931875862) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 991305) (lf 7453223278585886048278) (lf 991305) (lf 991305)) (lf 3244301)) (node (node (lf 954848892909928580) (lf 125358956118106) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015575691422) (lf 1130511269750145062) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 8560181053094384680996) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 8117414157133615939724) (lf 136347495612468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630151012419) (lf 7453151213295266594824) (lf 56630151012419) (lf 56630151012419)) (node (lf 16712016103) (lf 122058542137424) (lf 16712016103) (lf 16712016103)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 1053968765970890854) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 9150612001129799385178) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 828753600296828940) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 7600842271574581133446) (lf 14227767348) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 1130491477735243802) (lf 3959840787) (lf 3959840787)) (node (lf 1810525) (lf 6272631660065350516762) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 12416458901) (lf 7822239236948668891180) (lf 12416458901) (lf 12416458901)) (node (lf 869299194305052832) (lf 1130531061228175402) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678076773038304280612) (lf 891817190964641830) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211591)) (node (node (lf 14966579355) (lf 8043735279319965663286) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 7453223270889304653832) (lf 44535120453701) (lf 44535120453701)) (lf 131407411765419) (lf 3441023))) (node (node (node (lf 13490004101) (lf 900805692213329948) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 1103492968507588616) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7453160227091591118868) (lf 14295916691) (lf 14295916691)) (lf 208914994790492)) (node (node (lf 11879456905) (lf 14227767354) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362191382) (lf 1130496975696117792) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6376054863) (lf 7305649331493499338784) (lf 6376054863) (lf 6376054863)) (lf 3195173)) (node (node (lf 50031738740763) (lf 8634031084182186917932) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 138003608961118) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 909831590145245232) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)) (node (node (lf 1335331) (lf 1026937269984591930) (lf 1335331) (lf 1335331)) (node (lf 5436416009) (lf 999900281473581064) (lf 5436416009) (lf 5436416009)) (lf 13503516619794991923246) (lf 1138740))))) (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 1035947767908483130) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 104462732099592) (lf 110514274869385) (lf 110514274869385)) (lf 16040911023)) (node (node (lf 221195) (lf 819740897981153308) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 1130534357481406472) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995625029) (lf 6272613642368306118676) (lf 51132995625029) (lf 51132995625029)) (lf 137455329837244)) (node (node (lf 1812111379) (lf 16643981370) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 909815093511405600) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 7453250305681208459296) (lf 52232909938767) (lf 52232909938767)) (lf 3260711)) (node (node (lf 120407194837147) (lf 9150611975841031946284) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021443) (lf 134703731949642) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726957799) (lf 107764891713604) (lf 135805726957799) (lf 135805726957799)) (lf 3539291))) (node (node (node (lf 1204359) (lf 94567328596012) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 9150639008433912496192) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 5682263784414951669772) (lf 14698504387) (lf 14698504387)) (lf 2007267)) (node (node (lf 10537246853) (lf 9150485866255372320796) (lf 10537246853) (lf 10537246853)) (node (lf 12819243183) (lf 1130534357749841932) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 909831588266197012) (lf 52232641470487) (lf 52232641470487)) (lf 3449251)) (node (node (lf 46732801187861) (lf 14227783764) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559213) (lf 909817292534661156) (lf 12953559213) (lf 12953559213)) (node (lf 6241787937) (lf 7453250307880231714852) (lf 6241787937) (lf 6241787937)) (lf 3391797)) (node (node (lf 103914654638235) (lf 981894675969933364) (lf 103914654638235) (lf 103914654638235)) (node (lf 15369674949) (lf 1130525565817438282) (lf 15369674949) (lf 15369674949)) (node (lf 9076870067985174806694) (lf 891820491110137924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1035933476740448320) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 8412697198885266473044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 6051225687487578062860) (lf 6376005711) (lf 6376005711)) (lf 958517)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 138001058545686) (lf 12953460911) (lf 12953460911)) (node (lf 12765570287955625000986) (lf 7453250300183650320406) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 136354743648356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691421881) (lf 1130525563401519142) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 7453250308979743342630) (lf 15772442819) (lf 15772442819)) (lf 3350935)) (node (node (lf 2214846487) (lf 900819985864540214) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 7453160220494521352200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899593) (lf 909835981749305414) (lf 136904835899593) (lf 136904835899593)) (lf 3187075))) (node (node (node (lf 319495) (lf 109961632350236) (lf 319495) (lf 319495)) (node (lf 1053937981860438154) (lf 1130485978969063432) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1513254010252492816) (lf 8191120057635816423436) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2039929)) (node (node (lf 5435957261) (lf 15704342580) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 138001058578458) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 761885) (lf 7453232287984164061210) (lf 761885) (lf 761885)) (lf 3195163)) (node (node (lf 101165808402580) (lf 981879282807029804) (lf 101165808402580) (lf 101165808402580)) (node (lf 5033730115) (lf 1130514568956166192) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 8191264187117543702566) (lf 128108474179749) (lf 128108474179749)) (lf 3424585)) (node (node (lf 1318945) (lf 1053942375477067830) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 8191102041038283653128) (lf 57729796874311) (lf 57729796874311)) (lf 9224444022773874507946) (lf 10470121500)))) (node (node (node (node (lf 155659) (lf 1106006) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 900825484362317888) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 7305793433487435923464) (lf 110514207752328) (lf 110514207752328)) (lf 1949928)) (node (node (lf 1269899) (lf 900805692213379100) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 1130488178260787212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 117112149942421) (lf 7305649324896429572116) (lf 117112149942421) (lf 117112149942421)) (lf 25636487262)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1130525562998865952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967062734) (lf 909831589071503392) (lf 14967062734) (lf 14967062734)) (lf 3195179)) (node (node (lf 981871590655615114) (lf 981884780365135924) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13490495683) (lf 138004280098920) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 122058542874718) (lf 128108608413863) (lf 128108608413863)) (lf 3391845))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 981894675970048072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832722117) (lf 6272559594774731063308) (lf 14832722117) (lf 14832722117)) (lf 2023635)) (node (node (lf 139275) (lf 8634031075386093895708) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 1130496974890811412) (lf 16040452267) (lf 16040452267)) (node (lf 8120885333) (lf 8191264177221939052564) (lf 8120885333) (lf 8120885333)) (lf 3211529)) (node (node (lf 10182981059645083369476) (lf 128657088397396) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115691372719) (lf 1130534359360454692) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 1044936279626416164) (lf 7181475939) (lf 7181475939)) (lf 3522869)) (node (node (lf 103914654638221) (lf 981901273039798324) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 138004279394384) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 909835989131280454) (lf 66527500755017) (lf 66527500755017)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 1117009265149542484) (lf 9463472261) (lf 9463472261)) (node (lf 58827026571307) (lf 9150639019429028773972) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 1695883) (lf 126455380754476) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 1103492969447112726) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066907) (lf 909831588400414742) (lf 122610245066907) (lf 122610245066907)) (lf 3326223)) (node (node (lf 10805764245) (lf 819749693805723692) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 138001461362730) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139264549) (lf 882806693175001126) (lf 57731139264549) (lf 57731139264549)) (lf 3522881)) (node (node (lf 6375596055) (lf 1035927976698921014) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 855768600722751496) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930564976683) (lf 1044946171204337738) (lf 59930564976683) (lf 59930564976683)) (lf 3416479))) (node (node (node (lf 1368199) (lf 125354795368476) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 1130494775062216712) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 909831587729326092) (lf 5704933443) (lf 5704933443)) (lf 1121531563521933496)) (node (node (lf 3288604689) (lf 116560447045686) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 909811794976522266) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 8191120065332397817882) (lf 1810645) (lf 1810645)) (lf 3375389)) (node (node (lf 1269787) (lf 8043645201829859950636) (lf 1269787) (lf 1269787)) (node (lf 6644392003) (lf 1130534360165761072) (lf 6644392003) (lf 6644392003)) (node (lf 1099005867796758692) (lf 909828291207708714) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3260747)) (node (node (lf 10625612834976808796176) (lf 8634103147273783115830) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259986953) (lf 8191120055436793167880) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 85771235803164)))) (node (node (node (node (lf 548883) (lf 15301959780) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 8634031095177303195712) (lf 1351717) (lf 1351717)) (node (lf 127556839309448) (lf 891787498379329544) (lf 127556839309448) (lf 127556839309448)) (lf 1900720)) (node (node (lf 80999653353768227677749252) (lf 1116978477548388380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1130496974353940492) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 7453232284685629177876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 1103475378200330276) (lf 136902151184567) (lf 136902151184567)) (node (lf 14966964382) (lf 909815091028377632) (lf 14966964382) (lf 14966964382)) (lf 3326251)) (node (node (lf 18143888236565) (lf 5771837492) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543875) (lf 1130514570432561222) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 107764488208452) (lf 135805726941383) (lf 135805726941383)) (lf 3408231))) (node (node (node (lf 1597603) (lf 100064886964278) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8412697192288196706376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14765605060) (lf 7231790286609372577804) (lf 14765605060) (lf 14765605060)) (lf 2056371)) (node (node (lf 253963) (lf 1116978477548617756) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 137998642053140) (lf 1450033) (lf 1450033)) (node (lf 696393) (lf 7453178242589612261398) (lf 696393) (lf 696393)) (lf 3326217)) (node (node (lf 14295474325) (lf 15435874390) (lf 14295474325) (lf 14295474325)) (node (lf 105565935550622) (lf 134702523793446) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913024035) (lf 1044939578161299492) (lf 6913024035) (lf 6913024035)) (lf 3473719)) (node (node (lf 6936696433977169445004) (lf 119852807929908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630151028807) (lf 5460866824533992112136) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257893) (lf 111063425744970) (lf 15638257893) (lf 15638257893)) (lf 3539315))) (node (node (node (lf 10000375941) (lf 136348770959446) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1117018059967332438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 855774098549407756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974951)) (node (node (lf 1433759) (lf 475188) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 1130531059885998102) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029609626) (lf 6272613645666841002010) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229)) (node (node (lf 12416458903) (lf 1026915279751774252) (lf 12416458903) (lf 12416458903)) (node (lf 106115288670369) (lf 1130514568553513002) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 999900283486847014) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)) (node (node (lf 14966595743) (lf 8486367065097252634678) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177416278150) (lf 720650712538939400) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13355929156955920744490) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 774704901304713244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 138001461084168) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107586627) (lf 909804095912099852) (lf 6107586627) (lf 6107586627)) (lf 2056411)) (node (node (lf 10805715085) (lf 126456051843126) (lf 10805715085) (lf 10805715085)) (node (lf 1396180759362289702) (lf 1130531060154433562) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6376087639) (lf 909831588668850202) (lf 6376087639) (lf 6376087639)) (lf 3244321)) (node (node (lf 50029725442067) (lf 9150485875051465343020) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 134703731900490) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 8191264189316566958122) (lf 61029942616103) (lf 61029942616103)) (lf 3178833)) (node (node (lf 12953329821) (lf 981894675969933370) (lf 12953329821) (lf 12953329821)) (node (lf 4899512329) (lf 891813890416492552) (lf 4899512329) (lf 4899512329)) (lf 7449960495) (lf 1116978478823964700)))) (node (node (node (node (lf 1204357) (lf 15436177510) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1053947873035206720) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328519692063694858) (lf 8191264170624869285896) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 811059)) (node (node (lf 9887652997285959254020) (lf 7822320292945868685340) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449468971) (lf 909804098395127820) (lf 7449468971) (lf 7449468971)) (node (lf 6376054855) (lf 8191120062033862934548) (lf 6376054855) (lf 6376054855)) (lf 3260675)) (node (node (lf 14161240211) (lf 125357748158536) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 138001058660388) (lf 32439015923739) (lf 32439015923739)) (node (lf 778321) (lf 855775199671664676) (lf 778321) (lf 778321)) (lf 3260721)) (node (node (lf 10478164982626875817996) (lf 981890277923356724) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490495621) (lf 111058526797898) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394278) (lf 111063023091786) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 1053942377691824182) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 9150639012831959007304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14765555852) (lf 8191020978444014092300) (lf 14765555852) (lf 14765555852)) (lf 9224480056518695862450)) (node (node (lf 81605370723245044590002182) (lf 11543150636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369129474381430800) (lf 1130491477466808342) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1794139) (lf 738672807629848598) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 1237015) (lf 128657491050586) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1130512369261789222) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 909817290051633188) (lf 15369789603) (lf 15369789603)) (lf 3440955)) (node (node (lf 8117414155484147122316) (lf 1026940568519524404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 666607517010395144) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 127556100358224) (lf 15638257865) (lf 15638257865)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 1117021359777448042) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 9150639028225121796196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 855775198061051916) (lf 14966972615) (lf 14966972615)) (lf 16712130791)) (node (node (lf 1187857) (lf 704564) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1130493676758532122) (lf 12282388643) (lf 12282388643)) (node (lf 761947) (lf 6493992588950267789338) (lf 761947) (lf 761947)) (lf 3277079)) (node (node (lf 12416360585) (lf 8043600165833586163756) (lf 12416360585) (lf 12416360585)) (node (lf 869299194036617376) (lf 1130534359763107882) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678058756990325784612) (lf 909831589474156582) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227975)) (node (node (lf 12819095703) (lf 8412670160794827784246) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 828753600028393480) (lf 4899528773) (lf 4899528773)) (lf 1126030764498763978) (lf 3473791))) (node (node (node (lf 13490069641) (lf 954848888547082268) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 1130514566271811592) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 675621313334919188) (lf 14698569923) (lf 14698569923)) (lf 2056413)) (node (node (lf 11879587985) (lf 704570) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 1130500274231050272) (lf 105015777091751) (lf 105015777091751)) (node (lf 778327) (lf 7453223284083444187168) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 50031738707987) (lf 9150539918246993887276) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 138004682702958) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 7453376415266868084784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829)) (node (node (lf 2617548835) (lf 1117009263874179130) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 1044936277747367944) (lf 57729796874249) (lf 57729796874249)) (lf 16040943847) (lf 12214951990))))) (node (node (node (node (node (lf 548869) (lf 13422911560) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1053962166686400570) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 999903580008464392) (lf 128106595147913) (lf 128106595147913)) (lf 131407411994831)) (node (node (lf 352267) (lf 7379517370382741323804) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 1103463281961631756) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995624981) (lf 855771900062990356) (lf 51132995624981) (lf 51132995624981)) (lf 210014640652382)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322663) (lf 1103492970118201376) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087639) (lf 7453277327278972731424) (lf 6376087639) (lf 6376087639)) (lf 3309863)) (node (node (lf 120407060603027) (lf 9150638997438796218412) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 138002266832970) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 108864403341382) (lf 131407277777095) (lf 131407277777095)) (lf 3318163))) (node (node (node (lf 1335431) (lf 954857688331354156) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 954873077937373256) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772246211) (lf 5903624713299868942348) (lf 15772246211) (lf 15772246211)) (lf 2007251)) (node (node (lf 11610988677) (lf 8043735265026314502172) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 1103466581033435156) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 882786896194338836) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 46732801122309) (lf 119860995244116) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559197) (lf 1130514568150859812) (lf 12953559197) (lf 12953559197)) (node (lf 663585) (lf 855780697229885476) (lf 663585) (lf 663585)) (lf 3424565)) (node (node (lf 121506840682651) (lf 1026930672914726964) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295801989) (lf 1044946172076949578) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 909834889619652676) (lf 1908841) (lf 1908841)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 109960223178824) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 9150566961834990714964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 6272586616372495335436) (lf 7449747535) (lf 7449747535)) (lf 2040053)) (node (node (lf 1695889) (lf 11543429164) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 138001461198870) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287955624935450) (lf 7453277321781414592534) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244303)) (node (node (lf 12282159251) (lf 128658296356966) (lf 12282159251) (lf 12282159251)) (node (lf 106115691421873) (lf 1130534359494672422) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 828759099599880230) (lf 15772442787) (lf 15772442787)) (lf 3375425)) (node (node (lf 6375612447) (lf 954863182198292534) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 8191029983444245594120) (lf 113812943986883) (lf 113812943986883)) (node (lf 16712016073) (lf 999907975236288582) (lf 16712016073) (lf 16712016073)) (lf 3219847))) (node (node (node (lf 581639) (lf 116558702215196) (lf 581639) (lf 581639)) (node (lf 1053936882281627786) (lf 1130488177992351752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728595) (lf 855780695619272716) (lf 1728595) (lf 1728595)) (lf 1693419988264583272)) (node (node (lf 2214731785) (lf 16643981364) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703188) (lf 138001461231642) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853205) (lf 6494019610548032061466) (lf 14832853205) (lf 14832853205)) (lf 3244315)) (node (node (lf 101165137297544) (lf 1053936877918699564) (lf 101165137297544) (lf 101165137297544)) (node (lf 5570601027) (lf 138000521101360) (lf 5570601027) (lf 5570601027)) (node (lf 1099005867797004484) (lf 8560199068592405823526) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3162443)) (node (node (lf 4362346527) (lf 1116992771199778870) (lf 4362346527) (lf 4362346527)) (node (lf 44535120453641) (lf 6494019600652427411464) (lf 44535120453641) (lf 44535120453641)) (lf 7315742821) (lf 85771235524636)))) (node (node (node (node (lf 286731) (lf 704523) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 9150485886046581620800) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 7453367386077380771848) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15973810352)) (node (node (lf 1400971) (lf 85767678803996) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 1130491476795719692) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653364932) (lf 7453223277486374420500) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 210014640652382)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1130531060557086752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 104464342712352) (lf 122610177917086) (lf 122610177917086)) (lf 3244331)) (node (node (lf 981870491076804746) (lf 1035927976698888244) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853827) (lf 138004682752110) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 127556101013608) (lf 131407143526599) (lf 131407143526599)) (lf 3424613))) (node (node (node (lf 1597579) (lf 1116987273641295879) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 1026930672914841672) (lf 125355869642884) (lf 125355869642884)) (node (lf 13624713357) (lf 6493920523659648335884) (lf 13624713357) (lf 13624713357)) (lf 2023603)) (node (node (lf 253969) (lf 9150539909450900865052) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 138001461182484) (lf 12819226791) (lf 12819226791)) (node (lf 712777) (lf 8781559987581718446100) (lf 712777) (lf 712777)) (lf 3227913)) (node (node (lf 10537312403) (lf 136353669906516) (lf 10537312403) (lf 10537312403)) (node (lf 106115691372703) (lf 1130496976098770982) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 891817190830424100) (lf 6778806339) (lf 6778806339)) (lf 3359031)) (node (node (lf 121506840682637) (lf 1026937269984591924) (lf 121506840682637) (lf 121506840682637)) (node (lf 43435608825923) (lf 138004682096720) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500738633) (lf 108864402489414) (lf 66527500738633) (lf 66527500738633)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 119856096297046) (lf 10000343173) (lf 10000343173)) (node (lf 32438613270563) (lf 1026940568519524438) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989319) (lf 6272613637970259607564) (lf 6375989319) (lf 6375989319)) (lf 991351)) (node (node (lf 1302663) (lf 128654404042796) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 1130514567211335702) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 999903580947988502) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 10134659209) (lf 864785690750517292) (lf 10134659209) (lf 10134659209)) (node (lf 106115691323553) (lf 1130511270018580522) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162520133) (lf 891813892429758502) (lf 59930162520133) (lf 59930162520133)) (lf 3547567)) (node (node (lf 10805829787) (lf 1053942375476838454) (lf 10805829787) (lf 10805829787)) (node (lf 927851487757353094) (lf 7453178234893030866952) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 1071967769371213898) (lf 61030076604459) (lf 61030076604459)) (lf 3441021))) (node (node (node (lf 1630343) (lf 126454307012636) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1130496974085505032) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1044939576550686732) (lf 6107619411) (lf 6107619411)) (lf 136905708437688)) (node (node (lf 5436088337) (lf 12214517814) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 1130514567479771162) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 7453277323980437848090) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 32437673631771) (lf 9150449846254446313516) (lf 32437673631771) (lf 32437673631771)) (node (lf 13356277955) (lf 16845881528) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 909831589742592042) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 10805829789) (lf 1116998268757737530) (lf 10805829789) (lf 10805829789)) (node (lf 5436416069) (lf 7453277314084833198088) (lf 5436416069) (lf 5436416069)) (lf 7449960551) (lf 981870490002604060)))) (node (node (node (node (lf 548899) (lf 15435874311) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 981890277923536960) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 8191246156226359771144) (lf 1663051) (lf 1663051)) (lf 974947)) (node (node (lf 9887580933094851559428) (lf 8043645193033766928412) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 1130500272888872972) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653250196) (lf 747678907372978196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3219847)) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1130496975964553252) (lf 16711622839) (lf 16711622839)) (node (lf 122610177917086) (lf 8191264183819008819232) (lf 122610177917086) (lf 122610177917086)) (lf 3178801)) (node (node (lf 18143888236557) (lf 126450682773556) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 138001997496390) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 108863999836230) (lf 131407143297191) (lf 131407143297191)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 981884783653765174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 9150566955237920948296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13557596300) (lf 7305577262904345001996) (lf 13557596300) (lf 13557596300)) (lf 1859795)) (node (node (lf 385055) (lf 8486484144393913319452) (lf 385055) (lf 385055)) (node (lf 35737416622125) (lf 1130525562193559572) (lf 35737416622125) (lf 35737416622125)) (node (lf 991317) (lf 7453205264187376533526) (lf 991317) (lf 991317)) (lf 3178765)) (node (node (lf 14295408773) (lf 15704342614) (lf 14295408773) (lf 14295408773)) (node (lf 105565935485086) (lf 138001058676774) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504023779) (lf 7453367401470543560740) (lf 15504023779) (lf 15504023779)) (lf 3522871)) (node (node (lf 8117288054694580748428) (lf 125351037157428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687899719) (lf 855760904141242376) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 999910180702109770) (lf 136904835916005) (lf 136904835916005)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1053962168901124186) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1117019159478976598) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7305649320498383061004) (lf 13893198023) (lf 13893198023)) (lf 974935)) (node (node (lf 1695903) (lf 12885426228) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1130534358420930582) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 855771900465643546) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162391)) (node (node (lf 12416376969) (lf 1116987273641361452) (lf 12416376969) (lf 12416376969)) (node (lf 869299194305118384) (lf 138000118448170) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 1044936279760633894) (lf 59930162274341) (lf 59930162274341)) (lf 3342661)) (node (node (lf 10671579287) (lf 900819986804178998) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 6125057697579801018376) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411962059) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 8043555121041219354652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1130511267736879112) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 8191264172823892541452) (lf 14698586323) (lf 14698586323)) (lf 958557)) (node (node (lf 11879456909) (lf 128655075131446) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362289686) (lf 1130534358689366042) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6376087631) (lf 909811792493494298) (lf 6376087631) (lf 6376087631)) (lf 3277089)) (node (node (lf 50031738724379) (lf 954857684774584364) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 138002266783818) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8781559999676346351658) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 106113677893777) (lf 1117002666804314170) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 909828288926007304) (lf 57729259970569) (lf 57729259970569)) (lf 7449927759) (lf 11543085063)))) (node (node (node (node (lf 1335429) (lf 15704612970) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 1116998268757917760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 8781559980984648679432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 679987)) (node (node (lf 95118293082253) (lf 900805693153017884) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1130514566540247052) (lf 7449468967) (lf 7449468967)) (node (lf 6376054807) (lf 7453277320681902964756) (lf 6376054807) (lf 6376054807)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 126457259802696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 172627285393450) (lf 138001461313572) (lf 172627285393450) (lf 172627285393450)) (node (lf 778273) (lf 7453232293481722200100) (lf 778273) (lf 778273)) (lf 3309873)) (node (node (lf 10478164982626875768844) (lf 1116998268757737524) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125908377215173) (lf 134703731048522) (lf 125908377215173) (lf 125908377215173)) (node (lf 8781695141208057757862) (lf 999910180299456586) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 9328836666) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 981901273039814740) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 8559955859918876213260) (lf 1695823) (lf 1695823)) (lf 991349)) (node (node (lf 1187979) (lf 100067101294636) (lf 1187979) (lf 1187979)) (node (lf 1369129474381414416) (lf 1130494776001740822) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 52232909905947) (lf 828753600967917590) (lf 52232909905947) (lf 52232909905947)) (lf 3293453)) (node (node (lf 10256632915856606773254) (lf 136354072559706) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475369008) (lf 1103492970520854566) (lf 21475369008) (lf 21475369008)) (node (lf 15772475619) (lf 8191264186018032074788) (lf 15772475619) (lf 15772475619)) (lf 3473723)) (node (node (lf 8117414157133615890572) (lf 1035947767908483124) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98530627489893313900199942) (lf 5682272789415183171592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 891820483728162884) (lf 136904835915977) (lf 136904835915977)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 137998776573974) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 7453232280287582666764) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 1140957193) (lf 14630469684) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1130494776270176282) (lf 12282388627) (lf 12282388627)) (node (lf 6241869909) (lf 7453223280784909303834) (lf 6241869909) (lf 6241869909)) (lf 3293463)) (node (node (lf 12416458889) (lf 8412535047308448284716) (lf 12416458889) (lf 12416458889)) (node (lf 869298094524989600) (lf 138001058758704) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 107598678076771388835266596) (lf 7453367402570055188518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743)) (node (node (lf 14966579351) (lf 8634031089679745056822) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 855775197792616456) (lf 57729259987013) (lf 57729259987013)) (lf 1126030764498763946) (lf 3506559))) (node (node (node (lf 900799099506311300) (lf 981870486713958428) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 137997836746760) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 6272586620770541846548) (lf 14698569875) (lf 14698569875)) (lf 2056381)) (node (node (lf 792721505079361672) (lf 15301640250) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091735) (lf 138001058627616) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054815) (lf 738678305187987488) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 85231410240267290920763402) (lf 981879282807259180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 138001864179780) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 909823887121399856) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067)) (node (node (lf 2885984291) (lf 119852807929914) (lf 2885984291) (lf 2885984291)) (node (lf 7047028745) (lf 882809989696618504) (lf 7047028745) (lf 7047028745)) (lf 16040943823) (lf 475147))))))
set_option maxRecDepth 524288 in
private def p27343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c34d870315722d1c7438e8d1d170cf4737c2ed0665399e75086fe957301b415782051cce0902552c697154a2c4476b8af71d3a0bb47458a8500c20cd41418b6d04fe2d7414a8ab90d261b5c37f8e8d168e0c1456b8e6f1da7072409f4ab99d3a1a5c19a828316da3a2c54280e900c22a94588827f16ba0a5413586350c521aac38b80731da60ae401e833d15720cdc0ad82af061d3b5e0d18eb89d3b2a945888e9d06653b4e030814d00e600f455c4e8b954a2c440af8b7c954b19d455280d90a3e3a2a761c2b91c4608d275ac7c50dfd2a960f28697066a0a0c33f833b066e0c4c1af46978d2e032476b4697954a0cd47688ec11622038415280831da62d747618ed7019e07840ee81d917662b5c57b81970212018c7328e8f1d6a02f414d8b4704820bb409f86d90d2e1b9427c81809daf0cd476882a51dad3b0e19a8ed1054a3b0c76bce9b066d3b0e55283351da23b0458880311d622bdc0cb8ed316ba19fc1478205168e0a6c032803501c23a3c04186750ce6035c0f081dd08562ecc56b8ba91cca04242608ec29dab1f1c3724ed3954a0cd47688ec11622038474782a5010609ac33a867304f609a45968031006a01147588af7032e025435b86930dc63b4c19b80d703c207742158bb315ae2ea408484c103013b4e19a8e9b1da319fc3398ecf851a0a4404782ab1d953b2619a867f0ce602fc06180c5066e0b1c764828d1d9b0a44765c20704d13b2605183349d8f1f143ac4ec58886019c0e580bd0d8e1a6c3ae84f5077d3b0e0c080bd0dca1db63e386c48017060437286e90d2e1a7c362876d017a002c20c4ec183a60a9475fc34f066d0cd619a8b7c9d6b04240318eb49d7b0cdc06d8ebb867a10fc0f680bd1d061bca75cc675031b02340c64ead8c6a18a4035806d061e298219acead1d5e0cd45b6834b066e3ace06182ce9d5f074c1a68336866b3a645ae833504da2cb41378aa500ae022c14a8ead0cea2c447478eb3150a3abc0c980ab018639e40c682ed05fe0bf457b8ad7168e0424755c2011d553abe03080ed1d1e0a540438eaf03c207740ec8bb315ae2bdc7328eb7821202f475ac6c50d8e1a5c34d86e50db6060427a81409d5f0a5419b833d1d5d3ace02b808b0cfe19f40798225015600c40ae81b91d6307647364ead866a3a645ae80c501960a4c1528b6d04da09bc5968aa500ae02ac0c98ead06660cf41a68b111d5f03b474781ed0dee1a7c38e82bc9d5b3a645ae8335054a2db41368b2d04de2a941578b4704020a4c06a82ed05fe2b5c02b8225006239b457b81c902123aae032813f046a3aa636e8ea78f4a1c12752c13f00e63a8e36b8ea18f8a1aaa74fc7c70da13a761a68b7c9d370d2c5be4e998ce608be047822e9cdf04040848e6e9c1702447054e978d461c1a74ac7d90f3f1f343cf4e938e0e02f435186ca9d1319d4744422f85560992113c227003e08ba748c2ff069a0cca747c1c10cea070c0e28af715ae02347444e8d840208d2745c51717653a2608a81909d0f0ae4742c0bd0e2e3a0e3e286c29d0303bc5d74e7f80aa02aa732c6750ce6113c2258b9b9736389c5d44a61819e034419d4335866a298473282a511a237742d3860e9ccb399419d81e1176639f633a8e7b9192141c4634e798186031419d4e77840a090219ace65066939d61af83369ce701bc1b783d29ce3008401a82249cdf39b457b4e698d121aa63ea86a90f931f2433d45678736159a732ce651cd139b633a8e6b811a0642734cad70cea231c24f84a317662e6c0f0845d0a2d37763278ddc9ccf0bf45be4e6585fe2df2731c5a70c190cd6199831916f90cce19a80d506651cde325839909da123a353c6a70e6d391672287389cc3193c3454e3f9c7e1ce272fc7bb0e4b1f3439246a58f7a1a943a5833e9cbb1a4c3ba84649cb7197c32383170cdd396632f8647062a19ba71ec6471c79395e35487469cab19643454e5386820bdc728c7470e5f1f5c3974e4f89de1a12726c5c70c19392e27586849c9307a41a047278e4e0d04352874a9c8f1f54722c7d70e45390e1738e118cf638443934e4189d21a123d8c7b10c411dfe3eb877e9c7f1f5c3dc4e3d8b7619aa71dc6470b8e19aa71cc6a50e660bda71bc7bf0e4d0b1616682c501b537ce31886251be538d619386849c670aac13042638552098a718c4ed074a10d2717c4e9085210d2716c6490acd38ae32c82f49c5311747014e278122115c1bb842a9c4b0aec711c6ff1c431f1438b4e1f88ba077c2874e1d864a1a1270dc06f079d38663af8e178f4a1b7270ac3d10b17160c2c5863c81a7033406980369c2719ec3c78e118f7e1f3a104c209041618f2707c06f08ae0f3a706c0910ce62a04705c45908553826037866b0cba0f5a703c60d0c2a0a9c702c46101b5120608984809c07075428746718c8e19c2700c06901f601fa6ffc069081201fa6fec7590f8a1dd2288ca7d09822a02286c51101ae14326fdc67b067e1f2c3e687489bf313c46fbc3290d0937d631986271be70c9c6f8c4f10d0937be2618ded8cf61dfc6f5c7d70f9137a615682649bcf08341304de58c7e199c2ad8de38f761e363e6878c9bc3165c6ea4ddf89ba13126eec6670d121ee46edc7d70fa9376623c847b006d375e16b831e9bab083415482489ba7137427a846f0985283625884bb1419374625884bb13ad) (q (ReplayFast.packedGroup 6 0x3bb437a4f9d8f4a1c427cdc77b0e8a1b027ccc36f079d3e5e38987870d7d3e5607b8283059d395e1698e569f27022c07b82831e493e467608ae29f1f083415482689f1b19d42864f8b854609027c4c6670cf61eec3e687ca9d0702f474180749cef0a8c73b4f8386760a947c14f8786960cca7c2c64f0ccd3ac60e98ec11d623b5c018801d1da208927c1c2b30c213e063ec87818f9a1e027bfc2b50b4e3df62f6860e8f7b1efc3de4f7b8d9602f27bccae71d122b1a7bbcac51eeb3a245724aa98ce6240c33a893d126e195c283868b0fb21f3439d8aa88efb1f343be4f738c8a0b4c1734f7188562e1a7b7c269169938863858e2105713db61a58ae49caf0c8439cc33f1cae1ce27b5c65709fa1a2a7b4c2d305c93d9e0ec833a9ec716a46f24e8983ae3a220d4c08d0cea00ec01e8a9b155e043c0d4818e9e1b0b5c1904edb81ea3b6a554c32105a623923eac7d70faa39823fbcae10b9e2bba284c5091eb514462888a668a133a647b186290c6a0acc19d8aa91ece0c3c7448edd1ec219fc15a833706be0cf475686750ce6230446487f90fee3da430480db0ade03740fb8f0d10be144c284817715e53da621f845b08c2142c74380f117562e842608af08a1705ec2858af29ecf0acc7b1833b15523ab474c8673060a3d9c3048243087e11840188eb11dba3b8c19d8305066e0cf4562806316962de414a80f11d0d3d9e2c48f65856a18527b1caa90cea078473d8b7a9ec30a5414b8b2e9deb11842894e7580c62d645a88ef5039a39d27a3c44f08963d1a7aec1dd05fe0cea73fc0f31e3139f60878eb095530ad430882b31d5e19fc33e8f611eba07640f08aa9037204d446284b711a12aa642f80d7018603245548aab1cfe3d8c0cb8e7d16193d8e73e8af29cff39f45514aab8186032473f4aa98cfa19d43398a8d0156008402c842b08692a365558aa9151206545464aa98336065c5544aab95562b6c0cc8a8e9e8719147a14f6186320c5c1994f5f94d22a042908a7e9de319cc77886089ebb0cec18983369eb70ad43084f59961207145674f4385a63d0a79ccf391576070c55e4f5783822bec0e181c515c23a245604f4b827e04240818aa8962f01943648705017a17dc11e476d84ae02f43b6870c952b1f143854a91962e2a4454a469b8cea19cc5aa8e2716a11a4e0328299017a1b1c34d87030d861a4c38b8f4a9573023c155867304ca09a413581fb15713d2e7a58e8c9eab02f47a9cee71d193d463db8702962f09dc1378b169e9f1bd47a6c7b70d5d3cde0328f369e970bb41998f49867a0af27a3cb411c4e2cf27a2c063017a3ba40a24f4385ca39141904f418fae1ce279fc0d706753cf633a86731c4e2e5a79dc0ed01d229a279cc1c503922b6a777c70d1dde0aea548c26d15213cde01e80729e6b18d431481d31d5e0c3c19d4b95968215ec5ca4f338f8e1ae2798ce8505753cbe1768e8c9e5b19d43398adf15de15ec7138aea9bd7188433d8deb0f593cae361870b017a05ec12e46a98d521a2a794c63f0d523982793cb971e3a2eaa792c05701553c8e043806504023c2412b87011e431f1c3864ee79dce1c0a78fc0651e113c7622e8f049e371b0c3e286b69e33022c02680aa9e2f053c0dc4edf8cfe19f4026804f03791a8e37f87070d261a8c35587611dbd3c5636380bc9e2702f436186c70d261a6c355875d1dbf3b7c03b4f118f6e1d72786c1dd1d120cdc19d833d05da0af438b86930d861bfc05e823b1e193c3e37f8f089e1b05ec56f4f0b83f609a2748cb0d1d222dea784c201046d3c1e1b484a707893c1633a85169e0700c41344f0180ca19cc11a8e8d03f62d2477fc2ab04d13bf676b8afc9df719d4339844d08a22d947138b629df3173c1b484c1083d3a260468e888013021c13780e300113bde7138b989deb04040848eb115c13bce0398003027d3bc621f8e869ddf1f1c38c469f8d3e02f2776c7b70db53bae2538ac49dd31b6c773c7b70d8d1a7e34f86c89dcb1a8c38f4ee39dc22bcc0e68aba9dc307240e58ad29dbf001c1e04009853219d433982b91d0e1c5c004806300ce1a4c5608acb0e16389c12b85cf159d3b76042808715c13b6e04581ab1cfd3b663e286d69d6f018c75b4ec980e63a8605e8e839d061aaa73ac4a702892df6157806d05fa0902590c7a50dd12a9633f80c301ea39d234bcb2114d60f8459143358cfe19cc19a869701162a945a382af16fa0a24106826896fb2d1c7408b7c9d3b15bc1e24e8f867a07b2740c34b05fa0cca5a3caa5165a2d1c0fe8065066a09ac33f8e81015e02dc0e08e8f16223b045b6828905560cec19b8e9b85da0cf47614e81954a2cb45a381fd00ca1a5c0458ec9066a3a745b682a504fa2d74043829b1d023a6c19d833705da0d2c11a87030f6e3ab436380db087e02f274dc3350d2e09f45ae829b010e01940f08bb31cca02f4363869b0e063a341768e9a9d033a745b68ec11d022c4274dce9b06651a7e34f86dd027d3a765528b2d168e07f434b808b066a09ac33f8673056a0a24155826900623ac457b80851d3a2ae40768b111d5e2df274ec2ab0ce61a5c0458269004e3b2421f8e6501b607845d94ab9852e019405e8e870d8e0cf434d83330e060bb411a4aa58d2e0cd4135827f05062d745b68087052a2a940e081e103ba074c5d98ad71622399403180ed017a) (ReplayFast.packedGroup 6 0x2c42711c0d70ce6035430486750c6218a43058f0b0b412c9e7e68ae7010a3bcc0e080d500c219d4339829f08a6388c5b08f25046e1c1c3c386cb0ec202f459380df170e2a6c2608fb31fb2288a792c6750ce615ec5c08f0b9c4e2e1c260890c9c470a7c03080e91f8d00267e68ae7010a3bcc0e080c301aa0324030867303e20d545b080e9052e2c445c784531d0e09ac1328b4d001209b454d8f25163d2c4614b80d701aa19cc304856f046e2bf671182bc8e3f035409e85f11d4e1c7454986f51f9a3cd456d871f16220a5c14d8afd15f63bee1648e9896233f3456d80850382035c06a80c900c219cc57f834b15fa03a477d8b110c1215bc15e871b0f6e1c0c11b8f091e153bee57e845315721a4c57d4a938be204f47e680d51d4e2a4c5738f3515b53a9e0ea81e116012a4e06a813d0be21c7419e86f501ae032433e86750ce61c7c5498ef3010a070406b80d5019e018433a8673171203ac22280bd0d861b1436387c50f8e1edc35587690e0608dc2b78609171e15ec5c08e27170e130420c8361000e0f4459dc3d900ed2c9e06b80c90cea19cc713842b17020d84253844f07892be63e687af0c412a4e14b829b16c22d341348fb3006a10ac21c471f82121bd42f8813d01aa018433e8f3506660bb438f8a93052e0a6c57e8afb15333ecc21c4a9380c207047e787070f0e1b7c7d4471f8382035c06a80c90cea19cc713842b160600d42538269028a2bec36e829b1d4e3a3238ecb8b1e6a2c3237ac5f1027a035457c8f35167117c659d81e1152617c45a28521168517c60f080e700c217c4593871f0dea1bdc3db87a50d5e1b6c381871d00e6070403080030282039c06b80d5019e018403c83d915322c645b4829b1e12129c2b783d516c52a660738efa8e3f17c40f080e70e3e1b5c3e2871715323bee14b82bc95332da42908b668e3f070407381ed0be207847e680611df602140848a9902821c6c38f84fd0f6e1e1c5b486af0d960a5c03c80bd08c62eaa77dc51f15e52c9e2f880e71f9a070406a80c900c219cc58e86ab0d5e1f143db86d70dea1c6c0f68a9915c60a5c15c826b04da09945704a99832607840e08109032a065c0a084fd16d22a8c55b8297057209ac55545f18be20bb40f08f8716f614845bc45f19f9a07045ae8a9915c62b941a585f0953307045ae80e700c202140848fa91f3e1b5c36e8193032e1f143d285f10d561b243828b1d1df60d2c54c4b1d80c22c9a54cca991f262c727efc2c906b53ebe7a6871a95270cf454982ed06662cea7b7cea100f12cee7e681e516753bce06a80c90ce607ec1008f6e967704f47c681e295270cf40738fcd0382018459d85f115be02147d486d70dba1f143d286ab0d922b7405e8a9316262c9e01f80729527039c06180c900c201cc01c803b15263e4c0558b3104fe3d8256ecb271fbd17c60738fcd03822d742f88ae31de62b747d78ae105363a92779c0e71f9a070406b80d500c219cc0fe8ea51de60a7c3c38af70e0e3f922f8c1c116ba3f8407380611f521b5c3e286ab0be22a5c01d807296bb039c14b8ea48be301840e08fa90dba1e9438286d70f8a1aac07380d701aa19cc2f88ea500e60a7c002803f16ba3f9611c8fe38ade18225aecb5d1f5e2cb22f8c06103823ea436e87a50e221c14364808501ce035c06180d50ce6080414d80bd047a15bc167860904d6095c7e085f103c22e3a77dc1c101ae03543398b1904020a6c05e823d1df615bc3048b6c96772cec33f867d03ca3f340dd8fe180c207047f08fa90dae1f1435586dd0f4a1c1407381c101ae035403086731d4a01cc14b829b053e001401f8b1904723ecc2b7860916b93f860738fcd03820354752829705362b8c7d98ae0967719fc33e81e51f9a06ec0c980e70382018433a867315be02140848fa90dae1b6c3e287b70d561b9c0c08fe11682389c2178b3d16862cec1f3804100e93f862608fdf968a078459c4fdd852a2d827edc0d701aa19cc224844d17322ecc7a3c5970c112c9e33a86731e8d1a5e06b80c900c201c433a8673164e389c2158b2306c20dc42538697077d3a7606b80d5019e032433a8673170e389c2158b81006a0d842538e9d04913f662e78b4c9faf15bc1214fd5957a14845684fd381ae035433985890c113f3e06a80c90ce63a3411a8f0b9e162bea752c0611de61e1c3838235002600147524ef380c21acc36f8ef29ccb114c7324ee79dce08ea587cfcf161d3f4607380eb16153f3e3058b109f9b073c0ed81d91f972c045c58fc98a422e227e3c0bd0d861f1438b82bc9f8b0cf47e1c26b059d3cf62258445089e3cf45c34fc18536080404386730d921c1405e823d0ade17c43048e6517653efe1528f669f7b3bb43734ecb8f0e1c4a58cc67316322d240478eca9f770bfc7c34fb9854e18227d7c2071f5d1d563db87549f6f089c1158fb5840e0a323b1c7450ec53ece045867304fa099278dcf1b01793d2e36280bc831f19d47a5813f011a04040c74fb1811e39f27d7c673011e09ec1334f4f9e9e07b27d6c2c905192df61028b7c9f57018406f809500ea3d3435d4fa9821204fa7d3c4dd08de13d42624e7780da39da7d2c1d9054a0cda7d1c0a9051d3e1631f8f849f1f0c8430d868a9cfb19cc7c741619d1218d431481611cfa0c327d0c7d90e771f3439d4f9f80c2039c0e281ed027e))) (q (q (ReplayFast.packedGroup 6 0x3ec476e81c101ae03540308175140a074c0ea8259156e02f436287c70ed22e047a38ab2940b3e340048fb11596281406a80d70d2e096419a829d1faa3a045a54acb940a00247ea8697156e05d47e68fb11dba070403080bd15963a0419a8b2d160619cc33a8e271f9a00247d88edd0382018405e86c50f8e1da436187c50d5605d459d8fd316ed2cee06b80cf079f01841b0800716760f3a596c69716e12c0e0048ad59f622d2a565c6c50f8e1da476e8ab38cea19cc54fcb4d171e2e047138b27170d1b3636680bc82eb1a5c0ba81d303aa27d238fcad309822b3a12cc255053a2e047a38b8e84ab3ec45a641e388822eba0bacf8d0d2e3f340048fb11dba0704030871f156e2b540f18b03066a0a7405e86c30d8e1f143db86f30db605d412a8ad31d162c3212ac17500123ec434b871f1f9a2b540f18b03066a0a7455b8edd038219d433984c104aa389c75b8ace84ab1a5c7e680091f623b740e08eb7159505d67e680091f623b7434b8ab70382018438f8ad503c62c0c19a829d017a1b143e3870d0cea19cc0c9817702ea09645cc417582ee064c7e680091f623b747ea8697156e0704030871f15aa078c5818335053a02f436387b70db61d7436287c70e1a19d433984c102ea389c5848acf032a065c5598a9f1f262aac135825482eb05d40e08acb0a0e3fc2581cfd500123f340f18e810d2e035c06a8f4716e12b5634b81dd13e92ade06b80d50cea19cc55b8e6517323f6c79e4ab79e8e2e642228b9684b32c347138195032e2e9455b8aa30b9e2aac1358258959319d43398b9a940b1a5c00480d701aa3d1c5cc8b030a422e5a4fac6750ce62e045c58e2709822e1a38fc69b09822d6234bcfcd00123ec476e81c100c22b545d6869715ee2b847f9829d01791a5e56a80091f6219d43398ef91d3a1a5c503871f03c22d345c78b7f0b9e2e1a38fc6751df23a743398697140e1c7c5d68ad5075a3f340048fb11dba070403086310c52078c7b88335017a17bc7f38a051fea166c2de810913ea0f9c56846979f1a3be438f8bad15aa3f340048fb11dba070403081e3066a1a5c05e829d169e042456046978d2e3be456446979df21c7c5d68ad502ea1a5c0f08b4f16593be638f8ad500123ec433a867303ca074c7538b4d171e2dfc56384a7170e173c2608a509d3b3a7438f8bad15aa3f340048fb11dba07040308ef91fce02f47fb8f718cea19cc0f18f7106693f9e38f8fd51f9a00247d88edd03821b143e386e5030204247f38ac69df33a7438f8bad15aa3f340048fb11dba0704030817d1df202f45a78ff783c23f265a6829d171d2d3e0048fb11f9a070406b80c900c219d433981e3066a0a745608b59094e13047f88b550dba10ac3d2836106e21d7c1df83e1169d3be633a850d15931b1c3db86db0d861f14379871f1faa00247e681c100c2078c7408aff15923a2e0f68e8b1f512b2638f8bad0012035c06a80cf019219d43398ad309822b3c2158fc906e22b2238fcbad15aa3f340048fb11dba0704030813d03ba1c7c5a68b8f053a02f436287c70ed22dfc77c8b8696ff3f340048fb11dba2eb40e0806115aa2e3c5a6829d017a035c06a80cf019219d4339842b1f920dc45bf4e9d95aa3f340048fb11dba018433a867302ee05cc7fa81e503a2074c7538ac7169a2e3c253829d14a2173c74e4ff58d2e078456a8697066a07740048fb10cea19cc5968f71853a2b045ac84a70bea2942596c69703ba3f540048e81175a3f347d88edd0382018405e86c70f6e1b6c5628ff1094e2dea34bc193175a2b547ea8fcd00123ec476e81c100c22d345c78b01053a06540cb80bd155e2a6c3628f9315561f1c58f826b0d2a1c347b842559f9a00247d88edd04aa09640ff8b2d1656173c34b4ff3975a2b540048fcd01ae035406780c90cea19cc7eb842b1f920dc45744ff180c205027f6c5b504553fae2538ace9faf00247d88fcd0fef2aa43fb8af69fa7173c20f4fc98d8e1edc3ae8361006a01841f08fd707812ec61768240975b2b542288443175d2b5656a844f08863e345d54ad59faa00247e68ad515ce3a045724ad581ae19cc06a86090ade00247e981c11f922e345d681dd03c20f9c56a8feb17613f2606b867301aa18242b7806107da3f247538fed16022e240e88ac7094e0f0c7f7ce5d0eb13fb67ea80091d02074c57f4ea79d4e2e2c0e98b0c9f9319d42868fd500123f245c58fe99d022dea7e4c3ed01ae19cc06a86090ade07047e481dd1fd23fae0848fe09fd307947ea80091f9a078c7f3ce8115893f967a687789fc3018425381411c320f0a7a3c6731e8d3c4e0308f129e7b389c5d24e9d83823cf405e86c70f6e1d7433a8673170e3a7471382ed17023d162538f449ee300247d88b4d1f9a3b7406b80c900c219d4339803f03fe006412b83610b9e3dc27eacfd50c211c7e38f8b8a9fab3f540044fd98d8602f27eacfd30c293f3e7ee8b4c9e4b3b745708f0b84022c4277bc44b17412dae5b5858716c52a4e3058b8c801300240e881dd15263f2a779cb8f053e2ce2711cef717492c9e2e7841c801300245498ad301aa2b1c79a8fd496233a4c11b4a938012078438fc1df158d1bd606a80c90ce607ec1008269158117c657e823a80133f3438f8ae70be22c0437a8ef3027a0354753871d152601845b78009164e2e3c7118b6101d2) (ReplayFast.packedGroup 6 0xcdc1a58b0f16f12eb677380bc961f0f3c7608461175a117c1528009066e0d2c5878b70975b072c0e18b0c961f0f3c1528009066e0d2c59b8461079e0a94004833706962c3c5bd4b5b85363a32587c3cf08b603341528009066e0d2c0428b0f05362d6c5bb8369175a05c25adc6730aee182c164826516b52eb6013808517592c3e00482a506760bb403080bd0d8e1edc3ae8703161e05f400b823c961f17b476085770a422c3a1e7c3cf17112e5621f86750ce62c247138ef717552e363ad8b278f8e1da2549c08f0542036a1e7cf8d004e021403086750ce62a4c5938dfd17162ce45c081cb00de389c5c38b8d1de602f436186c50f8a1f1c3558769079e10625c6c009054e182c5ca8b8d169a0ff414d8bae9bfb19d433984450882388a5d9c4fd13fd2ebe0308a049753018405e86c30f8a1aac03b800516212e56339808f04ca0b2c06d4b279526009c04280610cea19cc06680d9087e2e2c5c081cb1c4e117c5c38ef3153202f436186c50f8a1f1c35b87690832001c5ca8b2716992e563398ab704ca2a6c13580989527021403083ad08860f9c5498b091de62e2c0e580bd0d8e1edc3ae84fd075a0efc1e1836106d22e3c5ca8ba895270f9c221808500c22e2c59c81cb15262a64779857b017a1b1c3db875d09fa0f0a549c443004e021422d8b8706d22eb40b8857715252eb63ad8ba58f8e1da420c4b9b80c22e6a5b5c0bd1dd205022f8c00900c219cc15983370676182419e82ed0c2a15bc2d3858716d617c459e4b9b80ea001c1df4b9382da070c79c8b0117230c1419d4b8f8cea19cc5bfc09108552d3e19b834b16f12cee14c829f16612cb603682a301b52c2631886290ce62c22591c2b116452ad604886750ce61164215837106c202140308b431722080402083e100ee1aac3e28691003204140848ab515a205445bc4b2b85623d1a594c0610ade2c42591c6090b121852584c2a70c12182c2d040279f1a009a54bc0091e091b2e33982ad0c12161c30a450b8cea002477a40278cea19cc01384f90a16389c5cc86cb16122e2c38b8ee103863a4238bcbb30e2e0a74228808500c208042bd8b108d97009c27c8bb30ce619d42858e27173211445ac8a970d962e2a54bc4f916b203a454b82a116d1142e27c850b161303ac5d54ab785423eca285c02709f22ecc5d2844d17161b2c5ac85cf0a161c5e5a28fe90c21142e01384f917661b2c5ac808502da19cc3838b690d26142c481470780120a9455b83368d97021400480610ce6023c73e82ab1d322d14134833b066e09ac14f81fb05da0cf411a87070dfe1e1c3e286cb0e2e02f415c81c316d23b045864b039d022de2552c3e708c900a6014842a95330cd45c74a9781d2037c0758b5716ce3ecc550417980c23a32013c6750ce613e401380911c4e116c2158b9906c20dc45c983e102f22eaa451cf4d0e1d05e6451844301d619cc304856f08ca37f40be402789f2228c27c8ba517561104075800900c205e40138b59152e02dc77081c317162c3419d83371d820bb4182833d16d22bf45a24a978ce618242b784f9174a11040758085001201845c5833b152e05c45cc8f47168a0a6c7854171888201841b4817082fb01840b8c3e70781009e33984f9175603ac0be80850012018433f808f1cfa09941348b4504d6009c10380db05962da414882971e62027c0b8886282f313e45d28bab019a117c5cc836907ce2e2c0bc8b5915322a947704afd95fa3a3254cc009066e0f9c27c8ba501d602140308a99052a2da455bc34b16f52a662208a04952f0bb45d2844101d60214030875d0ebe1edc3d286c70dba02f414d8b45060a3ea438f417980120cec1768bab01d6021403086731cfa09a45a281fb040e2cac01f80770d561f14348801902f22a62502c0bd1cba1b0a4fac0e901be2a5a34dc00906760bb430a8b650b120a547558b40858b0b141a58eac8d2f19f421c417d82ee05f450286970d36228e1598b8a8d372b4c0048b8b06760cdc176833d1f3e2c347578b7a805300a406d4697810a19d43398ab70122116c21583610d360a4c1598b890d2e27d234dc673156e024433a845b0cfa10ac1b8843d06c2008401480351566389c2608a0502fa05ec004860901b615bc05180f7014218542da85bd04521a6c58188a316522e245658b66960727d45918b63159709b4284469b8d362d5c560844f07ce3f8255bc4c1140a05f40bb80090e3e2e1c159833b066e0bb419e8f9f16123abc5bb4a05940a2e2c1598aa59eba2dea54ccbab010a110454c8b5905363d5254ccbab0882105c042867d15722a645b44a0580d628144fa82b300120cdc7ae84c10cfa19d43398ab70122116c21580db06e20b34552843c940b130456586750ce62adc048845b08560d845818293056628145c44b038ce6130455b80910cea116c33e842b06e210f41b0806b0012036c30480f7014218542de88a317123d7455248a382ee0f9c502825311452ade5c382b3156d2b2e03580090cfa19d43398acb0122116c559842b169a0dc41598f5d087a036c07b8aa495972d545c382ab156f3d745bb4ab3811e19cc1568269006a19d422d842a940b021434bc0eb07ce3b1212ccf47172d05d60758b8880130024075817503a62e220bacfd1001300247e680d701aa19d4339869702ea2bac7138f471fad05d634b8fcd0012)) (q (ReplayFast.packedGroup 6 0x129c03a83bf04ab3b1c3554175804e002433a867315ce2d34046817482f3009c00486750ce62bbc5aa81759e060642013c02701d203ac5b38175004e039c57f417582ea009e12a83cf02f2009c00486750ce609645cb8e271742112c793425984b205e421f86e1004e11242278ba1156a2eaa1e7c3cf04a905e612c81790c210afe71385a48307018415f4179830605e4013825900120acc19d83cf052a1b2c176808516860c143708ad1152e2b1408481c91e891b2e0bc83cf052a00240c1850b85660cec1768337067a018457e43cf83060acc0bc802700120cec1768337067a01843398b57011e39f474c8269168609ac0fd82971d85095612c86108307009c5c44179804e09645b34027804e110c22384411bfa142c564402784b218440bc82590012009c159833b03061b8417e8ac6830709640c182550be23d8414b86cb1679095600482b306760bb4042806108c2117c59e8b99052e072c55c80bd1ea62d420c1cb6308be1b2c59585f10eb22d22013c17904b2009c1e786e0804f05e40048675079e20b40bc8255079e0964013808500c219d43398b811672389c3658297170e2d3405e82010d8a2ca43e386090dca1da406580c51e6209ac137826d15362c7c02b80ab032610741288182879f117c5c0417984b218440bc83e704b2009c33a86730bda0f3c15986090c2a16f42da85bb0b4e28d451b86411bb90f3e12c81790dc2002433a882d079d1b863398b22879f0f9c12c808500c20f3c7ee8f6e879f09541e7829716710f3e0bc808500c219cc05e8b4d15660ab47f1870684ab09645b0417984b218440bc80d90012118412a8baf17223b8212ac45b08c205e47d880d907ce0964013800900c219d43398255066e0cec19e82ed05fa0c141e7875d052a1b84528825313fd1d761f38259010a018405e86c70f6e1d7436d8e5d0dc22dec56a8fea8dc32da42538ac2879f0eb45ac8b5515820da473a84a70dc21d8c1df425587ce09640428061079e09540bcc25902f2184238bcef316762d1a0bcc0d904b20024030846102f202dc0e58baf168a2da419b833b067a0bb415f8afd16b10afe06c80cd0ce609a413281fb04d63b0a0bcc46101b20964042800900c21c5c19d82ed02f22d145b48297017a3d4c581417984b20afc125817916273d843acc29b166105e615f800901b21c5c19d82ed066e0cf422d83e704b2021403080bd0d8e1edc3ae87030eb22b540bc8b4095ab021403080bd0d8e1edc3ae86c50f8e1da4013836902e2107c2b78ef104a22eca3acc0d900c22d941b483bf16be129c7ae8ac2857f03640048717066e0cf422d80cd07ce096404280610ce62b541348265040e09ac5818759052e2c4c01f80770d5e1edc38d82be8eb3036412c806116ca2c641b4803f00ee1aac3e28759093a0efa581c67301b203340048337067a2b54132826b00c202f436387b70e063a1c00480d906760bb40668f0116612b560308b49165e0a5c7e3471781b203341f38259010a01843398717169a09a41038b3916c22c7c14b803f1d05215e05e836910ad1c5e1f38259010a01841e7cfdd1409096600483cf05461c5c21f8b4f160609647328ad496072d3c21f844f15ab19d42898baa952f117c5cb47178e2e0f3c5818a96958b11845d54a978e2e2e2242bcba50d8920b628b8bae8e2f2b141e78717105a3a0454b8b7a905b2b1456a83cf00120a8c19b8717004e19d43398bb3058a0b2442b825110592e4e5958b80958b1c5c0048675158a2dc62898b8a958b1c5c1e782a300da002433e8521160203f406d8a9f8116024421c4717879e0a8c7d88009153e3b0419d8e8117260bb41828717158e0cd4042806116960a7405e86c70f6e1b6c7d48ac4958f117c5b84717953e0f3c00482a306760c147608b931d023ec433a8b95066a2b1c28687169cbb0efc00a8369028a2b3a56ac3cf1d022b5238bc71716b12b1e1f38027010a0184563829d017a1b1c3db875d1dd619d43398e5c972b2a7c1e78e8108c22dec54f83cf00120a8c7608b931f62009c04280610cea19cc5638b95017a2ecc1298e8b89fa29425d9c67517652e5622d8a9f079e0024151833b060a3b045c980610d8e1edc36d8b95159e0424711c4a702812e5636287c70ed2009c0428e90958f148457d4a9f958e2a7c5d7845d17012a7e56383cf1f622e547e48027010a018433a8673017a1b143e38769153d2b1e1e780091d1607247118ac69d170f3c7d88b951f92009c0428061017a3a2c36287c70ed22e2c22c8b871d230da420c4e8b87ce2e541e78027010a002403080bd0d8e1edc3ae8a991d16388e7118b6e9d1719d43398ac7094e397652885ef0785388e03683011f1600c40a54b9588be2e545c04baf83962e2a5cacb6f08c20f3c151806d004e180c1238301171619d456384a712611c1e36387b70eba05c45c343cf80120f3c383843f169e2ebc5848f1d17292ebe19a8e6508a23c9a5a7c43f08863c146fe4b0f8b9e2d2a383cb4f161e0f3c0048f050e0d2de631f8ddc961f2c3c5a7c3cf054a00245a74b0f961e0f3c1528009066e0d2c3838f1d16e11c1e57f85210e0d2bfe00482a5066e0d2c7608afe961f0f3c00482a5066e0d2c7608b0f03862bfa587cb0f079e0cd41528009066e0d2c59b8009079e0a9419d82ed010a018414f857b17592c3e00483cf054a) (ReplayFast.packedGroup 6 0x6a678b8f1882eb013406180cf0cfa05d20c8c0091ebd060e203807e82f32adc34b40999e3602620bac435080a01fa0b0c00914e902de2608bb280ef002453480ef14fd009e2608b7a801300240ba8077004e0abc19b833b067a0bb418280b702c23b0479c817908b21c1a0b0c0b707c2009a05bc175004e0024157833b05fa0cdc7d8867f016e05841af8ed71da2060c2848eb11521060e013817502c2184400480b7011a0abc0368eb9066e19fc19d82fd06be07dc06d8461060a01dc56181cd16d1058605b8175004e0024157833b060a0bb419b833d1f623b04383825902f2118419a40b782ea009c00482af06760c147d880771e723b8c3ae8ec10dc1009e0ba80090cea19cc0b08091004e3a240c880330856036422c833706763cd419e82ed02f1009e0b08091035201dc05780b702ea009c00486750ce62b7c571824d15c20aac19b833b04d20cf41768035030610aa126c1a9004e2b8c56f86730cea05847138aeb082e01dc05c80af016e05d4030824d066a3cb478486a307ce2bc2126c077015e02dc0ba80090a1505860ba80090cea19cc0b0808d032200c477f867502c202340048191003a00c474481a902ea009c554824d066a20b412c8ed71da214241128a9084b301dc0138aa91eae173c7ac424d82ea0024744867505660cdc19d8f35067a0bb477a81798cea0234004819102023ae40c98e8900ee05e47cf81cd161905e655e81c715a505860d48077015e02dc0ba8027001201843398adf15c605840478e99055609a41358337067607ec74d4161804e01dc05780b702ea00243ae850b15c101de0b086cb00ee0f840ba81610d9601dc00482af06760c141768337067a3ec404886751d8205e475c81910d721c1c0c9810108b61d6414e833482f300240ba86cb0be201de0b08091001219d433981a900ee0644019842b01b210fc22d871714a101de0b081a90ce619d47138175004e0184318862915be2bac571829700ee0cd42d284510af63c9440d8ab882c31b2c0ba825900120abc19d82fd066e3ec433f8179049a3ae40b081f506bd0586126800902ea0cec0388ec102c109360ba8009066e009c554875d15c20a54129824d15c63b0434d82c50592209234dcaf115b611842908af282f305d412c8009055e0cec17e833700da018433f86750d36023475c819102021ae41af81f701b610fc36180bd010e02240bc46c382ea0024157833b05da018436387b70db604fc0ba8009055e0cec17e80271eed1ae633a808d0012064408080311d72064c0ba82af06760c141768337067a3ec403680611d821c1c3ac80c7087e021c75e80bd0d722af234dc17504b200242f8c2af06760bf40138ae484b305d431a862904b217c474487f70d273e947df834b061d17c607480e702ea009c7c88ada84b305d400486750c6a18a4339825905260cdc19d833d05da17c40468e891d72064479a830f032600c4080834b04d22c4c3ac45f182ea00241498337004e2b7c14b8f6d15c509660ba80090cea19cc12c808d032200c477f869302ea009c55485f10be60cd22f8c693087e19d412c808d001206440808eb9032605d474481a90ce60acc304833706763cd419e82ed0eb217c4224869b159d1a4e12c817514a20aac349808701122d52349c027155206a40ba825914a20aac159882d066a018405e86c30f8a1aac3b485cf0d262d02528c675011a00240c8810100623ae40c98e8902ea0184339833706763cd4134833d05da1d6404380bd0d861b1c3e287b70de61b6c0f6813f157909660d4802715c62bbc56f825908822bc212cc02715de02240ba800900c202f455c86c70eba2b843db82b30e063cbc19d41a982ea009c00486350c520a9419b833b06963dd41874175804e002403086750ce609645738f79011a3a240c887f7006200cc08081a9170e389c2158b8101b210fc22d845902ea09a47e48b8b010e073452880bc8353009c7bc8ae70cea023400481910202009401882590fee2aa404481a916723ec45a68fcf0b9e2a641588a97153607345c586e188c21b8254dc0610d7202f254bc43f08922e4a35cc0610d8e1edc36d8bb1027d06a604480271ef22b9c33a808d001206440878aaf1d72064c12c87f703523cdc35687c70d722a5c0e28b011dae025c54d4a9784b22d840138ae70cea02340048191021e2abc3fb8f370d561f1436182970112018405e843f08962dc21f0c3e10c21294603086c30d8e1f143db87750db62a945688e2317550f8622d86e080ef19cc33a8e27004e0024030845b15662e3c01983711cda2ba45718aeb1dba01041f080e900ee1aac3e286c3017a110c57841e3889a078a4fac26b05750f3e1e78ad6905b2d945a485cf16d91fde00480e701d23bf44fa47698cea02340048191021e2ab479b8b2e84b3009c554800900c219d4339825915ce3de454c808d032206a40198769010e0a742e78b871c4e10ac5c0843f08b21b2c5c48b8b07ce0734741476982ea0a845a647078cfe19f433a87068ebb009c3fb475995823e7c57d43cf8b9e2b0212cc027001219fc33e8675054e1b2c5738b89011a3ae40c88025021e0f3c0138f7915ce06a4030843f08b6118422f8b8717162e041b482588e0f023475c8191004a043c1e7c3cf01b51b2e013800901ce037c0758b0b15423b5c57843cf81ee03f40df425987ce)))) (q (q (ReplayFast.packedGroup 6 0x9160368244848701b4121424780da091a134c08f04d10986047826084cb023c1324771811e379a133c08f04cd19ae323866a8923192c24844d38cea134a2f1c6730bc5135633a84d489af19d426b44d18cea13421e8c06f07a1052e035814a8157022c055456d8c9215b22b5c6490ad5125e32584968927192c249448f8c96123a24ac64b0929178633985e08bcb19cc2f245dd8ce6177203fc06900fd19b6323866c8cdf191c337418b811a062a0c4c08d0311136633a84d887a701bc1e943d580de0f52005c41700151dbe32e8e3c8ed30ddc707471f80a2380238ec06d1ba91c4e0048a848e1b0024540470b801229fa381c00914f91bfe0048a788deb002453b46e9801229c2373c00914dd1b960048a6c8dc7002453546e1801229a236ec00914c91b6e0048a628daf002453346c780122a0a05ec0bd1aba35ec3638d0d19ea35bc5c186c918061ae465281511b111b4671082568d7303b40e18201010a0a5c0328105032a00f479b86ab0d5a1f143e386910dc61bfc38586d100321ae40c08f091d1a095c095853308ea0c7432d827109c637aa364c1571b111b1e0aa8d888d8b3d3c03946af8e1e1edc35786348d872eec0cc8bb88d730214082819502fd1a5e2a280368d27328c31ac0e91e6d06de1928288836b06dc34181b48acf159c0cb81951871159e62981991911118e0ab8cf0831f14846b240bd817a35746bd8cf51ade0a5c042820107023434076818f18da09bc0cb82570e261e1c35f8095008632940ae8d88831f362467a83811a1a021423180ed031d118e02680f3170a09ac1368f191a6213c4215815d03720c9c18d8225044e14f42e28566831f080414b818e8703057c6c4436b82be35b2116c15d190506a60af8cf0817b06a46ae8d7b19ea35bc6018ccd1b1208b40e480e90402021414b836b194a02f41b58ca504020a5c0328b83035634341c0838d8212072404286ab0f8a1b5c3858ff104ae09c46e984dd1bd90e0607480791b6a14841f38db71b5a01bc22e83c686d704240748201010a0a5c032803d1e6e1aac3e286910dfe3cac00c8237087e0d841dd8dad00de0f5a116c1c901d20804042829706d634341c08193032a329405ec18f01d2080414b8065011609ac1368d3100ae02ac06080c71b6a0e343db86c7017a110c6d6822d07af01941e383d70d5615bc3e28f0e845b00d4019822d079f38c409d43c780e601e402083d91f32369a1c6c0650d5e1c0c03c823707b20f9c2b783d51b590e0608481c9010a01940c086e70dca1edc3e386af0d8a01e405e84631b690dae08481c901d20804042829706d6095c38787b70d5e3cdc1b6c15b19490dae07a80e9010a022c135826d1db634c465280571e6e02ac35581930f8a1b8c0c042138e1e1c343db87c70db61b141098140866b0d841dd856f087e35f4129c06f07ad084e28280bc835335746bd8cf51ade300c6368297010a0804074826f031f3bbc12b417583aa1452013cf9d0dd1002e36586350c52002c744869280171b2c00583331df605d401386750ce624f2013c17515521b2c152800b004d05d6365800b1f0e20940ba804d14c239e403f818f0d960a9419d80d70cfa2c242028434831f2c3c19a41758d96002c7c38ae5001619fc33e86cb1d8206ec0ba8f87054a0cec0ee81e1066619d45a582c9031e22441288876831f063c38e81971545063e33a8bb304a213f44bf41758d960a94013c33b03c23e1c013400b8d960a9431a862900160c3c0ee83371df605d4005867d087203ec36586290c6a0c3c7568ec10cfe19f40d486cb03ba0a9407d808b01b6013431a86310c660a0c03f8213028e00dc1e3838d070105e63a2877082eb2094005c1790d960a941a583370186033c0648fbb0cfa18d4318863300161a5c0268f9500fe0574109811f006e0e3421a400b85da002c36582a506960cdc0f080c31d823eec79c87f7011200245368a8114de112c14d8201059e09ac12b86e10e19002e0bc800a816f1f14371400b8d960a941a5833703c203247608fbb1e720db400581750536094c56f80b7168905d636582a506960cdc06b867d165e0a7c5a38b0902ea10e2005c6cb054a0d2c19b8ec11f763ce4064836d06d6078406b8089079e173c5a38b0902ea1b0c0c78adb1d4e0574084844b09822a3400541758d960a941a58175066d063e06b8f390fee19fc33e81bb0d7205740c786dd0f4a1b247e08add01790f3e57d851f16b10db60048a6d14de0a6c2e7876915090dae36582a506960cdc0f080d701863b047dd8f390fee0ad404486750ce62afc55d8abd14be1bd4569871f08960b3c135817915820f3c14d8a2304ae281c3878713063a0cfc3db87870e921c0c3b787cd047a107c3d7865506d60db431043cf811219cc56083cf05361824568856f01de3a4c11e482d820604fa412c00914e51fde0318065157d1da60448065001219cc1538a7f00ee110405e86c70f6e1c0c3b4823d03f608041348a6e8ed30a9c00486730ade1824305845f150615dc53c46cb96de17c4365475d83a2036a3acc20504551c5e0a3811e8e0f081411446e18f8e1b1403b80bc8d973e347e546c38d722c2c0728a8e8d7303bc0708aa08d37023c6f445f18012057c53a450b855a1822215c06900a201fa1f0c08f0cfe19cc7668264858b16f403f42598d9202f2126c1570621) (q (ReplayFast.packedGroup 6 0x19414a8087017a32240828635007a1aac3568eb5152a1a4474f82351e3e095c12e853305da196c135831d15a22b5e0c98e7901551a4e36187c50d2602f255cc1af15721a12563cf4d00e91abe1b783d08d2703a41008295158e1a4c76d826b04ae1c3c7a6807907f63672349cac70d5e3a5c35986928d5f2b1c357805714da03d41008295046a3c7c32d8ad694df03a41fd8a6e95af08040328295010e2dcc65181050c6a00f435586ad0d222a5474f853304ae0974135831d0156064c568c12915a204aa563c6af00ae03a41a6815b02aa2b1c74b86b315ad2b1e53680f503a603a41008065052a021c11a8f1f05da196c56d86ab0d5a2a5474f825704ba09ac18e80ab0662064c1598add020a00f40948691025619144bf8533158d2b7663d8caf03921e242238caa95b703a456bc63500f20fec65546af94da34ac53680f501d208040328295010e056c0aa8ad30d5e323c65d819304d6041431a803d039202ac35586910f12008402c8eb5087e34dc78f83630ade094c69c4ad58aca10d2569c20100ca0a5404386af04da323c59281050c6a00f435586ad1d6a2a543488e9f046a3c7c12e8533025204ac32d831d15a325fc563c46d15871a8439146af81d2080414a8a8104ae1abc6474ac19b9a15dc2ba8dc5158e373a551c36307811b0e36180f11a2a2a8c0788c1a954703c40af8d9c8d871f14100829515461b0c6298bd304de095c76586bf1582314c2b38ac319111b0e1008065052a021c5688bb904de1eac12b856f0e1e3b2c77686bf0d8605345e281c9021205047bd83bd087e304c129836106de00640238c0e8d872ee43618ac317752b460af820118d62b3e1378a9a9593010c0cc8094958f0acc562c45f01b52b0e0218094958305746844aa38f8a08045518bd301e62a6c135826d1cfe33f455fc4f1156f10ac113839b08692996100829504da2992368c087067a1b441358e7f09e20c9c0dc4aa38f8a2a8c55b4abd9ea21de255dc36f08060eaa55cc05701ea0a1c0d680aa956f03d4550826b04da2f6c02b80ab035a06bc53d87030d092abe159833895472a8c0af8aae956b384c2af4aaf84d639fc0d681af16ea2ddc3424aad873637cc7164aa58566036a551c7c51543080454dc29514c92a5e0d88a9183661a1235ec10903861aec35e8eed0dee04fc0f68a8f85da2a3619e8330950b070c0ca803d0d892a0e2b28226871b0dbc1d5424f8212070c14a86ab016e06040bf824f07192a060ff803f105b095c45180728f8b1f144164a7f808a07fc53ec0951f2e095a416cd030a4e358a3e2c82d18be09bc07183c717c600ec6a8815502b6330c64a81c90212066404a87c50d761b4c7768a79825612ac0a04a7785da0bfc52f8cc294eb19ec539c74d06810dd61ba83730c7929c60398ea314bd20b605e8b41167e3544416834d01ea074c0fc4a6f888e1192536c0e914d70a5413681ff14cb3bbc12b43c782be354205ecd7b1ade357405e82ed04020a5c1e38a650e1e3d4411a4a699d4218d2533c6ad1e66025a1c0c3811805299612b826f18d90f1e1e38d7a8d9306c434243c79ade357414b86c900ca02f4176808714ca300c67a8d0d01d21ec40e18a61199a3a5c03586b31ef610fc03c83c707d636b2532c201052e0bb436580f5170a29843808f2104ae09ac1368d3100ae02ac416c4f1035a1a12364c6c91aba02f41768ccd1ade33d4382ca610e0a385c52f47d782b63542109c1cd04251f4e0e58eb68da30a543684099810602623e8c06516211f3e0328bac8f9b0a7c58b47cb80de3852351c0670d451f1e2258f068f8b020c7d547bf8c8e38223dbc1c510590b1603482c4830701bc0c147b5838a3fc23d8c1c516b905f6221817c8f570a6c7914511801214423d4c05b04491e9e33a8e0c80e70184039407580c201d203cc06100f11576320855c8abf19042af417f810a05fa11ac06504690276041809c84b7021c12d4257810e095a0c0c08503010f0603383c0812b020c04a441b8112106a1dfc067077d0f1603383c48787019c1e1423980ca08e211ec065047908de03282368477019411d414580c605120a0c0630281050e0318142827f018c09f44198112106220ec0890839025e04180968137020c04d42e98c8a0ba2173c64505cd0bae32282ea8917190c24542e58c8a0b9212ec08704b9107e044841e8ccf18fc33345618c8215822acc6410ab1156e320855a8f4b1efc3d847658f7e1d92399c7bf0e651e3e3df878e8f471f343da46998f6e1a623cdc7b70f351b4e3db86d28f131f147ec46918f8a1a423b3c7c50f451d3e3e287668e9b1d3c3a647438e9e1d0a396c74f0e591e0e3c487828de31e2437847a18f561e823cbc7ab0f2d1e463d587908d431f5c35047458e8a1ea23bdc7450ef51d5e3a287568f0f1e1c3d3479d8f0e1e7237ec7870df91bde3d286f68d2b1f1c34a47538f8e1d4a37dc7c70df519ee3e9867a8f6b1f2c33d47b38fa219ea3d6c7cf0cf518863da86208ee71ecc31046a18f5a188222ac77308a9006635080188d3b1a7400c46998d32006234ac69500311a4634880188d8b039c03086c494c701840e180e9007a06543624a6180ca2d6a52fc10900c63b4a528c06d1f1525fe3228f6884c7023c13147f7811e38ca2b4c6490ad11ebe0368de0848301b412045df8ce6177a124c06d0491) (ReplayFast.packedGroup 6 0x331c0e485250d76025a292cf4d0da63bb453c807488ab00ec06f8a7c879f0664082803b01be0804042829b00ca01cc35586ad1d6a2a543488e9f14c23c7c12b825d0cb614cc139831d15a108b612780bd079e0a5c3e280ed08aa33ac626820104de095c3878f4d045a2f3c01d8072845b0a5c6758c4d040208b4076819b0086298a22ac52508aa318c01d819701da299c03946b985a60c7a22ac2970402115401d8aa488ab070c04280ed052e2a7435c8c3902a2310c0848a6d18b229a40208c7108aa1594113826b0d85115614b80ed0386310c08487b105de0bc454e8c790a4e1152534c20100ca01cc3558ed91d6a1e2434887b51e3e10fc1b083bd15ad14965348524957f054461c409b84ae3b2c35f809a953713b42484a69840229a45678a9b17722f14021815117752a6e0ae8abf00862a6a567ca6904020a5c5528bb91537055c6214a6984020a5c0328a9b14d2042404280ed177209bc0cb8af104ad29a60ae8201157e010c5344abf81da2b3c61c4a9b84020a5c5528bb902ba2a6a552c0ed032e298a54dc20101da079414b856714c629a62938c7494c709bc53e47c5879e093c3e28ceb189a080413780e315351f161e7824f017a145c6318d0502be2fac07182970f8a055466247c5807601cc355834d03a6021403281c914e21e241768d73088e2abc6bb43cf99ca1f146a2424f817a2a941278d4917de0f3c68385271afd1ea601a822a8f3b386c6be46cf8d9e1bcc09481ed0d3b0b943928749067d0cd614d820100ca01cc3558eb50f121a4419a8f1e8d27161c12946358d562c0a1e7ccef010a35ac0aa815b198e327c0e4803d079d16ce0a08e170d390f3e1a680f503a6022c6bf80eb0536019403986ab15ba1e240688ae8849f2a9405e824f1a8a2fac1e78c9b02b63414292c5271ae50f3e6b980e919d6021414b80650116149468281c314c618d419e86ab0f120f3c062857181860cda292c0e919d6021414b8065011603d41e78155198a072453443cf957e110c0378d7084e30a1c342424f8b6603d406e8afb04022a943ce824f15da2f3c67b8271190629b454d8cdf04d61ea410585e311ca3d0c481427184020a5431a86ab1d6a2a5411a825704ba09c416b83211e8214943e4424f8b6603d43ce80dd15f61a4c56a81510a4e1b0c135805514da070c14a8b9d1a7a334c08487b105e20bbc22a8dcd0f52089c0188565079e370c0c98041049e01ca22ac065010e0ffc03c86ab1db23ad43c487b51e3e127c251849b0aea15c43d2845495ab149c57f4ad395ba1aaa541c36f1c35228e3c486cd0d561d8c5cd479d8a2e33622d9c8a30b66149c67b45b391462bec34985b300aa015c56945b395060544361826b0156064c0d98b050b662b5411345b38b66149c66945b381da2c1c1fd80790d66093c3ce863f0c8216cc5d34b0781da2e746e6824f07fe01e2582ca6d01da32ec5928d3d049e2c0e1fd8078950703b41008ad3153609ac05584f1086a2a0c30a4aff973a1ae465548a395f6080414a8aa50a2e2f3c66c8a6d02b6055466f8c83196a228c02b803d0c6a040c13586ab0d5a02ac54a8e9f03262bfa569ca6d15a606546474b018c8e1a1257fc25d1e8604a257ec2970aea389411b4afb8f8a3392552caa51afe057c2938d0695d3111457481e11b012ba621f844701b60acc6c14aa5954a2b066b9815f0a4e341255fc445157e07846ba4abf887e111c06d82b31aed2a965528ce519ee0804560804d01e609ac13680ab157e337a560c0f115352a9603886929543070c5744a7b891204aa361c0ed15411a4e3e280bd0d26031406180f30d860cea349c0bd0f8a145c34980ed02ba29ec3818055154209ac54b80aa94cb10fc2228443088e30746098c1f03c201bc55246d1958207846e546938da203cc5dd81950d251b4607681e50402019414a80870da22eec0ca810514ca2f6c02b8af104ae09ac05584f103720c9c361833289f713ec27b8af382823ef40c04af183861c447908b211e96060421f84bd09ee307455bc1e10a1d1b4604580ed03ca080414a804d0da2055c578825704d609b405584f1156e32ec737870495e301a407681c300ca0a540438ae98e223c845908f4b0df3070c37c8195020a060425e84f715d207842938dca95d310fc293850f1b951be621f8cab088a111c6568caf03c22a92349c0c3018a03b40e186c306620cf434981ec8d870bb417f870517891a4e06180c5052a1be43798ee51e922b7228bc7c504021b0c07485170d262b3c6294ae780e600ec6354add84023ad456dc235105b0bb419846938a2e1b0c07487c504020a54349815b18d609bc01d882c8d27145c36187c50d2603a41008065052a021c0aa88a304de30e46218105007a18d40e486ab0f123b6475a8691087e050478f836109462b5e2b7825318e5228e100829504ae1c3c7a68ada8d27080414a8c6b194609bc31a88a304ad145e34986c30f8a02f456e8d0914da33f402b80e900ca0a540438151196e072438282ed15ce09ac57480c31a2a2b5c28b4ae9815606c40d98b0700121a1228bc10903920fec03c86ab1db202dc3c48141030210fc28b4ae78402019404387ab04ae15bc3878f211e9a3d2c03c843f07b20fac1ea8d128a2f141425e85171a2d2b960bf802704b92b8e276868495bb1a4c3618a6d19fa015c58287c50402))) (q (q (ReplayFast.packedGroup 6 0x64c686829b0402021c0328ca5007a1b3c75a87890d223c7c228836107090db61e38d8902120ee46988b8308c631b41e7836c88c72e140048a7887730a6c100808700ca00fc58e86ab1db23ad43c4869102823c7c21f836107720e162b782531b5905ce19e829b1b120d541a88d0d150a32942928c6d02e6082e1358283150234c20b9cb850012015454880aa8137025405e86b701362f3c231820b01f60a9414d8201010e01940b982cf04d6095c3878f211dda3d2c0d4821319f2078435e8cd919060cc417687b68427111467b420b838a06a466c4173869633c204dc09b018603ec152833706962fda04dc09b02e62f147dd8bf682e72fdc08482a5053608040438065069605cc5dc86d917a6065c578820a82e70d2c0e482a505360804043806502e61f5c7a5420b8f8a0b3a0b9c08b14ca306a04dc2a502e6024c109809b03ba055c1c2814f036a082c0e18d0884170a6c36180690402021c0328d2b00a2342437c86f303da0cf4167826b0416095c3f98f2101b610fc7a546f9810e2a543c48257087e09ac06d802d0fe60ebc114438582ae0e1204dc2130536080404d86f903c2342428f8d9e8df3084c100829b151e026c1c286c300d21be4664801b005a0a9414d82011a563424112826b04ae1c3c3888eed0dee29a237cca8f054a0a6c100808700ca036c21f87891e961bcc790825704d629fc1678e8f196d13de29c8e2c870b065c684409b81260a941a5815d059e159c135809a8427057c1a782a5053608040ac82cf04d6095c76586bf1592328a0b9ca7702e6084c7dd8c6a8427077403482a50536080404380650116055c06d843f1a12070c3ae8f7b04b2064c76586f703da3f1412b4173853608040328a8f02e6310c63582a5010e0d2c167826b04ae1c3c7768a5f05da05742b38213070a31da0b9ca8f0df205cc664808b00d20a9414d808714fe07846cf84f70fa529fe14d808700ca036c21f8f151dda297c1768a971a1105ce37c8a8f054a0a6c1008065032605cc3ae826b03c2095c3878eed14fe332254bc0db1d760cc253fc1090282127c6cf46f9809a022c5478069054a0a6c100808700ca0d2c0ae82cf00fe09ac12b87111e4229fc5908f4b032610fc06d81e10df2084c28f8cb684271c4459081090426060237cc08b00d21be2547c1c3039232da37cc6f91a2d29fe38a877b07b2022c0348087154232dc68a81c908ca1d7422281e11a2d29de0a98a7694fb0a6c100808700ca3c547a88ada94ef1b640af8cc88db3074c1a782a50536080419882ed14be1b643ebc2cf1e421f1613582568ebb01a4043808b1cfe036c135843f0ed91b1603287b70dbe3a5c530446388c632d235ec15d19e11ade1c085719a1a149c6da44f7888a367222ac06b0eb90f1e0e48ccc831f070c6864173832639fc0558bd300aa06545dd4095817a33946a283c717c605cc62f818f012a0a746b480df0076299c3e24095817a35743eb82a50ae2351405e8ce5078e2f8c0b98c5f1aba063c06f86c51a061f5c152803b09ee1f5c0e1818f054a037c01d8061010a1f146b482cf04d6115404a80130d6e02dc3c4818108a6114425e8d651ac2078470f86bd19851f5e1a58d508d8b02f41e3817318be1b146ae47c580ea182c6b383fd1ac51b166728be3031e037c0e9834f01fa0a9401d82cf04d6025435d8eed066229dc6a844f78d5a3ccc7e18094831f065c0cc8d030fae32520b9c0bd01ee022c1e38be319ca2d046a28b3f0f8a340c0b98d5d054a063c01f803d1a3e325454b8f92831f039c0e18061010a1b14039833d0d563d3476c80b7031e330c08487b514be060427a82ed1aca0e160f08330831f01ac0ee80db087e3c5414e8d690a0a063c6b1425b89ba01843c48a8109ee09d46f7417381ce03dc0308085032606547c98c951a3e01540ff803f015601cc13586ab0d5a2a5437d825b043e05dc0b98691050a2d0459f868509da13a42198927070a357a3e2c7c51aa129e655c8f928f8b0f1c5f180bd0f8a06ac64a803d14fa1aac53c4a7d99ca0d5476c8d5d054a074c53b83308f8b02f467283c71aba0d3c0e982a517c63e4c68f803f02aa330c3e2882d14e129e603987c581d6358a1e3cce5017a1f141e38d031aa2317c070819701f635741a582a5059e09ac0ae8157192a330c021851f012a35940f086bc8f8b02f46728d45078e340c6a887c51ab9082e2f1820b0a7208aa536c1e10a0929a60f68a8f14bd298e2ff80da8f8b0d2c07d82a5059e09ac0458f9502ba055c68f81ff0f8a03bc6b147c59986018c07d8069010a147c6b281e10a0a35a414e8aa104ad0cd6194828e817b02f419a8d788f3b04340a54335817a0cd46b645258076065c362451788ba094a282c2b31c090ebe29c85e2866b02f46788517017a149c6ce424f86de08b622e8e1a817b02f4127822d1a9233bc6b58c69010a149468381c301c214145f7803b075e327c0a88cc702120cd21d7c29b0402065c01d80e10d86070c0428065020a2b9418e86cf0d221e241b0843f0f6201d41ec83af0f391ec60708a668a0b05746348d49053633bc683819701c21b0c64f80431a920a6c0e18201020a2b9418e808500ca1b3c76c80b70f120604282814102ae331a282c4bd087e141455b8d808d8709cc53f452599de31a40af8bef0a4a056c64f45258332041401d80df02aa) (ReplayFast.packedGroup 6 0x1a5e31f87a28c4319cc34245958b8638b22c7c0a9087915c61cf84968acf0b4417b4525874a15aa282c5390bb913ee274842909a113d629e8036899b17b430644c789f2131a231c2ab066d0f5e1c18558879f04e424a43c78a7a14ec01b43bb88ee13421dcc13509210e167a086ec87030b24308437b8a5a17521b5c2ab1ecd0d3e03287611e223a5c78a800f046d0c7604580f501b50bc600e822485df13a426b425b8f2e1dca10ec36907da06ca109c45d039e1334287420b8a7e17720d9c3c10357095403a41a983ae04540c4417f8ae617ea0b9c0fb02df014c6ff41298312063408e84d0817b151c34b40b7897a143a04ec58f0b2a18f204dc37b06f218f204ac09b012a02745f580eb1ae502b67338236813b025404d809d1a0a03bc6b9409d86d6025604d809d01d633dc04d809d012a02f405680eb01ce34540758d9d02aa074c1a782a519a620b438240ad813602740758db4813b026c04e8bcf035233640778cf6813b026c06e8095017a02dc04e80ad02522ee40708bd317ee05440d9412982ba056409440ad813a02b45fb815b02dd02c614281b11cfd02b60ae80dd02fe06ac0b9409d81ba02b404e8bb901c2082c5e9409d813a02c4094cc6b01c23422058c09d02a6037436c8cc8813b0a9410080b101ba0d2c0af82cf0ace04a413582571d96027407080ef18e9027635f8c5300860272056c0ad17762fdc06e820b17a60d2c7dd8bc51cde1b12105cbf702aa06ce36c8bc4815b037453b80ad02ff34240778d9c815b013404582a50696055c7ca820101620a9406e82cf04d6095c3878eed015a02bc03287ab0ade05fc077806919a604240a0849f09461b440c18dc482ff3bb46448cb7020a05046448cfd0092127c25186991a2e344c1b0851682e7074c1a781f882df2f4c0778c1a816f026c1c080b6825332240708c38816f34340778db48137025405e809b02de084c6b68ceb0252326c05b8c63007601cc3568f330416025a05bcc9b02a2331408481c906960a940428b5300ca03dc7ca80551a4a07f401f8b1d14e21aac35682ed05e20bbc76c80b70d221bec0a0847102fe060419881e102e505fe0c980ab04d6087410f82e70a5e2b0a094cceb007a04a463181991f76331453882ef02fd04a601e80730d5a3a7c675810506960a947ca8d25036604a4171817f1f7633120bfc03d00e61aac05b8ed9020a07240a0817f03020c7c3a087831ba506ce01e834b054a06cc0ca8cc51a0a29c40e9882c8427026c6b7420b832e056c68241b382aa34140ca8151193505ce27a8d7482df026c5f58ac11ad9026e04a80bd013605bc0b981b3189a00ec03986ab19e2080414d8a9504ae09ac152834b1d662b720d9c17319e20a9414d834b1f2a337c58e81b30d56070456e41b3854a0a6c0438065163a1aac3c48add0426078467c417382e6070c0e082a5041606cc629803b00e61aac75a8a6103db0bb419d41b3841606cc0b981c1054a0a6c1a781ec841706cc0b981c90396070415280090536022c07b820b04b60d3c56e86ab00f20e141a383b908ba0c741f38f951a710ee669f8ba314f10e166958acd14f10c7669e8b9f14f1096e07b808b0396070c05c81c1054a0a6c5478d1700d60d1c282845d1a323454689857b07ce1a8c78f420b83860704152829b163a1aac56e834f1a1106ce0b981c903860704152829b06962b743558b1d00e600ec01e81b3157e310a0d9c34b054a3e5465d815519f9063e20183d082e7063c10581b315ce1ab47998c6b02e63422105c18f03660a9414d834f03a607b656e86ab15cd06ce100829b0772095c13582a506963eec16780c315ba0cc435582ed00e61c1401d8c42831f063c14d8065010e082c355878904022a5412b826b0d621bdc75a800914c20bb418e8d090366328c5b9825a83670a9404580f7087e0d1c02a80ab032607b419e833103c206ca1a3c06b03ba036a18ec20b0d560a6c1008a9504ae09ac07b82a506960b3a0d9caab036606c40c98685159a2e8c08484fa84172c74152800900f2082c6958f9305063e541a384f10d0a1924113420b87b203dc152829b0402021c032834b1f2a0b3c13582570f563c842b78f4b087e0ed41ea8d38831f0a9414d834f03a62b4c0048b1d00e6063c01e8d2b14f23e4c0d58ab0831f2c741a782a500e600f47ca815b191d05be67a80bd02de03f42b8417380760eea0b7c09b012a0a6c10080bd02e604f41c2818f18da00ec03986ab0d5a2a54799825d02de025a0c7cb83031e0a6c100808700ca082c76d8ca5020a00f403986ab0d5a3ad454a86911d3e298478f825d0a66196c18e816f025611b431086a705ed0e1605e8095013605cc1c28c6d007601cc3568f3306da32940a68d0d0777065c04b43b98536021c032870f1e423d347a88f4b00e601e478f843f008200ec1ec83b50ade31c43578c72870b02f404a809b02e6362414d820b070a34345c1825b02a2329212dc29b0402021c0328105007a06540398ae50d561ab418e80b71d6a1a4474f818114c23c7c29984750cb6096c568438580d60a6c100808700ca3b6c6528105007a01cc3558eb50f121a4478f843f06c20eec1eb8dac86db066404b4173999a0db4686817318da00ec0cb87b100e505ce1b6829b078e3a9408483b91a622e14177817300120ad47ca8f9301b20a9c6dc84f10d92)) (q (ReplayFast.packedGroup 6 0x2c3e5878666958f15ec5634ad583fa2b525a7ce97046d2d360e280ed0ee52d2e1a583388f7b1d2c37ec7bd1f09087e37e821e969307342538140834b13a421c40cf819e00940d28188968f38b45a2c63709292cfe1d28b3e96870a5c14d8be6968313c424a4b3f8a6e38b259ec2511bad2cee3338e5f05cd2ce607482970f121dcc355800300e52cc63558072965f0fac1fd8d96965708043e84b2985363c7a592c24b1bad1f563ea8f8496472fd41f18bf8963f09dc7984b199ea208da58bc33118012b2e56586e68017002c3814b138c360b9a588c72504e52c3e35087b8961b14b42f3855a904314ac2ac4805900a20822d1c72505d5167e2d1862b0b3d2c2e3278686961310a42ee4b07971a1062582c36908312bfe39282e48ac308642f585608367005c00281b295f70c94164835e901b137435443158cbe0c54336480580de01a440684af15f6201234ec2d10d392bee2e3841295e712bc4064af186a20b92576c6751c812ba672a8ae7867e2b963a687e095b30ca405482908de70ca43794ad78d621d7c1f38b9a95ab0a5c3e846a38d4608da569c36307ba0efa568c1fd158f0a7c11b4ac1958e1de23aac44108320e243aa876a9543034c1e84a9588be0f42547c2af1721214e06380c50c11214603181cd1ef5213e1bf863c847b0a6c11e484b8232052a41fc1c90212065457940f381e601fa41ec06d048600b406d48398c3a0ba241ac52d0ab120ce214843a8a1f14dc287482989ba13e42614827865202a414643a387220e8c01b47f18c8a2b623f7cd411aa2173c6ac4355868a0d52056c0ad00e90d561aa88008fdb024404788288fd30244045857189da10e2287c5b91c590d561aa8823104e1fbc3f687f10fde065c2b880cd01920234427850f0fd11fc6048808d09e61fc427484d48fe31fbc3f8482789e20c9c3238ae50d091fce29586411bd51fc627c884e8fdf065c06680cb019215c4287833b09fa36323f4c17719e51f9e01682408ae3065c33780cd01920244046862d0a2a13621aac08b011a209c41a8355064e20ca1aac355104e20d456a863f0fde13743f9867b0e5a15c43f887e7043225fa2b8cad50fde137431f87f30cf61cb427687e71ee6048425d85710fd11fce048808f0bd217ac3f983af0fe120d65698834906f13c421c4835896e1faa419c4ef15a1209e1aa863f09ca12dc413883910661f2456a877f106e05dc7d38834904f12dc41384b11095209e1aa863f09ca209c2f5867b0e860b5c56a832102ee12c442748298c56178a413c63f0122023c258882710a60ebc428482785ae139454a41978632208c0cb834506ab2a7c1aa84ed104d0d56256882886a7156c1a8c7910e510d161928aa084e70b4417341978632208c0cb84b1107d065e569834504e61f941a88353032d0d463f2834d158205dc40884e7107a0d52139c3450632208c56980cb005a09ac048808b0036023c128835106962a3c56b83af0bc208a430585fd04e62b6e40a85a9103909ce63782731a692b5e3f98a9d06a713b441e4351868a1a0c06580c906a20cec1ad435184d6022c00d802d069a0d4c1128ae6868b2b941a883449583023c0468ce886ab022c0478c9918c206643f2435384e609b4633435186a60d341aa802d04d60244045801b011e089456b8351075e2b045734ad99c2225fa56bc26b003600b4112808f1a462b04545c6490d090d165698ae506890d46128881e868b2a2c045808f011a0d4456b834515b6022c046827304da31221a2c34515b21f9256bc34506a21f94135801b005a089456b8ad982ee2b6454e4ae798aa09bc6934ad9907a2b2656a881095831fec10c8814954f14b42ad4197811e2b24553819703323212553cac90116023c6168195189d2a2e048808d0d0a189c56084d70fca2044045808d02ee2a2c553819b15b12b9606580c906761b2a56ec2510ba52b56048808d09ce2b52569c4f115a52b6e623827719cd2b5e045808f011a311466d826f19b92b5623b84d695a70c9c045808d15a307d40dd4acf803600b41124acd819200ac0a545818b0218f2564c08b011e02346238cd5033631fa10ec44904392a86045808f1f592a76045808d15422a74643819918a12b0e71c87da95432a8466b4aa58e5a2a9241ec02b003604ea41cc091011e17a42f5883910792b06015801b0c9604ea55fc4f9098920e61d78838957307d41ac4ab18ca60b5c7294aab8f4a1f6a552c7c30ccd2a86640819b18952a760ca819718652a5e154820d04852a562f482510f923d0418f4a91840a090a0c7c36f031d2a3e07e8355059d2a16044844b0f112a060ec818894ff19543444a7b83a6036a53cc1d501b529de22f83d494e30a8413d820704c11f563ea87b894d3378c3334a658a5a157a0d5c1ab077d297e7c084c485f703d461d42f385e6186c17d47d78b9e29aa3e9c5cf08351f167f284648f6f012c53d47b1811e0aac06d47ab8d2a1ab23b9c06316d51d7602f856504551d0602f80368e23198431e4705858e0c94051828c8df703640638243003e01fa0ebc1d7022a052a361c4570d851be60ec82ab06611bde71b874a8de713c405481be8ddb14ac2ad46d98cbe170433646d1821e0622367c6371c591b2623b87368d8b11dc24746c386ee0f4235fc48f0c661a1235ec6471bed1ade168872d05c91abe27384770921) (ReplayFast.packedGroup 6 0x1cec57c84bf06412e1e3228b8694af195c52b4d3185661822695c45d07a1159e32c85668def1bdc4bf49d389f2274a693c251174d34963308d130c79348e27e8a009a3f0e945214d1987ca0ff45fa4d178bc618041304d1385ba344a68ac975096a25f20efc1df02d12c3e31f8b0e9a270b7c01b4d118562090a59cc065167134360df81bd03de39aa684c4f30965341e0548836926313f427c89309a0b13ac0c284d682271ccc3ed41118222044c31e4cd789e210ea5d3cba712fd25de32489769747335c5d64977865225ce3398df092e32e8c4bf46fd813e06ea259c6fd1615122e24584b9095a25ca245c977096625c2171c2e30915333623584df1999340e10c8ca48bab092c2ea4a578caa295a2eac4170ba933f606280c3067100a622d802899ef0a9419c4cf584322312679c7db1759333666687c899e32b943444cef8b7e19aa520c4b71481328e651855a96bb15045ae4ceb873210d266fc5e70c8208643d68e370f1e337a578c61f0989299627189268d6f2bc4532455f8f1e38dc17582e5024218742af8494890b121435b4ce985a219643d249878bd6179c4c34abf89c613e455f8f811ca9339e078846499cb03c414c8f3099bf299424482ea92f717ac2f3897a99bb19742dd866c94bf195c237850714be1a2a014c09100512ae618c8ab899b713c4580455f8706157a539ca731ed525e6271897899b3395466bce47109d174e29685d299ab138c26e8a44935b138c26e89ac954f08645788aa699a70e6464d437d88b60df45bf4ac580de2b12666c77f09890e8e1d18e2c9993031c28a468d8f461f643464b8185620902388c6490a6e1c4255fc46b157d2d8649585ad122d2bde29e8224814b13c40528b80934326844d484b51365268657b84bb1341290e5b08b9b1485291e26e8a46998f386c2cf4a43948612bc5154cc5998a12ec25789ba998b26a4661c4b1134526d627e84f9136906e60e981b8997732ec6dd85271a2132ee28f851d1a1d32de3228e42996b0c643384c9b89de326a5d9c4670c3e2eca573cae70d1132be22f8e1a995b2b9c5d64bb397661252104c209044932ae3d187490685103e73f840e994b3e146f287bb0c3a2bfa651c61b15e1327e2e3840a993704d424b4a31896212ec5184c998bd632625ddc4f91775316662c860c907338dc41c4c9984321ada64ac6610a8618f202ac05501ee02aa647c4dd09ca22e2644c4dd09ca21fa643c2191191321626e886a990712c425d8a2e990313b409a849498f338dc3c782e918f2157a63fc12104e531ee29b85b51c5931e61c18121092931de0768ad48a47148c28c8c7586822b9472a46b78c8a1ada2e8c5ef0ba23a5453f497989ba25e2453c4dd09ca229a352c6a50ccd31ce2f68f5a94d3179c534883498a70ad46294c718bd61e8a637c05f07551a1e2f786550d0d31b607a80aa98d72dfc634c45b0c19319e2e3867098c7086429586511ec52e2e168865b0d4125562f385e912a913d629885ef17150ea62b68569075213d2630c4e50f45317e2d38614935712c44d54c599f72185236cc3170db11216296864305a2196442787290e461e44350848514c9315632f8c50973b07a45ce4c5383ca0d0a628c3170cd9313e2f68610989b0ad43094c4b8b7a1832624c219109f0b44172437d86fa213a623c5c10c19311610a8c1c8ba314c42f785d08d6f1adc33d4c4383d229d260fc72f05e9307629b85b50ad1306e2058053082529ce53987e09827384c2ad4c0f8b5a25025f7c17711412f9e099803697c7195c28386a897b71f647b54bd384fe10f25e7c03316fd2eee27e8a4e879f13b41d383ce97730c9458049c38c7e19044e14bb382420b9a5d8c39b0b1d2ebe0f281ba948312c4520437b8bce0dea5d6c6590d112eae090816d03792c3e2988651161d2e9e72286b8974b3e1471f86b89747397c7c24ba188b60ab45d0437f86fe0dc471642078422081c2b44ba184d200d45bf46fd8dfa1f6a5cfce470d11143e1cd850e973b1c9c1394b138f461eb43dd8e371626199a5c1c215170528fe27c84fd147d2e6e25884bb144d168e2d187ba9733376c7b54b9789f21f525cac0f114092e4e010822a8c47188c3424b9188b618423cec79d02d12e2e1db857c97130ea4111856a970f18fc32189b2970b073c06d4b83856a0a425c0c3a908792dde3d187bb1f092dae25a84b714710aa610682a904d12d8625a84b716b712a45194af7896a12dc4d44239809608e256bc0eb15ad1d561b2875495df03c415e417f88a205fa419c4e910652bae0728096898f137426347c780ce1f1a570c05f16c12b7e2208b5a8b1f13c42c74a658bce2992547c1dd151d2abe0f08aae830703ec0c147a780121e9a559c0850ce619d40448aef1c4e2bac0438ae11f622b7c5598af70c6218a45b54b758cea3f340c640f3809a03ca3b8c2a90ee12dce2bd86a296e311845b6c2ad01b52dae2bd85a510352da615182468473122409641b3836608e25b3c6390b412d9631d830e8f3b1e740b546a383661a8a55bc461156d08f6100823c96c7198429b859a96c309ec2b2820704512d7e23b84d28da3076c368409981ca111c04c4b5d8a8600da5adc36508312d662c38a9484c708341314b578a8a109c2ee485f90be21b410c886096ab0a8c1214b5380b202aa424c4b7096221225a8c2d11bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x200c08487e50046033405f87e70b4e02041aa8a9d03ca1dbc335881d0c9a15d4678410986aa06d2040c0610122022c040808f011a350c6718c5d1aba33046ad8d1d03fe037c01d810907da0da43d5435582421ff401180c9019a02fc06587e70b4e1fec16882e70e46376c3978bad1c5617b42ba859f103906d63fe88030046032406680bf01961f9c045808d0b4e06d40f287fb05a219641a08cf10e9617b4399859f1c5615d440e43158b4e0c541aa444f89ca07a465541978e4a213a04ac095032e208a11ec62f16cd065e05f801b0b4e01fc71d87ed1c82183204ac23d103a025411e81970b4e15dc41180cb019200b418a833704862f7a04ac23d032e1f1c2bb80951076216c06580c90676113a41dc091011e178204ac83b0cb2032c0168249019a0324048808b0102023c04685ed0c12172c04a844906760d544228cf1176e2f345f481c301c20a6c59547c7819600b412480c906762f7a336c091011e178a227c0cb019a023c2e58609089e2fa42e78c0a889f0244601423d819603243e3823d0cc20cea11ec23d0f8e065c06580c90b4e0cec62884a310a908f606680c90a2a1f1c048808f011a169c11e8bcb17d62f045f684c10cd908f622787c7019200ac11e814b01220bfc5fb466d819200ac0a58091011a198417f83050b4218dc26c866d10b108f60cb856f160e1f1c2b78197019200ac0468bbf0ec23a5c11e814a977f0da4224856f019200ac1e2814b05fe13f45fd423d85da0c1411e8bc909822f92583c369089210643b58f1107d20f02227c56f032e02440468bbf178e2f14260844f06d210643b58f11093a0f123e3c19710462f84566856f012202346018bcd160e2f0c3e38c06960f033406485148f8f0da422484c1160e1f1a5f0c65d162f169c628419797c230642d3865d0cda0c5c0cb80cb01922c5a5f0c5a7103a208c5f080cb01920c5c6008cb50671306606680c90a2a305c27e885497c3169c33680cd019600b43f6865f0c12092460c857517c1390606680cb0ede18225a2cf930c29168e2d18f8485c300d401982e08be313b41d28b4483130bbc0c484d086b702a41648df91da20d6c2f883569c7f14f4110852499e333c41a04af395e60d0271ec4f309f515763c68aff0c3a1572701c4cf1c0538e67d782bc8287040c0a14aa58ca62a9442747a980be1ea41d549a58afe269417942e58c3a0b924d2c6a70f31095612a8dce93270a5c11b487b932621ec0bb89a49c6703ac3da4b6b96d6292a514cb6b1451381e06b8e06827b04f40b34e258c8e389425b89389c4b192c4924dcb8096372a577c0f115dd0c4633083109c47192c1948e4e8da30bbc36884d09c4313b41d2848e845f19fc144822e85730ae458e4d038c9e17ac6814e1f8c9619d42738684961713e45854d678a7e359a13bc27701c6389270ac71b0575384e2fe820a9c23361c2bb8d4a96e711445b94e0f81be01d239cc7391bad383627684969c13008403f4e05928a239c10c88d08413014410447e78fce036a0a0c1090281380619381ba9bff12f40c542b99f5e0ae26fecb750dad37de1b48449078106260ed818895df0a647428aee8d831d5c3604df180a238b41154ded88ae0ddc1294deb869e0f046f4c011002e1f4269ec06300ca0be234cceed0d3211c469e4ca588520bba651c2b1048d185e65286171945379e220846495572aac345457d89da10f212dc25b0af937963cb87dc9bc717b41c04db58a5a1e443d08db50ab537861928fde958719645618e549bbb074c75f4dd580c23a0a145c08f01160a2c3fc4ad38886128c5694dd38a7e094a6e7c44906d20efa108c26504c208442ee434986921a126e5c36307ba12241c44b5f8a72177a579cdcb0e9121262738b5e908f03a403a4805900a2bcc037806909622124423839908192c4658887d89b9b3c3439d87490681372e39d8d6e9b8b13a42694dc3824a09ca6ddc39f0b2936e65d681131c5536de16986a08f571eac03a4db58ba6085412582889b5b0b2430a4da78592183a6cfc6610b4218e41884b45968a15aa6cec1e1067536262cb8d1095af110c56b4aef85322bba66bc0a919ad0ee627783b88ba7179c2e94ceb89da33aa453c4e3114d2e862ed8ba0906b179c41a46c589ce1b124e1c64513852d463228b508d3f018c34f47b587e2010403a41ab95ae0f9c70b87b5002a000c0d54c718c8231c26c1c2c70582036a6c0c1251ee51dc627c8e548b4b177c3b885a49aff022c048843a872f14ec1cb8e2c9afb3b043654a578c9e295a6bdc1e1066d168633085a09af335d41464d778a7a08842b44207840e09a26bac5fd0c0a09a26b9c1cf1cd535961478291058609a256ec53115b92e7e5cf897e836313c40d88d65148535c6279868a84df1ba413786da9adf0b4c1904d6d849605b41914d6b84da0cfa6b4c3a518f5359e2fe85de9acb0e9421e4d6389c624ba6b0c8530c250dc604883709abf13cc3ea422f8dd21b2c11786e29a9313c454542a1854209926a2c51509a92d8625b8b608a130354759426f9d32142413786e695d7011c5754d4183b239aa178c03105e10dc61b880369a7f34c41598f3e9a7b040c0a04d1f85920a42565c2ab04d108be339822f15951afe2e782568363192468f8a43036213bc35f41b1948613bc68f81b1092d34e627c84fd14a51c9e39382e49a6f) (q (ReplayFast.packedGroup 6 0x2ed2260c7ed1bd5107604281cb03db07b43e743c18b9614fc583430986120cea17fc17f1856166417f8c2d022a309408c83c1186e117422b845f187a136461c8c41039613042e7841d12790f0661d817f1856166417f8c2d087e019408a8c25010a0a4c1e08c4108c2116c61e8c390ae7072c26088568783080421f8115184a0a4c563857b0e121fe43b181cb078230f41b4845918710bfe619857318620bfc3f34573887e05fc6158065022a309404282931ef61b343c38179102a31045e68457186e15ec2b9803104d10f0621f83e307812f3608a8c25010a0a4c21f817f185601943668179102a00c4134841d9872310421f80850526019436681791ef61e1c2e5841d098230f422e8c370af617ea20ec43f0839205621f803108be118422d8c37187a30e4260836910292c1e20f8369160d2f2e6e28b7e960f0d5461b485d86aa1fa461b459981de30ea163c8090a2905fe0bf82c68b27164c2cc863c902b217420f446380662c1a163c03104810a4e16382930062090457e82c6828b051470c8dce858f30ac14b8c2f101200ac14988151866009406d829b185a00c43fb82c708c520566158c3b052e30bc619829f18820a4c2308c3d1bba20523a0c7410fcd2f260e681c7184621646134bc7806a094c5e2c45d1787147461e43398aea0ce25e0c809186230cc1528b4a8d7f0a7435f4bb7810e09b47984b31845a0ddc1b78436901330ec5988c271866078440440ef81d603bc5db459d8a7e176c2ce4bbf81da03a45dbcc270ef22ed258ec0e916392ea62228c3a96cf16341214b3183a630ca57ecafd18612cae25383c2962f1f443c480051661140e037801b01b60a947bf8c2e86730a7c22e8457187a30ec61c83fd01d6140c19c4b078b2e0d520eec1dd029506ce176844301d62c1c3558eb503662bf461541b387da15dc0d94b0787ce03ac03c4afd85fa30ca56dc77910b7216c613445581fa11521fbc3d907ee0f441b78c34959b0abc3ba8c2a95830a543fe4aaf8a2a30f2546c34b155d0ae614a826d151a0ae2408c4a710211f960e681c71846309c0a987e517692a7676387fb0f5e1c7461b856f0b120f0c1f68c3e950b30c45be8c28940b03ec203861490bb172c134485b8a4e30ea034c06901f6036a42cc1551861213617d88458886111461b81d518791d0617f8c3286eb0dd43a0483b98620c0461148158a42309a3f2c3e300ce30bc078803f00ea1aac75a881518560a5c0fe8721046a3104176846108b630f461c8a85039a072c3f28c22902b0f8c61780f1007e01d43598ee50d563b1c40a856f10463104230845b187a30e424e8dce904730bc0788299152e0aec1368c2c902b05c461c845b00223102408c14b184520262908c3c900f117c30648039c36031c03f480181d601d23fec26d057513fe1578c3282ff0c04618401187ce11440be81710786004461c84ff02fe30f23fdc2fd1861101620281088ff3021c59547f5985a1e6e37c8c248ef3057c61847758e422ed4618815f0ecf149c613472181e20a7c383c3e716e516c62238c3a84cb15d414b81fb010e003c6168afd046e0aac135870904ca1d142b9c5cb0bf507ee14b80650fa23cc40fd820104d61fdc61640ad8002003c0564339811211045d441d583aa117428a426380f22ed20e0cc3303822a245438349066d05fe22187670532110c2fd85cb02fe07045448a8706c2382c27484cf184a070c0e48c33184e308c1578349060a0ce2008c011053203c422180671409005e2b983e50886005c0bfc3c11e2205fa00bc3e50886005c0bfc77919cd005e1b18c35002e001c14c80f10e420aec135857307ca110c7a68f510f3601d411b85b1176a30ac2a480530e0e30a41368c2d04c6172c0bf87678ece1dd4673472187ca110c390877b19cd1fb661887eb82ae0fac5da47e9888630ea3f3c155184e070c3f2c1d718491f1e0ab8c308b0b0ca43fb45818b0a16020dfc40316b1027e194809f037d1eae0758ac11bcd1dde0768a6a8c9b1724306464388be36242cb803504a5026614f80988c5f379c2e78777164e106a2e6cf4d00f116b602e813a8b3f11043e2459b8f8a01d2289ce250c8e192c25484b1125d0d5622f8252866b3e6c232431589c61394433428b8a26032406d41b581f60426029807e8047007c01a83aa8037008c00d81b5062a199440e8c1d042a1fec4008f4302ee1f9408481b0836b008c00d85ad0212201a00dc7fb0046205404781b51ace207c00d87f90b5e201c18a84dd0122337c675880881170864693401b86aa008c40a85af100e008c13588150c7e006c047802d045606d4145808b1ace0ad419a881f0bce37ea18ac31510210d561a28802866b024467584e509c61faa198c4ed074a35fa045c08b011e0cd20dacadb00471fa401141098122022c1cd84368047008c08480cd005e374c3364109821206d418ac4e9019303340648091011a35120dac85d019a032442c8513109a13e43218091011a06d43fa8315108605dc67c85cd19990c563fa808b0056006c047808d19da31940cc813b193906d6048808b106d042601180cd005e1dbc12940cb89ba2f8a04ac62f0c72166a040c4e51885008e04a88230046197c58b402390020c5408487e50ffa032c06482d70662008c10a808106aa2a72040c80303ca1c9c3fd402381960c540648331159a) (ReplayFast.packedGroup 6 0x1a204ac2ab1882006c404809518560bfc08b80da812b098c155801b0b4e202459680d3186e025461d8adb176a0fb400d800f15122a1c077821d185239dc102866106ea30d414980410ec61ad440040d3887e003c1e683010072034c11f8bc086032b6c5da8c3b07fa03bc2cd426384c60b1e08e8c2a843b2b6c5da83ed007e10fc0078809043a01d461c86ab08b23b1c61e83c3165620ec40842638556310456d8bb510120a7c17f8a93185a16645948eb50d56098c61b8451058d098e56d8bb507ee098a17fc29f15b62ed421f8599058e0ce461b42c787da1a8a155c01b15b62ed440482a718760aac06d42bd987205c43b186b504c50aae22d8c3908be30dc0b887630d6a0ff4077826395b6098a151c4070b1a1bec1ea429388860f6c551409d986e30ac14b806701de10fc3ba8c4108b6118461c8c3d01120da41f1809d1e2a3c4424e83be813b071c6138779093a2ed404e8dce84d30ad46208461187a019c077843f040a08346148c2d052a1f945db4265985e2efc22f8457188230e41218205041a30a43eb8c2c8477073441d41c1978e2d9a0dfc45d04a60fec077803506c20ddc61c8441152e3444616862f1881047657e8b6882332efc2e640b386de06fa012ca810fee1614148400f801e30dc3f48c3b004a02cc61340258b32003c61b877907c62ed4012809d8ec61ad403c4025801e30dc1f1802518821de45da809d18460a4c031823b0232166408e88a31b9e0efc61c8363186a10b40e040b382320094620811d0b3208ec04e8c23052604040e28772804b30ec0078c37004a30ac2bd8599047602746118293016607146138779061104660078c370232310461982a5185e2b3461d423b813a308c00784a3186d08d6230817483f71164701417f8ade090a08ec031010e02246168c390bb609a2059c34f1bd20f12057ca8d186501a64048b4a804b00c461982af0ff60902007c025176a04742b7806905da02746118293006605fc6158c331862003c05781cd038a072461e8c27184a11741a686f9185a080411b8eb50d560bfa007c06902fe30ac6188c33016604742b782ed0526202411a800f169630ba007c293177e02cc08e856f0ff230b40348c3305da07ec0078085067a1e6a007cbbf03f60af40078b190e3508d615282ab185e30b45df87f882ff01a41768031022b13fc12040259866045404e8c230ef2309c0e280b3023a009401588090796101c5028c3b187e036c07782b3054a0abc6208c2f04ca30aa08ac033003a200a059cc3301662ed421f8025005620240bf80db056604520bfca05166230ec2228c3c816705fc059843f00660bfa0bfc071087e01a417686ab1d6a30ec2238445108a310461e817f185608d46198c31151a03fa11ac11d0ade00944048b2918661ec4616411d8066094c04e8c230526040421f845d08ae30f461c8c3b039a02240778773013a308c22e849f187901a6034845d187a0274611843f039a30ec07781010526115c61c80890d3d01a60198e1b07b2047470b86b115b62ed411a8c2b00d230bc5df807882ff111c2318c4080d300c403482a302fd08d656d8bb5023a385c35886df1d2e0f64149823b046a30bc0598068846b0f64149823500e908ee4238235800a08d208ec09d184604740e682c71879047604e8c23020204fa08dc5970c2501a608b809d18460a4c0808033004a00ac4048a89150e036c03480dd01fa30ec5da8c27038a04fc34f8e17010a00043588c2500ea046c08e83d907fa1f2c61f417f8b6231042cb8242822b16c4620409d813a04546208119856630ca08ac09d022a30bc08bc2a51865045604e80d90232045c0198a89150e05fc6158115186e164c129411582fe30ac5df87c7176a11446188115184a08ec042829300620c04122856f0fd63c4a17fc07907b2386a0bfc5b100ca2efc11d809d022a30940428119022e0a4c0198f7b1d2e30cc06c80c5055630b41008ac702fe30da11dc09d01b2031408a8c250232045c1498033004a00ac05781cb038630f46138c3314da1de41578c41176a30ac0bf8c3707d62dca0bfc80915122a1c2818c3f0b16094a04ec119022e00cc0158a89150e0bfc04e8c41078230dc0bf8c2708aa30bc1298f7f0b1630fa0bfc09d188216c40bf41ed83da30e20bfc115184a070c1e08c37047630e40bf81ed8ade37b20bfc17f185604546128085052600ac012880905fe036c06e81ed18650f0604e8c410056009440482ff01b603740bf8c2b022a3094149857b08a20f0461381c309810f0606e877905f60c261f18b73176908ee11d8c37013a3104226802b004a202417f80db01ba30cc0bf8c2b022a3094149803304a615bc20e8aae84770274620817f185615ec384409d8056009440482ff01b60374619817f1856019408a8c25010a046408b829300662a24543823b0b96119461c809d0612217431e85d9067630b4176820114c21c047a88f21164e3c5412e817b07810c264048309186502765438a891012045c08c8c330476119461c856f013a1c2461b44658bae0c2431e423b8056009440482ff01b60374619817f1856046408b8115052600cc5448a871a6215bc04e8581186e30fc3848c391796367461d82ed08860f942328abd04751c26015802510120bfc06d80dd02fe30ac08a8c250526112426081c3184e1de417d83e30d46))) (q (q (ReplayFast.packedGroup 6 0x10a42f1401189c6291a007c2b314f5003671a82ce800f0d943e94005886e389c274843c8007108c105400190b6000400380fd185e30cc14a8c2d0532310414b8c2b017600446118adb176a000c61b80050d562a7425382351879001603c8006800700046198295185a0a64620829718561fec3d74001800e00044268adb000603fc0034003800600042d88c3b1882111461e80af1861000e00080b90022308c00380dd15b62ed417680031d4a30aa001cc3b0fd230dc56d8bb5088a111c61e8c410b2e06fa000c0111846000c0358003012a1acc77286ab1d8e004461181c9184a30cc0028c2b000201b4617800f001a0c0c183803f186e00e46148061185a08340124061800e03745604039800e0bec06280c1017e003c5448a87040a00e461a817f052500fe00382fb0022308c0e68c3d0392309456d8bb515122a1c0df82130b25003600380030022308c0e48c2518660014615800100da30bc06e80c515b62ed40078809001a30b415c8a84801b2a040fb86f8800730cc0028c2b00020044611800701ba2b6c5da80611d92000c01f869f18520bb403440018022308c00380dd018a2b6c5da800f10122a2454380870112021405a8001001a30b461c8c2500e6083454086ab0fee39ac76c84cb027e027c1a4882c800b001c06e806f185e02b419e8e39000e037456d8bb500e602540008004815b30cc00380c510120cda04ac0070022308c0e28c2700f30bec06e8adb16062ed2002c06f185e0044611800701ba031c56d8bb500c21e2478a8ec916721aac7a8800500f208dc1ec83b70ade0f5461b406f98660044611800701ba2b6c5da80fd184e07147528c3105da0d2c0368087010a1fd2036c0111846001c07e8c27038a30ec06e8adb176a01843c4863480d3081408a4041818a090201cc20506e900460088c3a802f12c425b8a108023005c0088c2e802f001c07e876680232b6c00382b510b203fa003c011186e005c003845d179230f2003c011186e01a40038c2b1866202403787b1185a0a5c5df80390d561acc75a8ee516520aec3fe856f04d630a47388252807330ec0088c3715b62ed40348bbf1c6601e461a83d91505005e61d8017002230dc034800718560a5c56d8bb5177e00e461a804107e23754056808903d900e604a8c2d011e005c0088c3700de01a40038c2b052e2b6c5da8bbf00c220241b780391e2a022461c845701b60ab4620806d0ade02b404ec3d90ed101b60088c37011230e422b80071856063c40d8575187d00e60088c3700da386c0368011186e115c61c808907a615bc01c40959876005c0088c3700d2001c615829715b62ed45df80611012021c3fc8f150ade3d347198c3506de01b454a83d118820364577833d14fa30ca036cadb176a01a41ec811880d707146134039802e01a40038c2b052e2b6c5da8bbf00c22c5a00bcc3b175230f46198011186e01bc2238441188230e40488a6c802330ec1d68069000e30ac14b8adb176a2efc4048721013a0f9c2218c41002e30b404782ad01b601ac61180390fc6004201cc0391865005e0038c2b15b62ed4034829708862efc1f386a30ade1c8462083ad013a080461982b3002e00e46118347011a02446128c3906d234c408c85cb0e1e1dac12e817b083d00e6159800f10122a2454381c9039a07146128c3d184e023406d80cf0d0a069c264818a802f001c615808708862b6c5da83e700d20a5c5df801180c23dba003c069000e0ac47ad4007987601b403482b515b62ed44048007187e006c1fe80db0022099461b8017188209a4230845b049230f461c82ed047620ec25381451b9e000c3b186b501a5004661f8069056a004408d8c36802315bc56d8bb507fa01a45df80171882116c15e400780d2025461b80d10ade1624620829900222efc56d8bb501a600e40038041007e05f461a8c290ec215941028ee513ea08a2008cadb176a1aac763801081a3025461b8069056a2b6c5da8809152230a401f80d30d663b94411824304d220f204ac58d038101a66178069187e05c404a8c2b0b1a047204acc3b01de30bc0b8806f012a202461881171526034421f845d08ae117c6148c3d187231040fe808915a20a7c74b821d0fa1045e6188c3b01de30bc0b8806f012a01a461f8adb176a01844048c2d010e0a6c5948e97022e06cc06d843f08ba3dec61e821d8e82214461141b3985a024440e8c390b06161c2f28c410b9e207a068cc3b185e05c40378069187e2b6c5da880915262b8422b8c35187201040684171986e025456d8bb5187603bc1f38443036605c461c41b3843a20240488b2d185630dc0348c3f0c1631040d98c3a843b30dc04a843f1876087461c84591785087656d8bb507ce03bc0b8cfef02e106ce14f8adb176a03bc38340d387ce2002068c3f10f55025661d8069187e182c6208095185615ec61b806f101203445e28a9281a303bc0348c3f0c16310404a8c2b0af630dc2b780d30d8630e456d8bb5185a03447398c3481a3113406840d380d230fc3058c41080630ec61a8bc5101201bc5498c2d0ade37b461d844701de2b6c5da8c3901a30d942e7841b0ed63d343da40958ade0472034c0690ade0b1c034801b101215d42bb8c41186e0a9c5624069812a206404a80690cc201bc03685a7047a01ac1878c3715b62ed40d98c3a80d330c404a8c3301a2) (ReplayFast.packedGroup 6 0x190432c859d060628dc2cd851b15d2336415a821515b2160a08bc64109c60c0c2f385eb147a25d4278832901520dd451b84291c2628ec260846708d2045c27d4375957e13e40b68baf18e90c0e32c8237146509a631f830311d6290c13483750bae176405c85990d5e1c8c09082730bca13943e445e58bd625422ecc0cf1235175e0678a35134e1664357872318fd174627c82d10ca618fc3b8859d0faa1f642a98afe84d309a44324593864a1882181c269148637441ba8a0d0b260c0c0f482d70ca60d0417f8c75156205f43a485a9093e1742181c2d70ca6175c258851f0faa1a2c56185a90fb20c0c3ed4593914207a42c945d798ea2ac424f889e8b2737342cd85928ba31cec16745cd9efa2eb22d2c633078915362f38db484d316942e2837505ae194c31f85cd026a0ee43578467198609a42a687d484d313e413445cd896228ba2e2c4b70962289a08bc4f3022d16c605484f10375169625889d68b33376c7a08e5509e61664786459d89f220322cdcc751b9a13cc2ccc16d10911536555854d19b111ee054847a8b2f049459d459397de28d2195c32b0d091636272888686f709441bd447b89de1abc248847b1a19162e16982aa8b13213c139821502421bcc6298ad88b07160c4d4458586523e8a2c1c21912e906e60ec81b8879720141e54451900a114208fc805023d0af640282bc84cf2014133425d900a0972121c805048503fe40280fe80e7201403940bf900a02fa2c0c80516b902564028094801f20140074577900a34921e3c805078d0a2e402828a8a8f2014703453f900a360a1b8c80506e1140e4028d12875320141d4431d900a0c7227fc80514d9036e40280da806f201401b44d5900a3762094c12909a9132e19f824b056a209a264c32719b5130629582d30cb62e2c3f987a50e461d1c2f3873d109e129e19f83410eee0c7a24ac53f0b49124e2d4891e891b18f405ec80501790dd625889f285970e4c0d342c3900a02a456c82c3059613c437981bd06ea341c21184211aca00c46b944819ad6375a21dc43b199d0c3e168830e88cb2c2431b84fa83ef07dc37e4463924625142d5894888ab35d42e4444d874a13b45a3443f8bda2e8a102c53d040a15a220fc04f00fd0dd60468b8485470144102841f00fe03140638a9106ea0a8c541844c86eb0144102841f00fe0314548843f0e3e08ac11280f306ea35e221fc051083e01fc0628a91040a010421f8051083e01fc0628a91040a3fb2223c17714bd10ee24f84a31b61107e20f843b040a11341028446883f170c20f445188fe11f401b444d80a208ac29b8df0823f18dc08f444796aa3444309443f840a2d8c115436d80860db221dc20500a20e6c115442580a208aa20fc0510eb11076246848087ef015c11543cd8a8e097c2ef43cb811e2dc21e2c64b15c50106020807e852b021c14a8f14878723e41e0c4b711d90efe15d8b8d1b9d0eee24e849f19950e8e21c8b5308690e264c389850bd22972140c6830d0219fc1388281087a159430a4375983a16d41b2c2810c290d8e71086370a490d860b68af2869f0b7c38b434d865221ca0bec17d06810d2e125832286731cec3c083210c3e377a0c6c1db03190c3e3298b3a861318fc589430781f210aa067c4f9019d0c0e39d8733059e0bd2180c7850f061d0c3ef8f8e85ff1ef41a0413b8066008409d42af8d16049458840cf82ee1384067426380de0abc13142fb9312221409289c680bf017c2b28aba823f047c5ae42e99bb629fa171c65503d233c208bc2d7022e3952170c2151e850b760ca8340859f3c3418f81411d522ca2163c4b1149d0af60988137006d0aee2248b04815f1894057426f9da209ba0dbc2c9036d00ee01d8e0e8343139c1dd40b5834202d215cc44719c90aae2f48aa6854f1914674429f864a347a14dc2dd19290a4e2d78c0e84d313f451642678bba178c22f8b6c84cb18fc32289c0828307240a040e381c62c7a131c62d16c9098613083eb07c60f74608426184c20fd41f78c1484c336fc1fd8c0c815f18ac31c8631015d097609c813316b9095e39b862d1c75094e2e2839b1c5a0926315866a84870e941cb8e2d0c6e14f45a083cf17cd08ee1d28c9a846f13f4354423585923edc68f4229864e387a10ec1e918e9084e09b83a10925083632b833f15ca1a2a0f6c38f091d073e31f8b7680db0c9403641c184321bb20dfc4e9084a0e5421d41b38a7206c40d5c39b0b29069e276848e831f021c3b6409b85c2026a0c5c2d305d105fe2238b9482fb394417a417b8ca618fc7c4417185ae2be20a2c77d0c8a0b8c57c413f8c8a1e8c79487490a3e0d0208ec5190fa9011e02383890d82025a08dc6450f6619ec3c8872d05ca156a08cc0250c6e329208bcac30fb21f84392873b0e9a3dcc1a0883f0641045622181aa81ff18e416f82dd074503be23b84290da21252069c589194503461cd856c819f39843ec873b0f022bc41904007889a001a060c09b1c3502fe018803507520eaa05dc43d09d22dfc21b40b9864a387a05ac10f039e062a057c09b07a502b601a826104ce0ab45ab409f9c4e16746b340958c02298a03cc5fd189501ce048845914f101be316863b061901b6164835680d705b426b84170ba101a61cc8e0c80c31b4c095403f8bda369a01cc2f7093e3952013cdd71e1a095c0138180804b)) (q (ReplayFast.packedGroup 6 0x13de2d384f7047914a63208ab487af14a41eb4681812a177a2c6c5290b1907c60f884348c7f3c3431f8dd68cc3092c08c46438bd6167231fc24b02da04622bec3990af918f61a08cf10e9217b439d8b2516bd18e627686208c6b29dc306460583be1e72213c6751c9502b62a280ad084d178e51484bb16d50f9e6048dbd07ce36ca2eec641182517561e88a950d86036406d458d9a2e1772213c4270bc5070e0e181c50dae3a2436e44958bfa1252282c76914ee14121accbdd1a9e0f9c6a940bd8ed2161c28240918bbe178404880bc82d305a41ac43db8e161bd41ed86fe887f10fc2c64597965e2c8a2c6cbfd1b460f9c6cd458981b23cfa275c17715510f0e33a84eb15150bf60c3803685bb35bc16e8f72802f005c17e84b113c90f06271895a85fb0bf400b8665078612ec26e84e507822224364858c8783334c6e842fd85fa005c1e042fd802e16246e885c305f9162600b823d0962073c2f389e2802f005c2c488e50ca608f433387bb0e4a1f0c3a6873b0c0a244a2c4c653047a165c33387c30e9a392400b85890baa118c25b88ac8b2f005c47285890baa118c1688653047a165c44d45d5802e239416885890ca608f459d85d510e2049449645d58ca608f447282d11676048403486650976045a2cbc5971429162600b8653047a175433387bb0f861c943a6858911c9175600b84b11439038e2968a6901c62c32112c1b10356034429e80a50baa0892260c0f302e60a4209cc6530cce1eec3928273024204e455240178ca6005c11e86670f861d343dc8ddb098118be272885e88c70cc471f83a71c4107c66f6840c802f283400b823d0e6e093423385bd08c62c3c0f8462b844215aa231c2d108c5181642788cf0902240a2eacbb1036117160718834827308542f840d18b860342099c13902660f1a2d0c5f10a4a04e40998331078d1616289868488c70b5c4c840e3842a0e0c071441d8bd231821bcc3d306f2123a1b6c6451b6d0b0e19482c283ef0c940fb411f823e118a08ac0e506d9007e016801e81cf039c08a437386e610722a3c0c70a8d0c1e29d8306890b3b7c00e8b750cfe19f433a804d009e343201cc6570071042e085869884ef0a5c13b417f8bce121205fc29902fd007e00f80be81df13a4077448b89163452121c3310485151e066854681c716142ea8cd68107020c071459189c627722c0c4dd13f105a60b4810d03b9150e25b89aa857b12dc4c5410d82d604340b441f383e637820f6c49103da0af2281c0a515ee06aa207c4ed073233ac21e8ded081d12e62d4891081ff015c07f41d983b2290224bc4b113910f263248e3484d309a44af85e712c109a62f485eb13d908f611e85a7034e09361cc8ceb0d92093211ec269047a0f22134c26916c10f2608f82698976199400283c90b4e2cfc13444938f92376c72a851f14e910fe68c8bf907da365a208c64f0d110f265cd85c50b4e307410a8005097212b430689d7087e268a1d4c7230e5e38aa1d0c66504d10c462f68c4d067d0c1e1ca8e2c8547028c21c428389c6139443e426f874a38b2126ce2708150826271892a80f714e40d5400584de001403d40ff81563e4c6b04005835618ac31886370b4e0e6c27b80d10a1e006c07f8649082a102c151824d04120014141861308be34c2182c3550c190bf61d286cf1c4102ee05d8c69086d0a4e2b683950751059e0b3830702c909be03d8665148608f600d85a7072e0e942268e2d0a7a0af211ac0c701ae07e2108c5530e4d07c62588a1a83b316a425b892a80f701ec0f084b103b10786258893283b316a449a414983e20d6208fc29309260a4c48e40db84221782060cc8711bd027e0618cc880fb0c9411a407b8182052403d81e1092e312a03dc1490182069c00d85a7189601ec11f8643060a0bf4188840b03a60e3c15e816480f703040d3814918961814301801b0b4e027c03d84130b4208f42c0807d028e04c408f80da813f03040d381490cc2169c18881d91092027c6754213801609ba0a4c0c1034e006c2d38e63062205241098c1b0816367c1c786cb047e16442a143118182069c73186030c0a006c2d380db00fa0e6420a407b80f60e8420842138792190c188863b0426140a2a1c64b09aa15da24bc6030a290c2e2fe860c849b093418541a7896e12c449240c1818218ec73185c5092e069c1b78cae8183398c30185c50cc2030424bc5c50036169c24b85a1047e150627683a70922123c1c982bc874f13b423c83a709a9125e00d84ed0a8103063258caf018211e41b7867d091d0e9e15e83a7092d15062a185408bcb14540ed84d68a8318dc2a082bd0921175e447850711210fde14483f7051917162eb85c4823f076408f45d992aa23922ebc5af097224a2270c4e1088d166e19780da89832eb4639833e860708542c2411784d228e44ec89f70c82045c18188a509ca13042c18a37017216644ba85eb0f91160e3b884f902ee0ce43ec44c184d22d6c5154303822e09a451c864113b227dc32c83270606192c2778621147a179c2ce8e1f146d0c0e51c89a91456138c18189750b0617ac3f843038592209c56c824b042a2e9a08bc26913b2283c08b88a5043a13f4519411784d2283c4fb89d9147226a408b8a2b0606179c2f58a3d12ea0dd63398e2283d71dc427c87d918ea2ba466c873b03d629ac6eb43039352) (ReplayFast.packedGroup 6 0x8f40e7443b89c627821fec21905a61ada1ddc3bb08750f961fe83e51801115e32f866e86e70dcc206444f800a2de221fc447141104ce1cf81331c59062e722818a887313e432542939aee00dc1118292881f14f431543c789fa103a178c2f1078d103e32b86871bca13d2133c45704cd0f5e3f08f6a879739fc0f843c389ca21ca1d3c4e3149907ae2f581ea87471374532412989d204a21c2c4a9096a24621c0c6550cae24d21a1c4e31211070633c84e3124a236c0e08b990f150cbe27186cf0432236a185c1771381067e185818b042a0a4414480930496067c1c286b886171c8c3958f410de21ae40cf824b01260a320a4c327065e0522145c4e31365076e0bb89f6804b13ec5848025194a027c0ed83ca830b2c2465284fb0bfe18040c2809f051507ae10c81ea85df139426e84b11161036e21180da83d719040f541ed89c607b2166c4951c250af6079843c85471a8c21a4269842a04841614211812a0e020c4c17b0312033c00b81d98ce606962898df8831306240bd85af019e15241d080170b4e334c18581d88313152413483a102f6005c332831b042202b421481a51c2603cc2e48188842305ec332831b042109a60678cd3091508460bd83330a1a36344da8d031cf507b626e8a1282f7033c0bd823d0ce616bc1938549078a0e8403c81d883d71eb441c85dc83732f3c73541898baa10fa0bdc18902f6033c19386cb0789068626a848c8313033c19384f102f604d40dc8f8282f7033c0fa80cf091602a42788e01059237841b58826827f18a431140a1885202840d24119806a2e4a086c325031103de0bb84c681df13b41d381ec819f03bc2d785490742046400b8079023203bc0bd80f7019e12e4168852303d2084409f40cf81de16bc2a483a1023216a4067810c82f703dc07780cf0b5e15241d08119002e16a42d385cb02f606842fe8d670c26092c15a81eb0e72175c57441eb8ba2225a0d0c8b7112607ac44c417b8b5210a47098ceb115612b445940cf823216a42d78549074205ec2d380170c8206842148269019e17f430982b5092e07a422783430aa61bda067c9cd019e27a2134c01700f227520d0c5a9002e384c47a417b802e01e444540f7823203bc2d785a90a920e8408680f7002e16bc2a483a102f616a42d381a104d217f430989b5056a2ba2134c9bf019e265a0d0c9910b0626720bdc5a90852384c67589b1095a26e2086c01700f2263a07bc01700f22202077c0ef01ee1be43ea84b109f222c207bcf850f72376c08c80f70ee23dac50b40f793a61f52077c119002e10a40778d5f034103be08c801701de13a406482690c5e1bec3ea86371c7903be07b84ed0232193c33387c30e9a1eec3c087250f72005c32080ef02f615840e7810d05460e646758bb3082e0af455282d10aa21a8215ec82912b90a8e08c86670f861d3408682bd05461be42e8896c857b12ec4ac410d821a21d20bdc01708ee357c27d40ef8f1a17ac6818c7101de322207bc3c30232193c33387c30e9a1eec392817b01ee0f5c151810d1b8639244b542a390ee174443a410d9c92253a07bc01709d210a47178439074603dc07a86150cca0c6c08642698232005c2a484e9085238bc21c805904d20eaa141c4f308c905ee2f58d0302f509a62a2847d0df9046608c85a71b5a046411e85af0b4e152413483a100f2103a134c11904d2046411e85a7085213a430a82cd074509a611e85a70a920c2c2a188a70dad05ee141817b05790626274842915da189c31284d105de2c240ed82a3012903be2768477085203bc0c48383006216342ac41199f0a0464134832509d61f022a6c32509d70b242a64119823223942cc82691f0a1eec39d84eb154a08540db824b1bae240a275c325096e277c05c83c5139e13ac4f54599823221c2134c1190b321c042a487070ac2073c2f385d904d217444c1459982321c047c287bb0e4a1ee4320870918c215242ec82691b8616644bd47099f0a1eec320870712ce179c63047079f0a1eec32085eb18c11c0608c8f850f761e342a4885f161a239468188788df7009437e825f08a118be053839d1065185e2728c848ac31374272887687af12dc4ad411982320c941eb8673078a3e143dd873b0e4a185c2b08aa5042a06dc1258dd711f6370c431456185923e143dc8ddb0ac212dc4ed4617864a0f5c1648f850f72376c2b088de87af2bb431386250df904667c287bb0c82152408c87a307ae18bc30b43d79f0a1eec3c68c89050611dc37e83d701dd04667c287bb0e7615242f586fb117e2a9408c885e8df717ac43a86fb12991bf658484fb0bda342237dcf850f761cec08c8aa5117904664608dd71e1a092c0b681770232030237cc1e905fd192e27e88b08c731eec3e187250e761d3416e41c192560704462413d85a209cc17c8121027911e63258638859711e416542cf85ae0b3a11bc657046d042e031810a88f70ca423d46df85a20b4c474454d870217b42a64561989e2c2a24ac76909290d461a885608daf16a44718c9911e9150e46585a91199122e25b85431a0623121e1c6651342340c245416b86520f0a099c63702662d02086c40902d604342d646d18976330a246c67309191b3e27188c48d83056420946b38d862a542f045b98b7a184a05ec5b901791ac6296853112811a8e6f6840a8d33069c49c84a9125d)))) (q (q (ReplayFast.packedGroup 6 0x2392035c04500ee01ac01f808f00222cf439e8e37012a25fa035c011007e01141d1807700d6349c6228208808b0e8c047803f085201142f684650bc213cc1258e551f42375a047c0f10746023c04c8c54811f023c0028d62811f00441358315011e06c428180d0811f02640508011021a023c14582d304323d0c1558ba702da19841d3410d80223e1468187b90f8600a46ed874d06221042050c11d021d026604c85a7014103262e181b0814300946b1834305fe146c0c840998b4e16ec2e08149002209ac0e04029805200961d18315064e00441358025030a109c113809506262c6a04ac01104d60cbc0a44025804a05ec04a83150746199433a83271a9216440c585ed1896178a04ac3a3062a136c0648df31bea026421480a11612341404a4099862a0e8c01284db021a19d41e4803f041202642f780110cf2194433387bb0f3e2b7404cc0110cf2026463188e483170e8c00881e3004a104402287d901321cec59e410d9bea043411e4185862a0e8c33a84db0791009601281850515009626d8315074619d41e48025021e061618a83a30cea13220a4c4e3125102662718a48804b136c18a8327074619d45808011011e08646f98df50132169c2c58025074d04366f980248133136c1d183151bea37cc0c284db062a0c9c1d186751602109c008826b011e0e9c128810d0c1e0a8404c410d802209ac04783a704a21a6c04cc227162901de271892c807f138c47d4011874600fc18a801100ee1b3c26d80c9062602a41938149013214fc2108d0681333b3c1ab403f80ee1b3c26d809880231b3c03b84db002200fc04cc0c9021901ce2148d06802301dc18a86cf032e0264008817b19a900fe367809900ee072c0bd843b0cb20e9c047818b0b4e01cc0b68f0d0e861f8401f8688831719e418a86cf0316026403b817b0876375c12581da831714b439e873f0f1e1e842e28b0c80e7026421d84db062a1b3c0548077064e16c40fb81bd0242074c03982c1104e2b641258215011e0a2c0c58dd680e701cc68341cb80ee0c5436781970132043c2c8823d0395078e27189fa83a701dc18a84db1bea134a0e5c09900ee0c543678197021e07d43798121061e070e27189ae8133070c03b8647062a0c9c04c41c380ee0c5426d8bb9037f02a436582c91da101de03b83a3062a0ca426d86750b0906e61948f8505fe1eec3e181e50e761d342d8833f056a05b41a58826821f138c525408f89c627f203bc519011e043c327897900ee1a2c3ec873b03220f0431f8016832300143ea410f89c625f2035c2d309b619e433b86550bde14c453f87d90e762be46b7846700d503c627188ec811f191c18a84db011e026435e867501e2138c2c040f1862a136c35e8675135a0c5426d86bd0cea04640f64099862a109c4bc408f862a0ca4367407789c6258a022c6590d121f6439d863e8053138c4cd400b8c622e24052800b060e15a4716839b168a19fc014807f036a03141f0828c805319d43398c6b0d96084c5be8824801719f4014800b0aca2f4a005c67300520aa40528b75156619fc33a863104d615ac1cd8395098237f437186e500ca01dc14886db001601145d087a70e161c4c0e5809880ef19cc15486e500ca023c21780a304fa1b2c381870b0dd211040788297189e1c4c5ac84ff0dfe15cc38640298c6219fc1358029051e15ac144842f02e635f4365800b0dce1c0c371807703222a3c30581ff03c62a6436e85cf053a018c0c740298cfa159421e80a5021e028c01481610c6206fa014c67d0aca10d40148f930c2106460e186e0805319d433982b30051043e08781b90c623e340c881bf835603ca0dcc1d30d95043e2b2867d087902963248329014a1bcc2d8810f1bf205ac6a086ca814b25dc05484f1065207bc0528837153e06fc0de82c3044206e422d8c47044906fe2c7839509e22a7c0978201052506e60dc81bf05f9065e0cb82018b8208920cbc19703b70b24413419792ee081c1568da682670ca43104119823204847b987230e4a3d043a484cb0d71046627880a906521bcc0de81e506c1045e27c8177067100ce05480330e921c9439d8f73175635ba019c341067e079415a85b115b205b4170402f8b8636b2010c1b10b8604ca007c32508f1002625e850c800f0084019802f006a19cc33a800906fa045c0cb86e500ca076c365870300160ccc73c85891596350404486e9067a1b9c5a1822f04020464738826b000e0acc27f800f068e1c347718f3b08963a1a003c26b0dce1c4c30786bf0aca1c5437a8179000d076e33a8673004200cc01a8e2706e20f6a0cbca5104820ac4308411780420df4412802106fa045c7c38160822f317c0cb802106fa076c08b86c70b7600841be891f0ce624842f78a991a7e05821bec07f1cf21b2a0edc675074228dc0d888a503b60df21d0c6290b8219aa0cbc6750ce6008433283a1047a06c41be887b074219940d88673047a12b44e2888d032e0c3c10a812506c627c2256c665074206c4256817710c912b633a891a86fb2dd431886731bfa2bd41be807f0b6a214a0cbcf8512e21eec0cb89c4892f149413782150b4e25c2089c65905ea044c72a4495800a340a246c0f902dd0b763a6872d0e860b72245c4fd04190df62e1837d0ad605cc308437d8e3e184213bc1fd04ee264a15fc37d057d11f60028188839f) (q (ReplayFast.packedGroup 6 0x1de25d8076814f09342be85bd0795028633d85290e5a0b9204ec8e5047a2c3204cc65d19dd025e26e84f90d190256192800b0789023e29c826e804b034c012408d8cda1a02001c6070005022632c863c801f003c086823b021a003c09a86af1236236448c8645123a11ec46186570c85003e007890710ca01fe0f48a731231003e03f83190ce2170448e89191cb223ac32c88d910ca191427e84e5070a245c35485eb0bce230c007892080ff248c03bc4b1123101d62f380e280d707a4539406181922ab40d8405f860e0a4a02ec0051f09015e29c8dba809f173c472404d85ba19ea025c2fb05d5011e2f481ce808b17bc4724043929224e41db8922807f234c45f821911e500f67028d2c805b0f9c1f28daf07da301200ec6710b8e01fc00e804f03ba0592015c4031ce500a636f82e6802b25247088d8e801b00a45ee801507b20034649803d1aa603ac03a86b50ef600ac01f40159aa600ac6a880151a9a00a45ee8e330d561ab43a7804315be13e46aa4015802a0dbc70d8d5308ba02d2014c015008e354c00a802b1aa200346498d4d00960fbc2448755097a03c200ac015009a353c03b8d01005635440068c931aa6054c5ee8359007a03ac01640159aa6353c02680771a0200540a98bdd07d60034649803d005207440fc8499094200ac6a8836900ce02245998b37008a03ac6a68075096212a435586ad1d8e3ccc74f8df700ae052c0eb801d02023384348812d022a14d416a8c5b0d422be42198c6d0e461cc45dc813d13c2212c54d40579a9e013403b8d01002a054c5ee83eb001a324c01e80eb00ea1aac3568f330e9e01146a6802903a207e459a8b37028e015c62d843300b231b41a4806c80af01dc680804d03a2353c0158d51001a324c08a8ce11bfe0aea00ac19300ae005462d4057801a01dc6808d4f00ae2f741f58c93007a064c0d18ce1020a354c07580750d5a3a7c254812a80af01dc6808153009b353c65f84a3197e00ac6a88d4f009a373c1f18d52809b00346498103005635441b4844900521d6c3af8b271c2e106c0a18b4902820bb46aa8ce11a96023427f836b0fdd01160158d511c6603ac2cf4043964e002456f403b8bca1432015c02b008a3552015c03b18b610bc6a98d4d005600ec62d842f1a9a354c0068c930086353c6e587511d8e2b4c2938cbf02a63402021c03b18b6013405380a9001a324c2178d4d0912012c6a983ef1c1a010c670810506ee015c68d805d0f6e227436a84070eae355c2aa838a80bb35346a983ef010a003464981951a02054c65f806303920174203818316b2351c05f8d5880bb00346498d1b1a9a12247068d570ada19c42aa8a4b13f608f40bb8e2f1489015e01d8c5b009a10c402e404d801a00ec62d842f1c1a35340148c93008633840828d53009a02ac03b8098809b0034649848900960fbc026805717ba346c71986ad0ea63a7c1c58cf50471010e6a9803b18b601146aa84cf031a068c035403b801a324c021803b1a01011e0148404808700346498d53002a066467081fb016900ee0cd8014805b095403a40159aa603940068c93008600b46a683ef09122bac02386bb002a0182016cd53001a324c021802900be0dbc0168d51088202541ec83fb07f22f746ab8053058a14746958d54805b017c04e80290076003464980430059017e6a9800d1926010c6a783e3012d017659a8b3704e100ee2028bdc805b00ec06f8a66801b354c2938d01029a32fc6a980451aaa00b46a6800d07b201746a784a300be10245ee808f15ae12f470b814119c2133c1df8d5080bf01740068d530a4e1b04680405d9aa6149c680804503aa3552022c51d1aa500b66a980b500ee34040ac802b1aa5007e16883a904e500360068d4d0052007c6a9841f0057143425e8bdd1c661aac3a78adf1aa211640ba81df0a29007e6aa800d1a9a007c28f8d00803f05640a68bdd197e0fd424f8918801b00a402e800d1a9e00ac6aa849d003d00ae0508a43001a353c6a983e3123201142518cbf029a115c302401f92320fac073400d80ba028459a8b37071a00342d68e730a6e044432e8a42801b028402e836f071a0034016802b00362a842da8d56801b04bc050805d071a0dbc014803700fe13c4052805f003e02cc6ac810f00522cd459b800d054a352a087cbdd1a36351c58e86b50ef629bc6a9405f8052017c6ab810917ba0ffc086c385122d02860868d4f021e0dbc6a980a10a3a08b46aa410f9aa604346a786c501e102d628e8d54811f2b5c0478e171a02050405a8ce0821b354c1f180a11232128c65f814d00d502861cc86c51aa602840788d4e81430e646a983ad081a149c05040f18a4e14746808e291aa9039e03f8bdc81bb34e40c48bba8143056468040999a0206b40d78b35166e1a1204bc443012b039419a8096811f128c07340778a4e354a035c5271a010116251814f197d00a604f8028807f379c6a840299aa6031c06180c51aaa11142908d0101f20c745ee8c5b0052354c06e87c5007500a66a980c707b20fbc1f18d4d1506353a012c20517010046047803f0052004403b8b3d04a21ce401287430fc2025415a85c10b9900a60358028804b023c1768025008a005c6b14095807e023c008807704a21ce415a8b3d0e7e1e8439e878f00d619e40e1852d0ba617b430785a7012a156a03bc06b008a) (ReplayFast.packedGroup 6 0x1d343dc8ddb0f821e5c3dd873b000a0bb4327806100ee064c019808912da20ac4b282ff067e113c73081c7053203b422981390282063c76a8013040606041904089927e017403b893d036603ec3dd872500c2288450189bd12fe0b4c044403380ee0274277806106ea288c03b8329140e00cc472409d813a24fc25b89f8813b047404e4139863e0c8c30e82db05b206043758b210f0e04f40a185fb0267019c2bf411d80ee24fc02e87bb0e4a03fe4bf82691ee5027649f800500c201dc0dc899c80c3144c03b832712e6027449f806102f601743dd879f0f1a0014327807700ea24f204ec513127e01840bd8077064e25cc02e87bb0f1a00142a480c1161a03fc04e40619276018403b40d1870e003a044c7c30e9a1eec39d84a680ef01dc72d8088819f03b4097408991e202244358931043902ee099813a811302ec4864077817624340688077096227fa03bc07710fe27040f4811d0112033c00282fe81130bfc0448005131904760f4823d05fd01de03b821512fe1c943a4811d12fe1c943a487231bb60d0428f8e60823b392445c407780ee034645c81e914e6294a03bc11d01a201da08ec0cf10d618e402e40ff9306125452c40bb81fe007449f8005017604746f184b2823b047405d801d127e03fc02e87bb04ca10e427e8c61005e179c527411d8a2602ec19280ff003a24fc02e87bb0e4a04e44da8e8b023a18842768a3e827303fc00e8191127d02ee05d801d127e04e446480ff003a24fc24a82c68273254c07d89bc817702ec007801d097624fa08ec43909fa36044ff40ff81fe0474067c0cf127503fe07f811d803a24fa07fc8df003a099401780ff047a3e140cb87ba81ff007429c811d074a125c27b8139139502ee2e180d10356143c1cd83070a7203fc05d419790d6232420e893c808f172c023419585da033c0ca84b11431054e3a28787028e054c03282f2832b065c15a8195189e2de20cbc6530d4a06562d3860d0bda169c3298f6515cd0636076818b838e04ba059c0b3117505ae1f7800e82d3161c2e4416788be1a4a0b2c3eb001d025e1fd800e809f13e433d8def0b3a025c3a184170c3617b418f820b009d04ee3d1867b0fb205a2099c6410cf61cb43d187d90e6219542958b51175a09cc2b38e5514ea37ec08385f90bee0426252816480ff144c0994059865200ca01ec5350a66087c00c402d844e00f2012c10302c9006e6378058802b00742e08c55003600542e0876f04a618d40c5850919ee00b4007401b8b82185200ac01501ca092200ac0e50ad20d94052802f01ca15a471686d9002a10b430a8a71075e0654199866b0cba316411a8cba802b002c580400d81ca35dc006802514a2184a006c19704460854017831b002e06540728d770c920ccc6c68d8f1a72006c0b58451001a31ec00a850f0a6e0394017831b1b1e01fc09d810907fe2fc209dc0c7198e17b40c64015872e0dfc1c8813b09b206a40b3400d86662dbc00a8663013600320cbc02f0636005c0728d77183a15a4122853b001b00344a48333002a363c1aa85751b2106560ca864915da14320cac0e5050230742a38c58831b23e45d188e681cb0654072818d0aca065c13d827f022a18420cbc0e5001606342b186490bbe0ebc305868508620a320cac18d0aca1a0c143843c81cb02ac2da85c11292029401780e5008b220c4cf804505c503962e085b51292170c2d380e513ee282c1e38a0081cb16d42e08949005e170c2d380e5141e28941e38a1e81cb063410a897f0e4a1d241a085c1014a00bc072418d8b820d8c2e18a4280ff283c03f88a4823b047449f409581e60a7a017c02f1b5a02542e08a4282d32eb472a845305a21d3439686a7067e0d044278e2b01da071c0b44109885604242b5418b8e3e06d42b6418580ba1a5c3dd4085810a16ca0c1c08518ed042e042810a82eb021415c4169810a2b520b2c0851699054e0428850829b021434f4149810a1a520a3c0850d99050e0428258828302147a54019810a006209ec0850f9904be0428f30821b043435c412d8bd608641a9884e823b12dc49341158bb610da073c0e7084904462f6864c810f0ed41de891880af015c0554085810a1f647b5880e810b0214043873b06461ffa087cd0b0a4e3682086c74307ad0406010801081f711f407d40db81b2036a07dcd0309622372078c32d0b3503ae185899881cf3ed414840e5922a07a443940e3922a020443940d381a608b200ec3190039034e22e85170b7e1efa064c4ed0b4a124205fc351189101661d58059052102d6242837c803b007406988dc803b19c42e085c7003a24742578932803b19bc31680e3017e19c400e80b50b4e07ac06488c710d223f419282c915f607940cf40e399ba19c472c85c701c6003c739859681c705cc246816f1cf20d7205fc4db091e004205ac0bf01a6249433781210169037e257800e81a719c4064c4af0b8e003a05fc4a911ba04942548869003b396419381f5157205a41af80fb003902d63168a9a8167295421f8a5a81631994521839b0a1e06ac2e1840b0a760c12055c1a7015602c405940ab81660484055823d14621b4418485e719060d8c10a85a281631cdc31986c907320b2c2768ceb078a09342be8b7f0b7a07c40588b90816712ec2588069123102ae05584bb09620bbc48c86c9002102ae03b8cd30021))) (q (q (ReplayFast.packedGroup 6 0x3a052c3b3001d02561f1800e81270fc4007409187ea003a042c3e9001d01f61ef800e80f70f74007407987e6003a039c3b7001d004e269801280db135c009405f8852004a027c4e70025012e33a80128043005401040458a46124a006c0630109002e00689c30322012c0058013009e01cc0d8400b801613742ce86190089012e025804f801a270c00587a30fb23dac0cd404b84d606c40258010808b013c52b400d814a04f40d8800b0036118c0ca8b871885002e005800d003605042f5800500f63312006c19500f207a4539819a801701e40c981a901fe17a42f38141000a002c00d800d01ca01b402f804508fe0b7c38881b880f304f403e807901fd01f62f485e70282029400240798ce604f403c80050bd606940a04079836604f2036c0130cf20644223819a80b70c04262404b808e0502017c13b002a238200dc04b00b60b24017806d000e012c19282c9005e006c01a83f70c22115430a405b864a00bc02d809480db184430a81690175001e05c80070a1a06bc19283c506262dea003c0b90026012c19282c9005e01b4308861505662adc2e4860309da16147b380071da22e3c079851080db01b46f0832502b60322025c04b01fe0c9404884f1009603fc03c807d03e60c940538092814708dc0a14093809603fc03c807d01ae0d1419280f10122004c0d780a9026e04ec05e819680fb0d1410840798592184402580ff005e1c1405180790229012e19280b30096035c1648b910c22118409482c90c2200bc00286150b4e15342f680ab03721f7432a81af0d1d01e61ce807c80970b2430880ab0b96142c017800501560c9405982c90c2218542d385cb1a6201b46f081e50a9a1ca43778055036e0a3410a80930d96161403c84e90626065c02580eb033902ae2de8dac815313b40c7810f0b0605ea02cc0550239011e0548463065213bc07f80050bce270c055804700b1061e0c3801280b3067c0c886571ed616743ed87e100261d3423b833f1706157a023c0a909de0ca402c819b091629cc7b582b503ca1f6439d804680b313bc02c40ab815614b42f381950332242c16984fd0cae13bc7b5810d15561f6c1258467060631e2060c7d90d15001600280c0805b00140164045800a01120ddc0051a45038e00280e281d700140754043800a010a0dcc005129106d60028e04836300141e141af800a34e20d6c005071106ae002834c8353001441841a7800a20ba0d1c00510a9068600289e6833f0014500419b800a26ea0ccc00513dd065e0028872832b00144cf4191800a26620c7c00513c10626002896e830b00144b44181800a27420bdc00513f9059e002884282c3001444a4159800a24120a7c0051301050e0028938828300144ab413f800a234209ec005110504ee00288e68273001448a4137800a23e2098c00511690476002892e821f001445741018452004a07fc0051295039e2d5800e81bb11dc00940b18066147c66c405b81e61c7c073404b909e25fc0254057873e165402d82f0800b00140f084bb001e015c05840ab837e388a03cc4db00f1001600280aa80bb0f4c3b48e12800b062402e87b91bb600142278e61172e17b406e40fb89a2004a077c84900250376141801281b312ac00740c194aa12a4525805501bd02f632c82ae81770984206800e816b004c33a81a48167144c1ad409b8a26026a053c51315d9027628985768113144c14d40798a26387202ac25719a601542be809d1cfe01e4044405580aa1b2427683991afe03bc20780dd1386123c319846719a615f421a8417016a02ec0598189014d02ce28983330a1a004c64780b31bde36ac2ab82711a6502ee2898592816b0e6427684350afa1b2424782cb16fe18cc1e282851721029e0ca84b113c50246289862080df144c19540558a260e642768c9b00d204c424781370c5a18dc31d806f0cda06842be84350122176c12f8e7f00aa16e40f8409180de15f40348137059613b41cc848f02621b1464d8091014e39fc1b981670829029e0378069026204dc04885ed073213b421a8423082e15f424786370cda18b431d846702421b1464d80a31ace07c4151815d029e05642d3830d04c603c46bd8e3b0c2e029c05a89b5021d02d67b98b791209029e00987230e5a1dfc3e184c300ba34e2037c06f013b0e6464d84ed014d01be1cc84ed091e0b2c03486c5013a10d40f88b7f02ba053c0ac80d901ae01bc57d8336813b144c1cc86c509da35fc2a0848f0c7618dc319862d047e0afc6754089873213b40f84061874a003c718876904c1006605e8504802f2d3c00c4013802e00740094017802e2432023c1bb1ada0a3200bc8df002e011c030808900ea17ac464408980c2011c00b80c100ef00cc28d8cd880c3004c02382ed067a01dc278806080eb191405d406186521af409f83331c7602d40b040478026396c478403385a21c9a00bc013002a24ea009c061006601dc49f8013002e06cc1634033927e0624009c93f006603ec0098033127e01dc02380750402090c00840758066004c03a8251127e00145d289bc80eb004c01985e9127e01dc0c288410202280a019c077006601d404480a51405022603b8033127e01743dd872501fe01d40198077014a26f203ac0770066004c49f805d0f761e7c3c680050c9e01d2019c93f00ba1ee46ed8e7b1cc1004e49f805d0f86) (ReplayFast.packedGroup 6 0x2a6c31680450112008407a8571018a031c07e86110c12017c0208a9b0c5a011406180b70bda079473c81550776018449a834105d21d1a020c0c301f203140ad804501060cec021402980ae22aa000c04100020e1406f89248003000402c808902b6027401080a11c6e00a2050c7db070201ac687851f0d15027609a80028083027400d8040813b00040ae80588133020404840059cb60012049cc9f0009024671d8004811f3934002408b8ce20012044c3170009021e3358004810b19a400240838cbe0012040c65d0009007600e890e80f30074484406f803a235a029c01d12210116337800480831054209836f000a201c3df40159a422da46944001800a00042e38041008a12a400e80051966010402c8015121624cc036831711de0b440088cb70aa602c2020c069000301bc6598079010232a40b28bbd091a05bc64580c3018e000405480b70a3e32c2000c00500b201bc6598081195205945de807902ae31f42468c8b038a03cc000831702e632840338041192e0a5c0298c9104ee021c04140538aca1ea2020c00502de03140298041048e16dc011408180f239cc002806f0b7632ca03cc005194e024403d8bbd195203cc3b786c3086d01be03785a700f20dbc657860c80f30214654406f80f2329a022c06f008a01b203ec0571151011600e89090c8a23b402280b1000e24a403e807f80ae219a03ec5e719ea0764496406f800a0c5c02c406d91b612a446e406b803a0cca030c01d1215000e001886080b3001463380050ede0184035805917f101ae00280610ce200dc1e980c71c1101866cb8005003a02146d1816517f201ec6ca866f02de197c67e8d8a80b302447398d94809f001402780dd091e0e3c04c80d31bda0162005c24f00150176633800480b713b473983788007015406f8005003a0054272890b136e07a432089951c9229d43a487470bce045c6ed88e5000600b41c08d7080af00740358924809b001400a89288097001c499401d803a0012023c04700f60244600404797fe05946d2404397e205940488d871ce6361201dc5bb000900de00285bb07a900863b780048037171c00240199b8e05946104007802a0016003800508c61a62003c0070272006400286990662013c0258007004201ba00cc0050d32006c1d2805509da04fc2f480ff1ad2002427c82bd0086001434c83a500aa023c00c8dc1182e024c6e3401b806e006c0cf81910cae141c32286a88037001434c801b0346066c322804d004204c200dc4e117c6191400d813c806f06c40028699006e059c01040378362001434c801b014e08542d0401b800a1a640d4802080171da402c40058d32006c02a800501be016c0cf4005806e002c09d801b09f20014320813102c211bc32b82d31ed62aac3ec854f0a9615442ae4037801602e200dc69900aa331434c80550036037c0cf401b800e002c0d880050c821a6400d865714ae242c098800300ae020200dc6410d3201840b68d6f0e861f8433d868b0bce13cc01680fe80171a6402a8cc5006e006c34c800b007617fc06d400b8d32015400d8037015a0174005800909f20ee431682cd023e17246e4403780360dd434c401b80da1a6407f8047000a05642f386410036022c065814e80370b4c29686410d320374640838307fa069c0a780d70d6e195c0528a73021a2aac10b821b01da11cc23881490e322b02005c09d00161a64277807f008d002e002809d0016028c2f582190156039403e8699033e01cc0dc8167037633640c084dd0096037464083cf01120e4c00d803704ba061c1a7407d823601f405040ab801600140518219014f1a644bf87231bb63d0c0b681430cae1a2c279850701dd028e003809d0016064c0c481850146053a052c20d1cae13cc283816d01dd028e0338699090629cc2458f6b021a079c07687d90e4a1cec4bf8f731ade012408280550256029436982948017028c00581408147064400381950d32066c002806701561374539848b1ed6015407681e7056e1f6403980a5014e051c3cf81b902f2000c20c80cc813b027405181ad01730014003864101c502ae6388bda81471a6402a81b1027e010c00285eb0c82384c20b805f09f231c405c8dee813b056400581b1000a190434c809d0356028c03682dd0f0a19ec2f380ff1c26000c20b80f68147001c34c8055037201cc48582dd0fc2044453f409d813a012c0a184e1032d02761e2869880db001c09c40618d320374276864101de01b4279805f0d52015e2f380fe8007000c01d401b81ba2b2404e40078d32006c6b48007000a17ac4e180a30d3206c426e8100800f1a64003813e807713b406e805f007600b602f80588037006c0168699074a03ac56780ab00ae13b415e80610d3103ae01683630d3102ae34c802d0be21a6401680ab0aca3832055c02d089a1a6202cc0dd015500b634c8483005a016408f402d805a1a6400380050bd604fa016c02d0d32001c02a81b9000a14ac0da855b0f261cb411385c9037218d469d813b00e6213c0d0402d8d32001c18980550b92047c01640e580aa1a6206bc4fd029d03361bd80fe80b705dc02d406b80d62422064cbd5012a2f42060c2d10cb205f205ec09717e9016e26e84f900b60ce405cc619018102ce06b80c7019a099a055c04f01f5028632080a0815303740278490801f100400740a78762)) (q (ReplayFast.packedGroup 6 0x244954017802e21b40028009002e01f4009812500222e7401b401780220084002801580120004014801310de23d4092800e8023008402980018022005c0098019000e000400288f28003001c409800104d62eb45d187d90e4a370c139886d0092048c05a803d08d60052008c009002e004c32286550002001c00e88cb000a23cc6568ba304f2004473440198012013400bc0090002195400b8079002601fc47d811919ea2e7a00bc017000a12a44774017800200642958013002e005423480611746003c2a9848700e9005e295801f0706008c09680168047000432d82d10c8a096c1d68092803f14ac05f8015002f006c000846b08d200ac463801717450066295801301ce034405f80d9000201844638015174611ac00bc00f016a0494013401580020a9c6794013801201b2007c273003e1c8c3928ddb0e5e1d245d68e550ace0cfc1a0800108a60a640e680ed0306054c0bf85fa801707f400b4009800a0024010806b00a2010c02d803480130154035800f001201ac054800b00ae00d2007c4ed00d6123c06e8009801232ea001c00300761332001c0011282000c32c80010bda004c135881711c6014c1688015128e1ac42fa85f300f6159c7158033001e24043a4874706da1cec25282ce802b0f3440e808f0a820e1449540138002000c006c8e300a623342f5821900ee01d2001c001004223d2000c4cd00360014000800300e201ac01a40038ade013c2f78003000a0032000c4cd003615bc2f78003000a0004006c02d11ed000600385ed0bde000c26680050002013c006806b0ade17b447b803f079a30041228012801b18440b9806b006100062668001003617bc00184cd000a003447b8007044e17b41e6875d00d6011a006c0070045000600284cd008a000c2f785f70bf20244006805700a201640798001191a33ec65c8c57020603840e2814c800315bc2bd8073012a00540008cff004a32f2006c56f001a2f6438e8245048e01cc107801901aa02344f2402d87aa02bc05940138af62f7a006cbd70af62f62001c003001a01ba001c04f001a004c00384cd0b4e238446e85eb09fa39543ec878d10420e0c06888db1936000a009c5ed0c1a0034017800d0bee17e432a86410a56004c016806300661d240b888d4805b14ac2d38655005a01ec17b82d711a900b603280671349004e295800d0bee17e430f85a70caa004c17b873500f61e5c03281328027018c00784a511b9003600680130fb20b44398803900c1004e009800d0caa0b44322852b15f21c9413981210096018423780a8801b0104032802d002614ac16886450bee17e432a807b0ace003c019874915f21294006404180260b442fc805d1c56030439887330e4a1d2c4278041067d0176009804f01ce14ac16886450caa0184039857f0f2a1e6457c86a709360be2027c5ed011d00ae030846f08d201e4054804f0056126424d8cd0809701e42348060805b004c1688c490bd6086439487230f221cbc37685751c55004e025800705da01ac01682d104d617bc2fb85f90caa15bc113894311fe19cc02f8e2b0ace15e42ba857b00d20174009824b1a6a34bc022801b01361aca034c2d10c8a1cf43a1873b1c6e1e943f0874904e6041c72a834102120cfa009c2d111fe19141768f0d090201740b6874904da09d457c8ae91bf6119c25f84f309b6004a02fc7310e661c9439d874b0902213a016c02d0097001c00e402d805a012a019c34101060cfa016c5f70bf21954003881300f6159c27e800f98ea020c574400d85a201842fb85f90caa017c006857505ea202c03d400d80c2195402f852b05a219142f785f70bf201a4032823100f6159c007869d15d20cfc10d84f3039a1d243928af905ce041c006893708da11d40168924801f17dc030865500be17e4034806500f6159c0418c75039a04bc07482d106821d2439282e70c8a14ac57c8107006605d43a58765043615ec11885ed001a0d9c047800e81070714067407b8d4e1ccc3f0874b0d160d040c6833e80d314ac168865501820bd408981c70e6a1ccc3cb874b0afe0cfc03380ce80bf14ac1688c49025a1c8c2ba8c1e80bb23cc6eb88fe8087010c034402b82a200aa02cc1570055015e0ae802a80a3057c0154045810a00aa021c15b0055010629580410a0208641688659008a01940338d3d0e6a1e5c2bf855300850116076818b008314ac16886590c8a336472a811315862aac63a82170432086c02040278a560b4432c821b0432085c322802715d239540898ac3155631d4020c7d904660714076872504e6042c70a40278a56010419f8341004e179c021c51b00e9010616886590c8a1d243a58af90e66159c2528868804f0b4432c864510c631cc5d68db919e21f6411981c70e4a1cec0b88d37004e041c13940378952278a015c05d0055008e2158051004608aa015c0410042022c02c8095006e05bc015809f0a3a366201bc09502d60114041808b1b2600dc2c48d848083008404580590082025401580bc808305ac04b8bf2806b00d404b8095180100d660281651b5d008e06380051cf2008c0618515197500c60188daf00f636a2018c16b012a369200cc0050186008406385150062052c01a83d10046058c09080010032148404b80c8804700d40638e1b01f202ec02080070045006600c8097012a305a020c0210082) (ReplayFast.packedGroup 2 0x400880030036001400380870102021c00a88f50c52069400640078006026400080071281000e0038021000200240008941000a000c00b801101a20014009800111ea205c168800f0cb232b45d68ba31b7200340938123052e1f6405a800b09be11ac29781448013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27343 : (runProg 6 (evenMask 217) (s27343,get4 s27343 0) p27343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h31 h44 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27343 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z5557 u93 93) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1841,(R Z6849 u31 31),Z1841,Z1841⟩,(R u120 Z2855 120)⟩,⟨⟨Z194,(R Z4947 u90 90),Z194,Z194⟩,⟨Z1113,Z6020,Z1113,Z1113⟩,⟨(R Z2131 u107 107),(R Z7059 u31 31),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3206 126)⟩,⟨⟨Z387,(R (R (R Z5110 u20 20) u84 84) u93 93),Z387,Z387⟩,⟨Z1375,(R Z6316 u31 31),Z1375,Z1375⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7413 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3500⟩,⟨⟨Z621,(R Z5283 u107 107),Z621,Z621⟩,⟨Z1706,(R Z6576 u31 31),Z1706,Z1706⟩,⟨Z2640,Z7720,Z2640,Z2640⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4182 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5626,Z897,Z897⟩,⟨(R u102 Z1899 102),(R Z6875 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u102 Z288 102),Z4996,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1158 71),(R Z6084 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2197 44),(R Z7123 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3325⟩,⟨⟨Z440,(R (R Z5134 u20 20) u84 84),Z440,Z440⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6372,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u48 Z2463 48),(R Z7496 u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3551⟩,⟨⟨Z679,(R Z5353 u90 90),Z679,Z679⟩,⟨Z1753,(R Z6656 u104 104),Z1753,Z1753⟩,⟨Z2663,(R (R Z7760 u28 28) u104 104),Z2663,Z2663⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4392 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5755 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),Z6900,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z6188,Z1210,Z1210⟩,⟨Z2310,(R Z7218 u31 31),Z2310,Z2310⟩,Z3380⟩,⟨⟨(R Z515 u12 12),(R (R Z5178 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6428,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩,⟨⟨Z705,(R Z5395 u90 90),Z705,Z705⟩,⟨Z1788,Z6752,Z1788,Z1788⟩,⟨(R u120 Z2703 120),Z7800,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),Z5950,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z6973 u31 31),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6248,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2358 62),(R Z7322 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3430⟩,⟨⟨(R u76 Z593 76),Z5218,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1659,(R Z6500 u31 31),Z1659,Z1659⟩,⟨Z2586,Z7612,Z2586,Z2586⟩,Z3649⟩,⟨⟨(R u71 Z751 71),Z5471,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,Z6811,Z1822,Z1822⟩,(R Z2769 u118 118),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4152 u20 20) u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z5575 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,(R Z6854 u31 31),Z1860,Z1860⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4958,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),Z6032,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z2151 44),Z7076,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5117 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z6328,Z1386,Z1386⟩,⟨(R u63 Z2415 63),(R Z7447 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3506⟩,⟨⟨(R Z646 u93 93),(R (R Z5313 u90 90) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1734 u38 38),(R (R Z6584 u31 31) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2646,(R (R Z7735 u28 28) u31 31),Z2646,Z2646⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4220 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5666,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1905 102),Z6887,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u102 Z293 102),Z5015,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1167 71),Z6108,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z7153 u104 104),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,Z3341⟩,⟨⟨(R Z461 u12 12),(R (R Z5151 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1546 126),(R Z6384 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R Z7517 u104 104),Z2507,Z2507⟩,Z3568⟩,⟨⟨Z683,(R Z5361 u90 90),Z683,Z683⟩,⟨(R u102 Z1757 102),Z6672,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2668,(R (R Z7771 u31 31) u104 104),Z2668,Z2668⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4554 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5775,Z969,Z969⟩,⟨(R u7 Z1990 7),Z6921,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z5065 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),Z6204,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2325,(R Z7251 u28 28),Z2325,Z2325⟩,Z3386⟩,⟨⟨(R u76 Z525 76),(R (R Z5185 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1635,Z6452,Z1635,Z1635⟩,⟨Z2560,Z7582,Z2560,Z2560⟩,Z3615⟩,⟨⟨(R u7 Z716 7),(R (R Z5422 u93 93) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,Z6766,Z1794,Z1794⟩,⟨(R Z2716 u84 84),Z7830,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u93 93),Z5972,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2086 57),Z6986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3106⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),Z6264,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7334 u31 31),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3446⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5233 u93 93),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u1 Z1672 1),Z6524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u118 118),Z7622,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3663⟩,⟨⟨(R u48 Z774 48),Z5483,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u44 Z1826 44),(R Z6820 u31 31),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u62 Z2781 62),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4160 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5608 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u108 108),(R Z6858 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4971 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),Z6048,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2185 u108 108),(R Z7090 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),(R (R Z5122 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z6348,Z1393,Z1393⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7458 u31 31),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3522⟩,⟨⟨(R Z651 u93 93),(R (R Z5327 u90 90) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1741,(R Z6612 u104 104),Z1741,Z1741⟩,⟨Z2652,(R (R Z7740 u28 28) u31 31),Z2652,Z2652⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4308 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z5676 u107 107),Z932,Z932⟩,⟨(R u102 Z1959 102),(R Z6891 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z305 7),(R Z5021 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z6146,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z7164 u104 104),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,Z3355⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1600 u93 93),Z6408,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),(R Z7533 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3574⟩,⟨⟨Z695,(R Z5377 u90 90),Z695,Z695⟩,⟨Z1767,Z6704,Z1767,Z1767⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7779 u31 31),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4600 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R Z5792 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z6937 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z5071 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z6216 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,Z7276,Z2342,Z2342⟩,Z3413⟩,⟨⟨(R u76 Z575 76),(R Z5196 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1643,Z6468,Z1643,Z1643⟩,⟨Z2567,(R Z7591 u28 28),Z2567,Z2567⟩,Z3632⟩,⟨⟨(R u71 Z736 71),(R Z5429 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,Z6786,Z1814,Z1814⟩,(R Z2740 u61 61),Z3877⟩⟩,⟨⟨⟨Z141,(R (R Z4917 u20 20) u84 84),Z141,Z141⟩,⟨Z1080,Z5988,Z1080,Z1080⟩,⟨(R u57 Z2097 57),Z7010,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z5094 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,(R Z6276 u104 104),Z1361,Z1361⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7356 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3456⟩,⟨⟨Z603,Z5248,Z603,Z603⟩,⟨(R u65 Z1692 65),(R Z6544 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2617,Z7667,Z2617,Z2617⟩,Z3670⟩,⟨⟨Z787,(R Z5522 u93 93),Z787,Z787⟩,⟨Z1831,(R (R Z6839 u28 28) u31 31),Z1831,Z1831⟩,Z2837,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4170 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5619 u107 107),Z882,Z882⟩,⟨(R Z1893 u38 38),Z6868,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z270 u38 38),Z4986,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1139 7),(R Z6064 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2191 44),(R Z7109 u31 31),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3321⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),Z6360,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 (R u44 Z2455 44) 48),Z7478,(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,Z3546⟩,⟨⟨Z657,(R (R Z5338 u90 90) u93 93),Z657,Z657⟩,⟨(R u102 Z1749 102),Z6644,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2659,(R Z7751 u28 28),Z2659,Z2659⟩,Z3792⟩⟩,⟨⟨⟨Z35,Z4348,Z35,Z35⟩,⟨(R Z941 u20 20),Z5696,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6895,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z315 7),Z5034,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z6168,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2256 44),Z7208,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3373⟩,⟨⟨Z484,(R (R (R Z5163 u20 20) u84 84) u107 107),Z484,Z484⟩,⟨(R Z1604 u127 127),(R Z6416 u31 31),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2538 121),Z7546,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3589⟩,⟨⟨Z701,(R (R Z5385 u90 90) u107 107),Z701,Z701⟩,⟨Z1776,Z6725,Z1776,Z1776⟩,⟨Z2695,(R Z7786 u31 31),Z2695,Z2695⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,Z5824,Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z6953,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),Z6234,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2347,Z7301,Z2347,Z2347⟩,Z3424⟩,⟨⟨(R u76 Z583 76),Z5210,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1655 u128 128),Z6484,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2581,(R Z7596 u28 28),Z2581,Z2581⟩,Z3642⟩,⟨⟨(R u71 Z745 71),Z5452,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z6799,Z1818,Z1818⟩,Z2758,Z3882⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4933,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1089,Z6004,Z1089,Z1089⟩,⟨(R u121 Z2117 121),Z7025,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z365 71),(R (R Z5100 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),Z6300,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7385,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3473⟩,⟨⟨Z612,Z5269,Z612,Z612⟩,⟨(R u65 Z1700 65),(R (R Z6552 u28 28) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,(R Z7691 u28 28),Z2626,Z2626⟩,Z3691⟩,⟨⟨(R Z808 u112 112),(R Z5543 u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u44 Z1835 44),(R (R Z6843 u28 28) u104 104),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u63 Z2843 63),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4140 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R Z5560 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1847,(R Z6850 u31 31),Z1847,Z1847⟩,(R u120 Z2857 120)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z6024,Z1114,Z1114⟩,⟨Z2136,Z7062,Z2136,Z2136⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,Z6324,Z1378,Z1378⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7417,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3501⟩,⟨⟨Z623,Z5288,Z623,Z623⟩,⟨Z1712,(R Z6577 u31 31),Z1712,Z1712⟩,⟨Z2642,Z7722,Z2642,Z2642⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4184 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z5628,Z909,Z909⟩,⟨(R u102 Z1900 102),Z6884,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u102 Z289 102),Z4998,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1161 71),Z6092,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2198 44),(R Z7131 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3326⟩,⟨⟨Z450,(R (R Z5136 u20 20) u84 84),Z450,Z450⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6376,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u48 (R u44 Z2467 44) 48),(R Z7503 u31 31),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,Z3563⟩,⟨⟨Z680,(R (R Z5354 u90 90) u107 107),Z680,Z680⟩,⟨Z1754,Z6662,Z1754,Z1754⟩,⟨Z2664,(R (R Z7761 u28 28) u104 104),Z2664,Z2664⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5759 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),Z6911,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z5061 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),Z6192,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2316 u61 61),Z7221,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3382⟩,⟨⟨(R Z517 u12 12),(R (R Z5179 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6432 u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7569 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩,⟨⟨(R u7 Z707 7),(R Z5406 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z6755 u31 31),Z1790,Z1790⟩,⟨(R u120 Z2704 120),(R Z7803 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,Z5956,Z1072,Z1072⟩,⟨(R u48 Z2035 48),Z6976,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1296,Z6252,Z1296,Z1296⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7323 u31 31),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3441⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5225 u93 93),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u1 Z1663 1),Z6508,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,(R Z7618 u104 104),Z2590,Z2590⟩,Z3651⟩,⟨⟨Z754,(R Z5475 u107 107),Z754,Z754⟩,⟨(R u44 Z1823 44),Z6812,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2770 u118 118),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4153 u20 20) u84 84) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z5582 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6855 u31 31),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u120 Z2911 120)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4961,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),Z6038,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,(R Z7077 u104 104),Z2161,Z2161⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,(R Z6332 u104 104),Z1389,Z1389⟩,⟨(R u63 Z2417 63),(R Z7450 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3517⟩,⟨⟨Z647,(R Z5317 u90 90),Z647,Z647⟩,⟨(R Z1738 u38 38),(R Z6592 u31 31),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2647,(R (R (R Z7736 u28 28) u31 31) u104 104),Z2647,Z2647⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4221,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5670,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1923,Z6888,Z1923,Z1923⟩,(R u121 Z2955 121)⟩,⟨⟨Z294,Z5016,Z294,Z294⟩,⟨(R u71 Z1169 71),Z6112,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2244 44),(R Z7158 u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3351⟩,⟨⟨(R Z462 u12 12),(R (R Z5152 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6392,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2509 57),(R Z7525 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3569⟩,⟨⟨Z689,(R (R Z5373 u90 90) u107 107),Z689,Z689⟩,⟨Z1762,(R Z6680 u104 104),Z1762,Z1762⟩,⟨Z2669,(R Z7773 u31 31),Z2669,Z2669⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4556 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5777,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z6923 u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5067 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),Z6208,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2330,(R Z7258 u31 31),Z2330,Z2330⟩,Z3388⟩,⟨⟨(R Z545 u107 107),(R (R Z5188 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1637,(R Z6456 u28 28),Z1637,Z1637⟩,⟨Z2561,(R (R Z7588 u28 28) u31 31),Z2561,Z2561⟩,Z3616⟩,⟨⟨(R u7 Z720 7),(R Z5423 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,Z6767,Z1797,Z1797⟩,⟨Z2719,(R Z7834 u104 104),Z2719,Z2719⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4913 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5976,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z6995 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z5090 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6268,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),Z7337,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3447⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5237,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u1 Z1677 1),Z6528,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2611 u118 118),Z7637,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3665⟩,⟨⟨(R u48 Z778 48),Z5484,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u44 Z1827 44),Z6823,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u62 Z2790 62),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4165 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5609,Z859,Z859⟩,⟨(R (R Z1869 u104 104) u108 108),Z6863,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨Z247,(R Z4974 u93 93),Z247,Z247⟩,⟨Z1129,Z6052,Z1129,Z1129⟩,⟨(R Z2186 u108 108),(R Z7097 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3318⟩,⟨⟨(R u65 Z422 65),(R (R Z5123 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),Z6352,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7468,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3524⟩,⟨⟨Z652,(R (R Z5328 u90 90) u93 93),Z652,Z652⟩,⟨(R u102 Z1743 102),Z6620,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2655,(R Z7741 u28 28),Z2655,Z2655⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4332,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5678 u107 107),Z935,Z935⟩,⟨(R u102 Z1968 102),(R Z6892 u31 31),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z306 7),(R Z5024 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z6148,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2250 44),(R Z7165 u104 104),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3357⟩,⟨⟨Z473,(R (R (R Z5159 u20 20) u84 84) u107 107),Z473,Z473⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6409 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2521 57),(R Z7536 u31 31),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3575⟩,⟨⟨Z696,(R Z5380 u90 90),Z696,Z696⟩,⟨Z1770,Z6708,Z1770,Z1770⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7780 u31 31),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4608 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R Z5794 u107 107),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z6940,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z6224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,(R Z7278 u104 104),Z2344,Z2344⟩,Z3415⟩,⟨⟨(R u76 Z577 76),(R Z5200 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1644,Z6469,Z1644,Z1644⟩,⟨Z2573,(R (R Z7592 u28 28) u104 104),Z2573,Z2573⟩,Z3633⟩,⟨⟨(R u71 Z739 71),Z5435,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1815 u107 107),Z6787,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2741 u61 61),Z3879⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4919 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1082,(R Z5992 u28 28),Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z7016,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5096 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z6284,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2401,(R Z7359 u28 28),Z2401,Z2401⟩,Z3469⟩,⟨⟨Z605,(R Z5249 u107 107),Z605,Z605⟩,⟨(R u65 Z1694 65),(R Z6545 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z7673 u104 104),Z2619,Z2619⟩,Z3683⟩,⟨⟨(R u76 Z790 76),(R (R Z5523 u93 93) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u44 Z1832 44),(R Z6840 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u63 Z2839 63),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4171 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z5620 u107 107),Z884,Z884⟩,⟨(R Z1894 u38 38),(R Z6869 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z271 u38 38),Z4987,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1141 7),(R Z6068 u31 31),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2193 44),Z7112,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3322⟩,⟨⟨(R u65 Z430 65),(R (R Z5130 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6362 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u48 Z2458 48),(R Z7491 u28 28),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3547⟩,⟨⟨Z663,(R Z5342 u90 90),Z663,Z663⟩,⟨(R u102 Z1750 102),Z6652,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2660,(R Z7752 u28 28),Z2660,Z2660⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5700,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6896 u104 104),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),Z5045,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6172,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u48 (R u44 Z2259 44) 48),Z7209,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,Z3375⟩,⟨⟨(R Z491 u90 90),(R (R Z5166 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6420,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z7550,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨Z702,(R (R Z5388 u90 90) u107 107),Z702,Z702⟩,⟨Z1777,Z6742,Z1777,Z1777⟩,⟨(R u120 Z2697 120),(R (R Z7788 u31 31) u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1048,Z5826,Z1048,Z1048⟩,⟨(R u71 Z2019 71),(R Z6961 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),Z6236,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2348,Z7308,Z2348,Z2348⟩,Z3425⟩,⟨⟨(R u76 Z584 76),Z5212,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1656 u128 128),Z6488,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2582,(R Z7598 u31 31),Z2582,Z2582⟩,Z3644⟩,⟨⟨(R u71 Z746 71),Z5465,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z6800,Z1819,Z1819⟩,Z2761,Z3883⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4940 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1103,Z6006,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z7047,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6304,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u48 Z2406 48),Z7404,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3489⟩,⟨⟨Z615,Z5273,Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z6560 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z7699 u31 31),Z2632,Z2632⟩,Z3696⟩,⟨⟨Z811,(R Z5545 u93 93),Z811,Z811⟩,⟨(R u44 Z1836 44),(R Z6845 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2848 u56 56),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4142 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5561 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R (R Z6851 u31 31) u104 104),Z1848,Z1848⟩,(R u120 Z2858 120)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4952 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z6028,Z1116,Z1116⟩,⟨Z2141,Z7070,Z2141,Z2141⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z6325,Z1384,Z1384⟩,⟨Z2412,Z7428,Z2412,Z2412⟩,Z3503⟩,⟨⟨Z629,Z5301,Z629,Z629⟩,⟨Z1720,(R Z6578 u31 31),Z1720,Z1720⟩,⟨Z2644,(R (R Z7733 u28 28) u31 31),Z2644,Z2644⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4200 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5648,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),Z6885,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u102 Z291 102),Z5000,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1163 71),Z6100,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R Z7139 u31 31),Z2202,Z2202⟩,Z3333⟩,⟨⟨Z459,(R (R (R Z5148 u20 20) u84 84) u107 107),Z459,Z459⟩,⟨(R u126 Z1541 126),Z6377,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2469 48),Z7506,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3564⟩,⟨⟨Z681,(R Z5355 u90 90),Z681,Z681⟩,⟨(R u102 Z1755 102),Z6664,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2665,(R Z7769 u31 31),Z2665,Z2665⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z5762,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z6918,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z5063 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z6196 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2318 u61 61),Z7232,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3384⟩,⟨⟨Z519,(R (R Z5181 u20 20) u84 84),Z519,Z519⟩,⟨Z1633,Z6440,Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z7572,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R Z5419 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,Z6758,Z1791,Z1791⟩,⟨Z2706,(R Z7818 u104 104),Z2706,Z2706⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4909 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u93 93),Z5964,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6979,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3071⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6256 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7326,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3443⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5227 u93 93),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u1 Z1666 1),Z6512,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z7620,Z2602,Z2602⟩,Z3654⟩,⟨⟨Z758,(R Z5477 u107 107),Z758,Z758⟩,⟨Z1824,Z6815,Z1824,Z1824⟩,Z2771,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5589 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6856,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4967 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),Z6040,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2171,Z7088,Z2171,Z2171⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5119 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z6340,Z1390,Z1390⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7455 u31 31),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3519⟩,⟨⟨(R Z649 u93 93),(R Z5319 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1739 102),(R Z6596 u31 31),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2649,(R (R Z7738 u28 28) u31 31),Z2649,Z2649⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z5672 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1955 102),Z6889,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z302 7),Z5017,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z6124,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2245 44),Z7160,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3352⟩,⟨⟨(R Z464 u12 12),(R (R Z5153 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1584,Z6400,Z1584,Z1584⟩,⟨(R u57 Z2512 57),(R Z7529 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩,⟨⟨Z692,(R Z5374 u90 90),Z692,Z692⟩,⟨Z1765,(R Z6684 u104 104),Z1765,Z1765⟩,⟨Z2674,(R Z7776 u31 31),Z2674,Z2674⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4584,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z5784,Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨(R u71 Z326 71),(R (R Z5068 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),Z6210,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2334,(R Z7259 u31 31),Z2334,Z2334⟩,Z3390⟩,⟨⟨(R u76 Z573 76),(R Z5193 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,(R Z6460 u31 31),Z1638,Z1638⟩,⟨Z2564,(R Z7589 u28 28),Z2564,Z2564⟩,Z3619⟩,⟨⟨(R u7 Z723 7),(R Z5426 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,(R Z6770 u31 31),Z1803,Z1803⟩,⟨Z2729,(R Z7835 u104 104),Z2729,Z2729⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4915 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5980,Z1077,Z1077⟩,⟨(R u57 Z2091 57),(R Z7003 u31 31),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5092 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6269,Z1341,Z1341⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7340,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3451⟩,⟨⟨Z599,Z5239,Z599,Z599⟩,⟨(R u1 Z1678 1),Z6532,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2612 u118 118),(R Z7646 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3666⟩,⟨⟨(R Z779 u12 12),Z5495,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1828,Z6826,Z1828,Z1828⟩,Z2825,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4168 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z5613,Z864,Z864⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6864 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z268,(R Z4977 u93 93),Z268,Z268⟩,⟨(R u7 Z1132 7),Z6056,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z7101,Z2187,Z2187⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R (R Z5125 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z6354,Z1427,Z1427⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7474 u104 104),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3525⟩,⟨⟨Z653,(R (R (R Z5331 u90 90) u93 93) u107 107),Z653,Z653⟩,⟨(R u102 Z1744 102),Z6632,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,(R (R Z7743 u28 28) u104 104),Z2656,Z2656⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4336 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5681,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6893,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z308 7),(R Z5027 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z6152 u104 104),Z1182,Z1182⟩,⟨(R u48 (R u44 Z2253 44) 48),Z7182,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,Z3359⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6410 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2522 57),(R Z7537 u31 31),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3577⟩,⟨⟨Z699,(R (R Z5382 u90 90) u107 107),Z699,Z699⟩,⟨Z1771,Z6713,Z1771,Z1771⟩,⟨(R u120 Z2693 120),(R (R Z7782 u31 31) u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4616 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5805 u107 107),Z1044,Z1044⟩,⟨Z1998,(R Z6950 u31 31),Z1998,Z1998⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),Z6228,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2345,Z7295,Z2345,Z2345⟩,Z3420⟩,⟨⟨(R u76 Z578 76),(R Z5202 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1649,Z6472,Z1649,Z1649⟩,⟨Z2576,(R Z7594 u28 28),Z2576,Z2576⟩,Z3635⟩,⟨⟨(R u71 Z740 71),Z5438,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1816 u107 107),(R Z6788 u104 104),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2744 u61 61),Z3880⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4921 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1083,(R Z5996 u31 31),Z1083,Z1083⟩,⟨(R u57 Z2100 57),(R Z7022 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z5097 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6288,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u48 Z2402 48),(R Z7364 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3471⟩,⟨⟨Z606,Z5256,Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z6546 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7675,Z2620,Z2620⟩,Z3689⟩,⟨⟨(R u76 Z796 76),(R Z5524 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u44 Z1833 44),(R Z6841 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u63 Z2840 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4172 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5621 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1895 u38 38),Z6871,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z272 u38 38),Z4992,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u7 Z1145 7),Z6077,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2194 44),Z7115,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3323⟩,⟨⟨(R u65 Z431 65),(R (R Z5132 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z6364 u28 28),Z1464,Z1464⟩,⟨(R u48 (R u44 Z2459 44) 48),(R Z7492 u31 31),(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3548⟩,⟨⟨(R Z676 u30 30),(R Z5344 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u102 Z1751 102),(R Z6653 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2661,(R (R Z7754 u28 28) u104 104),Z2661,Z2661⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4356,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z5703,Z943,Z943⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6898,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6176,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2295,(R Z7210 u104 104),Z2295,Z2295⟩,Z3376⟩,⟨⟨Z493,(R (R Z5168 u20 20) u84 84),Z493,Z493⟩,⟨Z1606,Z6424,Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z7552 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩,⟨⟨Z703,(R Z5391 u90 90),Z703,Z703⟩,⟨Z1782,(R Z6743 u104 104),Z1782,Z1782⟩,⟨(R u120 Z2698 120),(R (R Z7789 u31 31) u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5858,Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z6962 u31 31),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z334,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z334,Z334⟩,⟨(R u121 Z1276 121),Z6240,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7309,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3427⟩,⟨⟨(R u76 Z586 76),Z5214,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1657 u128 128),Z6492,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2584,(R Z7599 u31 31),Z2584,Z2584⟩,Z3645⟩,⟨⟨(R u71 Z748 71),Z5467,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1820 44),(R Z6808 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2766 u118 118),Z3884⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4942 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1105,Z6008,Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z7048 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,Z6308,Z1372,Z1372⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7405,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3495⟩,⟨⟨Z618,Z5275,Z618,Z618⟩,⟨(R u65 Z1703 65),(R Z6568 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7712,Z2634,Z2634⟩,Z3708⟩,⟨⟨(R u1 Z814 1),(R Z5549 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R Z6846 u28 28),Z1837,Z1837⟩,(R u120 Z2852 120),(R (R Z4132 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4144 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5562 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,(R Z6853 u31 31),Z1854,Z1854⟩,Z2863⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4954,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,Z6030,Z1119,Z1119⟩,⟨Z2143,(R Z7073 u31 31),Z2143,Z2143⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z396 1),(R (R Z5115 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1385,Z6326,Z1385,Z1385⟩,⟨(R u63 Z2413 63),Z7438,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3505⟩,⟨⟨Z632,Z5308,Z632,Z632⟩,⟨Z1726,(R Z6580 u31 31),Z1726,Z1726⟩,⟨Z2645,(R (R Z7734 u28 28) u31 31),Z2645,Z2645⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4216,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5663 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),Z6886,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u102 Z292 102),Z5013,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1165 71),Z6106,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R Z7147 u104 104),Z2207,Z2207⟩,Z3339⟩,⟨⟨Z460,(R (R Z5149 u20 20) u84 84),Z460,Z460⟩,⟨(R u126 Z1542 126),Z6380,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 (R u44 Z2472 44) 48),(R Z7513 u31 31),(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3566⟩,⟨⟨Z682,(R Z5357 u90 90),Z682,Z682⟩,⟨(R u102 Z1756 102),Z6665,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2666,(R Z7770 u31 31),Z2666,Z2666⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4478 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z5766,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),Z6920,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z6200 u31 31),Z1222,Z1222⟩,⟨(R Z2319 u61 61),Z7242,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3385⟩,⟨⟨(R u76 Z522 76),(R (R Z5183 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1634,Z6448,Z1634,Z1634⟩,⟨(R u121 Z2551 121),(R Z7578 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3614⟩,⟨⟨(R u7 Z714 7),(R Z5421 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,Z6761,Z1792,Z1792⟩,⟨(R u120 Z2709 120),(R Z7824 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4911 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u93 93),Z5968,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2083,(R Z6983 u31 31),Z2083,Z2083⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6260 u31 31),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),Z7332,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3445⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5231 u93 93),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1668 1),(R Z6516 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2607 u118 118),Z7621,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3661⟩,⟨⟨(R u48 Z768 48),(R Z5479 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1825,Z6818,Z1825,Z1825⟩,(R u62 Z2777 62),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5596,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1867 u104 104),Z6857,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4970 u93 93) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),Z6044,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2183 u108 108),Z7089,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨(R u65 Z418 65),(R (R Z5121 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z6344,Z1391,Z1391⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7456 u31 31) u104 104),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3521⟩,⟨⟨(R Z650 u93 93),(R Z5322 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1740,(R Z6600 u31 31),Z1740,Z1740⟩,⟨Z2651,(R (R Z7739 u28 28) u31 31),Z2651,Z2651⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4245,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5674 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),Z6890,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z304 7),Z5019,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z6136 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z7162,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,Z3353⟩,⟨⟨(R u76 Z467 76),(R (R Z5155 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1585,Z6404,Z1585,Z1585⟩,⟨(R u57 Z2515 57),(R Z7532 u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3572⟩,⟨⟨Z693,(R Z5376 u90 90),Z693,Z693⟩,⟨Z1766,(R Z6688 u104 104),Z1766,Z1766⟩,⟨Z2680,(R (R Z7777 u31 31) u104 104),Z2680,Z2680⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4592 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,(R Z5790 u107 107),Z1028,Z1028⟩,⟨(R u7 Z1995 7),Z6934,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z327 71),(R (R Z5069 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z6212,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z7262 u31 31),Z2336,Z2336⟩,Z3412⟩,⟨⟨(R u76 Z574 76),(R Z5195 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1640,Z6464,Z1640,Z1640⟩,⟨Z2566,(R Z7590 u28 28),Z2566,Z2566⟩,Z3620⟩,⟨⟨(R u71 Z733 71),(R Z5427 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1813 u107 107),Z6773,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,(R Z7836 u104 104),Z2735,Z2735⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4916 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5984,Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z7007 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,Z6272,Z1355,Z1355⟩,⟨(R u126 Z2393 126),Z7347,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3455⟩,⟨⟨Z602,Z5245,Z602,Z602⟩,⟨(R u65 Z1689 65),(R (R Z6536 u28 28) u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z7654 u31 31),Z2613,Z2613⟩,Z3668⟩,⟨⟨(R u76 Z785 76),(R Z5519 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u44 Z1829 44),Z6833,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u63 Z2836 63),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4169 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z5617 u107 107),Z873,Z873⟩,⟨Z1871,Z6866,Z1871,Z1871⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z269 u38 38),Z4983,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),Z6060,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u108 108),(R Z7102 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3320⟩,⟨⟨(R u65 Z427 65),(R (R Z5128 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1430 76),Z6356,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7476,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3545⟩,⟨⟨Z654,(R (R Z5335 u90 90) u93 93),Z654,Z654⟩,⟨Z1746,(R Z6636 u104 104),Z1746,Z1746⟩,⟨Z2658,(R (R Z7749 u28 28) u104 104),Z2658,Z2658⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4340,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z5685,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6894,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z314 7),Z5031,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1184,Z6160,Z1184,Z1184⟩,⟨(R u48 (R u44 Z2254 44) 48),Z7196,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,Z3372⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6412 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z7540,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3579⟩,⟨⟨Z700,(R (R Z5384 u90 90) u107 107),Z700,Z700⟩,⟨Z1773,(R Z6722 u31 31),Z1773,Z1773⟩,⟨Z2694,(R Z7784 u31 31),Z2694,Z2694⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4636,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5809 u107 107),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6952,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z6232,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z7298 u31 31),Z2346,Z2346⟩,Z3422⟩,⟨⟨(R u76 Z580 76),(R Z5206 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1654 u128 128),(R Z6476 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2579,(R Z7595 u28 28),Z2579,Z2579⟩,Z3641⟩,⟨⟨(R u71 Z742 71),(R Z5445 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),Z6793,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2757,Z3881⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4929,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,Z6000,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z7024,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z5098 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6292,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u48 Z2403 48),(R Z7383 u104 104),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3472⟩,⟨⟨Z609,(R Z5268 u107 107),Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z6548 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7677,Z2623,Z2623⟩,Z3690⟩,⟨⟨Z798,(R Z5530 u93 93),Z798,Z798⟩,⟨Z1834,(R Z6842 u28 28),Z1834,Z1834⟩,(R u63 Z2842 63),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4176 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R Z5623 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z6873,Z1897,Z1897⟩,(R u57 Z2947 57)⟩,⟨⟨Z287,(R Z4993 u107 107),Z287,Z287⟩,⟨(R u7 Z1148 7),Z6080,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2196 44),Z7122,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3324⟩,⟨⟨Z436,(R (R Z5133 u20 20) u84 84),Z436,Z436⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z6368 u31 31),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u48 (R u44 Z2461 44) 48),Z7495,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3550⟩,⟨⟨(R Z678 u30 30),(R Z5350 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1752,(R Z6654 u104 104),Z1752,Z1752⟩,⟨Z2662,(R Z7756 u28 28),Z2662,Z2662⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4388 u93 93) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5753 u107 107),Z958,Z958⟩,⟨Z1977,Z6899,Z1977,Z1977⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z318 71),(R (R Z5058 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z6184,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2308,(R Z7217 u28 28),Z2308,Z2308⟩,Z3378⟩,⟨⟨(R Z514 u12 12),(R (R Z5170 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6426,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2544 121),Z7554,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3594⟩,⟨⟨Z704,(R Z5392 u90 90),Z704,Z704⟩,⟨Z1787,Z6748,Z1787,Z1787⟩,⟨Z2700,(R Z7798 u104 104),Z2700,Z2700⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4904 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,Z5886,Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z6965,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z6244,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2354 62),Z7314,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3428⟩,⟨⟨(R u76 Z589 76),Z5216,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1658 u128 128),(R Z6496 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2585,Z7606,Z2585,Z2585⟩,Z3647⟩,⟨⟨(R u71 Z749 71),Z5469,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z6809 u31 31),Z1821,Z1821⟩,(R Z2767 u118 118),Z3885⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4944 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R Z6012 u104 104),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z7056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5109 u20 20) u84 84) u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1373,(R Z6312 u28 28),Z1373,Z1373⟩,⟨(R u48 Z2408 48),(R Z7406 u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3498⟩,⟨⟨Z620,(R Z5277 u107 107),Z620,Z620⟩,⟨(R u65 Z1704 65),(R Z6572 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,(R Z7718 u104 104),Z2637,Z2637⟩,Z3733⟩,⟨⟨(R u1 Z817 1),(R (R Z5551 u93 93) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1838 44),(R Z6848 u31 31),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u120 Z2854 120),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27343 ok27343)
