import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 8191291208715307974694) (lf 90117)) (node (lf 2886000675) (lf 900819985864507444) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710789) (lf 1130491477332590612) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 7231790286609372577804) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 221195) (lf 3441021) (lf 107758045675588) (lf 221195)) (node (lf 103915460059301) (lf 918834386655871030) (lf 103915460059301) (lf 103915460059301)) (node (lf 941365585509941392) (lf 1130525563267301412) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007267) (lf 7674539170375017906196) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465171) (lf 16644137080) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 136353669906516) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 1103512763743715396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1941693) (lf 855766398478565398) (lf 1941693) (lf 1941693))) (node (node (lf 8043618171440365453450) (lf 1026906484061798428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311429) (lf 1117015860944126048) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 6125057697579801018376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244321) (lf 1044936279357980704) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3318163) (lf 8191291210914331230250) (lf 1138823)) (node (lf 3557072901) (lf 15435874356) (lf 3557072901) (lf 3557072901)) (node (lf 121510062301381) (lf 1130507970141470742) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355938164705535475786) (lf 7231817308207136849932) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 112711552835717) (lf 954848891969896476) (lf 127550328864838) (lf 112711552835717)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1130517866820010022) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 7674593213570546450452) (lf 958565) (lf 958565))) (node (node (lf 117108525670533) (lf 1117019160485757030) (lf 117108525670533) (lf 117108525670533)) (node (lf 1432179320012849182) (lf 7822338331533634011208) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 53332690034767) (lf 1103509466014089296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 1071939182068957206) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 900819992575541302) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 1130488177992351752) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497435301) (lf 7674611221371986198536) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 8781587015776552484896) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 12348751942) (lf 1409392645)) (node (lf 127005875364007) (lf 1026937269984591924) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 1130511268944838682) (lf 6376005711) (lf 6376005711)) (node (lf 7449960551) (lf 855785093665898508) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695883) (lf 136348502523956) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 954865382698156090) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098999269653250196) (lf 134702926594110) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023655) (lf 936830091722801172) (lf 2023655) (lf 2023655))) (node (node (lf 10134659209) (lf 6863008536317934354460) (lf 10134659209) (lf 10134659209)) (node (lf 6644392003) (lf 9150620998433449492552) (lf 6644392003) (lf 6644392003)) (node (lf 53332689952801) (lf 7674476113383164837896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260681) (lf 8560054946807259938842) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 16644407416) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 1130514566271811592) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805324288167) (lf 882780298453483528) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309887) (lf 936838887815823396) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 882809986475393086) (lf 7231862348606289805445)) (node (lf 1333122666856742920) (lf 7822257256844736544822) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 44535523156041) (lf 137999447277600) (lf 44535523156041) (lf 44535523156041)) (node (lf 909417) (lf 8560226075896518934540) (lf 909417) (lf 909417))) (node (node (lf 1543675923) (lf 14227767307) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 125357748158536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956297288) (lf 138001460543550) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1153058410180968632) (lf 720658409657204758) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 50029859676187) (lf 126454307012636) (lf 50029859676187) (lf 50029859676187)) (node (lf 97926681115941660810297348) (lf 8412724220483030745172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564843680) (lf 675614716802023432) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326229) (lf 8560226083593100328986) (lf 3326229) (lf 3326229))) (node (node (lf 53328528793629) (lf 1117009267364134996) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979607107) (lf 1103472078054785036) (lf 58829979607107) (lf 58829979607107)) (node (lf 860263) (lf 8191291192222633558024) (lf 860263) (lf 860263)) (node (lf 3244363) (lf 101166210547750) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 1071947978161979430) (lf 548871)) (node (lf 11208532131) (lf 1008906378532012084) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 134702523645972) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 666609716570521612) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269899) (lf 3359103) (lf 936856480538820676) (lf 1269899)) (node (lf 103915460010125) (lf 8265123229802647207990) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 6125039689778361270292) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509573) (lf 1008922873824018516) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029098) (lf 14630600794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 138002668585030) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7449862207) (lf 8560172038198548529174) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236557) (lf 100067101294644) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412634141899923931268) (lf 1117019159479009382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162274341) (lf 7674584199774221926408) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227943) (lf 8191210140623480274976) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3440993) (lf 104465953243198) (lf 1204363)) (node (lf 94569074278532) (lf 954873077803057204) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 137998776336406) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 6051252709085342334988) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 1116978478823964700) (lf 8191291228506517274698) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1103509463195516966) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 7674611227969055965204) (lf 2007269) (lf 2007269))) (node (node (lf 1252017190627065862) (lf 819749700650844188) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015844192430) (lf 8265096218100487585864) (lf 105015844192430) (lf 105015844192430)) (node (lf 12913153249393756454942) (lf 1130534362313244752) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293443) (lf 6125039693076896153626) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 1116992774689718326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453641) (lf 1130493675550572552) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074083391570215076) (lf 101164197134344) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 7674593222366639472676) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 111063023157322) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1008926169741606964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 137999044771866) (lf 7449731147) (lf 7449731147)) (node (lf 7449960551) (lf 1044936278015803404) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 1116992772206690358) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 9150566947541339553850) (lf 34638307680279) (lf 34638307680279)) (node (lf 14899888278) (lf 16845832262) (lf 14899888278) (lf 14899888278)) (node (lf 13872496543863466164312) (lf 7674755343157132083220) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416376969) (lf 7379535384781250838556) (lf 12416376969) (lf 12416376969)) (node (lf 14161633475) (lf 9150539935839179931724) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 5903624711100845686792) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244301) (lf 1044936278955327514) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1117002670294368328) (lf 6375858207) (lf 6375858207)) (node (lf 114912455598217) (lf 134699301928968) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266394278) (lf 8191237149027105013768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 936838888352776228) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3375481) (lf 7674755366246876266558) (lf 319495)) (node (lf 1342130965958639626) (lf 112162400469046) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6510223437) (lf 1130534359092019232) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 7010438369321756573716) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5570256915) (lf 15033171975) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 104461457096766) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105595) (lf 738672808166719510) (lf 2105595) (lf 2105595))) (node (node (lf 50031738707987) (lf 8043681221830785957916) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907571876035) (lf 9150611997831264501844) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 7231817306008113594376) (lf 7181475939) (lf 7181475939)) (node (lf 3277079) (lf 738678304516898848) (lf 3277079) (lf 3277079))) (node (node (lf 1297089471455674396) (lf 1117012565899018330) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 113813212455107) (lf 1130496974353940492) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121032805) (lf 1044909887320686600) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 855775194571587622) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 101166478983210) (lf 548883)) (node (lf 11476983971) (lf 1116992771199516724) (lf 11476983971) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 1130488178931875862) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61030211084363) (lf 675616914617319436) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1206980094170578948) (lf 3473791) (lf 8560289157077627813956) (lf 1206980094170578948)) (node (lf 1062944631225090188) (lf 1008906379203444790) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 1130507971215212582) (lf 1745107) (lf 1745107)) (node (lf 2056403) (lf 720657308937617428) (lf 2056403) (lf 2056403))) (node (node (lf 10182981046450943836164) (lf 1026943869403299936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 15033253984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 138004279394374) (lf 14832853149) (lf 14832853149)) (node (lf 210014103650366) (lf 1044917583901933590) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1279039888305635340) (lf 116559775957044) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027628456416746422278) (lf 138004682154094) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076771388835266596) (lf 828753600028393480) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457321) (lf 882793493800976416) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3309923) (lf 999903583229689918) (lf 1597587)) (node (lf 1026915284114751620) (lf 1117002666804314164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8117504253868195217548) (lf 1130534358420930582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893029) (lf 7231844329804901122060) (lf 893029) (lf 893029))) (node (node (lf 1216014782356865030) (lf 125355869429860) (lf 999913472794493008) (lf 1216014782356865030)) (node (lf 12550856883) (lf 7822320309438543102010) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 1130511270018580522) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 936849887495585812) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 981879287236476956) (lf 12282159251) (lf 12282159251)) (node (lf 860289795624386718) (lf 8265123239698251857992) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321423) (lf 1071984262515638376) (lf 15101321423) (lf 15101321423)) (node (lf 3416479) (lf 720660607472500762) (lf 3416479) (lf 3416479))) (node (node (lf 8117414155484147122316) (lf 13423181896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852101) (lf 134702523547656) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 1044936277747367944) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 882806693040783396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 1044949475108126800) (lf 11074084997)) (node (lf 7046750245) (lf 1117012562409111604) (lf 7046750245) (lf 7046750245)) (node (lf 14027448523) (lf 1103472079396962336) (lf 14027448523) (lf 14027448523)) (node (lf 16040902830) (lf 882782498684698636) (lf 16040902830) (lf 16040902830))) (node (node (lf 9731940489) (lf 954865384644313146) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 1026922976736215098) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830104726) (lf 16443179096) (lf 135254830104726) (lf 135254830104726)) (node (lf 141303956300009) (lf 8560226080294565445652) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416458889) (lf 8412553052910864777244) (lf 12416458889) (lf 12416458889)) (node (lf 46734143692867) (lf 1026932872340865100) (lf 46734143692867) (lf 46734143692867)) (node (lf 123710025113761) (lf 666607516339306504) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211535) (lf 8191210137324945391642) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 1026932876770050124) (lf 14966595743) (lf 14966595743)) (node (lf 114362699776136) (lf 1130531058946473992) (lf 114362699776136) (lf 114362699776136)) (node (lf 1108016365720846502) (lf 74772696842248) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162439) (lf 1044925280483475492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3473785) (lf 8191291221909447508030) (lf 1368199)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 134702523777060) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 8559964871516177481748) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 15301959780) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 126457528238156) (lf 16644513974) (lf 16644513974)) (node (lf 1558297154224209946) (lf 1130531062570352702) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2105589) (lf 765694405930991638) (lf 2105589) (lf 2105589))) (node (node (lf 102815008792731) (lf 918820093004709916) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 9150593986731289870426) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181459523) (lf 693629115311538184) (lf 7181459523) (lf 7181459523)) (node (lf 3195163) (lf 747685503771656224) (lf 3195163) (lf 3195163))) (node (node (lf 15100813471) (lf 1117015864433901664) (lf 15100813471) (lf 15100813471)) (node (lf 927853687049044106) (lf 1130514566540247052) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032805) (lf 5534689831825006821388) (lf 8121032805) (lf 8121032805)) (node (lf 3244369) (lf 882796792335859750) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 1044928579018211370) (lf 1138821)) (node (lf 15235113123) (lf 14227767348) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 1103473178237517846) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930564976683) (lf 6051225687487578062860) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112710479126669) (lf 85771235524636) (lf 999913472794427462) (lf 112710479126669)) (node (lf 11745452199) (lf 1035927976967716918) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 137999849930790) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 7674584206371291693076) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1117015861950873696) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916332482716) (lf 136354743648356) (lf 103916332482716) (lf 103916332482716)) (node (lf 14832804045) (lf 138002265997386) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 8191291199919214952470) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 11543593012) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106338197510) (lf 1130484879457419272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 7674593206973476683784) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244331) (lf 909815091565248544) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3457381) (lf 936856486981271620) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1026932871938015284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898083468) (lf 1130496975293464602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 1138740) (lf 8781650092559614853200) (lf 1433745)) (node (lf 12550824083) (lf 8412634134196832010298) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 138000118513706) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798647) (lf 8560145015501272629268) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 94568469839900) (lf 100615985488019) (lf 100615985488019)) (node (lf 6644342851) (lf 9150593976835685220424) (lf 6644342851) (lf 6644342851)) (node (lf 1008928926708908190) (lf 5682227753418909384712) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3383707) (lf 738675007189975066) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 15033794656) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 1130511267736879112) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118569510) (lf 7453340364479616499720) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3506491) (lf 1044936279626416164) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 1071978769453793374) (lf 13221601413)) (node (lf 303113) (lf 1117018059967332404) (lf 303113) (lf 303113)) (node (lf 16040714443) (lf 134702523744288) (lf 16040714443) (lf 16040714443)) (node (lf 7449976937) (lf 7674755338759085572108) (lf 7449976937) (lf 7449976937))) (node (node (lf 14026940553) (lf 13422911560) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 112163608428616) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 134706147819630) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284712) (lf 8781695095570539806740) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165137297544) (lf 116558702215196) (lf 101165137297544) (lf 101165137297544)) (node (lf 55531042086981) (lf 8265123246295321624660) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 8559955857719852957704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326223) (lf 1044919782925189146) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 981901278542774356) (lf 12819095703) (lf 12819095703)) (node (lf 1044949476249731208) (lf 1130484879725854732) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 57731273498697) (lf 7674755336560062316552) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 882806693175001126) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490069641) (lf 3219847) (lf 1071961172301512766) (lf 13490069641)) (node (lf 783720904639398026) (lf 7822320307239519846454) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556881) (lf 134701180829732) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 828747003763834900) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 868359) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 123159530176596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 134703328460868) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007277) (lf 1071957876451164182) (lf 2007277) (lf 2007277))) (node (node (lf 120409073868947) (lf 9150566931048665137180) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853765) (lf 1117012562409242714) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 720650711867850760) (lf 15369789635) (lf 15369789635)) (node (lf 3440925) (lf 765699903489130528) (lf 3440925) (lf 3440925))) (node (node (lf 15100813457) (lf 1117019162968784998) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 1130534357749841932) (lf 1679437) (lf 1679437)) (node (lf 8121032777) (lf 6124985642184786214924) (lf 8121032777) (lf 8121032777)) (node (lf 3391829) (lf 1044926379994955814) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 8560226090190170095654) (lf 155653)) (node (lf 3422871587) (lf 918834384642424884) (lf 3422871587) (lf 3422871587)) (node (lf 42336231399437) (lf 1130493676355878932) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 666609715362562060) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 352267) (lf 3473789) (lf 1044942872669372484) (lf 352267)) (node (lf 95119232770189) (lf 9150503894947532996662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 1103509463061299236) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 693635712381304852) (lf 2007251) (lf 2007251))) (node (node (lf 46731190509587) (lf 981896878281670732) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276699) (lf 123159932829786) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 1130534361507938372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1810621) (lf 8781505945485701529622) (lf 1810621) (lf 1810621))) (node (node (lf 8043618172539877081226) (lf 9150611967044938924060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182341) (lf 1035953265735155812) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 828752500516749320) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 1071957877122252832) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3342687) (lf 8560226092389193351210) (lf 1204359)) (node (lf 6778429477) (lf 868404) (lf 6778429477) (lf 6778429477)) (node (lf 130306155323589) (lf 1130511268676403222) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164705535475754) (lf 693631313126834188) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112711552966797) (lf 981870490002604060) (lf 1044957166320730182) (lf 112711552966797)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 134701315194918) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 747678907909849108) (lf 958549) (lf 958549))) (node (node (lf 954848892909928580) (lf 1117019160754192486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911309487) (lf 8265060189303468556360) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338139) (lf 1130531063778312272) (lf 6510338139) (lf 6510338139)) (node (lf 3252619) (lf 8560289131788860375062) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 954863188104085558) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 1103469878763061256) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041039229124) (lf 765686709349597192) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391797) (lf 8781695102167609573408) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3457383) (lf 127555697705030) (lf 2483134469)) (node (lf 819750800901554310) (lf 1035944469373550644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 137999044624410) (lf 7449747535) (lf 7449747535)) (node (lf 909419) (lf 909828289194442764) (lf 909419) (lf 909419))) (node (node (lf 1302663) (lf 136348770959412) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 8265123232001670463546) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005335) (lf 138001461477438) (lf 14967005335) (lf 14967005335)) (node (lf 16577781943) (lf 81369766608916) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 100066027552796) (lf 12416376981) (lf 12416376981)) (node (lf 13624713411) (lf 1117002666804592712) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 630578720528236552) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 855785094605422618) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 954873083708735560) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745161) (lf 936823497136144392) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526567) (lf 7453367386077380771848) (lf 131407143526567) (lf 131407143526567)) (node (lf 3350935) (lf 90165859631140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3473779) (lf 936853181466984510) (lf 1105927)) (node (lf 1400875) (lf 8043618185729653817398) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 1130514567882424352) (lf 6510223439) (lf 6510223439)) (node (lf 909393) (lf 999876089399148556) (lf 909393) (lf 909393))) (node (node (lf 1812111379) (lf 14228217940) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 126457259802696) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481672) (lf 1130514569895690302) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056411) (lf 8191075027137100775446) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 10469851164) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681115943860034904068) (lf 1008922871877861460) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214430625952) (lf 8559964864919107715080) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162391) (lf 1044919782925336602) (lf 3162391) (lf 3162391))) (node (node (lf 158331889238044) (lf 1008926174841929818) (lf 158331889238044) (lf 158331889238044)) (node (lf 99739700883462732043010058) (lf 1130493675819008012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 8560226073697495678984) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260747) (lf 999900283486847014) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 8781695105466144456742) (lf 155659)) (node (lf 11476967587) (lf 1026920777309929524) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162573) (lf 1130517865612050452) (lf 59928820162573) (lf 59928820162573)) (node (lf 136355080093896) (lf 8191020978444014092300) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1400971) (lf 3383707) (lf 8191291225207982391364) (lf 1400971)) (node (lf 130303739076749) (lf 8412697182392592056374) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 101166210785318) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 828750302298767380) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 1117009264881107028) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 136354072559706) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 16845045830) (lf 15101305051) (lf 15101305051)) (node (lf 210014640652382) (lf 8781532967083465801750) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15944730714125) (lf 1409076) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 137999716098084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280644) (lf 738665111585325064) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 8560145022098342395936) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3473761) (lf 909831590682116158) (lf 1335435)) (node (lf 125355869642914) (lf 981894675969933364) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793800333) (lf 1130525562327777302) (lf 121509793800333) (lf 121509793800333)) (node (lf 893035) (lf 6125039685380314759180) (lf 893035) (lf 893035))) (node (node (lf 7527046286980775231620) (lf 1409159) (lf 8560226109981379395658) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 12483117114) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1130534359494672422) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 765693306419363860) (lf 2007253) (lf 2007253))) (node (node (lf 1252030384766599174) (lf 11544002588) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015844192414) (lf 8412670170690432434248) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101321435) (lf 134705744511064) (lf 15101321435) (lf 15101321435)) (node (lf 3318163) (lf 828750302701420570) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 12483657786) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 1103473177297993736) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 909828288926007304) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 747687704002871332) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 999910180299456586) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1026940568519524404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1130525562596212762) (lf 6375989319) (lf 6375989319)) (node (lf 7449960527) (lf 7674701295563557027852) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 12482723847) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 8412724206189379584058) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104726) (lf 138002266783818) (lf 135254830104726) (lf 135254830104726)) (node (lf 1693419988264583272) (lf 909808494495481876) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805747849) (lf 7527109337371195686940) (lf 10805747849) (lf 10805747849)) (node (lf 15235375299) (lf 981896876067078220) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 6051198663690790535176) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293453) (lf 7453340374375221149722) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 954875282731991116) (lf 10805829787) (lf 10805829787)) (node (lf 128106595131529) (lf 137997836812296) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166999206) (lf 8560172030501967134728) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3227973) (lf 8560226089090658467876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3408249) (lf 909831584239665214) (lf 581639)) (node (lf 1342130966965346314) (lf 116560447045686) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6510223433) (lf 1103473179177041956) (lf 6510223433) (lf 6510223433)) (node (lf 974965) (lf 675621312663830548) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 119860458373196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 138001460691006) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056429) (lf 828753600967917590) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 8265042150715703230492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 1035944469642133588) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 693629114103578632) (lf 7181492323) (lf 7181492323)) (node (lf 3293463) (lf 7674584212968361459744) (lf 3293463) (lf 3293463))) (node (node (lf 158336117121054) (lf 1026943871886327904) (lf 158336117121054) (lf 158336117121054)) (node (lf 120410416455883) (lf 134702523580428) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047258185) (lf 8560289124092278980616) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 8560145025396877279270) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 999900283755282474) (lf 548899)) (node (lf 12013854883) (lf 12482723892) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 1130491477466808342) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61030211084331) (lf 7674521151578461880332) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 1044946171204288582) (lf 9887797112474035109892)) (node (lf 1062952877763674252) (lf 9150593966940080570422) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698586323) (lf 1103489671985922086) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 7674566191972782178324) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645083369476) (lf 1035951068658057312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685107373) (lf 136354475212896) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 134706147213382) (lf 15101305045) (lf 15101305045)) (node (lf 1720439936224313406) (lf 909809594007109654) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1279038238836817932) (lf 119858310889524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 1103458883646619656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304034852) (lf 7010510420318724866056) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522857) (lf 936836688792567840) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1044939579503476798) (lf 1597603)) (node (lf 125355869642884) (lf 954875276826345524) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707800064226900869260) (lf 1130491477735243802) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893005) (lf 720652910891106316) (lf 893005) (lf 893005))) (node (node (lf 1187979) (lf 136350985707640) (lf 1044949469739286608) (lf 1187979)) (node (lf 12282388643) (lf 8265042167208377647162) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 138000118366250) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147447) (lf 101165002588180) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 1008900885000749084) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 9150566955237920948296) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 1103512766159634536) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 7674566195271317061658) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615890572) (lf 13691617356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874309) (lf 138001058430984) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 1071957875511640072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 101166076182564) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 1071971072872398928) (lf 13221568645)) (node (lf 319497) (lf 123152416636980) (lf 319497) (lf 319497)) (node (lf 14966989007) (lf 1130493677161185312) (lf 14966989007) (lf 14966989007)) (node (lf 16040706222) (lf 936825693676290060) (lf 16040706222) (lf 16040706222))) (node (node (lf 10805715085) (lf 1008908577555300359) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 9150611983537613340730) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 138003608961118) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956299961) (lf 8781587009179482718228) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 828750302433935496) (lf 837755299711893532) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490593) (lf 7674512142180183867400) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244303) (lf 8781505947684724785178) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1035940076024807500) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249731208) (lf 1103512759717183496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 999873890375745544) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 8781695104366632828964) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8560226103384309628990) (lf 1122313)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573321) (lf 138001058660388) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 8781325800401094754324) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 13691076684) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1130534361105285182) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2105581) (lf 936849887629803542) (lf 2105581) (lf 2105581))) (node (node (lf 102814874558611) (lf 9150503880653881835548) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840344261) (lf 1026940568922259546) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459491) (lf 8559982879317617229832) (lf 7181459491) (lf 7181459491)) (node (lf 3244315) (lf 7674593220167616217120) (lf 3244315) (lf 3244315))) (node (node (lf 10805813393) (lf 125355869159524) (lf 10805813393) (lf 10805813393)) (node (lf 981897982156300426) (lf 1130525561656688652) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121032777) (lf 5682263784414951669772) (lf 8121032777) (lf 8121032777)) (node (lf 3260753) (lf 909818389160575014) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 909820589123387434) (lf 1204357)) (node (lf 8338730055520019054755) (lf 14630469684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849541) (lf 1130494776001740822) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076801099) (lf 6125012663782550487052) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 112711552868493) (lf 10469212167) (lf 1044949469739221062) (lf 112711552868493)) (node (lf 12819226795) (lf 1116992771199942710) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1103492970520854566) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 738671708655091732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10537312389) (lf 1117015860944044043) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 15435907174) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1130525565817438282) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 8560226081394077073430) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 136350985551924) (lf 103914654638235) (lf 103914654638235)) (node (lf 1646665) (lf 1103464381204840456) (lf 1646665) (lf 1646665)) (node (lf 130307766132933) (lf 747672310840082440) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260715) (lf 936836689329520672) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 107764488273988) (lf 1409359877)) (node (lf 100617059360931) (lf 1117004865827602484) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 134702523695130) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 7674593209172499939340) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 116557292929076) (lf 8781695128555888640080) (lf 1695889)) (node (lf 837769598262853778) (lf 918836585679126586) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 1130525563669954602) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 882786895523250196) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 1116987276057837596) (lf 12282159251) (lf 12282159251)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 15302230116) (lf 4228128799) (lf 4228128799)) (node (lf 57729259970569) (lf 134699301781512) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 7674701293364533772296) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 1071984267011932264) (lf 11074183301)) (node (lf 860197) (lf 136347495776308) (lf 860197) (lf 860197)) (node (lf 16040845519) (lf 138001058627616) (lf 16040845519) (lf 16040845519)) (node (lf 7449976913) (lf 909804096448970764) (lf 7449976913) (lf 7449976913))) (node (node (lf 14027071633) (lf 13691347020) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 116561655005256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346960968) (lf 138004682702958) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9445854497302812360888) (lf 693636811892932630) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165808402568) (lf 119857237147676) (lf 101165808402568) (lf 101165808402568)) (node (lf 46734412128261) (lf 8412697198885266473044) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714698912) (lf 7231799291609604079624) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178773) (lf 909811793030365210) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 1008922876307046484) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 1130485979237498892) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 909801897425715208) (lf 7047274597) (lf 7047274597)) (node (lf 3457353) (lf 101166210400294) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900799099506311300) (lf 3375485) (lf 8781650082664010203198) (lf 900799099506311300)) (node (lf 837765199746654346) (lf 8265042165009354391606) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085524113) (lf 1130514568150859812) (lf 123709085524113) (lf 123709085524113)) (node (lf 13651122103079349665842) (lf 7010456383720266088468) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161240211) (lf 868363) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 125358553464916) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 138001863344196) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007261) (lf 7231979443291280621590) (lf 2007261) (lf 2007261))) (node (node (lf 6862900449933387776138) (lf 8412724189696705167388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907571875973) (lf 1026943867457142880) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 7674566185375712411656) (lf 15369789603) (lf 15369789603)) (node (lf 3490077) (lf 855785095008075808) (lf 3490077) (lf 3490077))) (node (node (lf 1008894837821505680) (lf 136350985551978) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921925) (lf 1103464382010146836) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 6272559594774731063308) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 8560199068592405823526) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 8781587019075087368230) (lf 548869)) (node (lf 6644097059) (lf 954863182198259764) (lf 6644097059) (lf 6644097059)) (node (lf 59928551710733) (lf 1103473178103300116) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355080093924) (lf 7453151215494289850380) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 614411) (lf 3506557) (lf 7674755369545411149892) (lf 614411)) (node (lf 103915460059277) (lf 8265096208204882935862) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322158224) (lf 1103512761596231716) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007219) (lf 8559982885914686996500) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 1117004867103031372) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911211163) (lf 125358956118106) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 138002265882694) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445858999802391134396) (lf 882787995034877974) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1286173) (lf 1035913683316555804) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162520101) (lf 7231862342004387381256) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293473) (lf 7674701306558673305632) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335431) (lf 3375457) (lf 999892582073565226) (lf 1335431)) (node (lf 125905692565667) (lf 16643981364) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 1130514567211335702) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164705535279146) (lf 7674539165976971395084) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 6346382602072256233604) (lf 1008892087766876188) (lf 1071984262045827142) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 123157785346106) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 137999850078246) (lf 48933972369477) (lf 48933972369477)) (node (lf 958517) (lf 8560036929110215540756) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 136348770959466) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 9150503904843137646664) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034719) (lf 1071971068376105040) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260675) (lf 8781695096670051434518) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 1008906383632629814) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933703852103) (lf 1130491476527284232) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074085041039229092) (lf 855785093397463048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 828753601907441700) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 130854232637510) (lf 4630618117)) (node (lf 1035923583015338118) (lf 116555346772020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1130514567479771162) (lf 5302214727) (lf 5302214727)) (node (lf 909415) (lf 936849886958714892) (lf 909415) (lf 909415))) (node (node (lf 1433735) (lf 12214951990) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 8486484160886587736122) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16577716375) (lf 134703329247300) (lf 16577716375) (lf 16577716375)) (node (lf 2023607) (lf 999880487445512212) (lf 2023607) (lf 2023607))) (node (node (lf 10805764233) (lf 8264961085922410414108) (lf 10805764233) (lf 10805764233)) (node (lf 14161584323) (lf 8265096220299510841420) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 8559919828922833928200) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178765) (lf 936849887898239002) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 981894681473007688) (lf 4228112407) (lf 4228112407)) (node (lf 99135754527527676485861384) (lf 1103496267042521096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135805726941351) (lf 7674728314962298044424) (lf 135805726941351) (lf 135805726941351)) (node (lf 3547567) (lf 1071946878650204196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3506547) (lf 104459510792254) (lf 73735)) (node (lf 58827831861283) (lf 837769593363054646) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750395977) (lf 87968782680096) (lf 53331750395977) (lf 53331750395977)) (node (lf 893033) (lf 1071933684510818316) (lf 893033) (lf 893033))) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 13422641224) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 936853183950094398) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 8781370837496880168982) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342723) (lf 9150593983432754987092) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 5903651732698609958920) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 8781695098869074690074) (lf 3211543) (lf 3211543))) (node (node (lf 1297089471455674396) (lf 1026940573351444570) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 99740291179273090748661770) (lf 1103473177566429196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 8781587002582412951560) (lf 8121032807) (lf 8121032807)) (node (lf 3293515) (lf 1044936279760633894) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 855785095679164458) (lf 548875)) (node (lf 12013838499) (lf 1035927976698888244) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 1130531059751780372) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355080077512) (lf 8559955859918876213260) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1663115) (lf 3408255) (lf 8560226106682844512324) (lf 1663115)) (node (lf 846771849111306380) (lf 8412724203990356328502) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 134702523793446) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 7010483405318030360596) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 1117009265149542484) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227824150619963546) (lf 125359358771296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 138003608223814) (lf 14832853205) (lf 14832853205)) (node (lf 210014640652350) (lf 936831191234428950) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888187405) (lf 109962706092084) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 16845283398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280612) (lf 8560027915313891016712) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 882793492593016864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3490145) (lf 936853188446388286) (lf 1597579)) (node (lf 1026915284114751620) (lf 1008916274136809524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886822541) (lf 1103509462121775126) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742821) (lf 828750301761896460) (lf 7315742821) (lf 7315742821))) (node (node (lf 253963) (lf 1409163) (lf 1044946171204403274) (lf 253963)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 138001058709546) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 8560054943508725055508) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236402182) (lf 900814493943660572) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105015844126878) (lf 954873079279550536) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025195727) (lf 138004682096728) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326211) (lf 7010483408616565243930) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 900822191598796858) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 936849886690279432) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 8560036937906308562980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 114361558040656) (lf 9463472261)) (node (lf 319525) (lf 1035947767908483124) (lf 319525) (lf 319525)) (node (lf 7449731143) (lf 1130531060154433562) (lf 7449731143) (lf 7449731143)) (node (lf 7449927759) (lf 855760900920426508) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695919) (lf 12483354682) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 8486511182484352008250) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510501014) (lf 134704134553680) (lf 16510501014) (lf 16510501014)) (node (lf 1693419988264583256) (lf 936830092259754004) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416458901) (lf 8043618171436002656284) (lf 12416458901) (lf 12416458901)) (node (lf 1017928978064244931) (lf 1008918473831350348) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025212113) (lf 6124985639985762959368) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326221) (lf 7674701303260138422298) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 981896880496263244) (lf 10805829783) (lf 10805829783)) (node (lf 128107132035209) (lf 1130525561388253192) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108013067185963174) (lf 909801896486158344) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3260741) (lf 8781587017975575740452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122439) (lf 3424633) (lf 8560199081786545356862) (lf 1122439)) (node (lf 10994736881380117200906) (lf 119858981978166) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396644407632502292552) (lf 1130494776941264932) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958563) (lf 7674521155976508391444) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 15033524320) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1130525565012131902) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2056413) (lf 7674593214670058078230) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 9150485866255372320796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 1117009263874359380) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 7453178234893030866952) (lf 6913024067) (lf 6913024067)) (node (lf 3326231) (lf 738678305724858400) (lf 3326231) (lf 3326231))) (node (node (lf 10805829789) (lf 1035951071141085280) (lf 10805829789) (lf 10805829789)) (node (lf 120410282221763) (lf 1130507969470382092) (lf 120410282221763) (lf 120410282221763)) (node (lf 860261) (lf 8781650052977196253192) (lf 860261) (lf 860261)) (node (lf 3178833) (lf 882796791127900198) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 855777393594843178) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 13422362676) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 1103472078725873686) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930565173323) (lf 675616915825278988) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1207006482449645572) (lf 3539327) (lf 1071967769371164742) (lf 1207006482449645572)) (node (lf 8707709974640019669132) (lf 1026920777712959542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 1130511269750145062) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 720657310145576980) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 123154631311456) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 126459138850916) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 138004682096710) (lf 15101305037) (lf 15101305037)) (node (lf 17249018081) (lf 8560199059796312801302) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305586188) (lf 123156845822004) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12027736542807803314182) (lf 1130480481410842632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474425541) (lf 7231871349203642138632) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162411) (lf 87966836375584) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 1071961177267748926) (lf 7158066364012550996100)) (node (lf 1368103) (lf 981896874993221684) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1130493676758532122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 7674566187574735667212) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187975) (lf 425991) (lf 1071971067906162768) (lf 1187975)) (node (lf 12282388627) (lf 9150485882748046737466) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1130514568553513002) (lf 117112149942421) (lf 117112149942421)) (node (lf 974951) (lf 7674701299961603538964) (lf 974951) (lf 974951))) (node (node (lf 1302679) (lf 1026915283510263836) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 8486511190180933402696) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 1130534363923857512) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 720660608680460314) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 14228488276) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 1130507969201946632) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 7231979435594699227144) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 936849888569327652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 122058139484248) (lf 10000375941)) (node (lf 860199) (lf 1117015860944044084) (lf 860199) (lf 860199)) (node (lf 16040730831) (lf 1130494776672829472) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 76971720097804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 13422362631) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 1035930175990972474) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 134705745166440) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 999880487445659668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87970997764232) (lf 109961632350236) (lf 87970997764232) (lf 87970997764232)) (node (lf 55530505183301) (lf 1035940071595622476) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890896033) (lf 666607517547266056) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260687) (lf 7674728324857902694426) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 112161729626188) (lf 12819095707) (lf 12819095707)) (node (lf 127556839309448) (lf 1130534357481406472) (lf 127556839309448) (lf 127556839309448)) (node (lf 7047274597) (lf 1044909887320539144) (lf 7047274597) (lf 7047274597)) (node (lf 3227975) (lf 828755801064947750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989884648439812) (lf 3539321) (lf 999903577189843006) (lf 1188989884648439812)) (node (lf 102816082649251) (lf 12214681654) (lf 102816082649251) (lf 102816082649251)) (node (lf 123709085556937) (lf 1130507971080994852) (lf 123709085556937) (lf 123709085556937)) (node (lf 811091) (lf 6051225691885624573972) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 136353133035596) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 138001863196740) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105565) (lf 101165136805910) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342661) (lf 9150612001129799385178) (lf 112713432342661) (lf 112713432342661)) (node (lf 106993846205060452603936802) (lf 6051252706886319079432) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3277083) (lf 8560036935707285307424) (lf 3277083) (lf 3277083))) (node (node (lf 15100813469) (lf 1117018063457157220) (lf 15100813469) (lf 15100813469)) (node (lf 981896882577490058) (lf 1103509461450686476) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 991337) (lf 5903624713299868942348) (lf 991337) (lf 991337)) (node (lf 3342673) (lf 936839987327451174) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 8560199070791429079082) (lf 1335429)) (node (lf 1351717) (lf 15033172020) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 1130496975025029142) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076604459) (lf 828747003226963980) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 10469212171) (lf 1071971067906097222) (lf 95118293049477)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1130514568285077542) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 828753600833699860) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 1117018060974129252) (lf 14295474325) (lf 14295474325)) (node (lf 4228341815) (lf 136354877866086) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1130534361910591562) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 999881586957287446) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 837769597792239670) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 1130485978969063432) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132901) (lf 8560036922513145774088) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309867) (lf 8191291205416773091360) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 1071964475802632260) (lf 2483101701)) (node (lf 127005338427555) (lf 981901273039798324) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465227) (lf 138001058578458) (lf 5436465227) (lf 5436465227)) (node (lf 130307430383788) (lf 747674509863337996) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1302667) (lf 123154362794036) (lf 1071978764487606360) (lf 1302667)) (node (lf 29140480991253) (lf 9150503897146556252218) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 1130531061228175402) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2040055) (lf 7674728321559367811092) (lf 2040055) (lf 2040055))) (node (node (lf 12282224791) (lf 10469408796) (lf 12282224791) (lf 12282224791)) (node (lf 5570617411) (lf 9150611991234194735176) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 6124949611188743929864) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 747682206444732442) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 15436447846) (lf 6375612447) (lf 6375612447)) (node (lf 57730333810761) (lf 137997836664840) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726957799) (lf 855758701897170952) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244351) (lf 7674701308757696561188) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 882809985267433534) (lf 13221666949)) (node (lf 7046733833) (lf 102266795671606) (lf 7046733833) (lf 7046733833)) (node (lf 1071978771065200842) (lf 1130507970812559392) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 909421) (lf 936825694213242892) (lf 909421) (lf 909421))) (node (node (lf 936836693155217544) (lf 14227767303) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015642841255) (lf 119860189937736) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297300) (lf 1130511271360757822) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1153058410315284664) (lf 8559982887014198624278) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165808386184) (lf 123155772080156) (lf 101165808386184) (lf 101165808386184)) (node (lf 97926090784102505085681668) (lf 981901274113589332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 675614715594063880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 936833390794637338) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 1026937274816561236) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 1130488178260787212) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032807) (lf 8560199052099731406856) (lf 8121032807) (lf 8121032807)) (node (lf 3162443) (lf 909828290939273254) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 3391869) (lf 8781695118660283990078) (lf 1138699)) (node (lf 837764100167843978) (lf 9150485880549023481910) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229322191048) (lf 1103496268921569316) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023669) (lf 7231817312605183361044) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 1138794) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 126458065109076) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 1130525565414785092) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007229) (lf 855766397270605846) (lf 2007229) (lf 2007229))) (node (node (lf 8043492070650799079562) (lf 1008892085552283676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377247941) (lf 9150612004428334268512) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 720650713075810312) (lf 15504007363) (lf 15504007363)) (node (lf 3178785) (lf 936849888300892192) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 837769590141796404) (lf 1335331) (lf 1335331)) (node (lf 59928820162635) (lf 1130485979774369812) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108608659657) (lf 828743704692031500) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473749) (lf 8781559997477323096102) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155655) (lf 3227993) (lf 1044926379995103270) (lf 155655)) (node (lf 6644129827) (lf 981884780365135924) (lf 6644129827) (lf 6644129827)) (node (lf 59928820162629) (lf 1130494775867523092) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 7674512144379207122956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155211) (lf 3539325) (lf 8560199085085080240196) (lf 1155211)) (node (lf 130303739125901) (lf 9150539923744552026166) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229187940496) (lf 1130534359360454692) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056439) (lf 6051252713483388846100) (lf 2056439) (lf 2056439))) (node (node (lf 29139004465157) (lf 981901276059746388) (lf 29139004465157) (lf 29139004465157)) (node (lf 102816351084699) (lf 126458467762266) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 134704133701702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986733119) (lf 7674728322658879438870) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143888236565) (lf 1116978477548781596) (lf 18143888236565) (lf 18143888236565)) (node (lf 7822338331541218279556) (lf 1117018059967381604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 738665110377365512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 855771896036704288) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 3408225) (lf 1044928579018358826) (lf 1597575)) (node (lf 125905692565637) (lf 918844280247222324) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301325) (lf 1130517865746268182) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355929156955920744490) (lf 693631314334793740) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7526974222789667537028) (lf 85771235967004) (lf 936859779073704010) (lf 7526974222789667537028)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1130525563401519142) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 8781397857995132813332) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 94568469397532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 860289795624386718) (lf 8043735289215570313288) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087583) (lf 1103512764549021776) (lf 6376087583) (lf 6376087583)) (node (lf 3285391) (lf 6051252716781923729434) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 1026920782142144566) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874311) (lf 1103472077786349576) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003056068993060733092) (lf 882806691161735176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 747687702794911780) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 936859785516154954) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1117009263874179124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 1130517866014703642) (lf 6375989323) (lf 6375989323)) (node (lf 909391) (lf 101164465717260) (lf 909391) (lf 909391))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 981886980462428218) (lf 1499191) (lf 1499191)) (node (lf 16510599378) (lf 16443179078) (lf 16510599378) (lf 16510599378)) (node (lf 2039929) (lf 1044916484390305812) (lf 2039929) (lf 2039929))) (node (node (lf 12416458903) (lf 102265050841116) (lf 12416458903) (lf 12416458903)) (node (lf 15235326147) (lf 954875278302806092) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 5682263782215928414216) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195149) (lf 101165405241370) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1008916279237279816) (lf 6375596055) (lf 6375596055)) (node (lf 128107132035269) (lf 1130517864806744072) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108016365787996386) (lf 882780299661443080) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3178821) (lf 909817290588504100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3252619) (lf 1044939574134489150) (lf 188423)) (node (lf 1342104577679573002) (lf 109963377180726) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 5436448841) (lf 1103509462792863776) (lf 5436448841) (lf 5436448841)) (node (lf 860241) (lf 8781695091172493295628) (lf 860241) (lf 860241))) (node (node (lf 3422773267) (lf 14630871130) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 1130517868430622782) (lf 52232909905995) (lf 52232909905995)) (node (lf 25502318700) (lf 7674584207470803320854) (lf 25502318700) (lf 25502318700))) (node (node (lf 50031738740763) (lf 7822320292945868685340) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853827) (lf 1026937270387376212) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 7010456377123196321800) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 6125057710773940551712) (lf 3227927) (lf 3227927))) (node (node (lf 1297089471455674396) (lf 119858311020634) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 99740291233317385788735498) (lf 1130494775330652172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274569) (lf 999873890375893000) (lf 7047274569) (lf 7047274569)) (node (lf 3342667) (lf 1071957877524906022) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 936849888971980842) (lf 286739)) (node (lf 15235063971) (lf 100062672109620) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386436) (lf 1130534358286712852) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030211084387) (lf 8781316788803793485836) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1155085) (lf 3441023) (lf 1044942872669519940) (lf 1155085)) (node (lf 1062952877763674276) (lf 8486511180285328752694) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6107586579) (lf 138001058676774) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 7231844334202947633172) (lf 2056419) (lf 2056419))) (node (node (lf 10182836931262867980292) (lf 1117012563684425818) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224218816401005428890) (lf 126458870415456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 134705744511046) (lf 14832853197) (lf 14832853197)) (node (lf 210014640521278) (lf 82469278236694) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1279039888305635348) (lf 112161729380404) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412670172896167501956) (lf 138002266234954) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678058756990325784612) (lf 8781388844198808289288) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408169) (lf 7674728328156437577760) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335443) (lf 3514795) (lf 104465953390654) (lf 1335443)) (node (lf 125355399856260) (lf 109958276907060) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132676) (lf 1130531059885998102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742797) (lf 7010483400919983849484) (lf 7315742797) (lf 7315742797))) (node (node (lf 647199) (lf 116559776374868) (lf 8781695125257353756746) (lf 647199)) (node (lf 3959873587) (lf 7527172404258653405242) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1130507971483648042) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 991351) (lf 855785094202769428) (lf 991351) (lf 991351))) (node (node (lf 10256632915856606773254) (lf 954857689472204828) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015575691422) (lf 9150539933640156676168) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195679) (lf 1130534363252768862) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 7231844337501482516506) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 102266124976186) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259986953) (lf 1130496974085505032) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 101164197281800) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408183) (lf 855785095276511268) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 999913478834339920) (lf 10000343173)) (node (lf 2617548809) (lf 119853881704500) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 1130534358689366042) (lf 7449862223) (lf 7449862223)) (node (lf 16040902862) (lf 7674728317161321299980) (lf 16040902862) (lf 16040902862))) (node (node (lf 7600842271574581133446) (lf 12483387450) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 1008908578226700346) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16510599318) (lf 138002669437008) (lf 16510599318) (lf 16510599318)) (node (lf 1693419988130267224) (lf 8191291198819703324692) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416360585) (lf 8264979100320919928860) (lf 12416360585) (lf 12416360585)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 7010429355525432049672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162383) (lf 855768597501820954) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1008918478260535372) (lf 12819112095) (lf 12819112095)) (node (lf 127557309112516) (lf 1103509461182251016) (lf 127557309112516) (lf 127557309112516)) (node (lf 1108016365787996326) (lf 936823494653034504) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342661) (lf 999889283538681892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3449251) (lf 936853182003937342) (lf 1237127)) (node (lf 96218878664867) (lf 123157516910646) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912858317001) (lf 1130496975964553252) (lf 114912858317001) (lf 114912858317001)) (node (lf 974947) (lf 675621313871790100) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 125358016593996) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 1044939575007182910) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2056381) (lf 8781397859094644441110) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 8265060165114212745244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 1008926170412744794) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 7674539163777948139528) (lf 6913024035) (lf 6913024035)) (node (lf 3162395) (lf 828753601639006240) (lf 3162395) (lf 3162395))) (node (node (lf 123705863954589) (lf 123156845903968) (lf 123705863954589) (lf 123705863954589)) (node (lf 8043708269824413548682) (lf 137998105100300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738633) (lf 8781695088973470040072) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211601) (lf 7674728331454972461094) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 882798991359115306) (lf 1106053)) (node (lf 12013887651) (lf 13690830900) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 1130493676490096662) (lf 121510062301387) (lf 121510062301387)) (node (lf 59930565173291) (lf 8559964867118130970636) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 95118293082253) (lf 94568470110236) (lf 114355115524166) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 9150611981338590085174) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 134701315047462) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 6125057704176870785044) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 1117015860944044039) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 15301689444) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1130517869235929162) (lf 15101304989) (lf 15101304989)) (node (lf 17249009888) (lf 936831191771381782) (lf 17249009888) (lf 17249009888))) (node (node (lf 88521223397525) (lf 125355869110324) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736546106405347334) (lf 1103463281693196296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425509) (lf 747672309632122888) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195179) (lf 1044923081460072480) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3424613) (lf 107764488126532) (lf 1089541)) (node (lf 6912663591) (lf 1008918473160097844) (lf 6912663591) (lf 6912663591)) (node (lf 8707854107422429315212) (lf 1130494776270176282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 720652912099065868) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 425995) (lf 8560289163674697580624) (lf 1302673)) (node (lf 12550824099) (lf 8265060181606887161914) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1130517867088445482) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 855765298966937620) (lf 974903) (lf 974903))) (node (node (lf 1499287) (lf 1035922482765021212) (lf 1499287) (lf 1499287)) (node (lf 5033730115) (lf 1008916274808094792) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 5460866824533992112136) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 8191075029336124031002) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 14631141466) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745221) (lf 1103489669972656136) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 855758700689211400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 101166076330020) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 130854232637528) (lf 11074117765)) (node (lf 7046750217) (lf 125351439925300) (lf 7046750217) (lf 7046750217)) (node (lf 14966972619) (lf 1130496975696117792) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 1044912086343794700) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715081) (lf 13422878792) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 1116994970223198266) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 138004280049768) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185273) (lf 1044916484390453268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808402580) (lf 112160655638556) (lf 101165808402580) (lf 101165808402580)) (node (lf 55531042054213) (lf 1117004865827848268) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 8191020976244990836744) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293455) (lf 8560172040397571784730) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 1117004869317623884) (lf 14966579355) (lf 14966579355)) (node (lf 127557309112456) (lf 1103463281961631756) (lf 127557309112456) (lf 127557309112456)) (node (lf 66527500755045) (lf 1071931485487415304) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260743) (lf 855785095410728998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 1044939574134636606) (lf 13490004101)) (node (lf 6862972516324592599178) (lf 136351656640566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724066449) (lf 1103489671851704356) (lf 114912724066449) (lf 114912724066449)) (node (lf 811059) (lf 6125012668180596998164) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 15436177510) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 119860995244116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350171) (lf 1103496271069052996) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105533) (lf 1044936278686892054) (lf 2105533) (lf 2105533))) (node (node (lf 120409073885339) (lf 981870487788011548) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377215173) (lf 1035947768177016922) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 6125039683181291503624) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 8781397864592202580000) (lf 3375389) (lf 3375389))) (node (node (lf 123705863938193) (lf 126455380787302) (lf 123705863938193) (lf 123705863938193)) (node (lf 981897982089117834) (lf 1103512759985618956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 860233) (lf 6051198665889813790732) (lf 860233) (lf 860233)) (node (lf 3375445) (lf 91265371258918) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 936842186887659562) (lf 1597573)) (node (lf 3557072931) (lf 15301640244) (lf 3557072931) (lf 3557072931)) (node (lf 112713566560397) (lf 138001058545686) (lf 112713566560397) (lf 112713566560397)) (node (lf 58830516477995) (lf 7010456379322219577356) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 10470121500) (lf 122052099637318) (lf 112710479093893)) (node (lf 12819226791) (lf 112162668904506) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1103496269055787046) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 747678906701889556) (lf 991349) (lf 991349))) (node (node (lf 14295408773) (lf 1117018061242564708) (lf 14295408773) (lf 14295408773)) (node (lf 4228309023) (lf 16643981418) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1130525566220091472) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1044917583902081046) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 12215222326) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166964805) (lf 1103466580228128776) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474179749) (lf 765686708141637640) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326251) (lf 8560226086891635212320) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 114361557975110) (lf 4630585349)) (node (lf 127005875298467) (lf 1008922871206674484) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 1130507970409906202) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 8560036924712169029644) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 123154631229492) (lf 1071984262045827160) (lf 1433739)) (node (lf 1387172460461703204) (lf 8265096210403906191418) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9003002017000365523092) (lf 1130534359763107882) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 882786896731209748) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805764245) (lf 1116978477548339228) (lf 10805764245) (lf 10805764245)) (node (lf 6644359235) (lf 1035937872572366920) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 630578719320277000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 7010528444612839030810) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1409130) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 1103492968507588616) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777063) (lf 8560145008904202862600) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 7674728330355460833316) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7674728344649111994430) (lf 13221798021)) (node (lf 860169) (lf 7527109351664846848054) (lf 860169) (lf 860169)) (node (lf 1712209) (lf 1130511269347491872) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 8191291194421656813580) (lf 7449944145) (lf 7449944145))) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 123158724870216) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248486494280) (lf 104461456949310) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1121531563521933496) (lf 7674566193072293806102) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 9150566961834990714964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005126304) (lf 7674521149379438624776) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227925) (lf 8191291202118238208026) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 116559776137300) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1130491476795719692) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274569) (lf 936823495189987336) (lf 7047274569) (lf 7047274569)) (node (lf 3195211) (lf 936849888703545382) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 3416479) (lf 936856480001867844) (lf 106507)) (node (lf 837765199679471754) (lf 8265060179407863906358) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8265082710607389065360) (lf 1130517866685792292) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056437) (lf 693635711173345300) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 14227947604) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 1103509465208782916) (lf 120410684874907) (lf 120410684874907)) (node (lf 1941725) (lf 7674701301061115166742) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539944263818) (lf 9150593952646429409308) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289221) (lf 9150621011627589025888) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8560009900915381501960) (lf 15504007331) (lf 15504007331)) (node (lf 3211553) (lf 101165807894560) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 12214255668) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 1130488178797658132) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 7010429357724455305228) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490133) (lf 936839987864404006) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p38275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c22780b0a3d70a7c03891e385aa090a8efc29f00e2090c16a8cac80131bbc375829f010e4774147871b0dda1b8c00e802f006646cc8eb80b7019606d40ee81cf015202941fb81ad07f2061400481d923bd002601791b303fa020c8f1806723d600228f6c84f0ee947ae12c91e91996053c5e051e98106112430e91e784d246668cc8796801330d4640800918f5475e14f91d6a3cb09645d951e38dde1bac14f91dd051e1b948f0833105aa0b8c60f51e1805e46cc01986e3019607740ec83f718223094615861d09d2279a8efcc1d187232ec65a80810013039422784e900114776372821104fd1c6e38d91d919b5476e2d68398a3b31b9416a83288e371c6c8ddcc870d221a1c655824f17aa336c4fcc14909991c9e3938769024d1c6e8ec89f9050632fc041871b036a07740ec81d51a5e30c462790d122f3019c8dd4c0f858e0ca238dc71b030a46fc62791791956094c5ea8cdb02a2053c6348187181d45e6038829f041245e4121471b8e362f54195825322f232aa8cfc1bf024d34d60cc91be8e371c6c634815119b52e462fe822e8e371b8c8cf91d7019a0a7c655806906560b1c66d82d7186234b45c881270ec61c6c3be81e50a7614fc69a51d9a39e27e28ebc6e50659475643c8770a39f1bbc37586e505260a5c045829b239d474e372918b816e462a8e8c297239f082c13f50f987f21b8c20f84191a2a340c694806b087e0cd41ce91cd1a5e115c29c853b21f11f4643b87d0a39b10fc03581c3239702c43a9872323931f541c847e38ee21c7e43c8750801305b43b887750e3e1c9c3a887e3016200241f151c78efa07928e2c1e3238702c48e0d19b0ef946fe37286e302ff02240bf51bd8dca073c19651bb81ca46e605887530e461d9c09451b784a632aa8dac057010e1bbc37680d104520294017814f035a46ce0ea917ca3631dfc8d7c8790eb927e68cb86e5065a27e414f8cab049a08ac64351ad911621728d2c6e50116469288ac41907e52e4606f80e517211e3604691148e571cac3c651ab82a22f528d4c88d234f21fc423519d8dca1b8c8ce51a5853609ea115c22b003a08ca8d1c6e523430b5c194519f836a1b9437181b70372313c61891778112467269ac5391a5d27e68bb8d3513f146760798182a33721dc3a751998e3e46263a880b0a1a3112c68a4d358dca030c062833093f345dc8c9831b23320a7c655825504a634d45ea918900f643444fc5199a2ee1b94198919783ba07642aa5195a31a321a2aac6910aa9464e3729191816e02e4198518f80e20a7c8c6c2090485215e038829f0412091239ac73510ad462e05c832ca3131bac347867f00a2014c2d451878d5e1c348c2d0cf0d91460e00f8033045145fe02990f2972345f462749f9972245fc30085fd13f627e431591818d6a2226386873991121ce443dc87b0dcd45fe37586e90dc61a3c343867f0b461b641b9836913f627a445989d707ea0f7468e5177a2ee45d28bec6e50dc645ee0448182a1a32e442e986af21a145e616a8cdaa2ef0b5c66d51758d221a1c266432b8dca0ca619580c9065144f626c846b0be644f21b8c6ab06e2146425c5151a2a21eca8b9c6ab0db945c610982150d351cde39b8872a2df04dc175516d8d62178c364516b82ca063a8b4c8690e7222248b3c6af0e1d4596435916390fe1e8a8abc0db03f51526373854922ae21f28b0c64313e5457e88c80348e63203c398888d22bb1adc38747ad91161eb28adc54522b31fe48abc87f104d455635584910a36047425d51539112454644587a0a2370b043d2c6e722361e92366c69f0d992186430867a8ff721bc3fd480d901a222c3bb514f902a20bc3dc514d91162032399c7330f620b3a8a5c6e506160c3415b8278a2931de48a3c86f0f49451601780310b01450e14c8278a283146431b837d085d44fe38586691112222c428513d8d921514243c86d10de20a223ec47d0176121a89dc6a90b461bfc25c5139803600c41c35137841a082c8985135861644c4045820b053609e2899d1331bbe0e9c6e85133a256378c1d58dce861f1b94189830ea2631b94187512f816e02ec29c512d8d7a1b7a895c3bd074a3752894c7d7224f213c3b4512583a214e2891c0c1018e00d2890c631223f1a842c9911d8dce20dc88dc86f11014466106820f0d35445e0468bcd222b115c1fb51138d7a1b62888c45b019d443e28a8434a21b1a2434a84caa2171aec36f481990ee2062884c5150871441e05a80c303f544164e083131559440e03683cd00f51b8635386e0a203154487fc453090943f606481faa1f701b41e5807aa1f30e442abc46d0fa221dc3f645558d0e132a267c4cf0d1613222a7c5570aaa1c122a6c54f0a9a1c1287bc453090a02dc29c50f5978213a45e650ef811a0d0c87750f380da03641e4807aa1e307442a884530a7143be20a845107dd43b631d86910d0643ae28e83170e0943a628e8704a1cf0f7431790e589da438e373880d21c3222c43d50df8c5e0f7431250dd8d3e1b2c2c6886b106b21fc41a50db8d221a0c31d90d98a2a1c1286bc3dd09e5435607880fb0359434e239847b019d4346365870d219f21a4866c88b1111432e07d817ca1931a5434585cd0b8e0a8412150c78d3e1acc3664497892a125c01a50c584220a6412550c38c66103a364c69f0d914306233846b169d) (ReplayFast.packedGroup 6 0x34d63728aab232e288a608c93101121bbc34986870dd6072c69a91cf1821312634f9244988345f407681b298230bb45ff829282a7491c393807302a60bbc58f4bff8dca49625edc0ff02a9054e49886930d0e054c5ed82e88f6b21fc3da479b80ca06e40f181270f1747bc3c04763909e1e6a393c78b17fe1c9c0a68c3c8e4f491c3c58bff058e04dc608872700ce04b43b188770e7649745d0825904be094c61a8c4d186e016c1048c49045e497c2cf803f188149760a78c3ca4b71fd43e1874c8e971e74410874a8f17491c16380ff187a496c0a3815118222e8462480670076497461f81c50f161d8c43b873b24bf01d41d68c42a4bb0b5492b525b8dde1bb407f81ad12c61bb407f867f0d2212ec511810b15fd4966108829904fd495e1298c36a4ab0e8c620525392621552928c6cb249f1b9c435887f10f91e4642c8790a49b470c0f4524b909e1d52923d1d3248d1cde39b87fea493121c2a352478656488c0929174a48b1abc36552438ac614e2920c88d101f21fc407486d90de21b291fc7570161488e61f893118411fe643f87f8a42f1a9415582c0a3c70aac17c51d38dca46928dad0f123e54696555831d14e946862d6864ea32f0aac15f515199c6112467950f581121b9487a511783aa0cc287ac27d04f600bc064917c9263074c4984cd781121b8c37280ed033a0602636c2af063a0be2629c2a318531154329475d8eba21e439e47699872187462240ad8ed2002438d80ad191e0934129825518e62ecc66b91d323c24772611d0f51741305e22d8652981f11540674c038c9a0cc2600c6e503b20b5c1984bfd84b231b25efc0d1241d2f76151865297b703b48d940ad815a1da43914b99841208a25c5cb8b17322f640c38bdc973306340c48bfe97173004619818b17bd149e3528526925f1b941778328815b02b43b4c2a30dca465c196464d8196194a119c43b0ca502b632680ad046606d437186e513ce26bc12681670ed205440a487268ed31b944d7831b22fa00bc00d822917162664293c2ab22a102b611980ad036a01a48d286e30dca19344f389af04a6095491c81670a4e2ebc5e88ba1040245f4134802f003600c406f80ed0f3208b488b8b9910ce167c5e0872117720cdc02480148e4f488c60881b718251936321871a84671c6c03491a52346303c129823302a205345ce8baf0c9a2e62119c253046a485c1268c0f0e36468c03491a5029e08cc6378c1718061936041820101c21c9c3264233a34a08cc041807f236a2fa2119cc0f0e36468c03491a5046630748f181270ed2213c3aa80b1089a32ca119c0510cfe1bb4348814f0976314c12a8c0f0e36468c03486ef0dc61b9410091b5046608a40d9802b005e0604326884f0ed21e2c6178c2917fa167c61184ab17b60634497478b824e03940708bfe8c9b01a43aa878b0162193411c4c53849a094c60791a300d2469437786ed0dc61b946098c57174a46846298083029e300407081270ec646d4114887717be06cc015802f0e8a01040c08091031630ca3cac8770f2948f62268443087648ac3ac52178e361a3c3438bbd0b6a174490b523b81ca48c291cc24d04a62ea28d0c051049a314a8cec7810e7f219c39f47238dca4684004919d0e361b8c60d87230372071c62a8ca721e248be3318ca0a33b1b9403e8081010630dc64481d523391c8e0048c1b00ce1c6c91980b10ea61c8c3b3922ea46f0b1c918522fa45e48d60338128a467113464c523180ce47e2917c0df01ca48ba8a8c2bf22a20be23d9c88b0f6548be8d98c36a45b032c198522b8dc602341f98bef08323422914c6451635489e35282bf22ca1b2a912c151175d488e0dc81bf1865488664e85b51a091d1e43c8746a1c319ec37390e110b9487e39c870ea43b1a7c39c9166a437433441951ad8cf646b4419521990f21e5a90bc64313ed48560db8189242702c404992118e9e21dc3a2520f810e0134052520d8dca190c56a520b8dde1bb4904c04d009e06c288ac45122291d66224844d1a091cbe3ec80b10e5e1d62903c723240b1d4c05852038cc632da900c8670fa947fe034806b193147f62da91e8a22b021c3719114a3e31b94349868705d60ca28f4c33b073146768be829b183f00bc13f4c0f8dca303a498c0892339002600491cf234a1c6c4988c1f1959478e06f80e5236630e260fc71b001224c414f86e501060ca419682c705c606d40ee81d5183d47860289102a3bb198c66751bd811a11440674931a39e469414f80710dca1b8c16a91bd0662090c05e80cb036a07740ea803303fa0fdc8ee806723be24c48f48c4523e2346a498c6ef0dda06bc3718be91872315c65a8cbb031213a449851dd83b202f48d291e11839002614f8071001208248f1829f0e361b948eb81b503ba07640ea8329058e47728fdd1fb016147be4338766a3bb021c8ee91df183f307c61e806701ca049c8f791fb8ece219c3a951f981621d4c097c7230ece04ba8fbc663178d47d63318c26a3e7198c62351e5837e070c61551df8102020c61c40098012475a8b0c8770ec5002600486ef0dd60a7c04391dd051e01c438d86ed0d1e19fc05b81b503ba07640ea81cf23be020c8f9824305aa4794026807b015202940d68115006a0d942d491610446190c4cc51f3982e30d464091f1889e45e28cdc0b123361cea8f7cc1f19a6)) (q (ReplayFast.packedGroup 6 0x1cba957cc1b1a1a0ea419d843d010201940e080b10ea6219c3ea91f1872616b43284c1ba3e2306c15080cd017e13a40e180810dc64a741f9841507ee0ccc32785ad1932481e032844b240e4ab603287d507260e8c1298c94a54b094c644529d854247328f8cc1b0542033405f84e90dc647341fb833323e249d61298ca0a3e34a8c64cc253193147361298c9c983730a494c91cd09d2070c60d808100ca345c22080b10ea21d4c43c88670f2e1f5493a8d170882031c8f8529785264a6a93ac6570b5a3414908c44100ca0ea41cb51f19a0a0ea4133806503fa004c100839324ea32728e6c4e9239a4aac9528cb2a39b1b9465a808b17fe4a7260dcc1b239a0a8c94b8ceca39b04bc3729297065a33b260dc16502ce02040328c1b239a117c95682a3251647c401c92110121484e01380cea39b306c04086ed0dc61bac909808d08b20fcc1fb8333068610e404792ad05464a2c8e68ce0a55b4a64909cc1b09d204bc3728ce305460cb260dc4e90dc61b9417a9213004a008401380c5018e09fc60d4c019802334a94bc6e505ea32ec0458bff053a09fc94b8ca6a5331164329521389d21b9417a92131966022c5ff829d04fe082c94c92ab8dca022c14e827f00661b8c22c83f6a5334a6464e521385ea13a40b2816701020194371844b25564ab422f8455255232d493d808d07e600e41fc9212a55b13a409786ed0dc61bac950808d08b20fcc1fb8333068610e406992a3019e0a7465b52ab889613a404080650dc64a9422f8455255232d462b927b011a0fcc01c83f924294aa622a92a7853a194a952c4e90dda1b8c37586e52542023422c83f307ee00cc19983430872023c951927b053a09fa951c081239b0ea48e652a18dca32d40458bff053a4a7613f8c9d04164a661278c7aa51b2fe488a8d28a51733b46738bed09d24a7293dccbb17d232dc2749115196949e668a8c610eb2110c0c4922aa4cf0bd492ac61d04d548ee61584e9184946561fc83f2a31b019409450d181d6048a62fc1530ed31da462743e78c3a0f9a610c2c70485306e1fb8cb4929347646694647831225221f0c2f50022004c0b783e104d904be06580c90ca604bc93c8c1b24b2477c0da80650012191c60d9259025e49e48ef81b500ca1b948688c21016246343a98c3318ae219c17a8aab0faa187462f518d83a204bc60d925921a249e48ef81b500ca02c43aa884f0f7e1c249458cbb05ea0c84163918d04b23202868d279183649648ef81b500ca31a493181d11a5e43440588755109e1efc1908259232934d61c883a31a0533f6199834324aa0e4262fcc21019602f403286e30e12192467e81d118c60fdc630833306860e4c1d18c5e99fb032c05e80650dc6346c1fb8d0d06660d0c67e4c21a51e113c6104c6fa4763072610c44d03a23432323d28d18ba30fc6798caf19da07348f88c21016203943a888790f2e1f7c323861d09d20f9c00982688c8f06d48f880b10ea6219c3ea923724f504be60d80cb0192194c00486ef24b249e437586e51a6a191c6278cbf25360a3c1048c1b24b249e49318c4f036a032406180650486336c16382d9064230c43de80e5025d191e60d80cb0192030c05e86e304b2191c1218c6f23a600cc104861d24cd191e93c8c1b24b2477c0da80650c8e02c43aa884f0f7e1d3c43b877d0dc60b1c19086430e4e2c240b281e29a6b49e460d925923be06d40328c3f19e6191c05882590ea631d494c8867231a30843b382c71a691d663ac8d15088a347294fc74f01614a7688a8ce2a5370bd44d5529998ea330c16c918c9837032c0648653183549de2258c42a3e3112c6704c1ba3e2076460d80c9017a1b9493b8cab19e634bc94c8cbf04fe082c1278c86a53349e46278081036a0194868928581621d4443c879705ea08041335277a3e2076460d9279250a329c6768c4b253232ec17a9277089a343293bd2991976080493c8c4b010206d406580bd00ca1b8c05887510ea621e443387970faa09b430e8d1b07ee343419983430b6a33f693b8cfca533032405e86e504fe4a5e105824f19014a168f881d904a64a1294ac081192a2f9c01f818901254a4e2da9276a523187413451f18aaa306e8f881db04a6306a947c44d18c14a360e881dd18b9217e43f885f0cf54a2e62581d118654a2637186e514da0c7455152858e1232428f8d28504a6049406580c923e2194c391528785ea0c82942c1250d261a1c17682531922474c941864319554a0e06592818192194a5fec28317f949fe2d68656a4fb1d540584cd784fe082c5fe4c07807200ec5f38cd7180d31be92c918d18dd49ee06580c9018602f43718ce307ee3384019833323b6092a93cc1d724a5463606480c32319465616380c90186465293bc3a3072549d62d68244a4e716fc32b5271889e4342937c0650259470605891c103d549b622380b0a4d747bc3b9471f802a02c438f871ca4d320843ce5263a4c6313a933c3f718f549960668484a4c70bd465f47cb90ce1f2a930c20b05251f663e187d8a4234844058525f80ae0a0c92ec20b04511f8e17a80b10fc605aa92cc08b17fd492e10491ea9733016c5cc524780ca024403a92458e7e1d2269ac0e5024d304617a82668f47020c1334153a48e1c9c12c89bf18221e8c0a947918f2221c23d1c69f04be3124435887f0f4634d28bed24b0161) (q (ReplayFast.packedGroup 6 0x4c945928d875a2f74675528ba32a32540408065251602c43a988670faa0e44199833b1a324732945c0130f121b8c0db8653054648ae67390f118b9465664a8013232a481c5c75195992a004c5c790f98ca60a8c95d4ca585c60cc219ec44d00ca3294199833b1a32488419e83969a331b8c68bc08d07ed3296226806507220e641d685b51949325609780cd0dca004c3c48453192a0cb46734d0381621d4c43387d5075233ee19d8390992b1e2422d8013171f198c67946479a2e34a430e864695ab1e5c8ca46478d1e1a1c3728ad51941004e3c48c9505ea004c22b8cfb0c8e32649038d190c9634524d6c443240e3452323ccfb0f12004c22b8c9505ea113421f8647240e0234371845707ee0d0c097853907e60bd413186ef0dd61b9493a911508ea0a4c5c789ac8c8f0234371878908ae0fdc1a1812f0a720fcc040815f0dde1bb43728d0321f24a3469483a321e211d463481af0c8d33ee3718789025e004c22b85390a7602341fb834306660fcc1fc81c101020194058874f0ea621dc43387450fda1f5467d8cf5007e499c04a922aa4cf0ed42364cfb80ca0e445c7c3ad074633ea009c013171e341464a801305ea49561ef8d189a5b1df40f54d198dca2aaa5c7c445087e1d6468b929d1851004e64a81c101020194058875110f21e5c0098b8f232a34125c7c0130f122e3c68a9207193125260e0808112912e3e22d8d148027325404081c100ca02c43a988670faa1d4443c879705ea1e2428f8d2d232a2e3c19e801307210cf61d68d1880271e5c0408013067a09b430990e4a32b0bd404092549a5b1e2469691951a3a468622d9206a32b325404081c100ca02c43a988670faa1d4443c87970ee20f8494982a124cd34b669691cc908f211c43f888d0e1534b664a808103820194058875310ce1f543a888790f2e1dc4131831b0f120f848ca928b1a5a0a948d08398a527325404081c100ca02c43a988670faa1d4443c87970ee21e241f091951a59499e93383909a5b0194945839107320eb42d686571a594a2e229845b1a514656032928a992b07043c48081232a023464a921117fe4aac64c844d236d484604686e308ae0fdc1a1812f0a720fcc0af86ef0dda32cc658843f074632dc88a90f108ea2fa40d78c570312255264ac6e308ae02341fb8343066601949088bff255602c43a988670faa46dc64c806507220e641d185b5192948463718457011a0fdc199806519661cbc9495195a32a48442268cb301162ffc94ac253246548460e0808100ca02c43a988670faa484492c8cb51966496419d929380ca0e441d68cb8a5170ea41c85211a32a32640e091cd01020194058875310ce1f5419d8cdd07220eb46524cd781161b9466b4cdd86760194058875310ce1f5466e51958f12465468e87590382020403280b10ea6219c3ea8d1506764844933c3ad1a5948460328390a32b116c8ca92078542194a8cac45b254e4a92600cbf31a0a32cc21e92a91a112fce222843f196a4aa468b494981ca0b2c918478998021e248ca89490102070469786e31a1a1134046806501621d3c43b87450cc6347c88a845117c62fca56ac5d10b6a2b528cac7891a3646544a4cced04a62524653519598021e246978449010201940e080b10ea221e43cb919524b2499c65d51958f124ac269ac8670faa47f266ec5b507311e2660092990f1234d4679808d24e2070c04080650dc602c43a788770e8a00243318ce719ba4a2a69ac1c301021c24938806501621d4c43387d50e9e21dc3f687451a2a4a8c04686e3251a34a466ec45117c7465495a478998024a643c48be319e6023437180cd07ee0d0c19992710386020403280b10ea6219c3ea8cdd1932481c2da872299bb3004679806519c232449498cdc97c7023437180cd07ee0d0c19992710386020403280b10e121d4c43387d524e2019469a8d148f132f8c60092b719e61b8c94c808d24e2070c040812f00ca02c43a7875310ee219c3a287891932484495f911521de11441f983f707f2009c19980cf255a036c2da929518a948469388081038633cc03280b10ea6219c3ea92c10b6a4842960cc910e471c8c64752bf825e01943728ca119ce08042da8331058e08e2909d21307ed4a8e03283a9011a1b8c291839108da0ccc1fc83f497c704bc34386e50d224a8c5f19259195e0a7c95ec33105c613425f1d2a3254a2f8c14d92bb84a632425f1d2a518024a8c67992990dc60234372827f00660fd41fc820b04f61a1c34785d124e2070c040806501621d3c43b8745256a2f8c05192b38c8619149068165130933ce38d8cf2a5474a640468c0124e2070c04080650dc64acc06683f307ee0fe41998343256e49646598cb1254600fc93d92b981621d3c43b874501294ade6008709236d4ace600929924e2070c040806501621d3c43b87450e124aca95ac03901292f8e5f3824f17c54ace0468081025e1b8c3728cbf04fe00cc10583f5190e0fe487c803d012a2fe294cc4e925324acc671829f23994ace2748c0118354a6660084e91a3a04bc3728709065a338a60dc7091a39300660d8c0125664a62600cc1b256630a460d8c0125670a84958c253194d47c621e8065067647c2957c06523e30ea41c94c019836346c68f8d0d255e33b48f88c0123c947c61d48c1b1a360cec21e806523e2346c21e808100ca) (ReplayFast.packedGroup 6 0x1b94097832d01cf004c09780650dc61b940738c3f2446022449881830062037c1f98ce307ee033421d845908a2115c0748cf319da020c0e3812901610fce00980e7244630fc37186e5011204bc0c180df004600bc0a9808504a6324492c8caf0c3a33cc150875907e6071c8d08cec87e701941f980b08eb3111467043f380ca1d4c43387671842049a073c013025e1b8c1f98ac724b22e343ac81bb01ce115c29c91751262313c619855123e51d66371808d002604bc34386e50d221d644968c428eb31b8c046812f0d0e1b943488bed0eb22e3a094c0650ea6219c3b386630252309a5c7c01300ca2e3a5f6c01300ca24c45c7d1df189e1134058875310ce1f545c78cfd1a312e3e0098c4f08a247ca5c6c459240d2b1e1f98ac58dc6023409786870dca1a445c7892d92621d660c1803107ee115c26843f38026054c5c68759171a004c3718b8f12620fcc0e281bb01ce30c460990f123e90fce8e68b8d125a2e3c5628263158e11241f94ac7a1ea021409791bf030a0194058874f10ee1d141298c0701222ff45f34ac5958e3452496cb8d0026054c5f68759a4b22b14498892d158a1b8c3728089025e060c06f89310eb2004c0a9806517e60214058875310ce1d9c8c683e787ce30c25f9c065196a309404191b897db2e345f1875900261b8c6278c45186e2fb40dd80e7236a30ca5f6c08519b92e365c68be3926245d25c6cb8d240e2e3e0099256971b116c929801308b6039c22a843b00ca31146238c43010a340a563c6e30dca0224097818301be24c4009815300ca0214224861d1912307416591f8958b004c62f4a63810648c2496c1c5186230941f3c61d18390cf6165812684671f4439d40e9802604bc37186e5187e32bc0448c1f0305039e0e281c9185624c46254013867a004c073871b00124a52073c013067a10ec5ee401380261b8c37283e70fbe0cf4119927101ce33cc676844d01d108ce19e892d054208ca496d2bb07ce004c37186e50fbf0bd455143e7867a039c1f3927107e611340748d0c87e732fc0458bff236d0f9e19e83e71966112c5f9921119750f9e21d92a6867b0cf41f3800907e50f9e19e82a301ce04bc372833104a630a4163808119420b8c61380e5037e48c219ec0e700260204032878901621d4443c87710f2e0cf41f38ce10f122b121f3c33d125a039c3c4808100ca02c43a888790fbe1d3c43b874500261b8c5318ce719e60f9c671808d222a11445f18bec94c70cf4073878901020194058875110f21e5c3b8801314c50cf619e9259195a0cf492c80e7195e1e24009928924b2020416382d918dd24b607387890102019419e80b10ea221e43cb8771054224b46528ce708aa195c2df825f19e12b160408a62925b0a8492c8cb708aa195c2df825f19790cf664c892d067a33d4343868f0ba2004c37186e5158e2b1432491b6867b039c496878901020194058875310ce1f541298cab19120cf40668cd6925b039c4968789838206dc9158788925b24b4009808100ca02c43a888790ee21e5c1298c9114c70bd467d492d925a4aa495249ad87f21202496d27501cf039c21d843f135a10fc64c472385ea0b2c53143f384a61c8a073c66301ce24b492c808100ca2e3c0e080b10ea221e43cb877102be32fc93191e481cf0fcc09786e501ce0a8c1988c9905aa3322073c3f30026020403286e30dca24b492c920708b611643c48b8d1a0a343467080e71965329617a91e4925b32641f9c3f324060fcc4969259194924b61f9892d010201946759203016133ae3a988670faa33aa1f9c92d17ba24b490383f3038243e21f9c08100ca0fcc058875110f21dc43cb91e519eb0bd495d43f3925a020403280b1254a4aac14e927f07e524b6496920319ea49644968ca581020194058875110f21dc43cb8ca523ca0bd45c751e58026020467dc16f001e099a652c663197d24b667a80cd025e1b9422d892d0f1232948f2492d88b633d4066812f0d0e1b9434892bd08b2020403280b10ea6219c3ea83a900ca24b467d8ce2a40707045c74cf599ea198c8db4d0ba40632fa67ac45b19ea070c9584cf5825e0334372832d08b24aec1d4808100ca24b405849698162468c3a840e785ea039a383c78b03d50f9e19d83e681cf2b1c05886190c3e1c1c3a888790ee2039c0b747898382070c67643f38ea6219c3ea875110f21dc48f892af0f12338a074c6e3087604bc29c801302be1bbc37687591a1202341f9911521de43c423a81af19ea49e468583b912d1039e07480e721c148363e991a390f21f7a8cac08d07e533ae03283a907220e5c199833b1a32488468e4c9580ca4832496c0650ea21d4c43c88670ee21f541c887898382004c0408011067605bc17a92a080271e2464a8013053e305c0044013925a004c6704c95925a32543438691099a468c6644c9580264aea496c789192a004c0408065232a24b49038cf300121134675922b075a06dc945c0b10e9e1d4c43b88670e761f54906c075000a0e42496d195192a004c3c4808100ca1b8c4968cf3089a0cf43ea88670ea602c40db8167241a43c41298c54a41b1a1c34785d1194216d4906522b8dc648aa496cc9500264a3464a9195251611143c486e3025e14e4009815f0dde1bb43758653017e0a8c14e8ce719c6445487883f317da0a4c0d78c5d08ea0624496528b992a)))) (q (q (ReplayFast.packedGroup 6 0x3641e689af00f632bc00c827c958b1adc87049af84024a423abccf307cf1984678427d81b201b437786eb0dca0f348f0807b003a013414b827c82a733cc3318ce681cf32440098bb501ce054c06c875707cd1efe14e86568c8f01b4323475788b626ba323c05100f50f9e0098bb500da093403d805118e9054e22d92810dda1b8c374924281cf33b427480e72552004c5da80d90dde1b8c37589b7051e09548f08cf081cf31740db808100d233b422380b10eaa213c40f84e901ce339a094c1290dc6054c32390f107ce477409481530dc6191c87887568ed343c432641e98dca07a21f3c3e719b51d5e3ab83e689d713ac870475782a2193600991f68c8f054c32380130c991c8e009872287cf004c8d5415382521a4c343815307ce347460d8d1b03b60bb43ab43e782a6032405e81290dca191c0ed83e704f6099c14186930d0e0bb48dd87578c86474a1f3c6930d0e0bb494481c10102474c1ef83e700ce02c43aa884f0f7e1d5c30e894919111d5e0e08cab197e0b2c94341538252070404086e302a6327468e8c6300d21d5c60d8d1b0ed2023c562853915861e0c4278755247a02c23b4cc6301021bbc37686e317e206bc1338189019a258c29c864b0a7649323abcd1d0dca32d417a86431555054e09481530c8e1d5c3b48c5b00262e94343869113f11da60e080810dc61da4655923315aa14e45618783109e1d548ff80b095ab32ac229922e8ed3070404086e300d21da422480b10e9e21dc3be8ac5158614e2562c08b0dca0334229827b0506198c1268c7e8ed301a40e080810dc61da429c8ac30f06213c3aa80b1088a345219ec0e506792b0e29d81ea8ed3022c37280cd04f60a0c1268c868eaf070404086ef0dda1b8c0d78267019a14e429d875718aa31a4947806901621d4c43387d523fa31823abc1c101021da45f3818911361d5a3b4c1c1010201a43ab818917f2112405887531a6a2fba3abc6e3183d191e0948769180e191c0e0808100d21124058875310ce1f54600844900d247f468646478d261a1c6128d2e84cf022c37786eb0dca474413d41538252070404082a502a60fdc0368757010e0344067845323fe342c17a864717fa1d4443c879704ce080456a8caa8eaf1bbc37686eb0dca0a4c0d7929b0ead191e3238d088eaf1bbc375829318ae2fa40c4892a87ef004c3728bd5175e07a630e82f51555054e09487570f3a0fdc5628153194d04a60098bed03d204a4326cac3178107a60f4829d0c9904a637586ef03d2022c14e86e504f609fc105829717da034c01280cf08b630740a8812918253076372829d011609fc1058c1c97db07a4372829d011609fc1058bed193a093463d4bed83d20a7432686eb0dde022c14e86e504f609fc1058297004a2fb422d80cf01a230725f6c6e90dda1b8c60e80d1019e11542af8c21194231545f68ca698431a4c3438c2105da4a24274824d19013086126814918e530760099239175907a694181e887ef0fdc603cca7180313a4603475799120fdc5f941e9802607a45e08757158705446654757996a0bd40098bc100da1bb437186e90eae034402688cb08b614e42b1807b135f1a3c34383cd1841232e37186e515461bb43748d1b0a4615745524757996a0fce37786eb0dca4a5a0f4c75703d2232c1f98c1d0dc643c4274815119a50fce37190f100260fcc61181471825232e37190f1197613a46098013244907a63ab84550382020437186e503d2322462a82f511962aac55183df09d202c4653874f0a7221dc29d8d2c83d31d5c22a86e300d20fdc29c853b135e07a417a8ac324aa080417a8069158f070456341e98dc6115429c853b0dca315c65c8ac303d22aac1ee8a9f084a11d46598cb1073e2a72561c6930d0e4a2409b82ec83d30704040816503d21e0c4278755180202c24d7c0690382020437786ed0dd61b9414981af184e0bd41008ac3135e099c1ef9198984f070404086e317d2315c0c48c1f83d2258c4ad878307be45f21fbc06903820204372879d0fbe307c17a8c0709d22aac1ef80b10eaa213c3df928707ee05246694c078d261a1c6034c2589d2301a60fc08f08be1a4c343927b180f4a246098b8f82920bb23efc6ef0dda1bac3728293035e4a6c3ef4ac38dc61b9455147df8dc62fa462b8cbb031213a44ad479d80261b8c3728baf18461f7a3abcb8f0eae1e740a88c8e8f3b1d5c64482f50dda1b8c37486e5154613a45618ca68eaf2e3c0e0808100d2301c60f82f50402099c0a8879d10421d5c5fe8cce984317343274c1f8382020465b8cb9087a02c43a98cb310ce0cec1d291c8958f02045634c1d82a2304e349868705ce4a22603c6ed0dc61ba45618ac580d207040408bf305ea08045628bff97fa49b468f4bfd887a02c25f9c6e90dda157c3718c57197632dc5f6c4e90a822c0a5c7c1c10102004c5d68bc7175e01a421e9284958f02c4562c75110f21e5c1334ac388b6490a0a9c4e90e12054a496c453019d1da60098bd50e471c245e643f789d248ec1658ca687e71a4c34382ed00261b8c3728bad173a2ed4611872282a734bc37686e90abe054c69441838ed21c9a0a9c6e30dca0bd43848ac30a8231a2097cccb025313a466940e989d2039e2a085288027039c0748ac501ce004c074c12f23ad004e009815301ce03a414d82a30e364a9430e91cc81d3) (q (ReplayFast.packedGroup 6 0x20b42a24baf8fd621f2445c48b06a612b2443c6c505d922160e19178910701fc95c48818106304243fc07f248d21e6353912c90ef174c899486f8dca44d2094c1b90251219e0dc918c90cb01fc95a486180b608a242cc3bf225501d603280748b1f1a842c745918d4216420b5c08102d5025603f809484d3020c134416d810205b20b7c08102dd0e560358394872701ac1c9409180fe02421f2c08507c90e460358390873301ac1cc439780d60e5a11cc069047104ae033812a825b019c096412780ce049a1f1c08507c5024e03f8092909f11a486142c38d4a0b0a160c6a505810b1635282c489671a8c25944b18d4612c2257c6a3095d0afe35282be84db020c13646cb8d3e1b2a367c69f0d9d12b635184ac8b271a842c9458b8d42162a2c6c6a10b19212e3539112908b21bc430484190de21023d8c86f0f6120de4378836905f21fc432472190ce1c82403c867100d1d7e433875e8fbb21dc94f471990ee1c623e2c8770fb91eee3e287ba8f571f143d547938f8a1e4a416c82f1059205641788148fff20bc3ff47eb905e1faa3bdc82f0ef5210e42c884a907b216442147e990b21fa23edc8590fb520e642c88388e5b222c396482391162112410c88b10791f0e3e1882290171f0c40547f58f861fd23e7c7c30f9d15d64108574903f213c40f4809909e20223c1c84f0f051c7643c871c8f9321e43e446e7910e1b9a43ec8850dcd219643e86e690c7220c373485d91021b9a33dc8650cf520c6431867a8e5b217433d4575906215d200ac72d00291ca639480148e4b1c9400a47218e42005238ec71d00291c6638c8014975b0394033919e8eab06dc3aa4ba98d4a465a5d2c6bd22e52e860459142973b1a9c8854b9580be43ea5c5c0db22010fbe04683ee8157021c05540a9810e02a22d2c6a90b49090e038824287e302341f843f5811a0fd2125c0710495091e0388246848b01c4122424980e2092213fc08b04fd09de045827684f3022c13c427b811609ea185c6e506151b6635386d889771aac25d45038dc6140a282c6e30a09141e37185068a031b8c28040a7810e029a052c0870149168e35485a28b571aa42d545a78d52169a2d4c6a90b51130635584c0897b1aac25e44b98d5612e225fc6ab097d01ee036807a8db71a9c36d46df8d4e1b7a36ec6a70db90c463728310861b1b9418643098dca0c225bbc089219505f6044817c82f702240bd418181120602284c6e30a112b0e06c91e0935f01c4862495380262f524a5c013179924e60098bca9197004c5e347e780262f023efc01317791f560098bb88f83004c5d747bd80262eb23bac01317511dc60098ba48edf004c5ce476980262e523b3c01317411d8e0098bb48eb3004c5e847578c6e1c123aac08101c6061c0b547538e2e1c120d5c4290a9d06a60d5870303511d4631d828e8e9f02e432a433d8f32219c3b3833c8e4f18ec217433d838201a419e426b810609aa391d1ef0f7919fe29c84990a0d0fde3b1877487e720843e043e78e4e1b8c959864516ed09f63e187e683d321dc3b7418380fe010c048412f810a4712058cbe3016104a6070812681d3004c5d940e784464372058c0e724b203a462281831886111419d875724b2477c61f8c330376310c03580b10ea6219c3ea82a100e204a410491db048904a61508c350ca2096c2df8c4c81d304a4661812904fa03a2094c12901d2039c1f38151028a07a415086930d0e0ba49448c17025d0f9e09482f501d2039c37186e507ce2a8c00991a118450f9e00986e317aa1da439141e999b607a46654153839a033a094c0e701d2004c92c8baf02a232b2074c0e724b2477c03880130dde1bac0948bb519c632bc0748cf30c3a054c06c83e700f6013c028804d24160a3c5c5893887cf33cc0098bb5079a0f9a0a9c12919c6039c92c91df02a603a61508c290eb231740db8ce100d602c43aa884f103e339c903845b01d233b2094c0e724b21b940948cb505ea2aac46591a10c863472094c0e702521dc43a783f307ee0bd43a880d924b201c437786ed0cfe1a3c34386eb0d2243cc03d83cd0b461e5c147920f035a1e760a084cc8f2f082411743f3a4b20fca3a7d259197e496462b87091976114c22481c123be1b8c3438691196601ac058874f10ee1df45618ad50a711dc607383f70252496468586870d2213340a481e919b504a607382a1185204a23a8c6ed0dc61bac372804f009a482c0298b8b086e25344a983dd12950f8609a84cc8253039c15083f7038249648ef92070176116c3ef8bf3025201345ff87510ea621e443387710f2e1f541f0865124b204a403885ad0b7e1e741cd807a8f3b26bc1c98d090cce34421fbd2590f3a46841fb4ad583b613324d7c445087a3422469c0b10eaa213c40f852882531ba4376855f0dca01ac6598d0d1a12318417a854111a5039e09480e70eaf30f40098151174104a60738c37188a30cc09489af0eae47cc62749af987e30dc4d78445188526be0dd8069010a02c43a988670faa116c32785ad23d2310a094c0e7187e30dc6198c45010a06ec0348c4b24ee02c43a788770efa04a43abc013174203641268255186a47846264129989630cc623854103d5039e09480e7198609f600981511769039e0948ce3010231740db80e722a21d5c648806901621d4443c879719e6004c5da806d02a6) (ReplayFast.packedGroup 6 0x387e7178e1e8e531acc157812525c115d62ba87289c5f4b5c746818b1c5d1cce399888e9c3f387c79652d98f564b62970c16505f21ccc3db524590e6431a808c4850869390e155911a921f148c277490d811a0224476c4990a0d230e01c8075248a21921adc8cf010e0224486835b121e230c37a86f711d9243e05e80bf064d23b60d7813f0361230e4619155121e36ac47184d511d936ae0438089124b145c0fa81ae921f230c8aa8703118a238c26a84d711da23640fa85630aba11d428f88db063a18cc90e48c3811602247a3901105ea40ba1adc90d06b61bdc461490d810e02240a3814303510d6e467808701120d6c09f814703621bd4461d2df12010d6e8aa8185010e02240d481af01fe050c0a086f50a3a144496f8905121e2434461848b011a021c90b87a90ffe12c41a9835b124a0f74721887f1b554b7e35e86dca5bb06340c38e24a5b7211444750cba19621728dfd1bf09594b6643a86ca9c3f39ec0c68e1ea5af061c0c48dfea5ab062c71b52d39c8206247bd52d19d663d1c0c58e46a59f0a641088244a59b016405452cb826e4b2624884cca58f1bc43748217842e086434d52c58d36086489852c3810648fa960c20904894afe8eb8317014d4af61a28491071a17f41c352bb87e2345c2878d1ea573021422387dca56f1ad438652b5839e033a959c1d1019d4ac63189220a55f122c27752ad80de133a954c5690b214a9693d80cf011244c2951d24f218d4a8639a8870a53f0cec22283ad253b08cc1c8529b89c2202c3a1401584fa005294cc0db01a6381a94bc03907fe024a94ac4e907c51d2e048874b0f454a4e30e83e4a523062c049528f8e8e0242946c48b21cd4a2601c8090a50f094c79e5285905a21f2940c43d237149fe17987a297ff01245ff527b81160a6c06752798c3a09a293bc3bf00e949d614f8242a4e314ec26d526d8956136a3aec3b909561d7403a526386060ca292bc0e101ca37ca3aec75d0221495607c917aa373019c8dc525380be167c1174bcd837e2f343b9816aa48f017c01a52438afa1b0c34d523d83fe09a28fdc1b923f604b291dc62324730c6c1318308a467205444988131086190c310922f8cde1c2a915c32d0606317a912c31d218e433c38752238a3a028c0d952218ace1632908c8211065483e28b855ca40f144c25c520381da05ea8fec6430e1947de38a884aa3eb180442551f3a29a18c443d51e989721a542d151e585360cba8f0c4930971477e3518862a3bb162c41b8848a3b746fc259438f8d4a218a1c2c385003e0e3a8ebc0d50151474602c841f239b0d0c1c351c98db21a242d251c785521eac15f51bf8ffe21f28ddc5230a8d46de2868493097546d633b858aa3571fe441a858b0cea12b2312c62b0c49468624984bea33f18cc42e519986fa12fa8cbc6c505d146361bb917d892212f28b9c5f51891454643188430c4d450e34a85a50b46017c1a28386a277124425d513586fa16a2899d147242d44b6362813705d118963218624a2570c6c185510b8a22442a88bc8270a89444e1a784b8a2231b1409b84caa21705dc281510386ee44ea880c57b006943ee29184f0a1f31ffc43986cca1e72044865c7fb095d431635786cca18721ac3664d3590da12bc33886cc9a5f15ec2bc80349a5b135425784ad01fe0d3c0d9843903be117c2a54d2982ee347e24c85029a3b0c4c3824d1b83ee07bc0674d15823a12ea686c10b0325342e42188629a131ecc3bb4d0590f60aac3d982fa9a070aac17d4cfd841609e267dd24f0d9933c6678881099eb1edc678c86d0d9933b62b4862699d7122c2794ce385360c1488b4ce1810e034c0674cdd803608a266dc50f0a0d20c62db883d1061335e02c80a699a7465468b83432211332e02d822e99931d1c3e9492d83a2036c4964cc3a2c21d1265fc18d012132f6354822e997748fc1f983209973100c0228882996f145c0d94cb5807e0e8c659c393046708cc03a4cb1809a029a657c1d301e605ea656c63b086d32ae27d8b768ac302ec05c86528ab7158437a855a9897024462581e4994f014c87d4ca5838a0b2c0934ca18932142c2958500993b03b40e5819702f532660228409012932260668480990f160434d47e381061f8a640c491097131fe24584ec98f744dc1174c7588821f72639c075248a024a442c44b110931be8b091c698bf0cb4197831518bd054e037815298d314643824c6385ea07040b54c61865e317e158913098bb077461e4c5b89220dc262bc54308d9315619a8390989b07940498c4b8e8e1dfa623cbc7071530fe22d8bf2987b0a8c8884c358ebe1d22619d1af022130c62048092985703648814c27806608ba612c54303c9308e88c822e984348d460fd1270e49307614582890e09306e06a81a7084e029a60bc5ad0c15304e3d9887a982300cc1c44c07800a0e42600c527021d1e2e29f81e50f1648d25ffc4ab02212ff689b822897f306140914bf3854619525dccbb90eb50fde0b583f704d92fc688c823097df0cd41c941ab814e06ac0fd4291837e039491a428d85221c041464bed8c6220ba5f4c7ed08d92f9e2cf838a97c703940db87490e8a47bc0f4812702d60b1c179832697ab035421280a897a31d245e6d1ef24692f2e28a81fa978f0d1c1a2869a9783070c3ee4bbd85460cba5dcd16124692ed639c870a9767))) (q (ReplayFast.packedGroup 6 0x4e047e14ec5840a031c05a839b090a3b12488c37d122217bc46353ad8ce60b02463c5cf26d624649bb88bd0d8a312446393a990d64e9e8b192ea9d8b01c403680251fea3b146e7536f8736031c05a8027002e11fc1c38fc326ee1b14360936ea7033744762cd511192093c7624fc380e23fdc9c08ff49d8b3f0c1df8fc09aa335441df83c12141354684b83c321350816102806d1aa23b1476083bf1d853b5643587f909653b161028ec5274e3cc2102c205075e0eb476b820507363b549aa83a307523af49d48e331d314ea6038824f1d413b5610283ad07523b5476693a780da01bc6abc55102a908160368d57040a0e6c9aa93a6840b01bc03693a902a9080e10282030e594eae3968868a75315449d3cd55074a354a490c7d72402449c902800b2469173e29d85cf08d60e6c06380b500da24842428dcea74b12146ef53a38ad218b42c649218b9e0e6c06380b5090a24829d0c5770b4948560219214a73f1a5434484cc9b3b09346ce492188d64dac06380c500e201b46cc8ddf09b24e7c49085b50caa37929ccc60d0c1615dc2d4539789fa14e2460c5670b15173e46083ad07464e5c2e7846b0736031c05a8071004a12147ff908911924d9e1278fc89193167c66548c1a6d64e849cc84d909a62484485937711821ab436288c925d64d9c3d0539988d60e6c9cc53a188d60e6c9b59399273f1364269890b273b1b049bb5399818e02d49cd539788d60e6c06380b5272e4e641e1939b890a425a9ccc39b018e02d4242909aa72f0eb41d7846b0736031c05a9357890a42ca2e7c46b0736031c05a93570b9e0ebc2428ed0a72b458c16245cf88d60e6c06380b52729172e2e786890b954d5e235839b018e02d49ab9395890a3b029c9c51922754d5e235839b07464d5475e935726d618329abc0711d42167c1278e989e630e6c9aa4be7804e005c5f34e338b3e4d5a61ac18d1869388e7118f31031638ca711c18d030e388a8ccc4910a3246629c8c6af0e154e3e16591faa71b18ec05184388e5f1cbc1cc538b86760f8a6b2c1bf22f135264358d47a2c60afa69dc223175134e669c8d491a6e06246a34d399a7234ec0c58d649a7306340c38d38986b024c61a8110a6c30c549b05389807e01d41af87c90e794e1e39d87d1072133266648092a70b18e43824cb5866a32d29c1c07100da365c7d3c2591f4d4e06038806d074a0efc6cb537f80de13329bed2b126f74bb415f5373818e030c0379372a6f31af49bb5375818e02d49ba537780de4b229bac60109094dce2669371893214e29b7c8c7046e244a9b6c6530b9d4dae95680c7018601bc29c86bd093213329b4c6b526d12ece5d9870ea6d315144129367a19a4d96322870a97672ecc4495363802e009431b863b0461488e18b9222a6c314440bb81aca6bf09546bb535d9002485a9adc03f074621fa9acc071261d4d5e00b8025045d4d5606380b509094d4e3a087d7075232529a8c1bb06414d3e158934d86260c2a9a5c335073e0e429a4c2531ee91d3e05d874ea68f107c9a2c34307dd13ee27d917aa68745c412150e9862a43a29a0c0d30332029299fc49b06961a6a99ec0b501660d0c02e8034a677034403d419f833e480a99cc45906960fc299bc8631086188299ac071048a00ac067480d90d620d42c5419189de20340c853338d621b22998c491265f1b1434d532d86ae4cae2b4858a913319c433988988abf145c2af5329839e49ea992c62b0a464c9433a8671108f211c31053278e360a8c32853258a4618ac9198bae895319d42548590a6471c0437f81af035a0154054530d8aee4c328e6c5a50b46017c8e6441390c61fa420951b5a28e20dc8da82c0a3bb18c4321856923ba18825d7c52309d9213e5d7884ea64319042b58620a63f0c5c31d80a305254c761b4837b00694c6e02c80aa9ea31a947a853199b223f6498bc3a31fb54c567ea8fdd0c3a3f9a989c6411fcd4c4641b885492471784491530f8aee1732986c5fd0b454c2e2338668a613159c35090e0a60f11ac9735305817e4c0e0158242a6034a142a352ff88ea158a97ed0cd0e1919ee33d92fb8ffe12b297cc51d08693a2e417886b0d9d39e67458e79031237f297bc2c125eb1eac43a86cc922b03fc48a52f38c564bc63578e2ea5df021c0458293051a18e496952ed90721e9a975c2a905814ba604380890a3604740d852e18d82133283dc51322753d4e74381891bed3d463d28ba89e9721ac8b18ba89e7f1acc717c69f1c5d3cb62b4858c9c5f493c69ac5f50d95245634f84d510fa21743ff8d34914f17b42c648a5891612ba44bc08d0112143444b48a387ba189a44cc4af058220063d58800912f124c283472980320d6e0158228859f4b84394835b119e02f409280bf010e022c19388c5055e228c71788990d6e0b3c3d79163057e087414688968b7716ec34d48a39202030405f80bd01664b7c37a8715121a14e40fd8653122a3cb445188a5114e148c321907a9e5b05944734915811a022c0448f3f1e963d3c7a88f2d1ea614fc30e89149c5f051c0a18e2ea5c34b8446752e790c61cd43344729919e4b8439452e590c620e42c552e39086188a970c31d11894b5e2bb869aa5a70064746c02b045d1ca6462835b113e02f405f832706b6233c059808d010e1ca44738ca103f638bc0a192d301123d0a717c0870112) (q (ReplayFast.packedGroup 6 0x3fc037806d02aa068c0cf839b00da22846ef839d087e371c69f8063038a09b46de406381c201b4031812723f21d9403f8085000246bc6a18ddb083e109a136c39b00da068c4508ddf073a371c2f18911033e03fc0df8d71194a09b269fc0c3058e01b406280711b360b2c1978dbc8bc722840368ddf08d623aa136c26d2276178a136c06d179224e4136870497a306e45e8823897974164825861d20252ee60dc890781c248d217fc1c72469068e17f89070345109e05a8027002e029c1c38185084d241e03889071daa0f0c762490b882a43bc8db8386920f38cc6b1472b838e049a17fc2ff0346228439548d18a361302450cf3110c31544956472b8e560efc1dc907e8e5742041da9096884f128c08842ff97b6067a0d1c06d033e068c6e84239831a024a0d1c06d0736030c05a8027002e068c25184ab1b820e1c2138bdb1796178c0368bbb0fbe08e4382910704db154c956423980da01bc6ae80e100e2365c06380c50186008c9da92350eca1dac90c872b10c235ac0bd8ca505e60bfc6db8d9f0596080413682390c9216b432b8dd690c301b40378d5d01c248d43b28747004e005c1c383f90102218469f91d1084a37346e7843d22f121860209290884f0e6c0d184a3004e005c03684ab1b820e1c1fc85e309ae134c0378d5d01c2061428e84271a7e010443088a11ad606fc91a87650e8e024a430c06d01fe35e443081b2914301b45dd87df03361c1497a806d1ba6154c9b58918884f0e6c0138017070e01b40378d5d23a210940518dcd1b9e021421e91b9037206fc6bc93411ad5068e036806f01fe030c011890b177234fc0d18d6b02fa06640aa41a380da03fc4858bb91a7e2eec3ef839b016a005c0d180a7014a2f6c45084270c7601bc2679393120e059446883130e0a154c883442780da109c2158dcf07623702450d39311412f6e036806f17b5068e036806f1aba03840df92350eca46bc5dc8d3f01fe061408880491b82068c0aa48af8a3644ea0d1c027002e068c89d8387014622ba5dcc06d00de357407093bb1ad606fc5dc93b8a7770104036806f1aba0384061802302fa0614088875f0e920242485c06f236e133c295936b1213242426c890aa77301040c58110a76f1d7c3b94ca58186008c65253b580da01bc6ae80c3004607140df8db71ad632960cd82fd02f5244601380170a262442430c06d00de35740dc80e100e2365c06280c300c621840f287810efe47bc8ea8129194a0b1c6db832705e60bf43aa8d6a90c301b40c68d3f018602d40368023002e06140c38861014931360c68c4ca767100c0494c35808230d29d8c695097d4ebe28c84c0a74b01c49cec6c10b99134636084d0a73715dc2d153838a521f0c3b647378e6e1b3a9bcc06f22194d8e3d582c4a6af4d5c6d483b9206d4d5e1d6839f1b4d067e0cf92f58a3e4ab2965c6cb22ca0b0290ac3ab076e37027fcc3a920993fc61df903e9b9701b410288771b960e946f14fed9fda42041e190829fdb0ee41dd90a09f870e8c1d783ad211d08161d682049b9701b443b8de8840b0ea41d790b2833f067c6e583ad074601c410282531fe108160cf8dcb075a0ebc038820504a6401a102c205033e372c1d68071004a3f0c46482591f553f0e129819e9b97067c6e58ed580e2094c7fb4dcb833e0f0c6e580711d8b094c7fc4dd58d8a4b2a6e5c19f0772372c03882531fd9372e102819f004a23246b1c2532705067e102806d004a067c43b8d631ba23f0c6e78dd5076237044648ed49ac701b443b80251b96377c6f4839d1b8e23246b14dcb80da21dc0388025074a0e7c6cc8de31b8a23246cac24d1b11361e8b48c48922314541c3419f8736031c05a819f090121866b5831302f5173e6ea839f1b95067e2e78205255a067c430891100da358e6c58071049a366a488c86100da24446c3807100da09346cb491180e201b41cf8d95049a3612430cec50046005c012936310c232f42a68317024622ae2489206833f173c10292ad1d8a0e6c21189110a9a067c0118017004a2184665831706fa048a0cfc5cf255a0fe420a842508460e6c48888ab1d8a15342a880c30046067c18a8d630a5605f20cfc8ab040a173c95683f9082a1094211839b12223b142a685510186067c6b1c06d00c64bd46b18d7d1bb6350c6c58d71010a111490a52f580e201b48bacd971dab09346c34d6380de01b41d58d631afe37746b981b9010a11148bc4ec580de45d2489c1b903d522ae102839b1222108c2e792ad082a244c2a688ab06fa4e749bc86029157008c00b8123062e22aa489c0c501861b9419680b09223009c00b86ab0d520e2a463d2f5242d178e0138017071618dc1c345cf9222173c9b58919273a244c2f188c6922324442e7936b12320e6c06380b500da242426b8ec51daa371c1ce93a49dab173c9b589191212135c0368ec507360d3c9aa88771daa1b3a762c5cf26d6246448484d712220e6c06380b507520ebc7629357018e02d40388be7090a4d9c7ff4ec587460ea41cd80c7016a121484449118b9e4dac48c839b018e02d403689111d8a242426b8dd121020ed49cd538187361832762c91100da3b146e88dc1076e231a762c9110736031c05a8ec521020ed484b847f26df14646404ec58786231a488c5cf26d62464102936f1d8a244422f936b123201b4012890909ae) (ReplayFast.packedGroup 6 0x1e9416087ff28df19e4258546d8c5e18b45a9546b81aa029aa34c21d057d50663579418a8cf088c91054658bae1b2a0d1c6350345518e9e284b0a8c31a9467d545f8dca0ac49214c6182fa3182a2ec5690c5a516e88e858ca66f15a43169336a8b315dca2bc6c10d35515628c841508a212e424a84931a2d34763728d1ca8a704fc267545188a21212a27c0bb1a2d51361548a64a897345c2288438a893032c19751b5a36a217264ec69f0d42296246bcc9d0ab9005e00b88d6a88f4e642d55445805e00c413f80cd1a2d509606480cb2849510e14d944183aa0cb2a1fc80f222d50f607f9216a877057c68153eb8c624faaa1cc0ff058150de23585f70cd150be15482c288ef11dc0674027804e50baa1ac6a70e2a1c12676c62d19d950ce09b84cea86307b4067542f818e345a696c51d10d621cc3fc882d1a5950b636084c6a8571b042e840638ad61ac4031542982164592721c6a51c85459690b91651891509e1a583430b45086610c820b0b49509613f80331a2d500e51e9403148933c635784d519e24feaa11c5dd26ca4a2e945888e966f135426b8b36a667177499954218d2a1a24263541f86e64c32a0ec1d3283703cc0be541989aa33eaa0bc6cd278f21ac8b187f9278d505606d84849a93352436754138ba6171a9d6c82f10ba21ac8a393ad0d95504626a90c6a81f4cfc68b540d8bf615dc9fe540b8ace175431892e4a73717ec9cd5409a34e501e4298668a80b11ac33453658d6a4d92a01d325147d5006622824d0b6d4ffe35e84c6a7fb1aec2e35395a72a21aa9fdc48b175d4fe601a82b910b3127434d4205840a2162073c5f101cd4fde3578cf0a7eb007c1174487890e1b3a8b4d1690d99365e32185e91b2d4fce10585a8a7e3031401a53ef88ea15629f6c3730b51461e3219186a7d717a474553e986ea10e29d4d3a9218d4f9e1c093e5844e16a29f1c69f0d46291a9f0c645256d4f7e0e580cea7bb0e0421c53db8bd24f66417886b189147ee03391faa7af134c26a8b429a1718943158d0aa7ab1af434d53d38bd64cb29e8c211053209fa9e7c0ed02454f0e31593c2a79b485c88253cb839607ea9e4c20b045d4f1e25793c58cf20b029e1c63113014f063578cfaa77318c45c353ab89a613545184a578c6218ac52b537d8baa4df2912c6b724491e2e0de878a8fc707043f1528580924a120d1c5d703454d2612f9348a71b126488848a78c62229a61ec08718794cc607193b89fdb010c04a4fc39f863fb2992c64326494cb6316932ca57f1aac99852338c5648ca907c1f5241d2f360728bcca563010465f487f807221fa955c5112755441e109910687c710f41f1493583ae24d2954c1d7114108e60208238a4b314749c64d298c5a4aa2627c62b264131162ea92b0988707745de4c3981aa4afa61bc5111a5104a6033812891eb02040428c451886020c61c9259186e4aac627868f0d0e23d29dfc6e30dca0604018817f0196345c0ea80b089f7075c27d53bd8e2a4b7a99dc04d267532ae0eb8caa9837015460d5355a6aa02a49ddc01d003e09e49dac0cd07e14eae0bb8504a72f05dc28193678d3244c29aac0b9017609e401983f0a683116c14e80ce91eb16d42e888f4a5eb11a42a252d58412090a961c6a51a15229e11188a6a523157409f84c890b71fac42d528b90da3122942c4ab022549ae017801b045d47e69458001001a4a728c2c02f0dca0c441849171062a12640be517981d6006c018838b27260e22883c2d3048d433e1048246a0b300341c8504b8d2e1732175c69905d5404e39d80749f4f0cd41ca4f3188b21efa78ec45b03ba14e276ac05b02452d4631586330c622d42213c42725aa3cd2762c513097535462f585df0be62e1259fc6450c862cfa43bc6c30aee171a102c20510ed21661028de310b237a2102c2051aa138ce2fb85f516792d062ea85eb0bd22d0259dcb3d0bba2cea27dc0fb09f530f603680d1187932c60688cb09baf124c2814dcd83ae480a6e5c69b178e367e2bf80349b2f1abc8c2870a87c70cdc1fd83e2974308445d04d6b81f613fc8bd4d6384a63e9a49ac457272d249e49382231269357636085c68ca30764197464f8c9e03343284d5b8c8a1c3444787b110820b3433b85b682df49ac0b74d5780b2029269fd2010721203631a858a83471ac42b3880d0d95067e15490e080c74eac365401780de0e6c0cf81a300c6005c1d683a91e2e4d5403780630346067c00b83ad00da0ea478b80ff25ea355c78e401780de01b407f8d61074a0e7c6af8d5b002e4ab4037806d01fe355a652c51d036531360cc80a697cf122c2564bdb904e152a5e8c70b219e1b3248cc04118992446942854a921301040708bd0914313f40be4861837246e22f1c2290b5109b63d192692585018e0d1807100c60eb41d4826d04a63ffa136c19f01fe01bc036826d02a9109e0c681871c4d09b6430839b018e02d4242819f00c6068c1d483a3075a03fc1cd8dcb211209b403784cf018e030c450426d80e23ffc5f3936680c7068c0cf80ff00da018c1d2839f084e37142f180178736031c061806f004e005c267826d070e22868db85388bc7068c031839f074a01b42138dc51b96067c07f839b00e201b46cc907b17ce3652213c19f00c603fc5ed88610736031c05a847f04db4e4c9b5890909a6135c48c4063833e))))) (q (q (q (ReplayFast.packedGroup 6 0xedc1de4a2ba1c64aba13ad15504ea4eac3a993f32a624f8c51551bf87ba4fea515d54905621b9443e882f0ffe205443591bf145629428dfd549062a122ca9f9499095e057c1a780ff2a4e21bca5d85a9003a45b637f954c945728d4515835322da46fcaa08a4caa93263c4cc5531946e28b4524953d28070d4ca4c53f3a2aa28ce5198a3d164329141ee940284eb1d4c5908274a7af2d3ca908b7121ae2e0213ad15529f253c435282b1062a21f443d87ff102a433441189f12a922e84aa5952710de52ec00e803304ea0e1c9f985a70dfe174ca98848b2a9a03fc25793d709a6539c592554d835a06c406980a8aa970ac41828887826e221aaa4d4f10d4a21f440a82b12262057ca9f89e8a9f353c4352831516be2d945b6cb6d29f22d22aa3c48b21ad52a6321866884f34fcc13c8b35803a00cc1c34b2185621d4c8aa8315166a18a4a548b20aa83122496b54a98d4a4f0426a84d7166e2c8c6858b30966b1d4ca5486a50562455437295410ba6450c96b8b34aa8b549c43785a4a5af1aa496b54a9a2aa0ac43a9831516431a944ed954313b252a426c8b210c5e2cb2a54c5230d5e1b34434887310da433441694a90e16151430883fd168d550e9e084d916422c9ca7c8b2c966b533c35293c110f6135426b8b37219a444459a851f29355506a6793d8aa7f122c487553d93de18bc4e7553b968a18bc5b155398c16168aa9bc57b0af2542aa02c3152a4e18dc2d185a506da44dca854a29aa5a28fca028a28a7bb147431b809f27b954d635b870caa67147431b801f013e0e04a255531a9e61a945bc8b332a5f190c98354378c8650daa96c62b13bd497692e8229056e0c226adc6b71ab554ae54984d314f954a699d815ca6f305cc0b88177011215ec2bc912326f2542aa93c6970af652eaa8ed51d15f15496372869b26e6541a45fc31506160c3401082b7117d548e28e86370d521b9434d94f705720c048918d17086a021ca8380c3018a317aa90cb7109162d92a8fc4b116c94eae9d58a3114aa134c52353abaa3e4eac26c8a28aa3f28b426b8a3eaa3b136456d54e1950a135c53d52ab817a53821f5c63707d64aaa808c087011a02cc060901080430224010950eaa37086445f5519aa0e0c22a88c025043609d406748bfaa22542a063c089005652ea013c0b5018e009c242842e8bc700cc00f85790bc522f645f88bd2a15289e234846b144d545e2918a4eaa2b15ac3208622aa2711a433453798a724de2a88c0c504f13a2e34f8e8aaa1f0c2c186808b2a0d5436044808b0619542e18a9507006a05cca5d4f89aa1641c42a18f88aa1714fc29e8f84aa133e1c837854120e9541e15b82b900694a060429280aa0b15ec10d511b8d4a446aa30c67328c1512ea258436aa0710dc06a8484a36304448d881e4aa0321ec8a690d6a9ff0d0c1f854fda2a60b02a7dc643272153e61ee8626a9ef1aa437282b70af61a6a992c3dd26494f169e284eea47715ac324923b256d53d631589e6a9e718ac4fd54f193f618bc4eb54ef8ce20c6c31184ef2923098ca4854ed8bf61b7aa67c62b299d53ae39c9390a9d3193c82954e78c860f7486f94df0c42098c18d8675061a057c86b548b8b46522c2d54d0b87ba342c431887b04c6210c86683090636537aa72c6450bba19a2a71d0cd29350ef61de840ea9c303240ee914aa83f18dca0f4baf8d5218dc8744753862a1aa437286370a3a1d4a313c87b229a218c421852321f62ebc0af86750ce2189c90f94b184c652c2279ca890c861894a6f862104c60c6c33a830d02be13caa6fc6430c4219bc38654dd8dee0c22a6dc10b26c5536626c85f31d15535e3599460a99b174c2d34b6b96ba53345b554d58dca00d415b8dca9a8f1abc6a354d386fa12e2a68c34307e9533e31989d4a99b148c9b254cb89224ffa4f9c63113e543761be936e9a8f312486e886b0cee351aa64c0ff0979531e02a80a4a98b205431a887ca987148c90f54c181fe44eaa56c6e5295952fe03d815aa3c314348f054bd8d8615fc34d54b38d2a1a2ca5954bba2620c2c14d8278a9731a7c67d54b788ca1512a5acfdf04a636b2a59c23f0ba152c618d830ca95f0ef41db83ab20fd52b615892bea9571a7c42e914729564baa990c34300ba0e225bfd32116fd52ae07f84baa953148c408888f21f644ae8b3815f2255529e324932123524adaa52c6a70dca0ac435f869aa7e74fcc13c54a38d4a20ba97dd3212352526a41dd32b25f620eaa50c349098d527e3818438a93b4474995419f8ad21a8c0cf89a4a7e715ec9f954958f565252874c6e521d1526e32486b50e15526624591bea1870aa442f90c2a3570d648d5549789aa4e5aa4ac673057d524e3e9934aa923057c186548f81a60292630c17d18c20c32a46c82110d1265e3168996a20316ac2d2838122014e5e357946087d70c5428783eb02ee4e5c28186950d3221bc18585a90536107c13c81af29120094994548b8d2e21ba96bc6c525ad46fe35191bea91302640f981aea90f0b1416086790ce612c42c386caa8cb1ac4a324ac585522b12a42c2a9057d4e5e2888315272d4d8e9b186e6a907218c4219320a8fb18b4a3e498f8c5e263a8e3d1c70dcd520622c80cea8ff27cc31a89d4a8fb18bc4e8547b89aa51e60859416a8ef015c053547589aa505e44c9416a8e71924510547190fa) (ReplayFast.packedGroup 6 0x22fc52386992a0e4dd4a914a478a3a0c54898829b065e1944a4481cf297d23ae2798baf0dae1b444df860104ea4554503815f11d5281e31586a5136a2716417887d10a62054a9f9437138909e627982ef062a05dc8aa84f30c020ac435f82790de61b7248ac9150d6e48a43854915a6ca2a62475c315056244c45d0916e8ffb2084428427591d654f43fe86a5062a27bc417887d10f6223440a8823122a30dc28f86430e161c44337831b04e9245618a953d15da539c58145718562281caa24203aa4e080c2b848eb89e61a943fe89ef062a18ac417888d122a0fac28f936b11d6526c1c086430bf61c2c35b8a8e922b0c5431b87fd2a662454a45954507020db41588a3d8186031419788be922b54cc27987fd0d4a27bc18a86370c5620bc44695270bf62ff432185a906da22fc18d92b7161d0e0628e8637062a522c1b9838120225012475d527093252923fec17702be1a948aa83150ffa54f4417887d10f6223440a8823162224544754a019402281e379884a940317ec2bb939b0b4a450c98e89e98412173248acb030d4a21f440a848b21ae2bb2475cb5929ce2d123fec17709e62ebc3fe89ef0c56190c48a89e90c861a940bb83150c6e18ac417888d2a66022453788eb0d6e54dc38685a5063649724f4c6a510fa2054417885302be278c67583db13d124564f786a50c5621f440a882f10a62ebc0af8643122a33ac1ed875313d3147431b85d30c021b5c334845f086a06740cc9528922b05dc4f147538d7e0bbc36f44f3a2aa13cc3a98a5527c628023a9ca0722aa0c540b581770ea613cc9f18511186e147ca6789e9122a27a426a93008cff0c5495586e5035e4c8c04380b90176452c62f93550cfd27a64f48a44940f45543a984f327c6533c417888d02d613cc5038a52946f190c35b870a941f190c5da491583be24540d644f38d4a13cc5078a018ea653c48aa816b0a220c5435486e5186e1c5c28f870513c220bc413888d163e2bd432184690e22151418d84d314022b9a516c32f2295283e2798b129413115c1f84279a2620c2c14d827889e70c540b585110ea61aa43728c370a3e13cc38b870514020c6ca67921c94030c542888177061a0c2c0458699056e0ae48a58507018a02e406693bb263a120c991954d02960f42279c16b186e147c18a81772a4e14443a98a011412533c26a86a528c2505c37380ff0f5655340d881ad00b2077c92484f294132804352953d272e282459b4a018d4a45541de87fd1402282643d90cd140f30dc28f94fa94032cb426c93968ffb45544ed4571a39a450c2834275861a098c311416b8ea6455413a816b2a9215c451a8a3d1492294426a8a4f08d2280452685770bfa1b042e68d5d17420a8432985fd0aee357422d86c1062a1ff418d85f5230d2806a7292a12665246e438883d0b6d15c60b5891b14b61d4c51d83dd14aa4554aa493e30ae1273e2bb8d5c92371d4c0b5915527c6246caa489cf0a4627a632194ea939f5064522491b862a245e5298a372a92222e43e887b102a433441194e684075514a4582b705724c720b5c75304ea05ac10189e88ffb1ff418443b78552446a101c3b713f6122c352820329e221f440a91bf13ad080e8aa94f110f6208c43e8815062a2d3c9eb83dd21ce057c5bf851f04050ede8aa94f882d71d4c0b589e3122e0eda38cc6f30b550ede8aa89d882d71d4c0b583b68ae71c643e3835e82d7245c0b544f38d9e15cc15f44eb8aee169a101d5270bfa1b042e684c717424d9a0b5c9ef2a7a13ac4e786a510fa205424590d7030a0bcc5e686a510fa205486b808107ba21748a3887b10461eb48668315030a0bcc35784f305520b4415f911b00d2080c023816a8ffb1a6426344eb85621a94a9e887d102a27bc2458315139e0f7486b815f2262098c8a8866f0cee0c54a5d801d0d4a217443686cb2236174c07f916d2a890ede27583b722aa0ef44ef83dd0d4a15c618a862689d70edc8aa86a5077a21ec8668b470d5e148c321870a876f45541de86a5168a21f443d8815219a208c1db416ba1ce211486b81c30ae2038c0b543b7a2aa2d8c18a94e684eb1d4c1db954922aa4eac13a84eb111628ec5188a4714a2296c24583dd0ff9222e1db875322aa09d4275954927564f8c445891b2546281a48dd54927c6246c50492a31401282624583530ffa2f9c1ee87ff248a283a4e5c48b06a611943fe8be707ba1fe4a8b9116923755249518a0291170edc3a9915504ea55249d593e3249e431c50244eba75628dc5168a0914aa28fc2758a48876f09d43a983b68ffb0d4c23284ad081e1fa43fe4573843a5332275c3530d66222a1dbd155062a0edc2b98315122e53c44f486a510f6433443e88152a7e13ac48d84d32805246e8df8b4289d71a945ab8a830c4e1adc29182a909d6186c3854917a99e525a2b9c31522aa0edc0c2953d0ae5222e87c8be68ae71a94179887d0fd61ffc40a888b15262d3c59c891b122e54845b88b8127ae0aa41a986b721ce43841ee84112a3e070c2b98571008204140b5c16b23da1c92445c6a510f6208c866887d102a222c26b8b371646539c598488b8d4a21f43ff94d714fe29ec4458a88876f1a941db83bd13962c9ca6c8b5e93970ef43528b6d0d4a550a1dec9cb0c5e277a1dbc6a5168a2d945428b2916b22d8ca9d83dd0d6633ec43e93d90fd6)) (q (ReplayFast.packedGroup 6 0xac418a899113125044591c86b10d2469c8668ced2962459a542c6c10d3627662be8d9e917f22fc4f785690c5a27144ec80e78d5e039a4ecc8bf132914de29b8a84917f271454484d513b222fa590c67909dd2a663668a8f90d621a440790cd225613ba521c5231b2d276631689d9062a290a544c9c50d424faa4f3c6af22d127668aa89e7138a14dc4ec89928a6f0c540bb8499186e144418594bb0a0e14dc29a8323004a00cc1f894892549279e4e28a89150a45544ecc9e713b218b4a4b4a8993262a1618a8177186e14dc4754a2d85521adc4224a2990f6208c2b486238c86188a4e2c119138124362888177062a1a6434682b12216141c48685350a6e28b406280b9138a0fc400f8a292a991cc629187312a7d29fe3218a372352188a52dd25b08d9295634b8d5c94a74534957426d840209b2528c6b32185293640084b087030e046944a498c4e1e8208cc119004e29244f54851a5fa2142524c119162204644ca85690c5a1a844534a47901e13ba522c08d242527162888177062a0fb44e24a2f906e3112500c5ff1095048650391a90e21046608c8a01024120ee33884ee824326dc4d99325137d046641d80270a3a27cc50088f10d7a1a9c18a8b17160a23bc50f85230c861a944178a2f111a2bec51b93650922320489d8119024229c458a945f29a928be29186a3105e28bc446922e94871a84417887b111a453441185230ad2190c38894ef0e15229e4318839114d20ee01389f30d7a28048aa89b7137e262c41d89b50c86122c2f68a430dbe17fc11582230c9e3eea521c5690d420bbc111899f1e5a1adc15491ac945f148c417887b111a453441187112a7e188c18d949093e718ac4f94a078ad2188a4ccc22313312806353831502ee144450386bd121a30dc24c85370a6a141c50083f10562007c516954d017228a605481af027e1332503c51102ee1a9c18a86bd121a126466d936b07da28044e2c9c52a0d280637292c52975272e17786dc938b046c04f81b0933352149768f2c931f4dec796483b937e26d44db89b11376134c1ab85eb091620ea48bc8630ad24b8a48ac56b0d72190423bc2370b6d11be237847687d70fac95748bfa2aa277a207c3dd081d22ee11182a926f913cea3e947e8703453441942798d42517213ac2a12685031e2d1805f0451009e13c802702ee031c8aa84f31176291461b82750a3e0e0432185d30bf618045148a4329c6214213cc0c7132a031c4cc802702ee031c2798279175e4dac1c086d70bf61804327898d09a6190c82b4279804e09d6279831502ee549c2888c37255622fc13c8274917b032c23f434d89360d320b5c69f2781009e01380c71331009e01380c71325009e01380c7122a245ca99816b0c6e0dcc30085a30af615e445e4917922a45540638315147e1a8c48b4915804e24541b995330c6e05ac18a8601149a522a48ac0c722aa28cc351848b122a0ac44c7852310f6439c8668a371405245618a86a3131e342c50b488b88ae4652013c02702d51fde24d869a8cff11448ca45e3a35e1f4a013c0270bf6031c8aa8a1d1432286c29189990c9e190c4c684d3217a43dc23590b4804f031c50e80c722aa26442f186370a3a4044013834f018e264c245867f09a612b43fb914d2a7e4dac0af83808cff031c4c64627a29a13ba2f1c5e3018e285a2f1c0c722aa0c541fc95490bc6294c51f8a490d46222a2f1c99316420fe4aa486270bc628ba313c4d31395178e1ee86a30c4d15c68ad8be687d720443fd8be6840701640d840c789e6455418a83eb018e14440bb8c3725564dac1c0827511d61a643468507011a2944101427582ee0c542798511186e4dac1c082b10d7e52ecaa2801d0de619fcaa6814d0db5031e1f5827509e6455448a85e30aee1aec0638571136e1a94a67887d102a0c545008a068bc7245413a85e30d4a533c417888d062a27144db4a3da63a168a4e2c6270a460f74a4d8af08bc724541f58275062a18dca998a47147a02240b889c506e6178c2d1951b0d2e54dc18480c5065d27168aa9533147a057c3158a5513b21a944e24a558d4a20bc43e888d102a148ca9f949b15f9291e1f5875309e5009ea99851d0c6e009ca9b85a2940f189ca9f83dd15d124561f5827509e6455448a85770d76031c2b894cf148e28060af86a50dce1eac18a8a512a8a169415394688ae313cc35d93590aee0c5431b851d2a66507c1c085a50b4640440b8836d2a1649741048bbd0b91031e27986bb26b215dc8aa8315056252940638a070ae205cc5004a518de61b62527c2d50611281e18a82b1018e4d642bb86372a6616942d1836d2a1608249ce49158d4a1d4c50394cf105e223458485231229281e8aa9533147a057c503952d29ea148ca9f9241122928f631b831529160e041b68a3c949b4de42d14a07905e21f44468815140e2daa523c6a510fa205457f8a07aa7e2c2245fc8eb0d321a34283845707e2007c1a1954d17fa16a4379867f029a1b721f5c4f307d626fc30085d304ea1a94a67882f10a6190c334846908d62b621f5c4f30c020c5435486370a3a2ebc80886d1117e05dc1f59527140e2ff42d4836d09325492503c51d013e4f745c581ae91d744c48f2830a917f13cc30089bf04ea455447588bf02be281a45fd53309e62ebc36b86d10a3a180431b9011062a549c5fe85a906da) (q (ReplayFast.packedGroup 6 0x1882a0cc78d098d504e02f9116a8231c5436c514fa29e13ba48bc6a1122d2ef603989ef1779501e2da85b120851cce35b873322b95016a368b8716af18d45ab5159a2b212b2a01c92d098d1c9619b804b0e494fce0ce817ca7e345c412352418076038c0c3816d248201d29f7c1c7120d4f9e225934aa7c710fc9a541138eca46bc08953dd888a0cec1c853db81c606dc0b653d78a7e06f40f253d381e64aa29e0c0a7003e0fc23aec03b0eb94eee19a839f09560d72661c239198604a29d3c0d508a21064053801f07dd375e2868dd6a72f088c2c9537d84464df2427c633109d4e3e8b393a711194dee35e88fea6f3042c9755375855e0b328ced19d00e94dae28c84b8a6cf143428052218c5a20d48d39221140e0874131828e911f159c446888f106a2104a00535985da1a6426653558a2a4fba9a9c43f26a52a260518a8893c718b44f149ed8a2227b2503c62d140d4cce31d93e6a65718b499551358c6e44d261ec1dd1879483e38a920ea30f142c8c34a438a22290a909c639242532763528c9ca1af1b9486b41ab81aa06aa8c2c2b7230932ee034938e924306ec65d443380ce2482218c4330dfe10c2997c4ab06c14cb61da929d807e01d2433d3530752449c433801100064a726b2c0811ac94c8e028915ea3b71a8c8ed52fd8216485a971c05d070d303e06d8c0ea58b09c41864a4782ca291a8a4d149242d4aae315863316ad4a8e291915ca543021c046843694f73f0c6e38a7b1bd14a2e4f88bd4a4bb04dc88891978d32465a62fc68b0d1a03f2010c3150112022c05e80bf18be0082054c0d10151493e2bc836f0b45492605f93f0a48b1a5c34482e8a483475439e45c58b8a1a6a917c48b09612a1e0ee832c88ff114423f4a7994f22a1a90ec3f50161484e2bd82250b4947e610c827ea3cb05d408a81b0a39b3f5c1278da4a37f00d40b9950ea36704cc07e51ad85622daa3fbc6c50fed3f467e88de9049e401a8d4c1cf11d5461e2958d1ea2df0dbc24a84be90b31b0442c516d8112022c89851698dee06ca88bc08d222d45460ee830aa2971b8c4f8914a948705d4521514b89324cba620c705188206ba45ec0b7117944ae02f85a29863011461840c78d2e08340634cdd805e337288bc34300692ac65588ab309ae2afa558c4d51561442e1fa8579068616a287cd23500161f7287bc29b04fd435e019802f0dc645ec8d980cb1a33346405850c786920fba53cd4e109b229e2861c6a527c542f614f82449fd706640ce815c94f70e846e84a7994f229ec26a8a7c9e5b1b0c4f8869a9b3f00ec03a4c45988a360c1298fa4956313645584d2983ba133a5eac6c510b1270e4e384d5138527c61598d2893c301645ea49c9939227c426989e09b2f0bc40ae4d4982620552031c69f00c534a615a80349a2b114c23f4d0b9b7e094c7f54d058542091267dc70b0d6a2c725e8c6af17a133c6556831d14ed33b6232854a99a73f847db824f1b5d32b6a398a22988b09641268d9097fb36c45dec2531fc92dfe98e8b718d8a127415a869a96db06cc0d881ed22f52dae362916e96cb0aac6a44b6381464be25afc6a51a092a1ea958a8696b32d645738b0109a62c4a5acd51d09ae135456f4b4583ea156a59bc2bb178d2cc603591f8965b2a8418e8a6a964f2c2c2918b129647145ca1a4ac581de03c434d4a9983e650c2544c51d195929467a58c48948b1a6c07a84cc9487128428149fb826e13324f7c25504be36424e5c9ff063a284a4e2c6331c5d268628f8989a5164e42453c643227d07be4f981ef0d421b1445393db004e26844fd48a793e626242b481ef13e61a8401388a7134f1b144d0c71513950fa68878cd307d21e320f7c1ef13e6262635093da83df07bc4e045378e7247f20f7d15513e626fc0138715134e1af436c85370ba627144db8a43091607bc4d082a7131126862b486a113de26824c4c5690d4226244c693d30d6e46b2521c811106e4cb44d849c59322268c15489c483df009c38a86a70a2e07bc0af84ef0a3e07d42ae49ef86ae52724f6c1770a0d0e061c090d68abf02e405b832e83df009c28b83150dca23ac95581ef0abd2796022874a93c715a431049df88b229124eec6c30b91157e2af81ae88e30d64238455f8a2e1c14214855e93432b144d049c58ba62864111898e8a6f145c0fa8536934f14ac61b4997906a501a453c8a71335243628b8715117f07d42b14847891643cc27746278c4e21ea30ac6bb0e2a17fc36c45378e2a4bfa238c3571649046623c8471019d039e28d84ba804f039c01389eb01ce04640138537170e185426a915516cd185601380e70a6e04645c3869f13e64f0229bc9c501ce009c29b82b1121a455434f8847132e27744d389e509aa122c678861514a114de8aa89c501ce009c18a853713ba279426a848b0d5e148c54c484782d6067e26a8afa81cf039c4f788bf0d32264c4ef89c501ce22fc15888470c5a276c4d289e30d66122c0cf48478a2222fc34c81770a0e0f6c346910b0a3e27142b4862d01ce0ac434b8315134a1acc4238b2325f6312431f941313d9277e4ca80e7917e1a6407389938a363452073c0e7138a2a2426a89de81cf264c07389c4932745544e2899309aa26424c9cb27138a290c4c94b27a2aa271459380e78ad218b40734b2782ee144445f86990a0e0f6c61b851f138a) (ReplayFast.packedGroup 6 0x5182340cbcf0d02348234ec45917e51a061d48d0e839b073461642bd81c204aa0e6c137123a1bc40a38145176200ec3408cd5057a07340f986fb0d3a06143788147028a2ec43ae80e318763fac43f8bea8df71aa435393808d3b335437d8ccd00ea1cec3e88cd50d521a9c34e4951887e0e5a37dccc526060f1c93241cd8de2051c0a28bb100761a0466a81cd057a1aa435381fb01b633341df80750e761f4434eccc7087e0e5c2d68604857b1bc4340853b03ea07c415e8147028a2ec401d813718e2183e25583b90df50af635486ab057a2bec3408a47057a183c6a382bd0d4e1aac580460f8d521aac2c2c22315f50af633e86830996291c37881f50d02129c0858951057a2d84624886b0a3e1aa434e86af13124f6442f860f0b0a26024a8c6f103ea12ac34089512242260a4a8c6f103ea19f434184cb148e042c25384ab0a56147c34086a90d0a1bf4890897518922a3c528895099831acc96c9484948f330437881f50d0219f434184cb0a5619f434184cb0a3e1a1437e86a70d562864512893d1436129c6248a8f10d6291c5094cc1826e1bc40a28147176207d40f886810d5631c42558a1898e3335434286fd198a2f841cd9553078e331c2958ccd087e506c5988c3b11d607041948cc098cf18c47174c598d4e0bc2613c05f184e0e2a60ac22313d52fd6092851f0e652d861118982947f19dc15f49f98d521a9c30246fba9d601d2378c0ff0de2055409b86a71b2d1bc6340867d0d06316437884ab0cfa1a0c5f083cb13f23312378c67d0d062d8437886fb147e1a042a18c2d0292335466683cd17c31aa4353860c8df71a045fa86fb190631c40a48c1501c22ee43b2876d235e202c633933b17c201040c6811098cf0e6c1e684db0a8631f237dc6810cfa1a0c37d8c5993f2335237dc6fb1586316237dc6a900a208bc105822b0dfa1be437d4c5987360f2c6168149198a33346638543087e136c9a58c518fa2200a616c67d0d0613325fac67d0d062d864fc8c588df74cec14946f18d021bec378853b0ac62d845fa8c67158631425fac0d92aaa191c99d807b18e22f8401b8149031a46c460a4b618df61bc42b1853b0d021aa4353804716c2555499d860d19aa2fd40a4818d236230b2aaac68107360f3426d8cd5100605248b08bb918592d8635486a718ce0f343064a3f8d521aac5b08223147d351e3188d46aaa719f434184c68aaf155c9ee5551883e0e32aa6c3d507ae5534664c42519ad29669ee83ff1991260e35486a714b2042c4c1554f838a241aaa5c6312a93159c972549d83e214cc2ae54038c5a5272981d3030cfa1a0ca01537f8ade307a48ec6850dfa2472981c67d0d064dfa48ed16d059d1a062f685f72a92174c07f86fb0d521a0433e86fd0d4e1a0c2fa8a59123a2cf448f810b1306133426381db2a96171c2e6845b05424c0caa68a990365553606a80d107ad552e35486a717094c0e03781372605552635486a70d5617b42fa8b68a77701249dd55458d6e0c7444455438446294223bc6b908ed208641087a0aa8303b495444f9869213e468b4cdb99b614066e68500aa7709cc1874c11803a30427fdcffb227554de14f82d52685534e1118d46a6eb18e42d2528b8a32534a8a8d28b00693eb60eb91509b3b08dc9ba4d8d9f5a36746c64fad84a609647d64f23837e070c7914ee3837e06dc0e18ee29f8b4f844de4fc1aa6e3f142218fc0aa6f10fc2268fccaa63019493e4025806600ac012801d062a5462a95c209199554a636289faaa4f148c9c851b181c206e48d855258a16145c0be55238dfe1c0c14940a9809a02a2a90c05723ad547e68c8343016154760a1913aa9bf41ec2898ffb80ba12e217bc31d055e0bda795c45b17b938767fd8f2b1c3942be31b85aaa12b17547fec6450d6a44fa7fdc18d1c39386e0c681871c353d0604180811e813fce554831d14e50b8e10482e324e9224614e827e8cd718ac33588430c42537c33687388cd72244431866b0e193cbe7978fb9049a3f92797c25b04aa3e9241dc523219a453441d870a9d230d544064e8f8ab2036c2ae4e898d4620ba718ce311ff6424c2da90ae9c6338c47f985af1ff938c62d985b121293886710818b030e38c2710ce21031a3cba73bce771c0538b67168df89cff382474181891d2939f673e81891d1d39de74881891cfd38b673b81891d11387671681871c39259e1cf84ab12cd3cae0c58f2a970b17d42f685e117094c0e98180ce9c7f094c71f551b807a01d2a8bd1191995542e1cd93dc84ef085c13b550988ae13f49a254fb88ae4d12a7cc4e502f953d69df8766a9df1e0c0f554eb8e82202426d54e7867611141c954e3807201d2a70d19d03d5536605b80cb0901535e22894fea9ab144c2b154bf803652faa66c2af05f152fe0188388966f00cc0188b368f9f06e438381268e9b1f3c3a654bb80a208bc11486390b4552c606c83cd090a4cec23e8451086d529638a85629f133e24a8454978aee17ec2d2549184220a641214c57874a315aa45c3431411522622784430a890b46033806905a1307e168947d00ce307aa3fc2a1049108c602f8230a8fb0b3416881c524694b6e96d870ea8e7115c1f754698d321a34265481b8a5205b48ea881aa747190c4cb93a2a8c3119c1aa866926222032a2ec83d112150de24e84cca8631a7c9ec5409a812)))) (q (q (ReplayFast.packedGroup 6 0x4cc6f884d10e561db43ec91ef0e4637e40e38067246255a4abf44d18e4637e416381330a3e317c6f980fb005e1344123417998be37cc018802f010602146fd81791c091c8e0998df1038e037c1298d372abe37d4aaa8e0f237200bc0418dfb1122317c6f981331be2037c17983051bfe0b2c395872326a105e622c827f02f2345aac4c0df2371317e099815f18be50daac3c2531a6d561616382468b8b170c2e24ba1a69a2e84188558188864812abdd5551bf132ce01f8335089a0e7c2d68cb2aadf16b41cb42519c120364229806d01860944706822d019e55bc4a4c2a1129155be70686611c1d252612a8df884a345fc56180d908a6380c03680c31c020cd41cf82511c0a02340678dfd2abe37d46fb81491be206e42e0844d1c1e0a841268df88b8310cc1c842519c0638041cf955f1bea02142228dfd029237c40dc8d82836b1cfc99640c38186380a09cc39d18a9030e06181351be1030e70482511c0e10fc0618df9027237d40e581cf1be625246ff413984a2381c1d2843f018637e403481b502721db48f787d9072200349024251818637e405b957b1a6e557c6fa956f1c1a09446fe8df70c8e0524ac08df10fae449c09cc0c31bf24db409c85c0ab0355bc706957b1a6e030c6fc839b0792380c70085b31f4d55be0618df92af634dc561956eaaf7030cab3c2531bf14a0e10b827ea4af105424045c1859637fa09cc1b503b207546f892572469030e09c8df129f6030a09cc5c10272030a2e0d2831c060324121801d016e030c03d94911bf6020c0da8e0f089a0e6c6c14139827217042df8e0f1c060b1caaf95811be9170611f8e0d04b637dc028822f0aee52ec8bf9572827302dc06492c1048a09246fb801d058e01ec09c825b1c190b862268e0e8273557c6fa8ca7079a38247008e031c0e4db489493e28187032469b80c32582554a061d5851c1a34dc03281b5019216b42df85c11c1e380c226957b1be207640e98dff1be6020465a91891c0248640618243292207f44408dfa8187030c05e8bd917ae08fcab382e10272491c6fb557bab0a38342df8e0f1c061134ac38d37019255eaac3ce030b5a06d4163812d0eda1f641cc800d002248c2ac2c25f1a6d34a60ec8d28ab071db43ec8396ab0306d422691fb886647ec041957f801a37ec1cc85ad259d55f669b957ba5aa554aabcc1c52ad155de21f87f124024d2aabac33b072555ce3338e06aac7071c0de8df11bea0514ab14bd5853e2f645eb802f01f255cc34d8bd50d82092aab9c02f053e170caac824aaae355c41e682551c1955c606c86472adf09346fb50f98fe21fb48f790f8aadb0bcc0c2817aaad706ec3ee556981064812ab3c24f1bfa0b646fc5247978e491aab2c6671c19558e12c8d36aac3202c270555f82a237f2aaec3a51c11556e226839689f3115c27c555985aa37f2aabc6611c19555612a824d04a638346fb8d370cc62b0c70354d7882a535a652c3151949554e12c8df6aaa348041cb55018cc6383aa7dc1491bf953ae2da8335089a0e622ddc5bd0b7539e673c8dc70752422273cc39d0746377a0cfc19f1619387670e8e78a9a729c418e8aa6a8df267c18e89aaa8c329bc18e8aa49a7b0c4c69e545789aa287426a810b12b9506e5808965021628929f2c9b5137213544e04cd199a23b242018e0699a310241fd8e04981305046048cd0a7b31aa43cb53b181c248c29cac765243222029c0c1a126914db60dc812ca6bf017c1c6534980aa048a7dcc0590d521aac7dc533780ba048a7dcc3432aa130260e68c089c7f2f246d8c1cd172d360e8dc84331a8b00441c8425784ae3ee47f2824f1b61095e6a2825704a2360a6a2cfa504ba364269ec30f03aa0c220f8c1f10ab92ff65fe825f04aa34f25fece3f1a8927be4f78bfca1e74d249af8d7e895b12b486686710e153a96063822a9b1b122c87984ec9ab336346ac82531d494c1607c817a9b1b097c12a8d4c9b033634982825f1b014c1612d8d8c9b0309546c0530380a601ea27ac3b3212d106e20d84f529f508c61c5803304614b6600e803307154776085946f223547263179500a2db1244a2b50eb88d2152a825c10b223539fe31b904a845b17d41164427884e39fa825c51906fa4a827a9c37719013c9e35093369d0f18ec8754e7584861722714cf531ce9248e7148f2703163a1a456d20127b908b611688ad1246174c3a950118c6e40441b992a09cef0ac48b64e2b81160224158830e9c47062c715422d915a08b42e991dd10ed247e7118e76915b22b405f80bd065d22b611689010ba6247c45688ce923f022c044830d25b21c0437b904a915b174c48f88aca097006401582292391247e46282af010e022c31c828d052622e410e86f7057e1b643d086ad0d761eb418e8d9d11ed23c6346904a845b08b447b85db11e122c60c481e4845b247c2e9822d0d76030405f930526d91b6e0458089059e0c3437b86d8845b1aec0438019011600ac2e982ef0db61bcc37b8293045a22c296cc08b01120c4c18648b1810e022c14685ed1161247e2f6891ea3bb030405f8652a20318dc8804feb8be2088c6a3d395189133360198031057531c631b85a2987714641be93b122692fce9f0896097d717c4a694b61887210d41a783db23b9291e31c838327c9260e2bd822522692476183869a8df718aca5c46f18bd6) (q (ReplayFast.packedGroup 6 0x15ce2b3856f0ae555fe2c18604aafb1914973557b8d76503498793a105424b52ab9c09701b93e0e3318f82aae318fc4c4556d823e0de425e5567a59e0c22a89c6332a25559611f821aaac718c435087398e724d92aafc6b50c8a223c9b2555d86ce12e2313c1650c4d55663608491098d555e31d8d1caaab159c23b53858d524e12aa9d07b09224a42748c6a10bb2159c31a911d1d212f665ec9096aa2b17fc5ce5501841e165c66544b3821612caa7dc10b031d53ae2b1917f02a952762c692ed05852e26321864517110fb6287863707da0db421b54818ad619242db4b2b8d421a8c595547f81ea0aea4cbc6310c86265c995485190a219a25b1c64516c5479e04191e6a8d7124c83d852b1942535c264813f0ab54fce66e8ed4a66b19149f0945d0b6d4c46a488249053e0c2248ac5e112290b0e15582c2a56b0abc96d52b38b36181a94cc5671019432e35190caa52b124489d929382861332928c6b3244f1a7c92848bba44e22ec29d93e49f8b088c51f485f855e217a45dc8bb0bfe26c245dc9bd0ba626c430089bb0c62159c45d86b50c8a223c7e293650636147c29e925d0cd2267c939c8552467210423b48bb85de267c45d898aa44f134c4da474d808a0d743a68092947f1a9443186e710721eac51f858ca437316c54f4f4b9e9643128fdcb0123970bbc96f519d90960bc2433c43f10cd45a60dc81e4a2cf16fca3f515386e642ba884c5d70d62489a590d167111a1ed44078b2105f103e622480f8a20700bc0198b3522020e2a623c05d188d3d9e90d932a9c1f10e42878d170861281e3218a069c1b136c40188070fa21e041c880af03c93146225853f0722314426d4e0b888e14fc2944e09877246749eb4e0781c61d72702c4472529380e0d780550359380602d805703610cf6100833d110137fe05980bd03f537f629884ce8a0314044764dfb81da05f26fcc05528d5072e07681cb02f937de0698d5180aa029a05acd51016935d66ba8259049a35da6bacd7504a63d9a69ac6332861245e31689168f2317d469a879104c120361ac880c9beb1bd421c4df3862e06b26f8c49b0999374637b87032939360e02d805102b12fae3188bea8b8317f49878639274217042d14d37811a01c415094809967114420c919498bf023422b92b297df11d48844bd99cf20ed46e84bd78c7612025eac3dd246613c25b1c6310baa159c33493110b152d0603885c09677042c9ae84b2945718aca8a49498c7216a2490c6890d16440a3cdd15322b91dae1a783db15111cbe31d80268e5710dc391c0d5014913463518a2a85c318ec5b1429985464ad2125c41f29a108f607693f282f31bd48b440f9866e4a4a05acb411675008e07c8d3704a637e401180f91a6e554c1048179017203e469b824504be38342df82e11c05008e011823d1bf2556407c8d37231e554a011c02301f234dc12c8253016a37dc1048df8818702e412140b582f202e407c8d3704a6090c6fc40239bfe08f46fc80b5010237cc0418dfb00160b1c14c8df1038a05e407c8d370046030c26892991bea049c3cd876b030a0fcc12544d181f234dc12f8e0d09a24b3a05ac2c7053237c40e28179017203e469b80650fba48143be920123de1c8c05a8e0104b237dc9608e030b5a0a72391c2991be207140bc80f91a6e019401180c3253237d45d689211be655b40f140b581f234dc0bc80b50166008c5ec8bd71bfa0b4c16d95530b8308249234299853204dc0bc80b901f255f2219c451086505e60bc82999bf208f607c958682f30a641508e0f2aae380c07c8d37047a0a641508e0f04b237dc0bc8dfc847b0a641508e0f047a03e469b82591bee494c7008cb31c110a6603880f91a6e019406182991c0e46f470280851c06111419d82591bee37f4960924b25aa0b642d68dff1be207143974299aaca0a64268c5bf2a010a6670180c30cc6091414c933488670f1c92b4251a2e2091207cc4d104a2383c07c8e0d045a01b406185c11c0e115421945c181f25592268c0f91c1a0364ab944339292033a128c0f92aad092e125817a81f3380ca7d8df101f2381caaf8df51c12003621f81b9074a09440068d8284a30e9426840f98ba603e470794fb1be2557c6fa82511c16113c0dc8e031856007402984331c0253ac19a8df9073216b4ac291fa89a306e42e0429d887e0e745f742999c1e1164702845b1c16557419d808500d610ec1048df72ac6472a125c2f326a105e622681791bf6020cabd8e09075a492c8678dff05b237c40e28d8282f34b3cabd40f99c1a03e406c8d3708aa559c05c927281f3383422a80c301f237e412995711a6d03e615085bf2669008e0618029004600c47018c5f1be603e421d844d0896111421f8e0f1c16381470384fd07de24d408c82a11bf20944ac340f981f237e40bc8df52abe561a0bcc24b0532383c0bc81331be2037c430429981f255ea125c0f91bf2092caaa8e0e849703e46fc81331be2037c151829d1bfe37ec0e282cb14c503e607c82991bf6020c0998df1053e37fc0e2958881f3317c6f980fb01f204cc6f880df005e2f645eb84d11c1e17140bc824b058e48c40e28bd51bfd134633184d11c1604cc6f880230052030c703892d08a637d406781b901b234dc2688e0b18be37cc70181331be2037c8dc8b31010a0e8c7028e0109fa43ba268ce0301be) (ReplayFast.packedGroup 6 0x3e1c0e08f7f084e3a540208183029235f47ca806510fe02441d187471f2243bc7cc84452311060e047855102be109c770815505222b0c3b28f6d0e8e060a7bfc143029e3b846be82910eca449c3a387411efd319617881371dc20a443b2912723aa1d1c8d7874118ca053c6be8f7f90ca538c1fc839b1d663e441d18f949d6744e499b4c659dc206fc0728c65011e057c2138e9529d605b499880411f22122c049840d080643926e6d43d062e04cc7bf8189036e312c01b804102463aca669c31706261c0c37e86ef0dee124483d95531156045c6e6806f026e54740a084c5059e2cdcacb915f22e2334a6e6c6f72aa6154483d8dcd26ba053c7a388ab20f61bdcaa9855126ba053c6648e470dee41ec0a795530aa214eca1ecef5052247bc3c088b11efd4f1618e8942a6bb056c38186f7092256743bbcdd505e1063e0c787790eee451c8a693c4899312442645299a6ba22928c3c3dd142d304e861885d228e05ac60948c789aa2862209c413118e4a648c39105144a1a9442e9147287a46da8c3c413062e231c8c34b81a28e2e02a5bc0fd13b14a6646392f0a30f430c42e9147182744145c0d41b242e28924ccc499099516166098c6c88270c5c18984130d7a12648c3852b1701104e18983171332231c2c28a1306260c5c46389990b0a104c18986f70e06567c55044138dee1c0cacf8585128e1a9454f8aa50dce218c20987ab0e6a2a74500884b2b6e174c32295128b0b1bdc3818584a3b72bb41a98ade8b0b567c2c2893d142e287450c86a310c620e42098a1523ea28044258a1f1442174c94c44139d12209c351835308ca134c8ed854b031a104a2c2d59f0d7a1a9415594b70db254bc8e58f5110f64334ad5904b0b0a17ec59693e115f956ae4ac95a392aa134c4ae552f8d4a567c24c91f523963d4443d87b30b0a54bc1ed850702be31b44a145858556412c2c2552f8d4a0aac88d89590956255c427895ca96f52dc8fa82ab1ea2446c1118e58a96f1a948e5952f10fa20b44ab895512ba52dc28f95a2aa5f0aac352904b10f621f488d87b3105a2ba45358adb15f231b40c38cec93331bdc4cc884aa06b199c3308fa09fd71a8c3528a1893330c4c18b88c71331336e8168663206926664cc870319b617ec24c86bd2b5623b41ed8feb0ba654bc5118a15143a287c23586430ad25022a97c5d30d4a56e47e28b0d2a5e2b82adccfc5162d263e111898e99b71bdc38186bd0932567426384cd0a3e32bc47683db19b61a9443d86e7219a1eac9b295b795522bf497e896099b7288497d8a2293331af424c87030dee266428f8b811a3d266642585d3140247d44cc8a212abe287a4ccc84b0ba628048fa91cb133229ccaaf8a709333316c66d899904463d4455555b58c562d1aad9c697056a28f2ad8c61304d156ae65784cc93f718ac58f48c7918e1b1424c89faab4f258cad38960a89b2bf43248afea2932ba450b947912ad4036862941a97eb4524a7d48c78626231c5fa4acf8c562b3a5fac62b1555231ea2683130e060c5c463863317ea0c745748a1712ae568c085851f0f371e6c90b4bf5a89a0c741578499201a1a249cf8bf5098d403646383130e060c5c194897d289a0c7437b8feb2b621c04ad591f506e60bc42d4864f050240d48068613245156ae46383130e060c5c194944d063a3fac15784992b561af42638bf5099956c637b86c1283e56ac2fd86d8ab570bc45ac902eab5304cc9cf54fd8c56288aa26c62b14e93fae29595a299b70aa4a698e5929fa45725c0ccaf099525f631888d78c562c5a463c4990e061bdcace8dd505e256ac3818313062e18ccad486f719b60ca462d8499227612e446b95a328aa03fc20f8dcd12fa534c3168a2315ca2e0467886af09b24bdc463944c97033fac5c0497da05e40b47208f4312fa3dec0a58da52b5f0efc461497d8a8606244bd862d12f9336e24c8cdb227556b613f828cab572d44ad4c4990e060c5c18991e106de0df489d85011412568aad3c64917a1569666b828cab47126468f8caf0991568634684ccab3f1264acec6bd2276566e9498ba4ab3351e44a34e5992be042c57d48d7a30e14ac46b44018802101c2068e58a5071a3434286930d324a0aacbc117023e00d2458c1b71161554e2899552a35718d48d554818d6a5202920c1b72481382601f8e08a4df06e4937516d8d5645b2acac62b0c4542563189094aa8717c4aa15531810654c20f7c58303dd4e2e222938a827310fc09c40ada39e02b2953c459254d4f6e0c393da804300b401055938e2a4d526fbc1a11bed072e0cb81caa9bf1244a6f517783a645da664c0d519914c8e036932299f74e4467d5511856e544233dc6a30cf546fe18a91be931f18b44c741218c5a048253fc62b14fd46161089184945b1a9451640218032008297fc51525fd52f615994bcab234e0c4834fe99fd2094c6de558f845608bc1059522a6cf032c0fd525781a6335a91bc49122aa4d9c0be4c4d81a631328afc05b22bd41fe91b82469cf301641a1841f0711373e22892569b8313f43c642eb8d160baa5eccbd91cf20eb41d2839f1b892f665ec8dc107720ec46e74dc1a0fe0efc6e04bd997b24202ac6c5150c6e11d4ac5c373085d532614f82488cdf1a7c431882f107221ac365866f0ce6162c88d834f2991562694a8ba4ab0f009cac2c63b21d1))) (q (ReplayFast.packedGroup 6 0x22545d48d9d09da1c4c10f82230682186c2ba4191a29e53320c7c18f165a2bdc50c84dd0802059440481071e9a359c3a09276831f06444ff8a6d0216063a0c8c31d0802129c0858a1b02ca13440c88f4d1ace102cad744019cf63ad47348d4f05220efcab0876c87fb44144b28a2516162c0453b816529f6342463642898a3e0c5c18985f51892361c4358183165a458c11d831d285227fa11dca5d26f2284a062c7030dee158c0ef84130a3e0c5c8e5823b018a0c6c142c5f51b0d09760b28b20847744144b28a251616506c0c7c165031d031614287030dee158c0a885330a6207e418980c508260c5c0bf851f0e020a24067825d07d2028409b86c50dfa1bbc9cf84cd16e21a6424d8887047600d212ec6f72396430c09b86c508260c5c189881f07fa2bdc5508a1912b22ba457f816507ba18bc6b68f5104ba50c21fec401080e0ff45518a9f251a2aaa203c95b12c64a344ab44019436285c9468a2287fb0aac085904b242e45943d082d5a19a19649c84289845a22e444f88cf2852238a142c6f72396430c1898533018a1c0c2b181f90a62147c209870102d633840678c5f086a239c47188db0916439c47e416b826e058636282d4825b0c5c18986f702c2472c096910514263754acc8aa0825b1c0418983170826374409686f70e0615642b1853103f205848e580c50e4a04dc362851f02fe375414487cf13ce05ac1fe83e917a218fc4f3831b0d8a104c37e86ef050a0a94169940e87fb431443587f917a218fc4f3831b062e1c0c380910f085e0a141a782a5048232b4a2684b32b4d05ae209831702d6452440f83fd08020bd414280a700b2405c203901e903f431c26647cfa3f62894585941b253110068a490c5080221ac3fc83fd0f9e256c5f389588f9f059457b8b3b14351c960bf8ce1019e317c116889f119e239c480910f02ca3a2c46d83fd9eba0ff47ad40c5826e1b1403880c5099a0cb434c8886851337440b08313026e1b1414482d5899a465c14f82ea851304dc362832d0383465c26641618e061bdc09685630ab2147c1898413062e374419481c1277a05340a3815120f605820b1c9fd1282042c530416182fe05840b1894313fe29b4535810b2531058e18e8f4f20de36f418e82af0e660a44893935320c905860bf8aa1128e284c551810b1d0639bc7668d8d02c6058494041c18dee0ca438185630ab2147c0e0894714ba284c88282a90d660a244f341c1838229dc4a189ff0d5e279c1558289a5ee03fc085907b165907060e0814d20f60c74912941b1d6d070618e902e83074f144a3412d8626104c18b8dd102fe060c0e081371db61bdc8e582c719a614ec38186fd0dde3d1c16a8d7104b23ce460e82891c4e071409687650e8e21943198c1285130a247a342d582a2053c79a8e8301c21f3a144cf4f05aa4a1a0e0c31308260c5c6e8817f030614ec1948f4f1e8e104c37b919d038235c40a481511856053c76d8f35006e01340e28e27084e312a0e0c2f10e061bf437786f70e0209641298f391e7a307496a82a1219e082405c80cd0bfe5034240822f003e017ca25418383060c4c0e084cf03e304dc19441c18e061bdc0c1855d0a76104c18b81f1274e0a1414487250382207c4a68d611a8640946aa8ef09ac33f3c7748d5589d2111c9c182909a8707fc440879923de09641488d6102a23bd24a6d01b1f8e3c4c0ff93950521207e0a38145209207046d7806520aa0204274844711a51c9683a906b202a070c27484470a52207440f91ef2a620a446de81451e0107c637b8703030615740f884cf028e40ba0f8c6f70e06060c0f8855d1d1e057c209831706261c946a1925d1aaa368c77a813f20aa4b4427493c51299368e6b2844720a9355637b8d430e06060c2ae815f0826355409f8145209243bc6d7903b25a24d6c8204d558306133a6a1c6f70e06060c69bc55d18cb051c26747259cc6391c0a381511c2a350c6b28447089e094c72d8e651a6e38f20c1c1830e4a391c66985510e4a0c5c37b8c6502b60574631c13326911c960c185510e4a318c71b828904b23db2631c53b0aa2060c3928c63036e35546d18e150e0e0a426d1c5510e4a060c29d8c631aaa0a240db81eb04b21e047748d7da3de0a426aac14300460a2412c8e9a98c701cc2098317062603fc071803b02aa04dc1948c63030e371c3c0877f0e7e475403a8755278a39348328cc907464182631c0811f2a3e1c0e08e3700ca0c5c9d38285051233247cc8f791eda3e4419b844503fe1c7a392cd550a7615440c1872501c60c4c3c0877f23de47541488d7d030e373409b81490652350c6de828518c6368a6e6c3170dee35846328e149aab14ec2a881830e4a35546be8dc7836e061c0f24d7d9afa05247704d5581fe060c2a8853b062e1bdc09281bf02aa31940af8e37084e0792632ccb125fe4cea392c41318ca0a448f791270f021c946aa814f1a860a141448da303fe362a6aac023050a0a2475581ff1d351c9663281bf01ca019c0408725029e3a546aa81e48e4b0c5c6a193a7051233246ed8d8b0e4a371a6aac08102be0c5c21393a7051233247658e9b0e4a3afa0c1c55119a614ec209831706261c0c37b8dcd030606240db88b118961e04020803923de0a44632cc650286053c6b04c659cde05246aa4183811e154428f808102be31948fb91cb0652) (q (ReplayFast.packedGroup 6 0xc5c06294571e960ce2247c339018a0c5c24784a328ae39642f8822316c9123e07f870322762fac57d44738d621794365440b8bfa4e82200c5fd0801101e7db824d1fc1100637e86ef0e02484c986857716fd0ce63818313062e0422081c70306260c5c0818108840f15ac23b410981fe251c509810b22762a82081c6b30d3e03142098317055e1004a2b820707364faca5c86cd0df618cc43588690ff21eb420382d10206042c0848a1b116e287c50b848b17ce507c42f83390ae62882103c317018a1004a2b8413055e1acc34f86cd0df621ac43487b50ff21eb416884070206042c0848a1d143622dc50a816509162f9c89e82fb10be0ce42908525040e1c7a203c31712c510060628413062e03fc189870322760b1c57c8af712b22cb4291825c87fb190c31592e6868f00c400f812285ef4bcc56841538c6218cc55c40c58dde0c4c06282f702a60ff437b8703062e104c096907b01fe0d1c16087a10f561ecc43a84010682101c4b24401989244121fec2a705520aac200434782a60bdc06283130dde0d1c1fe82a70552100695f8a5c87fb1bdc3818313018a04b41a3910520f603fc17b911b07fa2a9c2f7863524362a721a3c3130826031483d80ff0dee1c0c09682f70556485c3d087b3068e1004203cb0b02ca478c6ea8cf08803031483d80ff05ee0aac88d83fd0802316c2f8863315dd10062f885f915c10ff611685d30e060314455907b1ea6484c1b780172b2d0d1e18b870312ca446c1a3895f1ea617e44aa43478bde18d44aa8c5b12ad0d0635792ca82a70d04062868911560bdc35286f70e060c4c18b8413025a41eca6f834707fa45140c092c92a3a04fc2b1845f19922e143028e4902a63e040c48f4887fb1a249bb8d2f01d64e7a1a3c347011200ac05f80c1045a227c46788e711ee23f42c0865702ca19242ca8f6486830314455856505ee1bdc3818313025a0d3c83d857701fe0d045538b17055618ac88d43418d4a03fc31888630dce20e43d5858b0bd24f3217bc6f70e0603140968a2505ee17cc2f48a151ea6287a17bd4311a6a18c450b90dd143d04b6248959c818b1c0c37b80c5025a34dc9de42a58bf60a0657d82218c623f120b3c1470ab904b60968313018a1bdc381855908262bdc50c831712b2059c56d8b010be650c40bfc62b15fd059e55081650d4a11d457486330dce1eec8f19433165904b606287030dee15740b3812c82a74f0c4b1864325cd04b61898317082604b4062817f0e061bdc2ae81df02a608841409105144a506c8b58779228e4bf2140c4d7153a28540f8c16502162fd20a9c313062e104c06286a30e061bdc2ae81df255a1bf43779355099e04dc09982cf03e20ff40a986c1285a1a5434c85c116a2064642e886d22e5054e37b87030ab215742398e8f0626133c1678153025a4ab41898317082605fc32794210dee1c0c2ac831706261c040c88289078e252414090cf05490a269098a3c83231a8c38186f70aba077c2ac845f16a221f4431877b102a1cd4144819112ca53944b0419182ca0642144d10529ca2aa20c8d4fb19d6461c511417f8e061bdc2ae895b1546286c15581671616135c56e93550511059e63293bc818b04b40b386f723960314209831702fe0644585895b15ee286c26b82ab15ba11d4144caeb0c66412a0c8c17f0dee059c8e590c30a3e0c5c0c8867909162c0450c895902ca0a2427882f7105e2d7c44693910c3a2bfa17bc6f702ce472c580817f0a3e0b5417d87bb112a4e443088afe85ab186457f428994321bdc0b391cb160205fc861851f102e20543dd889310fa340c9c8861315fd06460bf86f702ce472c861851f062e06445808a1912b21abc15581650c4e13bc4088817108a1eec681861715fd06460bf86f702ce472c8618191018908864b284d712a9064628f812d062e064411084d712ca27ec3134221862e2554313821f8c562b920c8c4130a3e11d40c881e78c6618ac579419188ea0c5c313840682ff1bdc0b391cb21860c4c09680c50a3e104c8828aa31542135c2458a9d08ea2a7c8738aaa82cf031420983130a3e04b418b816705e205fc4a38a5d14262a8c550823b0d6e1a94154848b0f4243348a6872d09da1c2c30d8aaa82ff14ec0bf819113fe29b4535810b02ca122c524921683231b1c18e81e715ee238450c88dd09ba059440281910a4e123c2468221043e1c720f3c31d03ce286c085879a83cf0594245819082ff4f144ad8943127a2564352848b0d6e0abc38792db111a1ed440782f7081613b20b3c51f0dee14cc194855102fe14ec96f8167220a251c52e8a13154208ec35782a90216446c3d082d52595059e0b381e716162bdc5368a1b063a042c9c741e782ca3d0c596831d091627fc277810b226620420b3d3c512b6250c7a18f7b055e059c0f38733031f35f43c040c58dee0c4c06287030ac6077c28f8413062e1c0414483fd277a05340a38151031e251c5098aa3154208ec085848b0f421ea48a6877b0ffe13b40ca84b107b6023c201910f153d063e18b8413025a1c0c37b856303be0ff41898533065205fc28f853b0e02063c9e2895b113a250c49e889b12b2100424586b70d4a0414086834105ee129c20584ed1022451c3d88ba91b3a08741118961292e257a253c6b72569102e30f896286831adc3db87b90f76451c3d88a2d102a) (ReplayFast.packedGroup 6 0x42d2155c3292a0e23aa152d1290521097645d89da84774e2c90693dc83471a3434b85c8832710d46ab842e82d3028c31d944a8213176c2c74101a5161a5489a40c58bda3f12031c1a30326018c0628413062e0c4c38186f70e0204045528b0312ba2c4c5878165025a2be40858109161a47d497e810b09161e843d4914d0ef61ffc6758d0d09620f6c047834f086e476a084c5670446176c318949c8203040420986f70e060c4c18b819300c62c2c0968af715462c1c4ad81a3239629b435c92fd0f421eb418e8d9c8203018c0808109160212440c98b1d0e06068c352816916321754889954a82d31c0c0318193020204245808b1d03461a947a98ae70bbe11ac4fd92e702a7190458f41098dee1c0c0318101025a47ec37b870306260c5c0318193020204240968aa102ca2bf40d18a6b0d72054c8f187b70f6236720a9c1010dee1c0c18982fa8213259409689588203122c06283170346064c18986f70202134c08486bd0db2174c11d81692b4647d40a9423b95522a748e591f514ba2a9c15486b9054905a60b281f125fa14fc52987a08213128c03180c508260c5c882896502ca2c9c9578b81102104060d1819300c6104c18b831302020424882816512c9042618983170826018c0c981a302021bdc381810902ca472c4a18961046e4a6408686b902d20aac040848b0d4a0a944af91f512aa11ac11d8be706a2097441790e10f5e4dfa12ec6f7062e104c0c981a30e060c4c084806302020594315896284771fe441385230a8904268e581088203128c38186f702021ebc11d91cb0f9e441211dc48b0d4a0424155929902160434082852312c2250c44e92af0d72204442282370ade15b460f4109928e042411d88011149068e0c980c508260c5c18987030dee068c0968a191436288450e8a1304ba122c8e589ff055e1ae41528a1f23ea285423584d3058650fc95742c38a46286a152c63126110a063508bec84bb286c49e81651425088635094028347018c512419380c6068c51280c500c60c5c20981a303261c04352910516160594110941b1602122c59392af102220548a387fb05862294258821d16b2102c43e85891631088603181a3220a064c2098b0b02ca031458982210c6218cc58c90dd15e9088688286a516be21f443d8815107643ec30e8b1e8347064c06287030dee068c12e82f9054a1b0436c85fb0ba605941558281242e1e843d4914d0ef645ac16a822116190b5629f911b255e562416a428181fe042c89d8280854b0be412e819303460c4c38186f7067203fc085913b1096174c152433982ca472c94c92170f421ecc8f182fb825a2cb217cc25d0d820c4c37b86d90ba617ec1108aa684bb0c4c50986f7140228540d18193018a1bdc12e8a1f04cb17ec425425d8e061bdc12e8a1d09a604b450c425d8dee05943818a1d025a28641ab852307d5068e20986f71436212c2e985fb04422c120c9c6f7062e018c49e89651096174c2fd8153a7863f144af41078d664b2a031c25d02a6018c8b285f3034609740a982ab00c6041c88d947504ca064c16ac63115f509963188ae083270974031815308260aac88d8c5b032637541324193a42e1ea43bd87a1229a0aac88d83170d664bdc318895f160a2bbc0b2916b032614fc20284f084cb29c431a8a68820f104c18b81a304ba054c15580630e06446c08384911ea64a2c3198ad8820f51d490b87a10f664534155911b15ee25640b28106834709740a982ab00c6031420983170e06068c56f8b0312ba23a47a9816515f2122c90b87a10f5245343d9877b0ffe33ac27782f9032612c422381c91971068e0628b0d0c6209740a980631c85054e132849104ba0c4c06281a300c61c0c0a98ab30be60b5456582fb0c664a2c55b42fb8d3e4eb216ac6310cdd054e2488c5b1ea6054c56585e90cdd099612e8313018a068c18b894f00c61a7c3808abf282e2ac413285d305aa2b2c31893ac85ab0c4c2fe8acd0d622b3c7174265959e1a7c417885d10d6451c3fd82c523ba521c10e834f0b562b2a0d1c1a30626097403194751541068e189825d00c61c0c37e86ef034637549d48a5c8347233c466849109b244ec25c8a9d069e316c7a98367153e2a9cacb8635034652ac55494bd14b909761898a13018a28742098a1b04ca018c0b2852304ba286426a884684bb148c12e8dd5063a27fa12ec25d04cb0c5c49e41e1a2fe52c2081c0d70c8d0406407953e80c7040406280630206231c50e4103818a018c50e80630826286c19c80630202286418b893d02ca4fdca9f41018e065302031c0ff0e0644ec24780c508260c5c19c82ab02061b1c34f806315f22bdc46f88e312b229ac0b2810116b2100457e85e50d621b2c43587b5101e20bc083c2fb05aa43ea080c06315fe0ce40628413062e018c57c8af712b2041c08084a703c212343388cf502ca040408388dd11c20aac34f82fb04ca148c39084f10f32205487195b111264e420f0c48d0ce20c5c4ac816511ba2384155869f09ce2bfc1ef8cf505f6186413293010e420784ab444a7862e018c19c841315ee25640b280c515f2129c43586c7062e4032253c80f121d018e20983170216256c24580c528ae123c19c82ab0e02129c10e84b30ba61b3c43587f917ce0d3c4a4857712c6018c4b044b38b564e842d2834f12c21594358867a894f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2203ec20902a6091405f90cf00fa049402893d900da101636284cd273e1a4434c823485c710f41ff846d24b6025215ac497097d08d63fb915082c302044424153841201445c8840480fb01f4104816102a60b8c104805100da433c1228131045e02fc69794ba82a7058403e8209056a433c85e8153029e149a0a9c161056a433c3a982091a0a01f410e823500e652ec34a84bd0a6219847848e7102a62bf458e84ab0bea3c7a0a9c1530d621e42298cf211e163c9473984ab15fa17945804527a48a52ea15ac40502c30ad486786c502c10986acb84bc82c3149c130853b04120ad412280cd019202fc867805127b201b411785970a62058488384e70a7114c62678527856a04dc8674261856a433c09b82b5219e01441048527045e18042c182c71a0a42f41e685d300fa0e6c10e823500e615b41308eff0ade14c2130c1bb03d609843c2878f0f260fcc8b1887526a22ea46248a248adf1f343c181eb0cc606ec781456d856a082468283cd0ada054476f86631dc915b677986631df10d86255804906c114c67348efd1e023bec0248335265d149e10482b5048a433c0a0814f02c10ad602882b48a4b0a4c278c6f30ac5139e371869b0942127c01a44138cc6415a202c07d04120b8e028822f0aee52ea16dc695296d0ad61048b9084834dc426741298c762fba093c041031a296207bc12503723b8c0e38f3680fb0f2c03e822d00a24f64104806d01ee433c12290bd0ea603345c2951f05b503de028820900da0f2c03e822d01ee049c09484e7263a170c9ec8b710d224b82095c1cf03f504a61048877045d049e07b8209079601b42b640f7879601f4116820900a201b407b8243219e0a84120879681ef08bc098931c80fb45fc093807d1e3645fc0a4905080fb0144104822f04120ad468285ad02560e6c03e8127025210fc07b8089010e0b8c7388f151dba385caba804103164a3c3e942e3854204dc96a40f786d20ad415092d5041234142e1812b024e01449ec806d263a101417180f701623cb2202d31d1a0a170c6178b70856b01449ec820900da0ad42928245217a02fc066951f045e0b6e2cc8b7e856b08248678051045e09062cc8d5c825708240288b8d0482090c066822f068604aa120c343041201442928245019a08bc095c37307e104a678881492085049e03e917f0736082409381292922090c8c790cf054204ac7cb8151208504ae2d68067025610fc15a83972402090475695791d710906aa78f8b02a240ca095ced120e642ecaa7844d2b0504a603e917f073601449ec820900da0b1c0948ed12136348c15e822f0eda0da42d083730fb24f74855808d222e56cc2028877276a0912094c2c707360824028806d02524b3c12290bd1a0a02fc066822f06d20dcc98e83f101be04ac852901920ce110c0e28a62825704ac21f80670eda47bc3ec93dd203a55e48364129873616b40948241056b1db43ec8950848314942e182c700fa01449ec820900da2eb411782bd181a0ad474241298a4a170c12085ad058e049c03e839b00a24f64104806d1a223e5c8508ec701ae054411783690b420dcc09482b51eb2104c0df8bad0eda1f6416d4413811a11641f795b308250b6e0708530856b0da4044931d01f63cb2094c37306d23444361812501161004ad9931d1e5a424c17480fb087a31747ac8f23214613a429e9590824f01f41cd81b9056a149c1638127259e16b416d81290eda47bc3ec878109e242846128185031a395c1418bde89e316b44a842db9d8e10fc2c04127873645fc15a852705b64b0429285ad058e06e40ef812500fa014403684e706d20dcc27880e102521db43ec8531024e116437183ee8a63254480c9093087a298a16dc39b22fe0ad429382c70372077c092807d00a201b406682a1053e547c278812705b6038485690a1204e111453145278372019c10494910486433c15085ad05b6428481390bf087e020caa8958085b706e40338543001a406485280830886470c48942b5837201f48bf82091da2426c07082b52922090c81182a1010646e422690ba856b45fc1cd909b00fa3b445dc876d0fb24f748558d2303be0494028806d024f082488b82b527b208bc0ab859906e60b6c34d84a129a101f68bf807d029e414203ec07d01da037c2988573037215bc163839b0412014409391ef0f02149c8508f590a86309445881851cae03446a88373045d149e06f81b9058e049c3b687d901da082421f956f259e3d0483f407d80da0824a0985730ade0b1c298917f0736014429380bf258216b403e909b215611142c0407d80fa02240a785730ade0b1c2988575208516061cb87d7224e4db22bac1b9087e003491880e51ec515ce0a0814f1ded15be104806d219e05042b6d0c925c114c60a5814f1f01149e98e822e8a4b21dc273452180a208ba278ced71da2003476344e780a21e5a26ecfa31f2e16d47ba40f181e23b520b3c50b0e2a12649de86bd0a56059c26544d19daa4cdc2d444b38856335a253c057045d123e0fc80dc84d30804134448d8d4a536a242c60110f1104e0388035048a090c25092d6880b1164682934509421712200c45907e10fae045934087bf02045e0435183aa0c0c9824339816e032c24241098ace088c08442fb8d5631a217cc4d709aa271a061c0c300f50b5635e86048587014c1c642af8cc2) (ReplayFast.packedGroup 6 0x3642670d46b1155334e28e80630dc61c5c9c2406180ee018265cd33b052d0dfe73f898306fe4a2a656c6430b8110461ee841099130c4c644465986fa1962644c2b704e644c469e8dfa98eb18dc9cc90ae98db087430b470f8e1e288a634c5f50c564942633c2731129317e5b38c5d8446521262bc69f185f18ac4174c2b8aee45b260fc59f24b1307642c88ce982b08dc51042e1a4b221d41704c138446262a037c46b00dd265636089948f0b14743c248df8056237a607c62b0bc9207e55f881e939f17f44e74b278bfa2c9a4abc89712ad1c4e2bf8712924318044904abf8af22afa2f7c3010bdd3036905801b277e1bbc37686e50dc601340278b6c97fb1a8442e489b8dca226a5fac06721f12fb63159408911f17b4447481b8386206a5f5c02b2a212f462fd957a91bf007446f4bc1837a382a5d6c1bd18e91bc631a86f0952b10fc62b49c98c624e8a2f2c5e528610be617c89c893b71af4a504895aa1a22524e1c6310c562a5217cc9c305f213644ed49fb8c6e1692280c50107e2032c90189fa97232f1c02e838c971f1a6c5e384b525c52d2e285851516950abe33382ae97030ddc4554b7f8de61bdc1474b658a363d4a17dc62905f62d425afc27304352d665b38b7b28f626025aac141099d2cf60ae80eb02b5068e34c868d2686068a342c4bb2aba23ba13ac68504e92cee1f08699026a3eb42674b2b9c5a386c7118f2893d3535c1ea43e18d820f823c9c9e90f25186e360861a964f1b049874a6394c60a3a590c64314452bde28091b695a30eac6db4acf91de44ea566c8db0b912b2e18b9384957f0db46384ab9a59e0a3a51eca3d261d2ade31995b48fef00d444e87f695670ac491d4ab18c5618cc5aa4aa9892e2aa209dc49d02761332278c6ff09e12a660198a98851318e41444a998062007c8c1863915312abe05c80cd09052aa64778ec4954f02b40584a99845a174c402889d0b452a1608a8d4894ef2b140ac43bdaa7a13541de48bd917a455a531d4770525298611685d30b5616941c1889c818f1a5c06385a494ab0564081815694a702ec9b34a498c5e0f74a414a3d80da0f524abd1b712ae4782509c217051d27f61589567110d27ee6eb84570a03124c286850093e31aac34d86ed097527b67fd803485cf2e3c17349e786460c9406749dd80c60a521b5c51906fe12ec25c836b11dd0dfe28c8495092e23bc1bf84c08afb15fc2be49d9a60605522bec6950afa23bc25d49c7851e129c14949958d2a171a4c8c13b08092636295938c92af0d9c47749518936233a4a7c413209925363219512928f14542b14941862e248e051851d035d17a62f48923167a29f455a86a10c62251c4b68585166621ec18e90cd0f66457428f89412999251e8aa85e89283057c6eb49238a4e248a2c2c1650b0917a659585e9167a29f455a86312a8a190c5a1492d82164b2a2f4cae10bd2248e570891b8c6250c2489ca67063a2a72487d41d05d923fe35092e491fb02e46444779817243f22c5c3170ef104269768108802f005c2c542b5802e0ad21f5c01707d515b600b856c880b005c20244e7802e139a16dc01705b508d600b823484c3005c130458f802e163a479c01722bd23be00b95968557005c1554289802e0a22470c0172b65237e00b910291b7005c4ec48cf802e2a12466c0172379231e00b92469177005ca094299802e0a6244fc0171e59227600b8d2e9137005c9fc4895802e5462442c017181d21f600b91be90ef005c54c4875802e445a42fc0172295046600b8118908f005c4f8446f802e11ba422c0172a0d20ee00b950e903f005c8804817802e372a402c01726391f3e00b93288f9b005c93d47bb802e4a923dcc01719c11ede00b8d1a8f5b005c496479b802e3172067c017019d1e5e00b90d2806b005c01a4497802e125a3c9c017219111de41f84768f23469c41f478f87ba3c9a3c2d55703dd031631880c48ee71dcc3af810e8ef318ec05182948e4b424484384e91ead1c7e34c89ec8e3b182c2d24471965e11c459e471986d64daa389c23f13b91c3e15480ff25951bee3578c668d9f1a64ad046cd849a2eaa33dcd951b3119be11b85e11ab519ae31b958a8cb314348d04657a1e606345fe4627887e0e421f7c4e507dd187e272816c8c374e7c2e6454f8d5218e42a746198c82288a2eec5dd1a69041e15481068c2f0c5c051863b052d184e18b8639164501c62b3891a80df18ac3208668802f005c03792ad273e147c9b9807126f517e612c8d9a802f005c03792ad273e147c03888ff23ee1c5450085d30c0223ccaaf88ee80e301c4a1188f280e301c49d2942b0ba655c2101c05d040517ce350940a84ef1a6c18382768be32e2483e42758d2e1a3434986990b9a09d452a45ef85364a0a2e2c46b08d22aba2e1c60106ee1b6437986f523d1169e30087190c021b6434485a68b8318cc985458f8d521b94a7b93f88b171aac56284b522bd16262bd82090b4916061ff88648aeb013c03d4573982a2652298c5311c5115be2b7818b03123a4a2b7c023030e38d22b6c08927bd14c6491818d030e3862293c5ed1c65113e4c8898d09a62652221c443089e112485444f580c60a5a1d0c3a109e901f684790a1073a42ca036c20900a201f4061807b01664f64036840500a201f41048137018512feac19234897b190c33541538626)) (q (ReplayFast.packedGroup 6 0xd6425849838c8a2382490c631124125c66588cd707a124863198a3891c3176caaa489f8b062d5a273c6a709cd1c662bf8d9c892b125438c471d9242170a1f3d3bf07cd17f62fe8a3c84ef43d413b42b385662382364c4d70d9117062fa8061091f1abc23dcb51244d117632285c0877b11ec03c848e8263333499f4061878a018455d83bd0d5215dc523894906de04c431c8d552216211ca568c2b0162462c8aa8cd7239d0ef603085771576252431c840b078a1aa4031829700b2368c14742ed862e260a137c059052d04c637188970926227a030c97102620c5c31c82ed078a2bdc1378ab91aaa0182137c97102620c5c31c83c515720bb457b8d55080a0dec1b48847100a227410d826f07791016362813a877b04dc2678a87110d04c6176897116ca04c42fa83bd1a6d0bb64b891550e3904c64b89155078a25c438e8abb062e36ac4d08639080a2ae4030c9490af61a2434b83170c72018444e813105d9018604e811b00c11016327898d026e5344202939f26e9101609b86c506f60da418b8dab108e18e43548595078e13342028ab908b9268618a851703ea26845af8949113a046c55b4b5f8c720ac41bd8805113a2ae45af49a1862a0ac40b981150262435407e471d878a17d438e8dd1134250ca38ec3c50bea1b1c38e8d36956f0c546f981b302e6027444e497192e228ae6ea83c484c312441304971878a2aec03186c50c7217d409b8af728622adc55889710b521a5c2bd8ab905db376c17649718bea1ac4365886b234e1fe48b194fd0c720d3ca31828f0216098c6c68a2b12e12bde1e28abb00c617d44fe831b28622ac435886cb10d2433457b471d8c72365c38e4ddba1ee0a3a1dec6af07793746a2684d7167d358e6b19174877b0ef49134dcd8b520f2c2d24dcb8246057257bd3e11561140657b91b723c20d0c2804dc7958a13426d1c6c3166a0e1c1a2945f27a222442e84d9d856655926cbc137273d2aeea6792f0913318ac3198aba8d93042c44c93c70d911c3e315870e9b2b18ac3198970949b042c52693789b1b18cc91344eb8bfa13aa6c5d4cf244d361e7db82591b5d35f699d828c9ae31c0c14b4d6d8d82226a6b3cfaf049a3f5a6b0d30301ae055a22ec6c5043609bc22e84c3150e0bb222ec55b08ba1eda6aec28f1aa202e413f490f921e4d326adc705036607d438b4a4fa59e293a5f3c4d717cd35668e68fae9593085444e80bf04892af655e83dd1591355604580870519353e6588c4d02a92d4e5a98b7507ba2e1a69ecd3d02f9321e88c8c86802b0cec00a938a9a9b0f7432c42cd849a0b3216dc69705b51e462b388308cb3313c3c8891488ef176c2b4922108ed0ad632c82b482d314740b449eb8c6227aa6a5c62b277128be517885c88e31e5c1e8435586aa11c24b7c46b08ce25ba6a4c05310e9350e7108e7d0045197e32f862087030d641c04d37a99e3a2a69ac5670b6d1c8e391842e96af51b45ab4d2f8d425522696ccfd06130c241978b69861207548984423884618f22b1c3c70ac5180e534831d153d10dea2884368be30334a2444e789364f521d0c01f00660234273919480fb01f4a5785f1211a0e94841407d80fa0e8484483a7210117c61d8839f213502d630180b50be10d561aa8b6906a60d5c5a9435586aa0d5c5a44b39a1822ce2691c7150db9346e83590150c3a41e2669d06f1b7a0ea483249318d42516a3b7c6ed0dc61bac058951f19a516162c28a9a8ecf06dc0dc876712621dba688c5630ab614cca9245318a6234e253dc4e91bb9173e53d8fc3242a173a32bc6571ab1254642c89510069044e0708113120d34366a5824d1a9933b6018838a96732c942348b389657534405891cf232651da298c531049e2caa634cc6919d916165c3898715ae2de435085849a13146421b4c3ba6ae30ea681cd030b6216cc8224d039fb616bc7f34ceda0823fe46d745f98bf209341298d8a8bf317e47d5447f80ba0e2a20bc41708fd08c62cf823099a710e48ca4c038546300a2e7cfc30b9d1e4e34a868b0f252146321885098d331a46d683a51b5131a61d68ff0855f0abc85f8663216530ee61d903a98bf03349164c5da08a3f9c2d9905a987736bc1d1904096f749cca8949838dc614449c2492da91a1b2a15acc3b1cfe0df428c863722de512c02b82b51306029405d80d51a2e45023edd24311b6227a1e2c3c525e629d2387c63315010f1663483c5137d1ace0458635810e0a4a1e2cc69078a288c38787db06fe0aa435985f50c6a258a3edcc6914460aa438783c50d6617d436592cb10d6458c3ed892d0216317a496c9810d6617d4365886b22c6317451147db8d6617d451182a9259603fc9c94635925a2bfa26cccb124ae365a1e2c3c50e1e31a44b186b30bea288c15492cb01fe042c83d8afe878b31a458886c70c6a1c3c4b18af30d6617d451186cb055251ec965887110e62bfc07f87db105a46348be8ae5069e13646768465078a077c178807302b918d66348af3162e18d479f48f98c622dea387cc690d6617d447c81f50e1e31a457986331e7d23e663485f522aa2bfc58884d50d661b2443588710e6a061447c88fb10e620b46818af3062e18ec0518d2d0cea342458b848b16121b1c6694d09906a18c42c6cc6d0b19340ea8990eb25ea52240de91c48e1f1c3c9114cf58116021c14a4ceba676) (q (ReplayFast.packedGroup 6 0x1d6455384151a2e1f7c4658459074e171c59f895280131bb437280e907f218e400493d1013608942cf828321ee224421c845f15861f7c8ff87d529ea1da44a9844d008a1e24441409b801203a49df88f50dde1a4c34786870d2218e475c8373197253d414b86e527a21ef4034808b0dc60fe4125809b084a02c43f388cb087a198c4a9879b0fbe252c19d8e05038625a2004c6ef0ea21bbc31c82930b3e1b8c07483f9022a046488a8ac321e202c43ea94f50f821f9c4a58c5300120cdc702871b0f7a1f9430e82688233045404d80e90c721bb42cf92a1085e04641f381692676507c99383ec82d347fca7a87c111961f7c3de8953087e080422c82990ec60bd4563411986da18fc074868f0d0e05a208ac09b01d2045434986870c7204640b9817102ea4cec03682e7283e18041f683c5171105c60748639022a026c08c81730dda167c217817107ce47fc13683ed8d261a1c372933b05ce507c30083c50c9e33c4679426da9ea1f043b188cb0fbe1ef417a843f04d90f9e5c6806d12a505c60b8836d80da19320b9c6ed0b3e10bc0b9800902e21c6a0bac7670ee105ce37182a313bd05c634786870c7e05a62e8864307cd046688a8ac3016253d43e087710fce314c0db8953001218742248e0b0f79045609a85550d0e1a4456a40e98d520c5c05180e912460454ac28e871882435c064827f263d045698f81150dd203a49118317124603b404480a30d52185c73f836d07da2a2499f8307284a495208ac6e901d2488c18b892301da0224354868b0d1a1a249998115103e25243688373119e182a08ad31f01d2488c18b892301da02240518e7f06da0fb45448115284a45ea08ac0e924460c5c49180ed011239fc55f86d101460fb498f817102321c5a074c0a30a3a0c5c31c80e924b24be472d836d022a06c430b8e7f02e605d4a22931e822b18e4074925906da147472d811516c903a60fa8a5501d22ff407481f514aa05a44b74a558a3a40420b4c0e90146147418b8639022a06c40798175052e05a41b98a5503ea147480880a3062e18e40a681b10c2e39fc5b6817502e605a41b99415019a47e498f4bfd8c2e2db6051851d062e167c73f91e502d103a60fa80a30a3a0c5c3548031157e0db42bc83ed151225242288ac301d21d5c5fe871681d31b945b6814d01d12ff63009415183e185a5b2ce7f0c2d12f624a851906264d345b2883a88df0f7425e42e18d4651c204fc63b08de027c170462d8c5a2ff2762c6b7063a530a453c62b114d373e20a90ef1b9e30441c294bf267a46da75cc6a90b521bac34d4eab942a38ce0628ae099a7334c7558e329d6f3ffc1298dde854316fc15092c09d5b175450f4a418d422902038c6b100e25192755c3bf075a418a601c89d18e1206e274881a93eb27d4111899a9227007c74d89130dca395c00f8031006621d43ef87d5073e24e2489c01f1d361b940198c0324ea244a601c6e51d56300c489c9130ec53aae347868712a6174459f4e9b8dca4cec03d80bb01b246443b7402d805a09d44a84e9583ba1f32745c6bb29d91fde35487f6823309c4139953302320b82742c6e7292a489a2aec5150ab93a0e2fd91f693f727ec0304e8181ae329a73fc227044a00d2188c845062138b6106947e9b2738b4685cd0b04be09546c94e7d81a651da73dc06b010a11149024e73873a39ca73bc6c526b139ce3a487cb24020cd414e835f0b5a55fa738c0eb178e23ca6fac6f31be939a62e988789827304c4dd4e65899a133c24c912e9cc717ec9ba426f80be09ba3edc6e51cee1f6a72dc087011a10d2517c631145d396631b93ec9a7712441b783830b1d04260848d3a9caf0ca40584e4d8c862a6a714c6a91c51392635293629043245441092ea9873130c26291188517015c61c952105161532723cc1124a5390e8aa939319ad35168b087d10896351417f4e339b6e0e946dd4937846e24da676d1a92699006e00d8cec9c5b195c0c14e298c6e4362713cd390ade0ea448f4e238d7e348a22dc45b0ba138867ed844b1fc5382e0348e0a93ef1a844fb46718ce2456270dd0351f3e198c7d1472b8e5611f270cca47092e481a70bc2730e31382e10091e68adf15bc799856f25ba3a0225cc4b906de23ba4b7d213006a089c40f496b92de25aa523c6390af608942d444978d2a291c24b48a58a46456c4524ddda232284a6edc6450d6a147c89f4dd18c824b9a627c6b526692e1e5c38b53189d36ae0858a569b47144c554849706de12e2260c88b2221047628b811d06fa130222ec5df08b9367602b948e9b2f04040304d8d86fa31d26b0c62b137d35762d185a500be08d2620c51d0c6e31023abc51d0ead28ce35186a51465290635186a5148126562e9899517092fb632189168ed7265c3b58bec9a6f026c06e4437886e11f24e4c5eb139133360cc82928bb31764350863119993426321870d0bd63d9a666c46b2af9272623589c88e4714643918d0893ef0884aa489f68fb70ac43ed4be9a676191c06c843882b335840ac4995826e4b84a198499232e3c744ca437584e60092094c0a106ea04a25b2c6991ff52d7e13c8a2296af1a6411a4685892e1a1245fc517117d0e2e029838a813f147404f93e895ef05cc8984ab780664fd2134d26904d12a1e050838a947b1f145f4448f8bea123a18cc063063128e66ae82969343) (ReplayFast.packedGroup 6 0x36441cd804300023f6c7f084a31fba15547f184530905155619d8c5107c63dbc6fb8e38880311f4021cfdb26de3f8421284151c723f7402181410801010e20a8fdd088a109471c85551ede01ac7f083f909463bac2c083ab1fca3dbc77581b90002056c5ca8fa50086220a2c0c33b18a24f7411d8fe30fae13942298539224e075c2abc2911e7515567f0936f084a105471c8fdd029610066c883e3875a0e8619d8445270e538a173c14b1edd0b8e1ff855684ef1a2c3e3417588121d3207ac3ff08d9000607a8e3901a236440008fe305c63dbc0ba8fdf05ce3f5413b828318890b9e0de8541088253bca98427781ea38e40688d9100ca00047f182e31ede06f40ba8fdf0a8211041d086970d1a1a6405c8c8d04ee3cec04091c081eb00047f182e31ede06f40ba8fdf0a8211042aa82e708da1fcc3c181e507c63a741718f6f01ea02dc0c281890ec50b9e0ba8fdf08120b9c7ec43e382ea3f7c0008fe305c63dbc2a084410aaa01040c687091fb20b9c52d809285c70b8c3a480b7017202ec3dc8e3901ae364401c80f502ea3f7c64c8581012a3f647ee83f926890b8e05b80b901761ee471c80d70802364207ac4e501ea0b8c79d83e31c7206240c58f6f1d3a035c2de805b188916f61d084e501ea0b8c79d83e31c72062c74e80ef0002375c5fc43e380020e8427282e31bae3cec07a818501a63dbc0c38e9d01de4d22171c3a101ea06141a887071fad03d60ba8fdf00023f8c2de80f51ede035c1f18e3900020b8c7f140f582ea3f7c0008fe3088203d2384c40914b630c2383c0011fc61c242b08fe687c705d47ef80011fc611040698f6f01eb15040de85290f861e1c0f2400182ea3f7c0008fd901ea0ef66c8932d0e761f441b6c1391fb50b7e0e584e509fa0f8c7ee40f59fb600047ec80d11c7201140ba8fdf081204e43e991a30e8e0db2000c1751fbe16ec7f0800101ea0e843468699099a035c7b780d11c72014c1d0855502ea3f7c05982df1fb6050474e818d008229647ee8343108a464207ac001074215540ba8fdf1b220ef47b785430e0e3bac16f80f502ba3f6c02e93530f06202426d84a30ea206dc79d830323211d465fc8c248e0f05d47ef83bd1ede150c0dc8707077a3dbc1d0926f05220b1c9318f3a877b0e842aa80bb016e02e43dc8e3929c61cec8b083bd1dd60a4479d830328810ef61d082df0abd00060008f6f01ae36441d08bbd188a083492940019fae3f840dd80011c7215540ba8fdf0a8601fc8e088e9077a2352000c55502ea3f7c06880d31b223dbc0dd8fe10dde00040b946ef8a8653821d0c55502ea3f7c7f087571b221d4471c80d31ede150c2dd876b074201d47eb8741037653ba2ddc43f1fb50e863a88e390dde3f6402c8fe10eae36440698f6f02ea3f7c2a183a10aaa3234647876b00ea1d0c33186670fea3f9c7f2846d187e0fe495e85ba8ed71bbc7ec87511c72034c7b787571b220e840ba8fdf01663234647803b007a3a747d28fdb10ce3bac26284c31ce105ce03281bb2ad605ca377c7510dde38e23a8c7510eae36442aa88c28ed310f47ee475187f21d441d047679fba139421e8a3d07c51d5e7ed80d11c723f841d081751fbe1d5c7ec876707f20ffca458fdc8ecf05d47ef843f01ae3dbc7f083a10aaa2a543f887ef2402468c3a38c0706db034471c80d71ede08e474e80b701260db40c2818909ca1d8e6fd8f3a8eaf035c7b780d11c7205d47ef84092aee2a523a8c1751fbe0ffc7ee840929163f6238dcf3b2a123f721b6c0b70472024c9c5836c8ddf03446c88fdb0aaa00fc03a873b02ea3f7c345c7d102710e860ba8fdf1fc616f41d0464d8cce3f922dec53d1fc10e867f18fdb074238e43268f6f01ae0b8e2de82e31fb916f606b8d9102ea3f7c22085550b7a11b43f7874710c916f60ba8fdf01760fe420485bc8c9b01fc03581751fbe11042aa80bb175a1fb423683f907fe10247ee85bda9fe3f62200c5550e7e538a1d0cfdb1fc60e847f18fdd0676034c7b781bd00d605d47ef84410aaa10047ea8d3f2ad1100606880b9188a0a0c67e43a182ea3f7c220855507421cec3a187d10fea1a2c236866306660fe42008fe68743034c7b781bd00d605d47ef84410aaa02ec646864d08da199c33183f91fca3f9c1d08fd52ad21bbc900868a87434ce42008f310b7a0e82377c0d11b22155400280748d1715540ba8fdf08820e42326c0d31ede01ac0ba8fdf088215543f887ed240241645d645c780ca1fc43f6873f175a000403a42e39b2200e40ba8fdf05c615560ba84499fbe3f841f6c3a51fb50f9e3318fe686db3a741348fdc85eb06346378bb885cf05d47ef80bb07f20ffca7f8fdc82eb03646c8817505333f84136c3ad1fb509a60c281891e7603b4450417581aa38e406c8d9102ea230c64589ef08be174c31992e684cf14fc7f141c3926a3cea0bac0d91b22019406a8e39007201fc06d8f6f191a323c7ed844d1fc20eb403a873b0fa21f740de81b703723f8c79d8eeb188a036406d815d01e602cc26284c307220ccc47941738efa150c0f541718ad2028c5b0845f0ed505a635487568233193c82d41158362098ca1d409b948e484c3008b34802b01ac042801480131a3c999863900122afc2d183730136109499d88cb0cce1d6204dc6ef013601ec05c82670525026e371868f0d0e)))) (q (q (ReplayFast.packedGroup 6 0x3f6c1d2843f001a0504775400d837245a401c877c800b00147ec8001079205040a5876a800b3f840028eeb001a1d44021cf3b000614ec1dc94e30e821e0c458868a801b00147758185032e3dbc7ed839f001a0fe420484031fbe3f740a08d911c123f8c27e867e801b01146398750800b000c0c2800d0fae00147ed400d830a000c29d91270f060a448b48f3b032e3dba002c335073e011429d93e327ce0e447ef8fe3015e15446258f6e800706ac1cd8005001a3f640018043030a013c1fc84191c7201146398d9102823f6c77580930e921d148f78d450522070c7f1404f800a1604001404380060014000804308323542021c005000600347ec81ab0736010c6c883cd1fca3f6c0278fa50b0e0cd471c804508a2000424183f906be1f2c3a48094809f010c6c88001035600140a083cd1fca013c0018451011a00346468c8f090621e49cf8c71132a2e1447887931839010e002800308a206ac1cd8e390002120c1fc88c28007000c0a08d911fba06ac1cd8fdb02e63f740d58fdb088a00347ec80030282364401f8065010a0e6c02181a1033a3dbc79d8075036e466a021c05500864344001cfdd001a3f6400281ab0736000c1e68fdb1b2200fc0dac23327b9000e7f08eeb1fba00347ec81ab073627bc7ed93dd0fa61f5c3a3912705223cec0018185033a38e402293b2800706ac1cd8fdb27ba1f5c89382911e7600347ec814b1ede06e491a8003036a0fe42018cb11c7106d60d5839b27ba1f5c40487d30f9200347ec833704760d7c27286fb1bf613840eb8266801b00140d5839b079236447ed800d1dd606d47ee83a127ba38e43eb8cc9224e06742ab41b59b223f6c7f087c70b0100360028001001a10542aa400d835600147ed83c91b220e6c7ee800d036a06740b941b5999205ce1d08e38801b06ac002813f1ede3cec0db8fdb1fba11141e48d9107362cc2002cfdf1fc200142a18f6f027e3bac7ef80051fc2150c7b78463001900167ef8005027e3bac2dd800d000903d61ff8e38801b000438340059fc23f7c7b7800502823f6c0068eea80731f448b08391002248d2002cfdf1ede072c7f181b51fb23f840d5839b1b220b7c0028e3929c600e40ad874303b61fd41348fdd087a03d2002c001010e531c6a883f9083e3f74042843d08da1fc43f7873f234601d4a8d80051f4a0f9414193150f3605cc7eb42df9b223f7c7b781cb1fc606d47ec81ab0736061401c82df1c7100e601c94e30e7a1d043a3878301264a5c45883f90e350b7e0c28d911fc23f7c0ce8f3b036e0ef461241cb9fc23f7c0e5818505be3bac0a08d91083a10047b7441d85be1f9a200d3d7077b1e0c9a98fda85bf049415241cb8a3e072ca298f6e8397072c152c51f099d072e0de8fdf08823f8429e81b51fb206ac1cd8001028236442e3846d07f2335c71c80390ddd06d67f08fdf03560e6c1528fe30a7a11040da8f6f03963bac0a08d91265a38243a181850fea0be493341cb837a110429e81cb1e760394148878b0eda06143fa82f908d9072e0e582f917ea11b20e5c185033a1c2471c41b59fbe0a947f184411fc214f409f8eeb05be071c79d81cb09ca14a40a5881d036a364216fcfdf027e3bac14891270e824cb40a58d90854b0a947b7814b03560d3c1528f6f077a3bac7ef8d91265a1cec8b087c505be155a152c34f03560a9477583bd82820f42152cfdf1fc2150c0d5839b054a0be41de8f3b01da075c954876702f90ef67ef81391fb50a960dc8fdf1fc20614612877f0e8e30c471c819d031e3cea09cc2a502710be600083f90812354471c41ab83560be430685271fc90be602181ab1fc24eac07f804303563f841de82f90c5210040d587570b063f647f08d910772511c31988c31c7210740438e7f06664e2220ec40103561dc4ad49538877b446c1db82a716d629e20d5c1ab08023f6400090ff1fbe1d5c1de41ab8d8e000496f86bd0de61bd437b81ab0aea36420d5cfe31fc210047ec8001191a323c01f83b9083a3dbc2de853d1fbe10dc19c8055034206aa2decfe11fc610047ec803f077210747b784e1027e200c775899922c216f220ec53f253601d2200c7b91fb6010c7f087c11b220eb43e183f90f12449c3e38fdf087e1f947b784010fb21d0ca7193811c7110063dc8fdb00ba010c9ee83911fba0ccc20e887508fe15ec3b184008fcf04fc77547e5887e0eb454a87f124021cfc64a47c7884a105471c83e31fb91f0e7ed83ad0086000497183431fba0f8c9ee8e390fae37dc66b819d0f063dbc0c28f3b27ae06dc7f18c251a2a3f7a3e0c05d000201ea3dccfdb008603ac07691391dd63cec1fc81bf05221db48f791270fea1e047f087891b22052c7b78a951fbe109471c818903c51e263a083ad26a6538c7ef84251c711e1e59f864f1fcd1dc60778c8d191e15dc42c476ba606056a3b1c0ed032e13423abc0010ae91d460a08d908087010c7ed474d801a3dba2dec29103963cea021cfe100863f7c21f80010b7a3bac0068f6f0e0f359479d8197279516f67f080431fbe16f42a1868b827e3dba2decfe100863f7c1d284a309b6050440493531b21100679d813f05223baa021c04308fa10042de8fdd07363f6419b84a31902306c71c804508060d743e387d127ba3f6a2dec0430b0300042aa440180860004200855588a2120a200c4010792) (q (ReplayFast.packedGroup 6 0x3f6c7f0807f028a3bac0018e9d073e072c0888b8b1fc501fe7f080030736044422f80f5079a3f647f2807f028a3baa03fcfdb066a000c74e84ab00d6077c020807f0002322c07081cb1fc6074411c934b1f4e02bc6818907022630841f587650eda0ab47ea87c9101607fc1b0910909bd08e625580410fa61f5c3e4880906ba136c206854883974fbc89493e682233f6c7f080031d3a3f7c006818503163cec0a28eeb0356072c7f1853d0221072e27e8457224906ae0018e9d0a7604447f1817589fa4aa4018878c8223038421f81c71a8a12fc3f6880308da1774270409187b600440018e9d1fc206f40c6853f001a079407a87811fb248049f38fda80233f847ee80031d3a364401d80111fbe0efc29e80750e761d044048093012249b47ec40938fa23f7422c8fdb1fce1914aad40919fc200447ef853d1b220efc22080031d3a00ec03a87430fea11b41fc873b22c24fbc7758741101201949a284e5236e0f7c79d80f301220e1459a88bb022102466c88fe11fbe0efc0018e9d007601d439d88190fa214f42208fdb07ae174c31383970a520cfc0e48c4e80233f846c8800108a2004424180031d3a00ec00083f90832105471c8fd9077231cc0c2818d03163dbc9e58f3a802336440008011086627ba008c53b1fc2000c74e803b0c1e3f62006cfdf00063a7402080910e9248040d58fe502ea0034029809301c63cec04480e11dd60044000807b028a0e6c7b78fe11fb6150c625843f072606ec0de8d031fae1e6c7f141ab801a05d40008ca6801b3644006887e81273f7c7f083ed012621fc6c8411180c21382049cfdf02ea3f840e583ed00063a74020809307f206ac08887611016522c7f1853d09b506ae7ef81cb02ea0d0c04983f900a6128c11c838681273f7c0ba81cb00063a7402080930e921d7c08884a3035608e61e5864c83973f840ba8fdf00063a7402080011fba0ffc0e58d9104720e6c981423980063a740208fdf1fba29647ed41cb877e31ca0bacfdf1fb205d41d88fe082eb3f7c7ec80031d3a3f8461887490ebe12ac5ff801102e9063e0c78f3a8387107c0008cd7000622bc000841f19ae070c288824a8387000400181c300b2107c1a1838d011a335c96681cb049618e400184991486140c73f889d033237340ae41cb883e522a0e1c41f19ae22bc8e841aba3a238e41a18fdb087e000c74e8053070e0fe47f081ab028a3dbc11c925b152906ae77584cf1aca370479d41a1874a3f820c7c73d0e8e000c74e818b2511055ea0e8ca522ed02060018e9d030e038c7f0808117fe364407a8fd8827306dc0f140f58686014c1e4890a8103000c74e81b7184a3f7c7038fd921de3f6c27283ad2481010e0ef800302ad00169f385e317fd000e7ed8003000a02044554005800a010c71c80f518c63baa07ac1250342000400280431c72531c31d80811fb2000c6468c8f099e14ac2998063047a153479d81391fbd010e00280030a7603d47ef80431dd6133c29585330aa237ec7b7818f1e75010e0d0800301ea3f7c23a80811fc23f641cf8141008636447ee8445196a16b43c341a183423f742228001000a354471c80811fb2100c02283351fc20e7c001853b18aa1f4c3eb87c910120d7c37d84e0834300040028d511c7203d47ef80030a76010c77581a11c4215447b7818f2a823cea0c7c18f1161010e7f080811fb20e7c00281411b22538c39d87d127ce3f8c9e98042834300147f080811fb20e7c001853b18aa1f5c89388090522138479d85c101da3b5207acfe101023f641cf8005000614ec21f82f92aee11b204ac3e31fc102060408fdf1fb63f848bf8d91075a02047ef917f1b2200146648e3900ba538c39d874122c2202404a84a3024603ac07685571dd502567f09271000502067ed8fe1000a000421f83a501021fc43f6873f03423f7404a8e3929c636440a0814b1dd63dbc0dc8038812b107c6a840819fb6025407a8fe1074a10fc22f805d000614ec0d58d91010211b471c83f929c64b8c1c6874107ae20242cf85c109c106ae7ed8fe10282052c3a68eea81eb3f841d2843f000a00041a18fdd03421fc40d58d912606052c1b28f6f19ae03d454a41ab800614ec04080f508d906867f083a5115902567ed8fe1074a10fc00280030a76000404a8343092a3f7466b82e31c7102562518fdb1fc20e9421f845f000614ec26d8803100e1f443f893dd1fba065c2958094832f514c2ad4095a8e60fe42364081800a33247ef80011aa23f84001853b077e013a002c003000a38e40408fd9012a3f7c0d08f6f033a3cec0db853b030a07943c0920106d902560408fd9000a38e40d08f6f033a3cec0db8003030a14ec04a8d91007e07943c0873f262e01d204ac0051c7206940018c8d191e3f6c04a84290a9a2d5204ac0811fb23f840028e3903423dbc0ce8f3b036e0614001853b0002323464781e50f0248049f38fe30516114c24083cd1e5d02060028e3903423dbc0ce8f3b036e06140018081012a05ce8bf8d90812b3f6c29d81e50f021e0c39f80951f4a546c1d68fe0812b27842128c8d191e0a0c1458fd51c4254c2040c0051c7206847b7819d1e7606dc0408185000614ec7ef8fdb00d610fc926404f87f2107c3b4846c800b00146c88fe1030a3f6c1d6887e801b3f7c6c883bf1fc1001617380051fbe000c7f081850a76) (ReplayFast.packedGroup 6 0xa22007ca6d122a2c22006c5e11fe5002e071818b103500060058f6f0002051400740058e86367a000cfdb000a3f7419d84451dd6003401c8399000216b432740019fb600147ee833b088a3bac0068039073200043b291a326260f92001c30521ed00060028fdd1fb63bac006803927ba0e6c19d8445001e000c74e80e100d6021400082bd05fe0a44aa782c71fc63cec7eb86471f4a011c00883e50fc21c840ff8ce31fa9004600080890f360014008403980063a7407080051fba0cec22280010fa61f5c8d1912707ca0af417f82912a9e0b1c7f18f3b1fae02243cd801199c64c52007cfdb000a3f740018e9d1b2200ec0da82991b2100360018e9d1dd600147ee8fdb088a0fe40068fd9080638e40078d91263201241198c54801f000c74e80e1000a3f74222800b1ede01346588c4d030a3cec7f081bf073e2ffc01c875a801b3bac0068fdf07f23f6c0058f6f0002003c71c80111b220f2426785511a29004600280951fb9003e775800d1fbe00147ee8fdb088a002c7b780031d3a33240cc8f3b037e45fc6c8803b1fc20eb403a80390e7500361fc80051fba002c7b783ff07f638e47ec8059189a3cec0df8fdb000a3f7400691ef1cf500360df8003120e3a72005c00f001638e4008800d00ca33aa006c00d000a3f7422381bd010a48140078fdf1fb606840028fdd0676480400786271fbd010e10682ba80233f6c1cd800f001638e40068fdf0a8206f40028fdd00020cec0218fd91fc2189c3eb92010f061fc40088c24808700147ee833b001a003c7ef8541088e0fec23687f12402189a00fc42917ae475a007c0051fba007c7ec800d00063a747f084ab009e3cec03884e500fe010ca0e917711a2003c0068fe10a7e2ca48d693bd078a2cba03fc0051fba007c7ec800d00063a742558337073631447ed40719fc201c440180031d3a003400f8fd9095614fc00784da80e300147ee800d10322f02027c0e3030e13a45ff93b727b5007e00f917f1b223f8403280051fba003422381bd010a14fc926401f80063a740c2818d199238e2006c0051fba00342228fda801b00342248fe1001a09b46c8801f22fe3f6200fcfe1001a003e1cf8fda801b00347eb81bb000a3f7404280031d3a007c007800d1fae06ec7f080051fba02140018e9d000248148c487dd0f961d1c3be804f1c7201340388185014e0fe40f5854300f63f7c1e48fdb27763f62038c1bb000a04bc7ee404f80064ac474e401f9b22019401d919b00e900460c2804f19ad003e0358fda801b077c001815d00063a747f0800f1fb212ac7f180051fba00040068fe7187a1e6c71c8089080630d40718f3a801b003c7f181dd0002003422987cd000a3f747ea861d1fb2000400883cd15863e9491e879f04fa26b407c40118cc23f92007c00d02e63f8413680031d3a00ec7f1800d00ea1cf43a3800f197e38e2007c73d235e1cec3ca873f00063a7401d806503ba000422987cd1faa0c6c0028fdd010e33243cd81851fce4c5493c956904d648f400781b7180100360058e391fbe3f8c00080870f360f9a005c0031d3a0634006400789ca345a002c0711c7200440268fe100063a740008fdb000a029c1fc8419083e3f7c0058fd8800b007c7f18fe11fb6000c74e80071e76038c0388e39030a00140e18fd88023007c7f183db0021007e00f80711c72107c7ec84191fbe0fe47f080031d3a002c7ed401f80fe007c504407f81023f6422b80031d3a001c79d80e300e238e47f08001014e06145ff875b03d201fc7b7919509ca05b40df875d1dd605146c8407f80063a747f080071e76038c5ff875f00fd020603881c31c71002e13b93ba800f001c7f1800b030a05d2005c0811fbe3f840388e39000e3f8c22b84fd268e3f640018e9d00163bac0708bff0eb61f449f18fda801701c471c80071fc64f4c0cc8f6f09fa115c9a38fd901023f7c7f0800b07f237041d880031d3a12ac024833306ba3f6c3e587f11529002e0388e391fc202047ef80071fc64f4c0cc8f6f0a8613f422b93471fb20ec40018e9d095651cc1998e0d1fb5001e0408fdf00e238e47f083db0a7a02bc07a81991ede06f404881e50efa001c7ec841f07da024c1f840078a7a06f40f287810ebe1df40018e9d17fe001c0058bac81eb02bc0388e3907b600447f080031d3a32c420f8fd9275e12ac4ac40af80e238e41ed80811fbe00447f0853d0882000c74e818519620fe420f8fd9009212ac1d8846d0fe21f2c40383630df6138a040c0711c7200042288419010206149e04081800201c471c841908a24f040388e3901023f8c20c84511fc206647b783f1012314fc0018e9d06660d0c7ec8fdb09560e7c706408189fa32ca038cfe100063a74000808f008201c47b7818d012200347f180811e7613f40eb90ef119a3f6425580af1dd646c429d8934815f13f49e9815722ee0c5465b8aae810301c47b780031d3a06340068fe101c606dc03f875f17fe02047ec877f21de475430f407f8f0204e2038cfe100fe36447ed83ad29c6063c03f8d911fc23f6c1d694e30e82202439e87c90e761f441ed80111fc6000c74e84fd015e43bc7ec84ab066a4d2c7d384df06c211342eb8070815f0f6c03f80111fc613f46c88fe11fb60eb422b8fdf001a06149e9912503563baa03fcfe100063f6c03f8fd901ea3f7c1d2811080ff))) (q (ReplayFast.packedGroup 6 0x34a46ea804f000641ec8db845280070ddc248956d22aa3754001832901fb32241174003822e000c1b3837705f21244355889705aa23ca027c00306ee532c302400386ee1244ab6915518b637540318003227646dc37f804f099e50741178c7b04164644531404fa36e41ec69484912ada45546ea80630a72317c117926b0801000e00188791baa215c07e8141099e30fc1e2804e81fb0ddc969800318b60f5c4f480fd099e056c3d68551155d03f61bb84912ada08bc96981171a520d9c17c8dd500c61aac61c80fc8007124424e81432b42000a24ecd2906ce0ddc248956d22aa3754031907b236e114c267941d1d1a0aaa229c5f10a71000e1b3837705f21aac2488c870d7a1ab49258d292ada4554031814f02860f5c746954d099e114c0018c3f04160a4c3148b85244e2e246f78253201503f691b82aa80071244ab6915518b62aa44ab868511de00d429c813328d2055407e8e7d0006548a249d19119ae1f3414642f998b6375403184910dd61a1c34786930dc61bb44f88c8129a202c48c9915505f2354414b448380c644ec8be86ff06f233d401a446d942628e2224c21713b910f69748dfe886f15e41a64433849e3efa214cd990a8635da20ec0d107a10dd61ba80268833017c02883d0881f352c95580e929e5103610484a6880737841299000880308341058d3d226d0ffea48828e87f702e493243ed901a19d44d043eb844627421f3c9af220e53240a943e5863a19ba1f1c49916ed0f7e24e8a448793167430343658c860d921dec7bd181a3a6a014c029297d047684b90b50b6a3ffa088c37f023a044215ac28b1445044628c8495056a0df431b811f23c204421d0cd0d04b2094c74b40c18182236c22d439997522a921c9cfc514390dae5a88c9d0b822c74697887b10462e1a014c02f00520dac00d438788d64da21bdc62b1ba10dc624983710a010db62fd802c86cb0c74a9a4363a2761bd45d243618dea44ea1afc71528c10d760dd81e286b70ddc70c406f8bbe01ba19fca99156d0cde1dc929c81df03bc76a43338aee398a17fcd4b0b0902d632780b485f31b8c59542eb879632e2173c5e116f50b961e58d7c85c718bc20742d385a6293a16fc62b10a108c602f8230857b17f4275402d8dca15dc35486392426072c6b68951056200b2156c6e31226487214cd13b0dea212a14ac63305171a7c7424285846e193c80542838a6e288a13ec5fb1ab909de31788a284db53f497840af849a02ba135cf2725ce0fec47f426999562472133d2c70529092e1db8a92801b1804006423d8a2604b211dc5152aad08e64709211118108ce1898ab283ff19a497388550cda48ca0f4c7fd12290066015801925de08a20b1c1630589079608582e083af261c4bc83dd12e5072e89585a4838733c40d5418f9c3e063c4c3897912e60f7483541bf8562243a0dacabd15ad06ae8179029075a36920d0c6a5149106467dd82591b65063e0c783c3075a419a0c7cad11b7d05d64ea864913a505ce354945882e3526ca2e948082db12544f6415785ca0942050c313052e2dfc0508273006904e60bb8643140e278c13183db0e3e44c2097c6430a3a18ec0b841278a6a30da08ac6a30d4a281200fc1af1c06035400f411389fe2dda088d44b014a513c39140f986364d3a07ac51d062e028c08a858a815f1ac449685b681531454a1a40a784a636ca04ac9bb1382246c2fa89c0812728fc5af4091944a031458c407f8c9e01fc6f782591fa501fe12f825b1b1d0046006801122a6018403f808b010e22cc31c89dc81032c745c480ae80ff004403b807f0b4a56a444e407f8022454c006863900c22702008c051012a1684008808b06b6018c31a4079aa5204dc1754011812a16641b4837706e602040368b27001a1aa473f80a9073601e41e4801101260242008d2cd163a2e2403f8151002101fe5c48b1d00a201b403f814f002101fe5c48b1d00fe38c4a68885f014d01fe2f0807e815f1ad45da40a980da2c9c32740a7878a270204ac06d164e029c3278094814f0144045835b00c618e431a4095810201b45938051001a227460182890b461bfc7a9805104520834861806d014e50cc443851f063602541428b1c814f0f14178804f809e2c7204ac6b5299e38bc5c48bb48127533c2f24091a186533c0c88b1c81031aa4006806d164e024402880810c9e0bc4027409180a202041e28b1c810300a4017899080ff137403890a51db2049c733404f809e0002038d003217616d484d4059a00a16cc84e404fa80e3172008c5e120b5003635e800d026650da006c84b0dd21bcc35e887923ee00342c4801100da492c1ea8059100a133c16c86da802316aca4b85a506f62b22006d1f70d7a170c43c884b0dee1bcc593804f029e01c4267939f099a16942d180110d3212640a883c906e602a40bc82ef195628cc32794cf10de21ec866800d03062fca006c329084e387c2b78ff328c200342a184dc80e321e40a4804f90961ba437986bd10f247dc02c84cf028e050c8fb86bd10961bcc374804f00b30f541bd837307ae1aa4229848301663994402889d098644642d2404f87ae0f541b9837b10961bdc379942127fe133c2d280110d3212648eb8179283a21bc1eb91f707aa0dcc557884b06f6475c0bc887905de04d41988d92808f366c12a8de8807339fc01340118d66) (q (ReplayFast.packedGroup 6 0x4c1c57c44778d52371a041c083276111b604188d288cb020c430445b810632ea229c0832461112604191b8886f020c93e441d81061f7220dc0832409105e041923e882b020c3904401a072167c7da43ff8b8a2a921b8d24904890dae86783fe86cf125c25c84ba86971af46f84341a73a56a446d41e988ee288a037c1e900dd0cc65ad897502160d0217fcb6f12ee51ec5ae42f986ea21f216ac5ff0ea50a6e0858d4684c3181c43c4257862a2c8a125d45507e108e6129825f200d08161a585d083af04b429041c39cb201820dacafb2ac62bf20d5ca19018a2bea0c7c631047105962ed946681eb03fc07a4085843a365a041c085010623ec315862510860e3c45b415ba2aa2be205ec265137502d62df8d0481031b1c04a400ba0f602d40cb80b51baa002c86e88ab00063384a68817d078a0dbca6f907b22aa018c2898df90a9e536426480811bf6050c0da883b03862b9a05ac5130016018c6ea90dd1156000c67094d102fa4e141b7863929be41ec8aa86ab0a3e14cc2a685531bf60f149558063017a06d441d8cf1016a05940ad8ce882cb20bc90f888d0d6e3934388415b99ca0e9466f40bd878a021c65882ab107633c466980b5956a2c94599896d168605945ea400b8016338431d907b1156000c05a8e79082a0fa40cb40b59baa000c8aa800b19c241ec05e818f0a6637ec03194df092a021c15584bd02fa18ec28983c519e202d42be86c120f61aac562815a831f002c4558425032e41ea05ecdd502fa002c31d80630a261aac21a854d078a02f20bec6e51cad02f6289915519c2537c83d88ab00063754031849109924a448bc941d0dd205f404580bd017e3184167417d8016125431d80031baa1244355816d009e0ca467880b50d824464224414584962872005cdd505e2002c8aa80031baa12440c794bf264205141e2940502fa06ac2f4417d9942018c0be8ae6836b018c2f8855f1a5212043e6852482fb03fc0da94d902fa23ac153911b144906d663481970a6605f447581412b4106ae1948cf1205206ac81783a5010240b20a2c003001637542488145036a0f1458c8af51d222c720dad2e1028211f4634418f8016000c455811f23c2051461d8141099e44bc03d414595c21bec5734081828203646fe8480801706d4267800322fa52fc8aa91b709223754040907b036a075c0be84bb1822018c0a28a53098e50b434688eb031e002c6a4815c831f17a42f88a53017605241028417078a33c4304818e828b37541788144840b0ca4713818319a505168be91b7268a000ca5f84911baa4554040907b036a075c0be8063001622f40a284c718d21a3467685e88017000c8be94bf22aa46dc0be8dd500c6124470e84c70d1a23ac19481831e8640bc7bd903120563abc720853f088e002a0ebc135099d06d68db917d20f6000c89781b503b607444ec41b5800641ec8db912f092212ec8be841b0dfe52fc04091551baa018c0be81fb0a7217c40da84cd25c21a3447583c50bd20a5c67886090c8e063a0dad1b720f63754897915503f6000c8be94bf02fa345424884bb083602041a783c5036a052457383c51c4e081458c89870ba608820dace1d03ae25b44b9897f08ca411a040c1b5010245546fc80ff1962000c6ea8c6915c21bec44f8a7d076e28c2040cc9d0286133c28f849125c237541e29405010106d68aa8cb100063754031849120f646dc8be813f0052332405b855f225e05f4a1684c70d1a0c2c2f486090409056e6ea806309221aac360916d05760834509413f9c8645f2096d261052d04265c28d2e81fb0b14a7e400385f2316c6ea806309221aac8aa956d000622ac640917d23c21bfc08486b3027e09845238c89078a04b4147846d0d7a1b0464e940501f904b6096958e827f1bfc0318437156e0a5c096cc1b083a25c2084c67f11162d541e840fd84c6056c17f8b89122d000e0018367092255b403181b518ce316c8aa837129a203f42e0800306ee0d3c6ea849102124b8414d849102124b848aa837118b606d407e8377069e0be403186ab042e0a3c37986ff025a095a084d15506e2316c09f94d1036a00ac07e800306ee0d3c24882f91baa018c35581350212085c8b8828f0de61bfca8e8ba505aa55642be845b0a710b561a78257970a0daa084c5c10d7a1b04084413f836a03f40019155066204fc36082d4827f41ec0a1915518b603f4248813f0282144c17c80630d5611b48b886f30ac6095a198d15501fa000c24892e1099a0b5662d837129a217041bb834f1baa0a6e35e8108836b03f41b381b51aaa2b3a0dac0fd00060d9c8aa80630dfe12dc1478483036a1bfc14b827f017212ca0dac13300c61244ab6915518b620ec6a7829681fb000c1b38377092255b403180fd2792225207ec2f906ee1244ab686ab18461b0435e86ad18b645541b894d11baa000c1bb834f01fa042658e8cf105e228948158b53021206d20adca9716fa2dd47628ad281fb17d423d404f806a2114a9d4003a2aa316c6ea8d290006013c62f8492809f0d9c6948003009e455462d8dd502b6022c07e415b86ce455462d8dd511de09cc07ec55f2b49013e248956d1baa018c89d86ff19ea0a3c67185ef05360cc413991b30069000e694836706ee1244ab6915505f2375435580030d824b84aac91190266255c01a9123059e14e407e907a8007) (ReplayFast.packedGroup 6 0xcc46608107043a03fc9c985c0835719dc166404b825e07ba002c04b000a0524616404b800a19f43418c09099900fe1d88138807b03840d54005854209dc2d6803f007a1aa437e86a70df2012c1158293000a2f145d58bb104aa2f3c30681cd069e0f420e6c39b0d522adc3558bb71f724d7c5dd8bc9177e0fe419d94e7039a48045cd87f1028e2a545d140058df21bf4354822b138e00741498ab724d61a9c12f8253193e32a4306839b0b5a0014649932d0e761f4414e8c96800b1aa43558fb926be325c64d80a323e2048c3ec800518090a86150820b197a017c92f803f007a0b7c1298c9f17ca324c20483b511850b7e01e82a124be082c65e805f006e00fc3538bc517562e4c5db8255193210245e78e7317750a8601f804b8542012c5d342a184b21b3213bc03d0d4e1aa45c286051a42198c3278d32807f1aa4353803f0c0a2e149678bcf04ee1aa437e86f904120e5201fc03f007a0a845e785bf17a6198c5e242a1807e00f41508d071a1e16fc3318d12854300fc01e82df0b7e1a0409c83d3054209da16fc5ad007a1aa419282df0cc6340414e87d30e8e326412c8bf7081a321216fcd2705be33da192c2a1064a096463e43258cc60964642403f84be00fa150c05f27b100fe01e8667178900f601f825f007900fe01e803f04b62e9a025c25318d500f601f804b05420c9413b83c7007a0e6c80983c70fa209641cd8c791f4e31da192c2a1007e09dc2d689f885431a9c3548bcf0c0a1a0c71f92e102862ec2025c03f0d521a9c30682a0807b00f45db804b174d0a865e7827784b2320a01fc32504ee00fc2e983d484ef00fc13b82a107a90e564e3822a85431aa435386830c0a0a8409292e085431aa415083952a56050c1298c18872b1a9c150839517f60bc416c825318090e5635386a90542181434192e118b20b641ca825319250e5616c839504a6328a1cac4ab0d5602a213bc03f07360a8435486a717762edc5e783350c0a2f242d681cd1736050c6d841cd8d5249ac11586fd0d561be40e68395172e1f5c6658ed5224e04b4148819d173d00fe5f0813907322f3c13b803e87331aa4353852685430a84662832580be1aa437e86ab0df208ac55b8cbd071a109409642a18d521a9c5d8825f19aa18142d68cc70542094c00042a18542336416fc44d196909de1e183b919fd00fe67c83bb1a5500f601f803d18ed08ce3218b82827308cc50a832504ee0e6409c41658a2e059213bc5fb1c65087e2fd875282730c9409c82ef064a3aac745823282733aac119832507e6525c10e8139153a285410f8f5082730fcc1928233292e08749cd813912aa236413b8009142a087c24642778aee1aec69d4139846604e48aa82de827328545338adf08e611ec570863113620aa435b8139228e121a09cc483062a1a94408884902722b74245841727f654fc396831b07b6057c419830d0446098c572859104ee0d3c5448ad882730c5409c8ae4890f120c41b8a2d044612a4a1744838ad22b9223dca150d4a299c11983f3064a525c10e847b238d11ce50a823307e60c9454e847315c2525c10e8f5108f718cc4d880e915b111ce0628a14882f1a8c2918416846708cc57143678a260d9a119ca150466299c239883f122a2b92239c6a5185e2b92119cae5136218ac50a86a5185e223443d8823046620fc2f09481049a3d4454e444988fa1a941c78d24882f122c96d42578dca095c01341658dca05921f9ca15018a2b8438086f30dd61bfc9c289b0873347dc192426b8ad209aa1c7ca2714390c9657392f315c901c65ac8a2280b301640384321ab5206d213ecb3d1b9509be2438546846b15cc0bf41c7a90a2ea452f41b58af2484c31c8e7f006a09bc2d5405980b216c42d78ff48357071c224417f8732287208cc3130ef2294c2b681fb19da0c9418540af892615dc1588e2b0dca1aa42418234815300240578b00801302a457e800905aa0024177817f01522bf400481ab023208fc50c8adb0bee06d400482b10dca1a9c4da80a915fa238c2bb863904f906ae50c89b501522bf455081ab1ea2087419941b59f8a2bea08cd1ad001102a63228009015e2c041778aff0c5616b42f080a915f600240578b011fd604643008adb134e11ea0b2c315286902be9798afe8153160c2d680af015206d2057c6b50c8a223c95b40a98c8a175431880a90cd2059442940a98882072400486b50c8a175431882c711ba105c1f9832101521e9c0578d35107e059641a8165143102be126847281531ad432285d50ace20e441e94008013127456d82df15fa02bc58086a700122bec2b380a90e2a129c32286f115d21454aab89b48153127456d8af900122bec16f85d915f9002616f8afd093a2b6c0048ae90c66117439a838f143100264da8637015e2c0453582df15fa127456d8009094e0c4c0548aff00de2be2253c2df15fa29ac1f28aa0815f29ac50c82a9093a0b7c57e86c7015d0b7e16f83c516010b7e0d5849d15b63a0c57c846b0bee17ec53588e30d6e2bfc16f8b2d005a26d224ec3c5160200340d5447397522862057d37d15f62b6c2f385ad1602182c239886b22c60afc10e89fb0aca2bfc32080ae892f446c33c90ca847330544ff40478472011a24ac1bb06ba1e0c21b4017a49e23bc2bd85a3002e1692249c2251c2d120e113933300c112068c5876e88f7))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc450b80af14a22a7a09dc3c500c208742fa8c4910e21cd45118a5115e6117458d80af155500461368071078a090403085f504de18e418b86b3044e0894362898d002219fc2cf8597069a04ec73f426f84da01c41e2824100c217d431c83170d66089c112898d0022167c2cb826f1cfe0d3424d84c084df0c9437488be80230acc008875903ea2a143fb426d9576090603880e903e717d4624886b137e18aca51898a824f26341e240718bea50c44f981f30df617d4624886b25e628ac03886fb130217d409385c116a2087415a41278df62d9c51185150ff2458c2fa93790d92042c74489c30272518c23a86c5024e04dc1a7898d0ab637c43c6872683e71b1c04a81f30df6287a0f9c48f22e621ac3da916301ea07cc12086c7091e18ec372851d01460c5c233424181fe31b416241f38df60bda042c0851751067e31d8435150e10ba0cdd2d31aa905fe6eb8008824f1b1c1e286c5026e049c0bf8095091e154c03190db099905fea1983c4824f0f1409b81270d8a39940fd81d1099d049e1e29155024e09bc26a80a8824f049c0fa9155143a45cc435916302fd049e0cf81f522aa2be40cd8137024e002424582a505622a3c8b9419f826e07d40f6819f04824b820cfc1f522aa28740cd917310d6458c0f9826d02ff05fc25a8223033d12d60fa8a1d154a455457c917310d61ed48b185f5096a46ac4dc80f515d909b6010826c896b07d4586826f83be45cc439882d0bea09bc28f81370d8a46ec259c9990011066e0fa915503be1c0c031819b096a26e42fa84b2896b1b1c9f244b384de147c68f852300110d4e1a9813889532a6c9928a82894f07d44a0449da6c2002224bc63906260ac4112827315725412249c4b508fd059e0b38008890f24dc49444839ad213a46e143d197b20f4409c41318dfe35c207acba9242e087407a4005800a04c21efc00507bd11ee0028ddc84d300141344157800a055a239c0050fb511b60028c3884a300141284467800a356a20bc005190d10360028b90881300145c743f3800a4cfa0d1c00503450fa6002958687cb0014aab43d3800a233a1e3c005188d0ec60028b40873300144634395800a226a1c3c0052a2d0dfe0028b3686db0014a9b4367800a3a1a1abc00527e10cc60029322864b00145b8431d800a2b1217fc00521d10ba60028d1c85bf00148c242d5800a205a169c00522e10b360029342842f001410b42a1800a2f1a14ec00522310a6e00287048517001434d4277800a1a545ab426d93ce27f210fc005000612445f841efaa5a20ba0bec4d70e6e2f9a037c50f0011003e002869b2232211415d8e2d14ed0026136828b043e003c0048b0302fa26da004c00f051614ec13b800908fa03a44db400984ee04e413681ef0012134c145846b043e29b42fb90b30bf62c1c0378b088517001413b8139160a09b40f7800906ae0a2c10f8a6d0d6e003c233846b15d62c0c38a878515460c746848b0885172c141368277027217ac0f7800906ae0a6a10fc26d134e2c0c10f8b0704ee04e40079155026e002426982a5070d087e136828b043e2c12145c26d0516269c581428b84ee04e450d822313922c2213bc26d051609dc16a8b0684ef09b413b8b050516239435a86452ac6223c95b8dd50392002414e8aeb06b22d8c220846908d90a760078277160a26dc2b385ed0c621a8488e858c851726dc007828b04ee2c142f6812f16110a2e13b8b050bda09b413b8b0505162c0c5758469001e455400483590537265c584428b84da003c4db9155001229b413b8b050d7a1854a08828b160e174c575864506b2063a0bec0e9121a184c33f817c852b177c09c428b814618ecac9847507d109de006826d961645cc4358c57161107be8aa800e8103119c09c400f9436003c0408b0b134e29b4154895b03de09b409c8615160e412c054871d26fa2c12136c27704da2c1213bc005001e020458589a714da286c38a8265160e26dc31c82a912b607bc1f2904b154602a42898d1c84db17dc50d800f01022c2c4d38a6d0552263c58441ef936e020400781ef0e2a09da0f7c005001e07bc3148d1d0c5618cc5a541ef8102003c5858aa3134e29b43188b0504ca0f94583411186ae04e2040c69f22e621ac04086fb054102068b9886b0d3e02046178976810302048b9811110d61a7c6178b5c822317d4136800f28f20a6c26b821d027217040e1958d0d2a1a24083c57928310206083800f0d8e002c2c18080820f003c0838a4b02221abc08385f50d9621b434f919f1469041e08381ef06fe07bc2e0821d044a0a2c2fa82948517003c481836683df43742e0821d0bea07bc14541079baa041a07dc62b092d003e581800f1546286c4ad80fb161651ec05486af1436550c4e28b0521ba2baa07dcb0314361a940628b05001a04e423585f707fa2c22007c29d01f6286c35280c5160a26dc1668b07001e2c24617883e859b239c1b6429d81f60f1458540fb92b60a7450d86a5161626dc07d831b16121a943158643111219cc82581bf9baa02a207dc2b102a603ec5848263160a18ac51440fb800a0ac40a98273269a507431c8e2b06261b9435f81bf05d20b4ca4b92d7273603ec46342a1985e2dca14ed2f129fa45cc435869f185e375417f423b800a08ea13bc62b16f107be31989cc839b0ff451141078df62a2c2fa8a4b0552) (ReplayFast.packedGroup 6 0x76426740cf8936004401083150a2e249404e804f03ea435204bc0110a2e025c24c8008812f004401083150a2e025c0d780f903ee033a07cc517062a0c3418582710d321edc2858008812f00440108517062a027404b80f90a16046c280817c8237004428b8021013a03e404b80ce81f304a4004849f009d033e008808d01f2125c2858e95019d03e6292801182c6004427e8177062a008438b82e901f20c341858271050e1a640d785070012115c43b40f9811a12fc25a801109fa05dc18a86e50636033c1398287060206bc0d884dd039e046c282850709be127c25080f8823709b41ed94a7097a1b0c1f98a0907e204a407cc11b2245033e18d826d09fa05dc18a91310d321a3434b82b10a0e00241ed80cf1886529c14f85d1097900460b1812f011a12fc136864300221e3c176401184da190c04684bf0ad21a8418a8523264a45541ad848b0022098c53f812101f20d32008c523061a44c418d82a705624b6c35b8010825f023425f85ed02b604bc136415b811a057c0ad839b097e45541768af9070209b20adc08d097e057c0ad826d069217b4025434984da148c0089325146e22344079155255e0d6a0adc08d097e0d240ad86a12989056e1a4815f02b609b21a4d15502be023425f831502c60ac4291835b255e204c40a8843112609b43218a0724721c420adc3dd21f6551c0ad41638e2e0fa2046c08d04da03a40b183150c860a9431c82f707ba1a9442e887b228e208c31090df0cee098c15f821d051d08163529180819f0c54898830d03ba48aa046c02104da058c18a86e502ee13f404693850a3e1c5c280850b0aa6380c0d78097019e09c42549131061a013c34c868d1e560a7c28383db040a4bec25e408d89fa05dc18a8505025200240468695069218e40278e7f040616a2282c17709fa1412294c645130914960bb84a68a4300245048506873b11d41ce451d87ba09b2288c2e310b611421d7cdeb14f635ca1d3c3a71f263e7c1d78d7a874f14441d483a71afd14466bc83c11f2d143e3ef83a711950e7672481d6873712fc11182a4820f1b140834075873601d21c8c39b07210e5e1cd839682730e7409c43a7874e04e2230c46102710e961d2813887470e8c09c43a9875204e21d6c3ad02710ed61da813887830f0409c43af875e04e21dcc3b902710eae1d5813887670ecc09c43bb877604e2235c46b02710e7e1cf8138877f0efc09c43c3878604e2269c4d3027114362fb813889cb139429c43f589ca0fd2281c4e522f5060627281808013140c00445058a0a0022283c50700111426284800889ff13fc004450b8a5a0022280c52f001113de27b800882ef05dc004449f893e0022250c4a1001113f6288800889d7143400444e38a16002224cc4990011124e2cf8e4688a318aca54423d8e2a08f200fc701003d09de348827684971144125415782ae53221a2c345092513863608df089530c5425444df91da14e200fc6ff003d13761898cec89b71a8451742698dca09a20b6c51902d9055e14f815683471a4c0d144ada5ea209c41287f90959135e2f0957c860b11a418243cfab2a48e48fe4221844209b203ec3cf00fa04e226aca1d154a15cc7a844c1828e4b2220bcab724d6105c14e82ba83674cec0a081b28703122c1c044a985722bda008c011095112fe0088b18828b00440a240918022024225ec011163912ee00889f48973004459c435580220d5225ac011113d125e0089404891f00445c44481802233c223ac01129e111c60088d4a88cf0044482445d802222a2207c01112010f160088aac86e70044589435b80222d221a6c01115050c9600889d6860b004451d42f780222bd2176c011169d0b160088972856b00444bf42b3802224ea152c011144909be0088a1084db004458f424180222702119c011116507ce00889a883df00444b241d78022266a0e1c011127d06fe00892aa81eb217443d91470f6603d20bed2c5019d058e008840e82770c14a21412994860022093c6450465041e37282b1051503f6a48824729920092057d33b03ad0296a428ba902c501c6a428ba91339004697881f3002201c4a7e83c50c5602944b18b1128f606fa052c6330c561b1c38b917310d2433417680e900122d3429195270d5e508c89e863f1562273c09c408581761b9424040618b9e04e2008c5f50d5e01846c5806100e2004431b8515010a02bc1b98bef25422f7c02b80a5017202dc23840af80c202148c18011027214540388637024e00241e285f5189221ac3fc90dd27e602bc5f3834f026e512c5f48d9d02a902be2fa952d286102160938009078a01842fa8c4910d601c4363869f1b2e1b14042813918ea0d3c0be81ee810b14540e184750cd61a5408340618bea1abc913806100e217d4624886b22c653f431580af01fa021405440fd80e2226486e8ac0815f01842fa8c49002218ac4b194fd10d6458c97e8aaa80c328ac054807100220f1405785f500c21b9451580fd0c5653f424b8e2b12c648a436489890272147c0948277222103f62fa8c4910d63a240544061878a38ac2fa8c4910d6458c3578061043a04ec09c835b0152489c07e94fd0216365209dc061044e0f1405784971c5617d4357826f1446489c2fa8d950c661b246d18b46802301c4120826d002204e41e285f5027609be030821d189221c439a8c0f195a)) (q (ReplayFast.packedGroup 6 0x44ec27586ed22aa021c00b800320f6466425c847d1baa033c11280eb026a04cca7c807f10ea04067b090b709d242aa075c2f102b1033e06380cf001645f41c1913b09d61c0c8aa8087002e000c83d9199097211f498d8e6119ba08a404a81810566062c7b040c781d6002c89d86ed0dfe021c0018017052a12f40638c2a81d708b4005917d06de000c00b84911cfe0a5409992e10979033e0058017010e000c83d9199097211f476880c19d9a0eac76040ab801644ec37f80870b4a56a45304087801644ec00b800b09d6146c83d91991baa45f41a780ab09b2021a055c1c3058a0ad4352851d109d021e00b800b20f6000c8cc847d0972021c28d917d0b2a02ac06080cf097a1b0469d8caf02b1033e00b8003182d030600b87768157002c6ea801720f6000c8cc84b908fa0bc4045ce451e8a062c75840878a361c0c044808708ba10f42b7407f88da448c272400b8016016c0558003002e124486e811719020d3c1b7807f044a39fc43a8089045a119c13685070102144203fc00b002e437410e80ff0739002e00180171b1a005c03f808b0016030423a84bd0992075c352851f0e71022e00b807f1baa000c23e84b9018212f407f81bf091e193c0458145089242d40a6882f1f42223429f936481831244970408b891e53a203fc0ab00fe15ec045407f815601fc640836f026a047c0a081010dca03ac00180170922030404488450b1e05cc262923707e2092c22c848f032e12e484e8de5075a42d2060c01704da02ac03f8c8106de047c08086e501d61244045802b056e53dc0278173098a12f40bf801703ae0684192408b99020dbc00b8acf011608cc31c8063051d01fe6ea8003002e1244060837d019e050407381730c16123c03f40e786560ab2067c0c10706375416780eb06de00d400b81410286084c24083291ab1030664080ab815612dc28c85130006050423e83d08157005c001939f096e1bfc2d1849125c2182a04ac02f056e44dc1058b6929f1000e0558b810006005c04a40ab819e1b040558377057902ae0558dd50922033c9708141022e047c0018017097608ac3ba80c10ba608b413a83d2818312446ea80cf0d8202ac08f81172ab24b840a080030456005c25d8775018212fc0678017000612441f0955918b611d427284eb19020d3c88f40cf802e12f405580ff0006316c6ea80cf0d4a039c97581f2819f11d4067826f0bc218640ff40e7802e000c62d84750f4902ae8be800318b6005c1a7918d08ea02ac11980e7097e042425e40e7a2761bb48be83791baa1244970827502660f4a055c01722fa0d3c8c684bf0006316c23a85d30976447a00bcdd509221af400b80ab22760a641b1917d01ce4e4c37684eb069e048400185ff06f20f2c10f931b09e60d5c2668133026a051ca7c81310a62249a098c5d3223e26ea090c0ab0532005c30380ab09224b8409a942d20f64e4c14c917d22761bb424984eb0e061bd400b84e5017604fc17d81310ba6304c04989ba817f074427240ab847a02fc0318117023e12444c980ab002e1af46ea8121033650b49708143026a4b7c37986e90dea0e1c0608c8102c6056c43a8e7904cd058e46d80630d7a32bc134828e82b7139427584de825f37642748de0823b41bc08e8ff2824302ac00b86bd0c0e098436c86f52529030606682cd018102fe24886bd017e4a4c9de40bf802e304c35e84910f3a005c115811701561af46ea84910eea04bc090815b059a0b4c05f816d11f9056e35e849125263112097c017045604bc62285f9029a35d42a189b8825f1dd424880ab0d7a37541ab82cd05a602fc47784e102863ecc1d28d868243124435e92931f6902ae35e84912b361bd464086e90006005c35e822b09223754055951510f20d5c1e58c4481571ba400180170d7a08ac2488dd50dae050c0a792e106ae360200bc6bd015609942fd85770de61ba437b8299002e16943598728815702ac6ea8c81092244ec35e84cd02864b7c43c86e906ae167c0a08c44815712444c990dd0e3a1af437f86f50dda1c0c28984eb174a212c23e84c102420e0c1b7859f096e4b240998135029253e409780ab125604ee2138d39077e15ba097ccf508f600d2090c6f50d7a2e94248929322f9046e3068fca81f311ac48840cf860a2872010c3530041025e1ac85f2811b0044120402189a65262008c26d0042004409d931f00220c6c010817708de0bda008c0110016025c0a98263011a12fc5f6826c812f00840bb8097091602a204bc08d097e025c316826c812f02341528021060e0ac4153817702be12fc350914704da15a415f91c9043a162c516834c8043004428b808d097e0c54010830d0616098c15282a704da11c42b486231092451c0fa94391be50086008809701f207740108315019e1a6418788eb04e609da067c011012e03e404684bf04da15a423880cf09520a9413192c30c4503e628b83151c064824101855107a1033e046809708e20774795851f063612fc18a80cf11d60cbc3468697053e0a942e884bd091e0812067c26d056211cc187848f04c6048204bc01100160044253801103ea004428b8315035e37cc07f80f9019e023c0468497012e12fc158830f04da098c2b48623109221343fd87eb245e10441ad40f9802203e4010808d06aa033c19187970ab5033e18a80f9019e23ac34684c681f3) (q (ReplayFast.packedGroup 6 0x10c02281d501da01240a7814301fe050429d80a9266e3b549a486a309a60f642d385d30daa0f8c26589350862248450b808d143d01260088043008a0bbc19482f3029a053c0a180ff0282012478b8ddf1f3606e402a8f5d01da05dc76a809280ab0a44072816e809322940544043802203fc0a0804505de053c0a18043038602a40248ddf1e2e22944ff82cb1ffe524402a809702a6262a04bc0ef012709647e44055862a05dc18640498022011417780a90282134c021814f029a0f5c2ff8055008a08e40248f7280ab00440a0804505de02a4269814f00860f5c30085ff0daa174c465814300aa357c04981d7003a016c1238ee7049e3bb2049c0fd04723bb202ac011028214fc02282ef038602a426986a30086053c46585d30daa1b5c2ff8601012e287c0eb801d00ba015412381ef06b2285c21883db03c6024c03791f318fd024e14d83e50c52304c04941e38e02527a0ebca1f02464f3c18e82b90aca4d3460986311261025e0088141008a0bbc05484d30c0217fc36b86d5029e232c0a681430a7606141f480fd03ae07bc0f184290596282c50680971405078e0dd83370e821e0c0f141ef9fde0b2c0c541d780221804367840c8387010c022814f028241bc0da90730386073e26980a8838700440d5860100b608ac55b822f25a6063a0cbc73102ed010e008804505de272c0a78dbb119606d4839819700221b5c36a9501063a010c18e805b02460a2c1e881bf8b3e1034876822a836b097c6dd41b19ee6094c6bd41ab9b76065e12c8fbc828300440228141143905868fb801082830bbc4ff801102c21aeca0885d30e2a099430a814101521adc50f82810c6204443d7911f035623fa0b0ca210282052e33789fe828300444e580a90e2a05040a586bb04ca504450f85d30222265c511414b9316011411c83e70c9e2c8480241418022011405486a30e2a2804510919d23ea174c0b28a1e80930f9c4c54045802206c404485ff29d201147da8049002206c404486010bfe05040939052828300440d880890bfe193a044c8790021011600881b12a2a0044022808903620504828860124d608ac0a5904f207e106426793ff089608bc0e9849903fa082c1048503201e000417981970f461e649008391072e0cec2da90470d3a414a0a5c01103624ef435e8601008a24d482380450362333c81f8419088a0cec117839103fa082c14e87d3201e13ec90c927e828339a400840458022011443c408b80c62ae2022c011008a3ed40d886012a2a193c82981270093088c5904045802206c430092d3156e49ac0458035041252d400881b10c024b4c9358ab7011600d4104800100d2082c807820d03fa08ac0278f45079640e481f8335036a011420a8799110240b45b58328808b3d140da804500923914758814102963bcc7be833d02c21194816904f089a30f482941b581ca038c77981411d61022e0d8904d1e8a01dc02f805700b636b481c808b1c0e3ac20d8c01103621aec74586dd0de61bdc0da933b015e0a5c00881b11d1606d435d86dd0de61bdc0578fb51a462e74826857309a6000c12e40af815e08aa0dad04d1b5a0eb481f41b1a07e41341d583ad1b5a0e7c81c930320a240e43a7860720a610042cf824d00024b3c17281a18c8626fa0cbc033031f211413981528317282c5b18a0c82ff19140c7417d874a358a0b9c9a70021059e0b3801082db15ac32082e682cb18c4abe4163a77a00420adcd43123e0e8c69c40098a3e148c27e800882b311ac9b44145aa0611f209fc01104920b3434a93fc825f143c3ac4101820204fc0a28159077604bc6b74159a10a13a47aa414587820ecc241413f827e0f041d98dc8827f37841dd908a82030ebc39283b5020104c6098813f1b6e0ee4832413f873e0e8c6de4131a0c236d41d6905c8253133c2668fad02430f8c475411f8022059417f847c823700442ff861a822f031449e4109876e2a3207aca1d018a25ea075d09921620eb46f040b18162115c68c40c7a40255a2055cdaf20760e8c820401180060042046c86310ba20e43fd83ec802f15143388bb2802302a404681ef054a1a8c00b86e70f564bf412080110789024631c80ab0a42509c283408d811a03d400b840f0152090417b83c50d46477c41787e910861cd444682a51ea208741368643012218e406392e7129a117c0408373168a102c28f8cfa818f18e432183170ba64dd42d593a10aca06d41a78cfb018e03aa07ad0c30212005c12080f50549042604683c481d7147c09440cf83ba1392063c3dd0cbe0b8a055c6390d2a12841449142810f24e434785fb0bfe1aec3ef83a51196373c05891d918a6174203fc9c704122dfa008c0030152004400bc62b04d9004603180110d4621ec411882f111a0a940f7810b2236005c136400982ee002200bc677054e19cc1e7400b8cae247c69c82310746350a001c0170016000c293801700fe087400584bf04f209b203fc017001612fc110834f00fe000c00b88ab26de12e203fc07f002e4dbc1a7800b044212fa03fc087000611f400b82a5001622ac1a7907b01fe01fc00b84bf0d4246d2043c01700160e6c0058003002e046a03fc00b002e125a005c003002e002c83d919908fa12e4043913b22fa1bfc275838306de01fc2d280ab04da0fd4ad490ab113a0f74233407f818e002c8be836f0706) (ReplayFast.packedGroup 6 0x43e497801081ff2e7400840fd85de004207bc6e1002103ce36c801081e31b5c00840ef8e2a0042076c6d500210396369801081c71b4400840df8d7e0042063c6bd0021030635d8010817b17ec00840b58bfe004203ac601002101ce36f801080db1b74008405780220154022952b1b12096c6f185ff182601b400880450bfe4b3c1468057006636849a482ef028624340c28617033a069c8b380fd065209246af8d6f1bca36ec06480cd00ce0fc407287e309be110a02bc057002101b6008802f00ad01a66f182551b31006600181228027212c008400d84a6000c0088023008a003400c805d00d200bc99b82ef002200cc1a78013008a097c12c8fcb1f521b5436b86010bfe0b4c8b3838d21da3f3409389f313ed01a60088023003201740068013008a097c12c8fcb1f521b542ff80b523d6441c1238fc11f7a0a8416382d906e23b9c06f81c508a5015e1778246803301cc1e8400d80e60f440088023008a004c00c803720060cfc006805b199608ac935838d04164c7c091403780221b5436b88c90c020e1c10681bf01e1006600882092a562e6431c859906d200dc35d8477063a0c5c00c8804806f0044104805b219e0dc435f831c80470044046806d0c0202f40118419045d008e00880231d9202f4046806d008a3b3436a8c0b053a08241058ea11d5201a401b8d530796054427c8ec11d7a3a4c76793e7037a112c0634037806e02f2011c0bd0182354c01180378412094c7504023802202340368601017a03046a983db045e494c01b80571d7a008c66888650e921cfc03a40c1802202f4046806d0c0201441178011011a01b4760844501c6486405e85ff03fa082c75492790181038e046806d1d820f2c75e94931d9902f60088e99017a023403685ff0c02000c022803b049a088c75082ef29920f9ca698eb48183193c76940bd8022023403686010456304c74c406d9da2095412f825b1d42354c0368e98811b000c008804501823b447668ec1075a354c05e82ef01863a8404680cf8b3e309a061c011194e02e402980c3049217ec96c40bd9d9a3af41cf8ec0811b093474c4055801a0042026c0bd0021010e48680108077004402282ef002f005c01d804d008620a441588410e6a00444e589ff00aa00340468a1f1306288202ac50d08a2288a021c0110d7a050402180170076013405480550a8a147c29184b280ab004426986a313960034046805509561294736809714421ad44ff8239143e0b243228790812f3ab4510408d8022046c50085ff04ea5244a6e405594422d8c50f404d8282005c83781cf0022005c0218eb500763bfc837804501c200340269073036a05447c28bb90eca1db48d787d9250a417c831834b05860fe44848e4b083e542c834404d8022050400b80431d6a00ec00686bd0a7641bc0228ce70dae02a4255905f079605540d584cf1cca0d2c115935f03a20d9c0fd403b808a051c02a801700860504054853b030a023401d89cb093a01140a4804d0ae201961a783d0809b01140a4804c8077011475a8f8520e2076c0a48dbb00ca00ec0678f4d036e038c04b810f09ca1d7c21d841a819f41bc49a9063253e41a204bc0e30ee64f6a046c51f0a4612744e58f8880ab010c0a08045028e02a40a4805503b6074c49e80491f3a3b3c0c38f5e80ab012449e8011008a051c02a8f9d1d9e061c7af83e327fd01564ff86b7008a051c02685451f363b344138825030e3a248668f5d0e164f4c85386111445013600884d3001a0f5c50f85ff212a2882024c0110a46147c35e8499098d005e0218141008a0c6c02482d703b21944194829f0dca051c02680a900aa03cc17e814929f2005c20181b10a7e3ada00bc011008a0524351851f09ee0f441a7801709a600341eb85ff0dae062c14d86b70c52487a02ac04505ae157c0a3832905e61944151829f0be207643e6812506360154046851f012e0a9c39989fe812f0c3c04b856f1279025e5ef8d5707a1023600884990a12276c95d40558a76148c2728f5f1f3a3b3c8009021217206dc0c3875501c601a410083f723da192c21b404d808a012416b855f028e194414f85f103b21f341948043028214ec18a8149009a44c40d6869909fa002402a404d8a760232024c01102820114024804d012e0bbc008815f063614ec19485f1140a05dc29180cf2546223440786bd0996122427740978022057c18d804505de0ca40bb873113fd01360248011008a0bbc19482fd06a21af409440498086050402480110a760114177855f0256004402282ef06520c6c45c89ff127a15bc0aa804d17be0c4c3378a21167613841554049802206140a0853b008a0bbc19485f105e6012429180cf012d010e02281430086012600886bd09321332021c0110092010c02282ef06520bcc2f8892f029a050c0a0853b0a4603b406780111e323e747af8bcd0312397c35e910d063a4d22076c0110282148c021804505de17c42af818501de03b43e640ef8022010c02282ef06520c540c281410a46012417985f1125e05340a1853b22621a64346836d01da0cbc27282a31e3203dc7af9001204242e407282010c860fda076c0110092010c02282ef06520bcc0a181dd012f3c645e68f5e80930044021804505de17c42af8329029e050429d82fd060607543dd829f009202360bb852300ab139420140498022)))) (q (q (ReplayFast.packedGroup 6 0x35d42fc8d63075a134c29f944d1bd90056007859f166a0d3c0058019005202e4017801d01ba34dc00a9349085605bc13e80ed29ee122407e81550492130c01b84990a46024a00fc3bf074a36a2007c061001e000c59a400f802600bc007801d001618dc909802b113a02e40e1881f0066211437b80951a5a1264083400f80b60182005c0330176003c8c58d190032018401480b7017200bc015801d0006031c0b08e6511be4b64079846d04120834107820b053a39fc32986f70932140c0758123003e03540df8d0b0016060a00fc3a7012606fc011854128c2342a007c00f01be007c012c1371cc9007e0b9800f804a02ec019800f07a2166c00e80b701720c9c68c802900062cd400a831904fa03c414d842b01b9005604c80dc801f009400c80bb01720074015802f113a092401980b7064e346401480d50006031c00a86f50dee03c413e81af0a0612640078c44802b031c012805d08fa18dc01980bb016e02e41938d19005200bc08d8015063205ec09d84210535005601780b7017600cc00c80c7004a0174732811b0286000c23e83f901aa02e412483271a3200a40fe81a906ce140c24c829d098e24d400f8fe91ac60e84227825d075a041408680151b71017600180ef0052017405b80b9064e11e404d8b35025d01764a38b3507a1009600c8606803f518459684d30bf1006601280190c76040405e822b004a006431d80b9003e09ec080805d017a00a438c813101ba10b41e84131884604bea378130803f009400c805d0e021bac015802f003a236c0608029016e00cc422883b051604bc23c801e825f02dc278801f8e5e0f8a00cc05d004a040405e80330056007400c818f0c79006608080bd006600741c480250de61bfc01480bb07a211f4747812f09f6007c017801d098600640aa412f820202f4019801d07120f4406a80250dd603041698217053a0a34609812e815b03f42af405d8abe030401286f301fa01b2012c02b005e007446d80c100660094423805d01aa0594056828b02b652ca0b2c025047e0074019802b108e221a0adc0bb17b9017602e8100823b27ac26a4025820202f402d83d101aa0094031812c804b0f4408e855f02620094a37412f9ac617e41d6839f1b0900962af8699005600bc00e88db017602dc05c80330ac250aca4883090622009437b8703022632ac7478144823b00cc00e802b005e236c06080bb0abe34641458845053a040405e800325b20f4409880d509ea51ba080c02b005e007406080bb017203cc374810105a6194c5664101817602e408086530e250406060802b005e007446d810104221732080c0c1005600bc00e88db0b9a02ec05b80c101e603bc24c84e500061bdc379811d025e1bd405c8033003a162496a92d9051e001c39581008277157c73283d1026203540c1814302b504be05b83e2823b00a4060802b005e007446d80eb01e603bc37b86f3016e1264281811d01aa04b4013411d816e00bc28180c101e603bcab9802681d71a6407986f70dea1ba40d681af01aa02640b240d7836e134c596406584563112014c06501b6035c069801300061bd437983d125b2237c59a8589005210d2032c1f900ca036c06b83d100064b642cf80c71cca04dc06b80b90492051c622409381d6024c6e983a51bcd024e1df83a9213d019606d80d700bb0f4405e805b80064b6200dc01b02fa17e202cc46b1d6d00de50e8af9006e29344994037928a042c1d0402987a20d0c02f859f0b3204bc00180c701120f7c8e880f310ea1bdc14e820d0416126427c84cf000e033407e8c650ca20c240a18179030204ec0c18d0a804701643288309023a3fcc01183c31b75008e84d83ad1bc5006e75b8d63075a19ea006c045004600340a7814d003603bc4a3804329aa3acc1e8401b80460114006814f119600dc00985d301da019450e8093069e017400d862900b6166c1a280291372066c16a82a705821e9c41c93971619024e0118045029e0f42032c003015200340228023029e00dc00984a309a6377c1e880cf0125016e0228023001a053c46580fd0de6004c076808702d2019402d4169829e091c883821502cb10241e8405b808a053c379801307924acc02d4065808a008c0a78064810f18dc303401b808a03f400180450046053c00d83d080d32cb408894d280af015c054405b9b8a10cc7f7405782220d4c577401b808a0034011814f006e467407688cb00ae11fc1c292d900360f1c15d82ff068d015e01b8023001a01140a788cb0286004c076859508ee0d3c02b816901d213340d2848909324be41ed84cf0a3e13b440887fb245e26d202bc1bd25c500de0068023008a03c42868045029e378c85983ad213500360018023008a053c0438057004600346cc86e505e601540228069049a362402d8ccb156e49ac969822b006e3b5402781fd041637140c2819d1b4227946a0408780ae003402a8045010e03f41948dbb29a60ca46dd8bc300d2174c05a81651fe5021e011814f0089015e0118045029e008c006800300ad004604380108387095c00841bf8ea600420dec34b002106de1af8010836b0ccc008409b813600420d8ce8b002106ae7118010834f139c008418b8c2600420c4c4850021061e5e8801082ef525c008416fa94a00420a9ca01002105069cd8010825350d40084125a41e004208dd2df0021) (q (ReplayFast.packedGroup 6 0x31c73290ff099d0106077855c8073415c01f903c806f11ac5874033874a0ea46d7402f818e133426780bf093100ae0158da9077240da015c39f075a369a014c3290abe17c43e784dd199a046200dc0ef023631942ad4019805200ac00d80188057030405e930e803700a407e801d01be002c03d83d100e6167c00d40298016007403d83d1166a18dc2c48209042202f400c80fd0c9e037c0d5806d16fe06446c3944d004b134c4dc4019801600cc017802b003a006496c8b350c6e00a44228037175e01042cf8039047614542ac8193004a4aa4a648ba08083467407b4039806e007400c92d9166a18dc014800b006600ac01c818f005e2ebc422807b113a1694012824926222e8406487790e0653e413e819301da13fca7b4039805e0074014801925b22cd401b8baf0246002c03d802b113a17c4a64812b04fa46742cf815503b22faa01bc033003a00ac01488450016006496c8b350c6e1bdc0778037262217c4019801d00562114017889d018e34a4a7b8beb0072048201bc00b003a01ec01986f701de20ec44a837527960864078827c8053002c00e801925b201ec59a80330652008c596802901ae010434886870162131a014c01925b2002c00e807b166a18dc0148589008d00a6005801d00324b6403d832900462cd42cf805b006d008e0148023077e0e946db405b8c6e022ca37404189a6518402183191c5100de96c859f004900a66dd9063075a41ba012c00b003a01ec00d40239b7a0ea4832401980160074007c07b07a1002e00580fd0356037c012400b8032000c00580d9005200cc02d800f1f363e4c1cf8f8f0716167c0618f6b049a3dca007c00b01b2000c007806700b602340348041017202dc01480d1010a01ac17981fd0046063401b906f1e2e1d2c80f8ce31eba2f8c958403780d2002c06c8003001e019c02d808d031a010400c80b9016e00a4068808500d6020c01b81b901c22ee417a876509a630ca041c18d008a03c4019801d00562114017838b166a167c061889d017a0fe45d7821b121209cc2438eec80d3002c06c805b01a200a471a800f05e6000c033808d005e02dc019801d005621140418e5d017202140358e1317721d948ea87551c4a0064729839f1c9e0e2c2cf80c3113a086c0348ce31c95016e05c80b70052002c06880d9010a003c001806700b601ae019801d00562114063814900da1bdc0bc8121042e0c22033c02f016e00a400580d90066007401588450106048c2af837480b7016c00580d900ce157c02e4067805e02dc014800b01b2003c019801d00562114041801900060e2c2cf889d0186086c139806188d626e202dc02900160064001805b00c200fc1d28f8d01860252030c0190006002c068802900663e547708e3700d604e421f81c51f2210741c58b350b3e1d141fc8fed1ed9016e00580d1005e02dc01480d9001e00cc00e802b108a020c18d83750006048c00c805b00ce04e404980c300c1019e7878e551d86019c0c6849508c6257202dc03f074a150c02d408382de1c0ca9288ea80b706ec18d802f003a287457c83750246020c043805b01863aea043caf90376020c02d8e9f059629ba02dc10b00b5020e7828e111cd62cd41fc891880c301847378e15010e3c3a030c06701063a8c71e80611fed020e0dd82cb013239547618cc308c2020a04cc43f08b5025601f83a51f1a3dc4067824d1ed101a600580d101b2008c71d8e5d1c260b2c05484d314dd008e00580d9011a063400580d900460fe459a803700b7553c8f7878106b900de78b8f0d073e3c1a011c1bb121224640e78f16801f008c05b80b9064e0064001800b01a203640148033005e00dc0a7805b017a0e2c02e8b2d00d2024c26994610086344400781828127422475f90811f223944043c06b00c310fc0c6849480bb0174832906f0272418202ec05d20c60e7c82f405b8016007401b8149003203b40178003029e008c05b80b9064e034406c8029017600cc01586550c0e2274732894702de13c40218b352a4a138c2d4800f07de082c0c1805b00ba0234831896720bd017601f83a520b9016e83c8d1b0a5100de08d80238032000c00580d101b200cc37986f701de03c40968045004606c41c58a411bea13cc37387ab08d608d2011c00b01b20064078804500061bdc06886f3025a02dc05c83270c0e092401180cf080e035c6b34023803a00ac017889d01de1bcc2d48df5043a0e3c1ff94cf1ea10066044800b0292004c07780e51cc90056235896a801f109c48f83a50add002e001800f0032181c00785d300160064017802b003a227400a83d1148e117c01180370b5218a437f808708fa3a3c28f8ffd137900de005800f002a0f44011859d023e00dc02d8033003a00ac005820b005e02dc18894f902cd016e0b9855e806f02ec00a83d1001e16740058023023e11f402d8145018e00da02dc703012a01ba01bc0bb0066001c00e800b001e00541e88023041600aca7b806d09fe02b41884023948e0074015802f113a02ec05b86f30dea1bdc07780e30b52051489b94f7004e044a00ac01d005600bc007800b005200cc59a859f0b36005423c802301e20284013827c804700bc00e800b166a005423c83e9024610841f2800f0b3e0d3c015889d0066211405d8019005202e40ae815501da03f4a7b82490912130c10d80370f7e) (ReplayFast.packedGroup 6 0x2c5a026c0130de600540128049818a29c2022c00f00261bcc08b895f002b004c37480c7004a05dc2d280550d2a4e7c2698357002a3f4201fc0031fd6288c1fe846b131600fc02a8a1e807f190c48b826316fe004a01cc0550a1900d62f68a1e80670014510402f82c22872011c51f0a46141200ec46b01022bb200cc05f279100061f38000802f043c000401582920002008c147000100360788000800f05340004005800600040028017000e02d40a880bd070a0f42002c001000e05440088001003a003400b8007016a001400c80fd03f20ca44e580148033001c001801d001a001428a8023000203f405e80a9016a03c42e98c1300320132011c63b063204a200cc111014a1e9c41c86310b250016000801d001a000c00b800702a2077c529877901fa00cc05480b5017a030400284d307a24b641218058800b18ec50e8aa501ea4bf408581f10f5201bc3bd8023032a00140478e0f184e4b64ad6400d8002000c00b8007016a02f40ef8a4101fa00bc0548035001a287408580390032042201cc62b11f1003623584d3001a36ac07c403581ea4f0c23584d3122100ce00380a9017a304c00080b501e2174c0268111224100be0008007000602f4078823b182624ac05489f3091a262a00ec001002e001c078801d00860fa200ec001003a001c0788367002e010c05a80bd08d6047200ec001000e03c41b38001002e001c00180b5017a03c40ef804314820fa44f980a9105e04742698bda802f000400380b517163192008c001016a24e400887d5073e1f7a003c0c101e603bc00b8025003a294c3bc86530066000406080f301de009400b801f006a00bc00e877914a61bdc37986b302a21bd437486530346172408c857f01a6036c14b821d24d60e641ec800716a202a401c8a1d091a03d201cc4d3008d00be06080f301de00743bc8a53004a005c329802f00670304019402f800200bc0128329018203cc0a88017003e342a01ac001029a03041b080f2805f030407980ef003a1de45298025002e0304329802f0067484c2bb8e74805f534c06289ca803b030407980170de6009400e8187003d0076000814d002e030407986f70de61acc0a3801d0332027416d85cc803b030407986f7002e1bcc0128293292217342bb8001004a030407986f7002e1bcc1499491052e04b40f686b302a203bc117805f00fa0f542e583fb1109005e001800102a2005c1eb8001028e030407980ef003a0334017401d804a007406080f30dd230a409f4017804a030407980ef0dd2005ca0a83fb08aa04fc2e54017804a030407980ef03be018400b80a90d4a26e426990b30a96209c332882e805711a450b402581fa0002011c42f06fe067a00fc6f70de6524403f401d9852172a00cc1110c620b82005c6470e52460c66e8051001600d200ac02326060172003c63b0871000608d86f30dee000400a9491000e0dac0d8807e800f058c003800f004a0224000801522ce068482b400f800602a2003c11b0dd2005400080c700ce0d5c24c8163001e091ca6482df0312000c52094910112459c4f9885d228e08d4291849b0492033400384e5179626fa00ac00f0002046c37b86e90de6031c202816b0032019c1288699002a44b200cc01d02d61014007800102361bdc37486f30112058c00182450c0e002c00c90ff002a497200ec0010112058c2df801d008a04dc02d401d88260e943319044802b4b3c14f815705ba215c1968499157244c40e194f8801f003c09a80c71a520702007c0b70192000404481630006092412181b1016a007496c8339001d000601581350056032c064801500ce195400080891a52046c37986f502c607840198cdb129e011437b84cf0d9e00bc7d68f830a8606da000c02b0112058c00080b50672007c0224001800200ac06580c90caa005405381890c86288c0628126806734a409e8e76805701e40198015005602241e680450796019c08d86f70dea1bcc00080390c6200fc23480492ac6198c12689bd15e23eec14792a7085d00e6033818900c900ce00a818925a62adc01c80150312019c00080650c62014a015c0150312019c08d86f70de600ac3598c4500022adc019803900a6019658a823714e1014e03380890ba600fc02495631f8a288201fc0890ba6058c1c94033802a06246228ab70002046c37986f700561acc019803996d604dc6c188468067046c37986f70d66062403386f50dd2031c01c803324d6028c98f812d045e027c02f8e0104e22a246b58416807306245a84033831249ac033816300063b540ae877914a607ec32a80db014e196c022402b802a062403240158066005401580aa802b00cc08d86f70dea1ba4379808902c6031c001933b03c201146fa80390d6613d40968293015e191c02881030b2e02e413f83950062069c18381af09a2387400a403982361bcc04486f502c6078400180390456014400c82288073058c08d86f301121bd40f080450102058c08d86f301121bd40f08045267637d41c780390362101c1f5803f1f6100e60b1811b0de6022437a81e1008a4cec6fa864f02ea00e2019c11b0dee1bd437486f302c6000c04480c7019e00cc99d81e126063a041758053008a02cc0058e65036604cc43a8035086a0a841c78015054e02a4a67904a8067022400180cf1889007e019801f2081019e05a80fe80b7))) (q (ReplayFast.packedGroup 6 0xdc1fe8b1a8007001c006800b162a0014000802514e21adc00180090ba602d40098041128e147c22f88a7162d004e3528b0d08d60ff458b4003804a29c435b800301522bbc0128a71055200245a880b52096015c1c2808112be0064586847d09a64222008c02501cd002e01280150022002c18b80070b5a29c411b80130dca1bac00b94d306d6324200cc1250086147c22f8b170012174c4534013801a00440058367002a00245a885d30032049400980428033003400a80070022002c538836715de2c340b68b16802b00940068011001603a402a801501ce2b2a00ac00300aa004400580e9002a29a405486330a2e13f40108a6e802b003400180e90c72015418b80a90b5a0b1c11b836b077a062c565801d08fa13f47ff84d315da3534588400b804e004400d800100060034322800b0ba618e415480a90d4a005417480190046258a00cc055058e042c9bc80190f5220fc3ff801e802b000c05486450016174c02a82370d720b1c33781830032042c9bc883f10020052013c003000e000400d80a912be042c4108b16803f08dc35c82950029006e003801f0006003400080270152002c2e9805500221a9401286450032214c44692b726ca147c01484d314de006c031845f0cd20dec0f391d31c5100a600180a9021603ec53a4027804a250a011c56b046e1ae41038831107e122c417806f1b290066001800d0152042c35291630ff230bc9bc82c1242e518c33c8353095e2a042698a6504762a4200ac5b70b7219d4257839f096100460128003002202a4000892b0216267c41089be802300fc00389bb001a002c2e980550cde1914163946f175e26cca67808103fd00360068008800f0314000c0011442009400c40018b5a000401280148003000401289fe80032884322898b0012174c16382370002009c50f80750046193c5118007002219640b88ea71dde111c01e40278006262c1898645015205fc1ac8a170c7607a2011c003058e2884337831f000208dc32288b5015200242e9864f144640247bb865902e2134c0f592b90ef9006600189ff0d6e02a400480b5017a287c0888631016a00142e98b2100324cac51140198ba620cc41a90cd10a61c2c334851f08be11ac2ad8a1c802b272c014401388be376a004c01900120874009800b018a1a94a4287ab11ae1b9a009c0250016012400c400b8026005400180a90016058400c8009043a3584013848d1255005600583130059004e001800b02c20064004821d0026005433780a9137a23dc5878b1b0c5612344b0803901d22bc499284fd012100560128a7300260064352802527c222346178a748027009418d8013002a267c0018025118a058453780a900160064004821d0c72089c53a862b091a250c17c80310af2509c144802309a6056200ac013004a29ca009c0030636002c0b08019001208740548013161e26f447b8639044e2c6c321862b091a258417c80e9006215e4a138af10512008c26983530959004e0128009219e17843228284801700643528009043a009400586e71ea21eaca428a5c801718c43158b17001600bc31980130032002410e802501d2005401581c6803f0094538400b8006004c0b0801900120874012822b19ba1ca400f80710f4200ac86680c10aee072c1148209159a18fc38686b71346002c4d2401380060584004802528c22cb401980130de6002a019c02502c2006406294d328c200bc35280e90c0618cc234801509ae3fca017c00300321a94004821d004a02943d586e70c56469400180250012087400c80a50d4a1eac373862b0f424334017865d0e1900be35b8a7480571e8486693e1004a00ac38686b714e500ae00c86a50f5619743734019803200ba014c14b144100660018feb003201540144019806a000c01d802b0012087401280190652272c01a804520ee150c7c5803309b6287a022c003006a00ee52081cc8033000c52080190053143423581cc8033000c004822b062618ec55b926b25a614ec01280450032017c44a822f009e21142af85f103aa1eec014812d0546109470d82af0a8600ea022c045008e117c03e40478006290452b8b21012e4b9a022c00924d61b9455b92d3004a0f540608793066100b631c86b3005900e60af819680173a943948cdd04560094063801300aa1ba400584d3008e0ec40a090ce802b18e401281868013002402580150072178458a40158012012c1168025008a14340a980151375012e2f68008808b4e8400fc6f30025005600f834100ee3602004c161002a01346aa800926ea0c5c1904009808a00244be804b00061adc15486a510ba1ec41689147290a0edc0548105105e22341fe8a0f23fa11040e4841b23de0934a3e404b818a2c5a004d4fd0006012c0048a41008a1adc141404b800600245208015004a272c50f8a571446190c025826b142d002650e804d008a1adc00a8025036a4dd4a7e864f16421a546988889176a00244e5404d808a1adc00a8025009a009c51194fd0652272c3218cef111101366b086a5008a0054417888d004e26ac1b289be808b00944cf8003004a013408a80151386185c022404d8006009408a8015007e03a4387804594de218c39a8a75129a29a201fc025133d005600a802514de25740018af9143a042c1db862b1621005601f800f00261bcc022810b009a0edc318862b002a) (q (ReplayFast.packedGroup 1 0x2c6a003c003001202f400580e9137900160018009017a002c002800f0002004457883530c6607944de818b12c100160018009017a174c00086a50016) (ReplayFast.packedGroup 0 0xc02a80250006002405e80010016003c53982a9000a001c4b0904b0c56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38275 : (runProg 6 (evenMask 217) (s38275,get4 s38275 0) p38275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h56 h63 h64 h76 h84 h90 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,Z7624,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5315 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1930,Z6112,Z1930,Z1930⟩,⟨Z2706,Z6893,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,(R (R Z7799 u99 99) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5460 u117 117),Z1107,Z1107⟩,⟨(R Z2079 u120 120),Z6392,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2951 121),Z7063,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z446,(R (R Z4464 u32 32) u96 96),Z446,Z446⟩,⟨Z1484,(R (R Z5615 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2342,Z6626,Z2342,Z2342⟩,⟨(R u126 Z3208 126),(R Z7261 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z650,(R Z5043 u117 117),Z650,Z650⟩,⟨Z1757,(R Z5848 u117 117),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6793,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3471,(R Z7451 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,Z7679,(R u65 Z24 65)⟩,⟨(R u20 Z878 20),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1961,Z6200,Z1961,Z1961⟩,⟨(R Z2740 u61 61),Z6924,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z292,Z4082,(R (R Z7828 u99 99) u108 108),Z292⟩,⟨(R u71 Z1174 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6432,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7102,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z484,Z4702,Z484,Z484⟩,⟨(R (R Z1574 u23 23) u32 32),Z5653,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2403,Z6682,Z2403,Z2403⟩,⟨Z3321,(R Z7289 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z5210 u22 22),Z689,Z689⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨Z2605,Z6824,Z2605,Z2605⟩,⟨Z3563,Z7482,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u1 Z40 1)⟩,⟨Z961,(R Z5376 u90 90),Z961,Z961⟩,⟨(R u7 Z1986 7),Z6264,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2826 56),(R Z6992 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4306 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5547 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2188 u108 108),(R Z6534 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7153 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4952,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1678 1),Z5700,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2463,Z6726,Z2463,Z2463⟩,⟨Z3355,Z7341,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5245 u22 22) u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨Z2648,(R Z6856 u99 99),Z2648,Z2648⟩,⟨Z3611,(R Z7547 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z3837,(R Z7772 u108 108),Z87⟩,⟨(R (R u20 Z994 20) u28 28),Z5421,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2031,(R Z6324 u99 99),Z2031,Z2031⟩,⟨(R u56 (R u24 Z2885 24) 56),Z7029,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4431 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z5592 u32 32) u96 96),Z1381,Z1381⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6576 u99 99),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R Z3123 u108 108),(R Z7198 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z603,(R (R Z4986 u32 32) u96 96),Z603,Z603⟩,⟨Z1736,Z5768,Z1736,Z1736⟩,⟨(R Z2505 u108 108),(R Z6760 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3420,Z7390,Z3420,Z3420⟩⟩,⟨⟨Z762,(R Z5275 u22 22),Z762,Z762⟩,⟨Z1888,Z6046,Z1888,Z1888⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6875,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3665,(R (R Z7593 u28 28) u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R Z7629 u108 108),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z5320 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z6130 u28 28),Z1937,Z1937⟩,⟨(R Z2716 u84 84),(R Z6897 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R Z7808 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,Z5481,Z1119,Z1119⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7069,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z458,Z4562,Z458,Z458⟩,⟨Z1495,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1495,Z1495⟩,⟨Z2347,(R Z6636 u99 99),Z2347,Z2347⟩,⟨(R u63 Z3231 63),Z7270,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z654,(R (R Z5193 u22 22) u90 90),Z654,Z654⟩,⟨Z1761,(R Z5864 u117 117),Z1761,Z1761⟩,⟨Z2579,Z6801,Z2579,Z2579⟩,⟨Z3501,Z7458,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z7734 u28 28) u99 99),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5353 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,(R Z6220 u108 108),Z1966,Z1966⟩,⟨Z2772,Z6932,Z2772,Z2772⟩⟩,⟨⟨Z296,Z4116,Z7834,Z296⟩,⟨(R u57 Z1239 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z6442,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7113,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4922 u22 22),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5665,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2423 u43 43),Z6688,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3325,Z7294,Z3325,Z3325⟩⟩,⟨⟨Z699,(R Z5220 u22 22),Z699,Z699⟩,⟨Z1825,Z5976,Z1825,Z1825⟩,⟨Z2611,(R (R Z6841 u28 28) u99 99),Z2611,Z2611⟩,⟨Z3569,Z7496,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R (R Z7755 u28 28) u108 108),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5390 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R Z6280 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2836 63),(R Z6999 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4362,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,Z5564,Z1353,Z1353⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R Z6544 u28 28) u99 99),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨(R Z3092 u64 64),Z7158,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4967,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1703 65),Z5715,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6733,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3375,(R Z7360 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z5256 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1857,(R Z6014 u108 108),Z1857,Z1857⟩,⟨Z2661,Z6860,Z2661,Z2661⟩,⟨Z3633,(R Z7557 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z7782,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1046 u22 22) u23 23),(R (R Z5432 u32 32) u96 96),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u56 Z2044 56),Z6348,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2899 56) u64 64),Z7044,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4441 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1390,(R (R Z5598 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2310,(R Z6585 u108 108),Z2310,Z2310⟩,⟨(R u126 Z3195 126),(R Z7211 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,Z4994,Z618,Z618⟩,⟨Z1741,Z5777,Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z6771,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3427,(R Z7404 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z5290 u22 22),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1898,Z6056,Z1898,Z1898⟩,⟨(R u56 Z2677 56),(R Z6879 u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,(R Z7601 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R (R Z7648 u28 28) u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5325 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),Z6172,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2722,(R Z6910 u99 99),Z2722,Z2722⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3884,Z7815,(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1125 u88 88),(R Z5490 u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6416,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2959 121),(R Z7075 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4650,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1499,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1499,Z1499⟩,⟨(R u126 Z2384 126),(R Z6648 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7276 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5198 u22 22) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1787 u43 43),Z5950,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2585,(R Z6808 u28 28),Z2585,Z2585⟩,⟨Z3512,(R Z7464 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7738 u28 28),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z5361 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1972,Z6232,Z1972,Z1972⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6938,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4232 u22 22),(R Z7843 u108 108),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u121 Z1274 121),Z5522,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z6464,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3020 57),(R Z7132 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4929 u22 22),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1605 u127 127),Z5680,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2432 107),Z6709,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3331,(R Z7300 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z703,(R (R (R Z5235 u22 22) u32 32) u96 96),Z703,Z703⟩,⟨Z1829,(R Z5990 u28 28),Z1829,Z1829⟩,⟨Z2620,(R Z6846 u28 28),Z2620,Z2620⟩,⟨Z3575,(R Z7523 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7761 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z974 20),(R Z5395 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2007 71),Z6294,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7012 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4382,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R Z5573 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z6554 u28 28) u108 108),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3102,Z7165,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z589 76),Z4973,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1714,(R Z5739 u117 117),Z1714,Z1714⟩,⟨Z2489,(R Z6741 u99 99),Z2489,Z2489⟩,⟨Z3384,Z7367,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R Z5262 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6024,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2665 u99 99),(R (R Z6865 u99 99) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3642,(R Z7562 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,Z7788,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R (R Z5437 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2058,(R Z6362 u28 28),Z2058,Z2058⟩,⟨(R u57 Z2940 57),Z7051,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4448 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5603 u32 32) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6596,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3200 126),(R Z7234 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z628,(R Z5008 u117 117),Z628,Z628⟩,⟨Z1749,Z5821,Z1749,Z1749⟩,⟨(R u57 Z2524 57),(R Z6775 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3443,(R Z7416 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z791 76),(R Z5296 u22 22),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1920 u117 117),Z6080,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u20 Z2681 20),Z6884,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3691,(R Z7608 u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,(R Z7671 u99 99),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,Z6182,Z1954,Z1954⟩,⟨Z2729,Z6918,Z2729,Z2729⟩⟩,⟨⟨Z288,(R Z4060 u90 90),(R Z7824 u99 99),Z288⟩,⟨(R u71 Z1167 71),(R Z5499 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6424 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2963 121),Z7090,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4666,Z473,Z473⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5641 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u126 Z2391 126),(R Z6660 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3317,Z7284,Z3317,Z3317⟩⟩,⟨⟨Z680,(R (R (R Z5204 u22 22) u90 90) u117 117),Z680,Z680⟩,⟨(R Z1791 u43 43),Z5960,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,Z6813,Z2596,Z2596⟩,⟨Z3521,(R Z7475 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R Z7743 u28 28),(R u1 Z36 1)⟩,⟨(R Z943 u23 23),(R Z5367 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1976,Z6248,Z1976,Z1976⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4264 u32 32) u90 90) u96 96),Z7847,(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z5536,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u108 108),(R Z6480 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3033 57),Z7143,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,(R (R Z4933 u22 22) u117 117),Z531,Z531⟩,⟨(R u1 Z1669 1),Z5691,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2451 u127 127),Z6715,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3341,(R Z7316 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5240 u22 22) u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,Z6000,Z1833,Z1833⟩,⟨Z2638,Z6850,Z2638,Z2638⟩,⟨Z3595,(R Z7529 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7767 u28 28),(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R Z5406 u90 90),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u71 Z2019 71),(R Z6310 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2879 56),Z7022,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4424 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R (R Z5587 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2259,(R Z6566 u28 28),Z2259,Z2259⟩,⟨(R Z3118 u108 108),Z7172,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z4981 u32 32) u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1729,Z5761,Z1729,Z1729⟩,⟨(R Z2501 u108 108),Z6746,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3390,(R Z7381 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R Z5269 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1870 u108 108),Z6032,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2669,Z6869,Z2669,Z2669⟩,⟨Z3651,(R Z7589 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3868,(R Z7793 u108 108),(R u76 Z185 76)⟩,⟨(R Z1072 u117 117),Z5444,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2071,(R Z6374 u99 99),Z2071,Z2071⟩,⟨(R u57 Z2947 57),(R Z7058 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5610 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,(R Z6614 u108 108),Z2332,Z2332⟩,⟨(R u126 Z3204 126),(R Z7256 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z644,Z5034,Z644,Z644⟩,⟨Z1753,(R Z5833 u117 117),Z1753,Z1753⟩,⟨(R u121 Z2541 121),(R Z6786 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3454,(R Z7430 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z802 76),(R Z5305 u22 22),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1924,Z6100,Z1924,Z1924⟩,⟨(R u20 Z2686 20),Z6888,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3708,(R Z7616 u99 99),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7625,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z5316 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1931,Z6116,Z1931,Z1931⟩,⟨(R Z2713 u120 120),(R Z6894 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,(R Z7801 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R Z2080 u120 120),Z6394,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2952 121),(R Z7064 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z447,Z4524,Z447,Z447⟩,⟨Z1485,(R (R Z5625 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2344,Z6628,Z2344,Z2344⟩,⟨(R u126 Z3209 126),Z7264,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z651,Z5045,Z651,Z651⟩,⟨Z1758,(R Z5853 u117 117),Z1758,Z1758⟩,⟨Z2560,(R Z6796 u28 28),Z2560,Z2560⟩,⟨Z3472,(R Z7452 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z7680,(R u65 Z25 65)⟩,⟨(R u20 Z879 20),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1962,Z6204,Z1962,Z1962⟩,⟨(R Z2741 u61 61),(R Z6925 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z293,Z4092,(R Z7830 u99 99),Z293⟩,⟨(R u71 Z1175 71),(R (R Z5513 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z6434 u108 108),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7103 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),Z4704,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1590,Z5656,Z1590,Z1590⟩,⟨(R u63 Z2404 63),Z6684,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3322,Z7290,Z3322,Z3322⟩⟩,⟨⟨Z693,(R Z5212 u22 22),Z693,Z693⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨Z2607,(R Z6825 u108 108),Z2607,Z2607⟩,⟨Z3564,Z7488,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R (R Z7752 u28 28) u99 99),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5377 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6268 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6995 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4308 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),Z5559,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2228 107),(R Z6536 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z3059 121),(R (R Z7154 u99 99) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4953 u32 32) u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1692 65),(R Z5703 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z6727 u108 108),Z2472,Z2472⟩,⟨Z3359,(R Z7353 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z5248 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1838,Z6009,Z1838,Z1838⟩,⟨Z2652,Z6857,Z2652,Z2652⟩,⟨Z3613,(R (R Z7548 u99 99) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3839,(R Z7777 u99 99),Z88⟩,⟨Z1023,Z5423,Z1023,Z1023⟩,⟨(R u56 Z2038 56),Z6328,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u24 Z2888 24) 56),(R Z7031 u108 108),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4432 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z5593 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2268 u12 12),Z6580,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7199,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,(R (R (R Z4987 u32 32) u96 96) u117 117),Z606,Z606⟩,⟨Z1738,(R Z5770 u117 117),Z1738,Z1738⟩,⟨(R Z2506 u108 108),Z6762,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3422,(R Z7393 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),(R Z5285 u22 22),(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨Z1893,Z6048,Z1893,Z1893⟩,⟨Z2674,Z6876,Z2674,Z2674⟩,⟨Z3666,(R Z7594 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z7632,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5321 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1940,Z6152,Z1940,Z1940⟩,⟨(R (R Z2717 u84 84) u120 120),Z6898,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,Z7809,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,Z5482,Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R Z6409 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z7072 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4582,Z459,Z459⟩,⟨Z1496,(R (R Z5630 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u126 Z2377 126),(R (R Z6640 u99 99) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7271,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R (R (R (R Z5195 u22 22) u32 32) u90 90) u96 96),Z657,Z657⟩,⟨Z1762,Z5898,Z1762,Z1762⟩,⟨Z2581,(R Z6802 u108 108),Z2581,Z2581⟩,⟨Z3503,Z7459,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R Z7735 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5355 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1968,Z6224,Z1968,Z1968⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6933,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z298,(R (R (R Z4202 u22 22) u32 32) u96 96),Z7835,Z298⟩,⟨(R u57 Z1242 57),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6448,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7114 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z4924 u22 22) u32 32) u96 96),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5666,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u107 Z2428 107),(R Z6694 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3326,(R Z7297 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z700,(R (R (R Z5222 u22 22) u32 32) u96 96),Z700,Z700⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨Z2612,(R Z6842 u28 28),Z2612,Z2612⟩,⟨Z3570,(R Z7497 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R Z7756 u28 28),(R u1 Z45 1)⟩,⟨Z969,(R Z5391 u90 90),Z969,Z969⟩,⟨(R u7 Z1995 7),Z6284,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2839 63),Z7004,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4369 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z5566,Z1358,Z1358⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6548 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7159 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4968,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1704 65),(R Z5728 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6734,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3378,Z7364,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z5258 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1860,(R Z6016 u108 108),Z1860,Z1860⟩,⟨(R Z2662 u99 99),Z6861,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3635,Z7559,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R Z7783 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1047 u22 22) u23 23),(R (R Z5433 u32 32) u96 96),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R u56 Z2047 56),Z6350,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2933 57),(R Z7046 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4442 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5600 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2313,(R Z6588 u108 108),Z2313,Z2313⟩,⟨(R u126 Z3197 126),(R Z7217 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,Z4995,Z620,Z620⟩,⟨Z1743,(R Z5779 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R Z6772 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3428,Z7406,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),(R Z5292 u22 22),(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨Z1899,(R Z6062 u28 28),Z1899,Z1899⟩,⟨(R u56 Z2678 56),Z6881,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,Z7603,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7649 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),Z6176,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2723,Z6912,Z2723,Z2723⟩⟩,⟨⟨(R Z269 u8 8),Z3885,(R Z7821 u99 99),(R Z269 u8 8)⟩,⟨(R Z1126 u88 88),Z5492,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2115 121),Z6418,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),Z7077,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4654,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5636 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R Z6650 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7279 u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5200 u22 22) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨Z2586,Z6809,Z2586,Z2586⟩,⟨Z3515,(R Z7469 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R Z7739 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5363 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1973,Z6236,Z1973,Z1973⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6939 u99 99),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4248 u22 22),(R Z7844 u108 108),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z5525,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),(R Z6468 u99 99),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3022 57),(R (R Z7133 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4930 u22 22),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1659,Z5685,Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z6710,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3333,Z7302,Z3333,Z3333⟩⟩,⟨⟨Z704,(R (R (R Z5236 u22 22) u32 32) u96 96),Z704,Z704⟩,⟨Z1830,(R Z5992 u28 28),Z1830,Z1830⟩,⟨Z2623,(R Z6847 u28 28),Z2623,Z2623⟩,⟨Z3589,(R (R Z7524 u28 28) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z7762 u28 28),(R u65 Z65 65)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R Z5399 u90 90) u117 117),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R u71 Z2012 71),Z6296,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7017 u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4393,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1369,Z5575,Z1369,Z1369⟩,⟨Z2253,(R Z6560 u28 28),Z2253,Z2253⟩,⟨Z3104,Z7166,Z3104,Z3104⟩⟩,⟨⟨(R u76 Z593 76),(R Z4975 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨Z2490,Z6743,Z2490,Z2490⟩,⟨Z3385,Z7369,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z5263 u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1867 u99 99),Z6026,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2666,(R Z6866 u99 99),Z2666,Z2666⟩,⟨Z3644,Z7566,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7789,Z141⟩,⟨Z1054,(R (R Z5438 u32 32) u96 96),Z1054,Z1054⟩,⟨Z2061,(R Z6364 u28 28),Z2061,Z2061⟩,⟨(R u57 Z2941 57),Z7052,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4450 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6600,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3201 126),(R Z7252 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z631,Z5010,Z631,Z631⟩,⟨Z1750,(R Z5824 u117 117),Z1750,Z1750⟩,⟨(R u57 Z2525 57),Z6777,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3445,Z7418,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5299 u22 22) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1921 u117 117),Z6092,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2683 56),Z6885,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3692,(R Z7612 u99 99),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R Z7674 u108 108),(R u65 Z21 65)⟩,⟨Z859,(R (R (R Z5344 u32 32) u90 90) u96 96),Z859,Z859⟩,⟨Z1955,Z6184,Z1955,Z1955⟩,⟨Z2731,Z6919,Z2731,Z2731⟩⟩,⟨⟨Z289,(R (R Z4069 u32 32) u96 96),(R Z7825 u99 99),Z289⟩,⟨(R u71 Z1169 71),(R Z5504 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6426,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2964 121),(R Z7091 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4667,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6664,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3318,Z7285,Z3318,Z3318⟩⟩,⟨⟨Z681,(R (R Z5206 u22 22) u90 90),Z681,Z681⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2598,(R Z6814 u108 108),Z2598,Z2598⟩,⟨Z3522,(R Z7479 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R (R Z7744 u28 28) u108 108),(R u1 Z37 1)⟩,⟨Z954,(R Z5371 u90 90),Z954,Z954⟩,⟨Z1977,(R Z6254 u28 28),Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z6966,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4274 u90 90),Z7848,(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),(R Z5538 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),Z6484,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3046 121),(R Z7145 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4935 u22 22),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5241 u22 22) u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1834,(R Z6002 u99 99),Z1834,Z1834⟩,⟨Z2640,Z6851,Z2640,Z2640⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R Z7768 u28 28),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R (R Z5413 u90 90) u117 117),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u71 Z2023 71),(R Z6312 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u56 Z2881 56),(R Z7023 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4428 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,(R (R Z5588 u32 32) u96 96),Z1376,Z1376⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6568 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3119,(R Z7184 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z4983 u32 32) u96 96),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1730,Z5762,Z1730,Z1730⟩,⟨(R Z2502 u108 108),Z6756,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3412,(R Z7384 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R Z5270 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨(R u20 Z2670 20),(R Z6870 u108 108),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3656,(R (R Z7590 u28 28) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3873,Z7795,(R Z190 u84 84)⟩,⟨(R Z1073 u117 117),Z5447,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2074,Z6380,Z2074,Z2074⟩,⟨(R (R u57 Z2948 57) u61 61),Z7059,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5611 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,(R Z6616 u108 108),Z2334,Z2334⟩,⟨(R u126 Z3205 126),Z7257,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z646,Z5036,Z646,Z646⟩,⟨Z1754,(R Z5839 u117 117),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6788,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3456,(R Z7444 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5308 u22 22) u117 117),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1925,Z6102,Z1925,Z1925⟩,⟨Z2694,Z6889,Z2694,Z2694⟩,⟨Z3710,Z7621,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,Z7626,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R Z5317 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1934,Z6118,Z1934,Z1934⟩,⟨(R (R Z2714 u84 84) u120 120),Z6895,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,Z7803,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z5466,Z1110,Z1110⟩,⟨(R Z2081 u120 120),Z6398,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2953 121),Z7066,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,Z4548,Z450,Z450⟩,⟨Z1487,(R (R Z5626 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2345,(R Z6632 u99 99),Z2345,Z2345⟩,⟨(R u126 Z3210 126),(R Z7265 u99 99),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z652,(R Z5047 u117 117),Z652,Z652⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨Z2567,Z6798,Z2567,Z2567⟩,⟨Z3473,Z7456,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7682 u108 108),(R u65 Z26 65)⟩,⟨Z897,(R (R (R Z5350 u32 32) u90 90) u96 96),Z897,Z897⟩,⟨Z1963,Z6212,Z1963,Z1963⟩,⟨(R Z2743 u61 61),Z6927,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z294,Z4096,(R Z7832 u99 99),Z294⟩,⟨(R Z1177 u88 88),(R (R Z5514 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2138,(R Z6436 u108 108),Z2138,Z2138⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7105,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z493,(R Z4716 u117 117),Z493,Z493⟩,⟨Z1591,Z5661,Z1591,Z1591⟩,⟨Z2405,Z6685,Z2405,Z2405⟩,⟨Z3323,Z7292,Z3323,Z3323⟩⟩,⟨⟨Z695,(R Z5215 u22 22),Z695,Z695⟩,⟨Z1823,Z5972,Z1823,Z1823⟩,⟨Z2608,(R Z6839 u28 28),Z2608,Z2608⟩,⟨Z3566,(R Z7491 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R (R Z7753 u28 28) u99 99),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z5378 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z6272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6996 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4320 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5561,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),(R Z6538 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7155 u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4959,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6729,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3372,(R Z7357 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z5250 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1844,Z6010,Z1844,Z1844⟩,⟨Z2657,Z6858,Z2657,Z2657⟩,⟨Z3620,(R Z7551 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R (R Z7778 u99 99) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z5427 u117 117),Z1041,Z1041⟩,⟨Z2041,(R Z6333 u108 108),Z2041,Z2041⟩,⟨(R u56 (R u24 Z2891 24) 56),(R Z7033 u108 108),(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4437 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R (R (R Z5594 u32 32) u96 96) u117 117),Z1385,Z1385⟩,⟨Z2295,Z6581,Z2295,Z2295⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7201,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,(R (R Z4989 u32 32) u96 96),Z609,Z609⟩,⟨Z1739,Z5772,Z1739,Z1739⟩,⟨Z2507,Z6764,Z2507,Z2507⟩,⟨Z3424,Z7397,Z3424,Z3424⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5286 u22 22),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1894,Z6050,Z1894,Z1894⟩,⟨(R u20 Z2675 20),Z6877,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3668,(R Z7595 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7643 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5322 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,Z6164,Z1943,Z1943⟩,⟨(R (R Z2718 u84 84) u120 120),Z6899,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,Z7810,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u88 88),Z5488,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u57 Z2100 57),(R Z6410 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2957 121),Z7073,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,Z4584,Z460,Z460⟩,⟨Z1497,(R (R Z5632 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u126 Z2380 126),(R Z6644 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7273 u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R (R Z5196 u22 22) u90 90),Z663,Z663⟩,⟨Z1763,(R Z5926 u99 99),Z1763,Z1763⟩,⟨Z2582,Z6804,Z2582,Z2582⟩,⟨Z3505,(R Z7461 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7736 u28 28),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z5356 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1969,Z6226,Z1969,Z1969⟩,⟨(R u62 Z2777 62),(R Z6936 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4204 u22 22) u32 32) u96 96),(R Z7838 u108 108),(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),(R (R Z5519 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),(R Z6456 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3018,Z7116,Z3018,Z3018⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4925 u22 22),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5668 u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2429,(R Z6700 u108 108),Z2429,Z2429⟩,⟨Z3327,Z7298,Z3327,Z3327⟩⟩,⟨⟨Z701,(R Z5223 u22 22),Z701,Z701⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨Z2613,(R Z6843 u28 28),Z2613,Z2613⟩,⟨Z3572,Z7499,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R (R Z7759 u28 28) u108 108),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R Z5392 u90 90),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u7 Z1996 7),Z6288,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2842 63),(R Z7005 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4370 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5567,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6550 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7163 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4971,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1706 u99 99),(R Z5734 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2482,Z6735,Z2482,Z2482⟩,⟨Z3380,Z7365,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R Z5260 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,⟨(R Z2663 u99 99),(R Z6863 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3637,Z7560,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,Z7785,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u23 23),(R (R Z5435 u32 32) u96 96),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z2052 u8 8),Z6352,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z2935 57),Z7048,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4444 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R (R Z5601 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6592,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3198 126),Z7222,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,Z5000,Z621,Z621⟩,⟨Z1744,(R Z5784 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2521 57),Z6773,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3430,(R Z7407 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z785 76),(R Z5293 u22 22),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1902,Z6068,Z1902,Z1902⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6882,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3689,(R Z7605 u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7656 u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨Z2725,(R Z6913 u108 108),Z2725,Z2725⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3886,(R Z7822 u99 99),(R (R Z270 u8 8) u22 22)⟩,⟨Z1127,(R Z5495 u117 117),Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z6420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z7078 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4660 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1536 126),(R (R Z5638 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),(R Z6652 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3302 126),Z7281,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5201 u22 22) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1789 u43 43),Z5956,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2589,Z6810,Z2589,Z2589⟩,⟨Z3517,(R (R Z7470 u99 99) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R Z7740 u28 28),(R u65 Z34 65)⟩,⟨Z917,(R Z5365 u90 90),Z917,Z917⟩,⟨Z1974,Z6240,Z1974,Z1974⟩,⟨(R u62 Z2789 62),Z6941,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7845 u108 108),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z5530,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6472,Z2171,Z2171⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7140,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4931 u22 22),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u1 Z1663 1),Z5688,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),Z6712,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3335,(R Z7303 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z705,(R (R (R Z5237 u22 22) u32 32) u96 96),Z705,Z705⟩,⟨Z1831,Z5996,Z1831,Z1831⟩,⟨Z2632,Z6848,Z2632,Z2632⟩,⟨Z3591,(R Z7526 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R (R Z7763 u28 28) u108 108),(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z977 20) 24),(R Z5401 u90 90),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u71 Z2013 71),Z6300,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7018 u99 99) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4421 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R Z5577 u117 117),Z1372,Z1372⟩,⟨Z2254,(R Z6562 u28 28),Z2254,Z2254⟩,⟨Z3106,(R Z7167 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z4979 u32 32) u96 96),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1724,(R Z5743 u117 117),Z1724,Z1724⟩,⟨Z2495,(R Z6744 u108 108),Z2495,Z2495⟩,⟨Z3386,Z7372,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5264 u22 22) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6028,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u56 Z2667 56),(R Z6867 u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3645,(R Z7568 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3864,(R Z7791 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨Z1060,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1060,Z1060⟩,⟨Z2067,Z6368,Z2067,Z2067⟩,⟨(R u57 Z2945 57),Z7054,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4451 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5606 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2323,(R Z6604 u99 99),Z2323,Z2323⟩,⟨(R u126 Z3202 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨Z1751,Z5826,Z1751,Z1751⟩,⟨Z2530,Z6779,Z2530,Z2530⟩,⟨Z3446,Z7421,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z797 76),(R Z5301 u22 22),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1922 u117 117),Z6094,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6886,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3696,(R Z7613 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,Z7676,(R u65 Z22 65)⟩,⟨Z864,(R (R (R Z5345 u32 32) u90 90) u96 96),Z864,Z864⟩,⟨Z1956,Z6188,Z1956,Z1956⟩,⟨Z2735,(R Z6922 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z290,(R (R Z4071 u32 32) u96 96),(R Z7826 u99 99),Z290⟩,⟨(R u71 Z1171 71),(R (R Z5509 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6428,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2965,(R Z7097 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z479 76),Z4686,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 Z1566 63),(R (R Z5645 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),Z6672,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R Z7287 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z683,(R Z5208 u22 22),Z683,Z683⟩,⟨Z1819,Z5964,Z1819,Z1819⟩,⟨Z2599,Z6816,Z2599,Z2599⟩,⟨Z3524,Z7480,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,(R Z7747 u28 28),(R u1 Z38 1)⟩,⟨Z956,(R Z5374 u90 90),Z956,Z956⟩,⟨(R u7 Z1981 7),(R Z6256 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6967 u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4286 u90 90),(R Z7850 u108 108),(R u71 Z324 71)⟩,⟨Z1296,Z5540,Z1296,Z1296⟩,⟨(R Z2186 u108 108),Z6488,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7147,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1674 1),Z5696,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,Z6718,Z2459,Z2459⟩,⟨Z3352,(R Z7328 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5242 u22 22) u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1835,(R Z6004 u99 99),Z1835,Z1835⟩,⟨Z2644,(R Z6852 u108 108),Z2644,Z2644⟩,⟨Z3609,Z7534,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R Z7769 u99 99),(R u65 Z70 65)⟩,⟨(R u20 Z986 20),(R (R Z5418 u32 32) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2024 u99 99),Z6316,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u56 (R u24 Z2882 24) 56),(R Z7027 u108 108),(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4429 u32 32) u96 96),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1378,(R (R Z5590 u32 32) u96 96),Z1378,Z1378⟩,⟨(R (R Z2265 u12 12) u43 43),Z6572,(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨(R Z3120 u108 108),Z7186,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4984 u32 32) u96 96),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1734,(R Z5764 u117 117),Z1734,Z1734⟩,⟨(R Z2503 u108 108),(R Z6757 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3413,(R Z7388 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R Z5271 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,Z6040,Z1879,Z1879⟩,⟨(R u56 Z2671 56),Z6872,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3661,(R Z7591 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z3874,Z7796,Z194⟩,⟨(R Z1074 u117 117),Z5452,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2077 u120 120),Z6382,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2949 121),Z7060,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R (R (R Z4456 u32 32) u96 96) u117 117),Z436,Z436⟩,⟨Z1476,(R (R Z5612 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2336,Z6620,Z2336,Z2336⟩,⟨(R u126 Z3206 126),(R Z7258 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z647,(R Z5038 u117 117),Z647,Z647⟩,⟨Z1755,Z5841,Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R Z6789 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3469,(R Z7448 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z811,(R Z5313 u90 90),Z811,Z811⟩,⟨Z1927,Z6104,Z1927,Z1927⟩,⟨Z2695,(R Z6891 u28 28),Z2695,Z2695⟩,⟨Z3712,Z7622,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R Z7628 u108 108),(R u1 Z9 1)⟩,⟨(R u1 Z830 1),(R Z5319 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1936,Z6120,Z1936,Z1936⟩,⟨(R (R Z2715 u84 84) u120 120),Z6896,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3879,Z7806,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z5471,Z1112,Z1112⟩,⟨(R Z2082 u120 120),Z6400,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2954 121),Z7068,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z457,Z4558,Z457,Z457⟩,⟨Z1490,(R (R Z5627 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2346,(R Z6634 u99 99),Z2346,Z2346⟩,⟨(R u63 Z3230 63),Z7267,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z653,(R Z5052 u117 117),Z653,Z653⟩,⟨Z1760,(R Z5858 u117 117),Z1760,Z1760⟩,⟨Z2576,(R Z6799 u99 99),Z2576,Z2576⟩,⟨Z3475,(R Z7457 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7683 u108 108),(R u65 Z27 65)⟩,⟨Z909,(R Z5352 u90 90),Z909,Z909⟩,⟨Z1965,Z6216,Z1965,Z1965⟩,⟨(R Z2744 u61 61),(R Z6928 u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z295,(R Z4108 u117 117),(R Z7833 u108 108),Z295⟩,⟨Z1235,(R (R Z5515 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2140,Z6440,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7106,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4921 u22 22) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1600 u96 96),Z5664,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u63 Z2417 63),Z6686,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3324,Z7293,Z3324,Z3324⟩⟩,⟨⟨Z696,(R Z5216 u22 22),Z696,Z696⟩,⟨Z1824,Z5974,Z1824,Z1824⟩,⟨Z2610,(R Z6840 u28 28),Z2610,Z2610⟩,⟨Z3568,(R Z7494 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R Z7754 u28 28),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5380 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z6276,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6997 u28 28) u108 108),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4342,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5562 u117 117),Z1341,Z1341⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R Z6542 u28 28) u99 99),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3071,(R Z7156 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4966 u32 32) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1695 65),(R Z5713 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6732,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3373,(R (R Z7358 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z5251 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R Z2660 u99 99),(R Z6859 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3632,(R Z7553 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R Z7780 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1044 u22 22) u23 23),(R (R Z5431 u32 32) u96 96),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u56 Z2042 56),Z6342,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z7036,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4440 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,(R (R Z5596 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2306,Z6584,Z2306,Z2306⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7210,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z615,Z4992,Z615,Z615⟩,⟨Z1740,(R Z5775 u117 117),Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6770,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3425,Z7398,Z3425,Z3425⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5288 u22 22) u117 117),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1897,Z6052,Z1897,Z1897⟩,⟨(R u20 Z2676 20),(R Z6878 u108 108),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3670,(R Z7596 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7647 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z5323 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u46 46),Z6168,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2720,Z6900,Z2720,Z2720⟩⟩,⟨⟨Z247,Z3883,(R Z7813 u108 108),Z247⟩,⟨(R Z1124 u88 88),Z5489,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u57 Z2102 57),(R Z6412 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2958 121),Z7074,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4644,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1498,(R (R Z5633 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u126 Z2382 126),(R Z6646 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7274 u99 99) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5197 u22 22) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1764,Z5930,Z1764,Z1764⟩,⟨Z2584,Z6805,Z2584,Z2584⟩,⟨Z3509,Z7463,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R (R Z7737 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1971,Z6228,Z1971,Z1971⟩,⟨(R u62 Z2780 62),Z6937,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4214 u22 22),Z7842,(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5521,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z6460,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7128 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4927 u22 22),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5670,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2431,Z6708,Z2431,Z2431⟩,⟨Z3328,Z7299,Z3328,Z3328⟩⟩,⟨⟨Z702,(R (R Z5231 u22 22) u117 117),Z702,Z702⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨Z2619,(R (R Z6844 u28 28) u108 108),Z2619,Z2619⟩,⟨Z3574,(R Z7522 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z7760 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),(R (R Z5393 u90 90) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z6292,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7011,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4372 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R Z5568 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6552 u28 28),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7164,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4972,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨Z2488,Z6739,Z2488,Z2488⟩,⟨Z3382,(R Z7366 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z5261 u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6022,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2664 u99 99),(R Z6864 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3641,(R Z7561 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z7787 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,(R (R Z5436 u32 32) u96 96),Z1050,Z1050⟩,⟨Z2057,Z6356,Z2057,Z2057⟩,⟨(R u57 Z2939 57),(R Z7049 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4446 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1430 76),(R (R Z5602 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6593,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3199 126),Z7226,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,Z5005,Z625,Z625⟩,⟨Z1746,(R Z5819 u117 117),Z1746,Z1746⟩,⟨(R u57 Z2522 57),Z6774,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3441,(R Z7413 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z788,(R (R Z5294 u22 22) u117 117),Z788,Z788⟩,⟨Z1919,(R Z6076 u99 99),Z1919,Z1919⟩,⟨Z2680,Z6883,Z2680,Z2680⟩,⟨Z3690,Z7607,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7663 u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,Z6180,Z1952,Z1952⟩,⟨Z2726,Z6915,Z2726,Z2726⟩⟩,⟨⟨Z287,(R Z4056 u22 22),(R (R Z7823 u99 99) u108 108),Z287⟩,⟨(R Z1128 u88 88),Z5497,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 Z2119 121),(R Z6422 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7082,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4665,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1546 126),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z6656,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7283 u108 108),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z679,(R (R Z5202 u22 22) u90 90),Z679,Z679⟩,⟨(R Z1790 u43 43),Z5958,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2590,(R Z6811 u99 99),Z2590,Z2590⟩,⟨Z3519,(R Z7472 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3778,(R (R Z7741 u28 28) u99 99),Z35⟩,⟨(R u20 Z926 20),(R Z5366 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1975,Z6244,Z1975,Z1975⟩,⟨(R u126 Z2815 126),(R Z6942 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4263 u32 32) u90 90) u96 96),Z7846,(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z5535,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6476,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7141 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4932 u22 22),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u1 Z1666 1),(R Z5689 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),Z6713,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3337,Z7304,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5239 u22 22) u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1832,Z5998,Z1832,Z1832⟩,⟨Z2635,(R Z6849 u99 99),Z2635,Z2635⟩,⟨Z3593,(R (R Z7527 u28 28) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R (R Z7765 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R u20 Z980 20),(R (R Z5404 u90 90) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2018 71),Z6304,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7020 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4422 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R Z5582 u117 117),Z1373,Z1373⟩,⟨Z2256,(R Z6564 u28 28),Z2256,Z2256⟩,⟨Z3115,(R Z7168 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z4980 u32 32) u96 96),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1726,(R Z5748 u117 117),Z1726,Z1726⟩,⟨Z2500,Z6745,Z2500,Z2500⟩,⟨Z3388,Z7375,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z5266 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6030,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2668,(R Z6868 u99 99),Z2668,Z2668⟩,⟨Z3647,(R Z7588 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3866,(R Z7792 u108 108),(R u76 Z182 76)⟩,⟨Z1070,(R (R Z5441 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2069,Z6370,Z2069,Z2069⟩,⟨(R u57 Z2946 57),Z7055,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4452 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5609 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2325,Z6610,Z2325,Z2325⟩,⟨(R u126 Z3203 126),(R Z7255 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z635,(R Z5032 u117 117),Z635,Z635⟩,⟨Z1752,(R Z5828 u117 117),Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6780,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3451,Z7422,Z3451,Z3451⟩⟩,⟨⟨Z799,(R (R Z5303 u22 22) u117 117),Z799,Z799⟩,⟨(R Z1923 u117 117),Z6098,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6887,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3707,(R (R Z7614 u99 99) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R Z7678 u108 108),(R u65 Z23 65)⟩,⟨(R u20 Z866 20),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1957,(R Z6196 u28 28),Z1957,Z1957⟩,⟨Z2738,Z6923,Z2738,Z2738⟩⟩,⟨⟨Z291,(R (R Z4072 u32 32) u96 96),(R (R Z7827 u99 99) u108 108),Z291⟩,⟨(R u71 Z1172 71),(R (R Z5510 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7100 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4688,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 Z1572 63),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,⟨Z3320,(R Z7288 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z684,(R (R (R Z5209 u22 22) u32 32) u96 96),Z684,Z684⟩,⟨Z1820,Z5966,Z1820,Z1820⟩,⟨Z2602,(R Z6822 u99 99),Z2602,Z2602⟩,⟨Z3525,Z7481,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R (R Z7749 u28 28) u99 99),(R u1 Z39 1)⟩,⟨Z958,(R Z5375 u90 90),Z958,Z958⟩,⟨(R u7 Z1984 7),Z6260,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z6969,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4288 u90 90),(R Z7851 u108 108),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5544,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2187,Z6492,Z2187,Z2187⟩,⟨(R u121 Z3048 121),(R Z7148 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4950 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1675 1),(R Z5698 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,(R Z6724 u99 99),Z2461,Z2461⟩,⟨Z3353,Z7334,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5243 u22 22) u32 32) u96 96) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z6006,Z1836,Z1836⟩,⟨Z2646,Z6854,Z2646,Z2646⟩,⟨Z3610,Z7541,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7771,(R u65 Z71 65)⟩,⟨(R u24 (R u20 Z989 20) 24),Z5420,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨Z2030,Z6320,Z2030,Z2030⟩,⟨(R u56 Z2884 56),Z7028,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z387,(R (R Z4430 u32 32) u96 96),Z387,Z387⟩,⟨Z1379,(R (R Z5591 u32 32) u96 96),Z1379,Z1379⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6573 u99 99),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R Z3121 u108 108),Z7197,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z599,(R (R Z4985 u32 32) u96 96),Z599,Z599⟩,⟨Z1735,Z5766,Z1735,Z1735⟩,⟨Z2504,Z6759,Z2504,Z2504⟩,⟨Z3415,Z7389,Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z5273 u22 22) u117 117),Z758,Z758⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u56 Z2672 56),(R Z6874 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3663,(R Z7592 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R Z7798 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),Z5457,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2078,Z6384,Z2078,Z2078⟩,⟨(R u121 Z2950 121),(R Z7061 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z440,(R (R Z4462 u32 32) u96 96),Z440,Z440⟩,⟨Z1481,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1481,Z1481⟩,⟨Z2339,Z6622,Z2339,Z2339⟩,⟨(R u126 Z3207 126),Z7260,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z649,Z5040,Z649,Z649⟩,⟨Z1756,Z5845,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6791,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3470,(R (R Z7449 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,Z6108,Z1928,Z1928⟩,⟨Z2700,Z6892,Z2700,Z2700⟩,⟨Z3713,(R Z7623 u108 108),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38275 ok38275)
