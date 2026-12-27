import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 327691) (lf 828759099868315690) (lf 57349)) (node (lf 15235063971) (lf 126458467762266) (lf 15235063971) (lf 15235063971)) (node (lf 13893181639) (lf 9371981919621785370682) (lf 13893181639) (lf 13893181639)) (node (lf 1007667) (lf 138000118513706) (lf 1007667) (lf 1007667))) (node (node (lf 900799099506311300) (lf 116557292929076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 94561624293420) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1144026463994724428) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 6124985639985762959368) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 136347495350324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 1103478674856214536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 7010501415318493364236) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 1867828) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 105560230330422) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 138001058578458) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 10067050518) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 12886007872) (lf 13154844740) (lf 1335431)) (node (lf 125355399856260) (lf 16643981418) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829040083011) (lf 8486511185782886891584) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859763) (lf 134703329247300) (lf 1859763) (lf 1859763))) (node (node (lf 9887652990688889487364) (lf 126453166161974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 125355868733484) (lf 4228259887) (lf 4228259887)) (node (lf 14967005383) (lf 1035944469642133588) (lf 14967005383) (lf 14967005383)) (node (lf 9445881521099734106302) (lf 84671522357256) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 46732801122309) (lf 8265042148516679974936) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 1117002666804314164) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587355) (lf 1130488178260787212) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 6493929535256949604372) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 17046683702) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 1008922871206674486) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61030211084387) (lf 1130514567882424352) (lf 61030211084387) (lf 61030211084387)) (node (lf 3441003) (lf 108862389141536) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483200005) (lf 15033524320) (lf 13288276038) (lf 2483200005)) (node (lf 1035923583015338118) (lf 126450682740776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052438445024641036) (lf 1026943873765343304) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986798647) (lf 1130534361105285182) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 1117002668079775816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1026932876769853484) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 9371981937213971415130) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 8781388844198808289288) (lf 3195139) (lf 3195139))) (node (node (lf 711652314142883974) (lf 13422362664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224218816401005428890) (lf 125358956036148) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17181712606) (lf 1130534357749841932) (lf 17181712606) (lf 17181712606)) (node (lf 3408183) (lf 6494001592850987663380) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 126450951569462) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 1103489671851704356) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 828759099465662500) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 9060139048) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 1117004865827602472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 8265123241897275113548) (lf 14966972619) (lf 14966972619)) (node (lf 1040507) (lf 2056280) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 1144050653854679160) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 8486511174787770613804) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 1144050653250650218) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 792708307113869320) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462613) (lf 116559775957036) (lf 101715094462613) (lf 101715094462613)) (node (lf 96114251522628260181950494) (lf 139646433312820) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789637) (lf 1130500273559961622) (lf 15369789637) (lf 15369789637)) (node (lf 3522881) (lf 107762072190996) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454609) (lf 119860458373196) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 9150485882748046737466) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584176538449985582) (lf 1130512369261789222) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506559) (lf 11006574628) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286727) (lf 1105972) (lf 891806190613872682) (lf 286727)) (node (lf 12013887651) (lf 15302656096) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 8265042170506912530496) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 1103486374122078256) (lf 2023669) (lf 2023669))) (node (node (lf 106507) (lf 15301926964) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 981879282806980652) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995624981) (lf 8486484175180238897236) (lf 51132995624981) (lf 51132995624981)) (node (lf 2089087) (lf 81372987424776) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 1143997876691861528) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 1116994970222805044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 1103486371437723656) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 828755799320117260) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 17046683700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421857) (lf 981894675969933366) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870067985174806694) (lf 1130514567479771162) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 6493992588950267789338) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 13422911560) (lf 111063023157322) (lf 1597579)) (node (lf 30239724216359) (lf 125355868651560) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 1144039662563606592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 2056376) (lf 991349) (lf 991349))) (node (node (lf 112709673787525) (lf 981886982408585274) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468971) (lf 7527109346167288709164) (lf 7449468971) (lf 7449468971)) (node (lf 14966907031) (lf 1144030862041235540) (lf 14966907031) (lf 14966907031)) (node (lf 17249067257) (lf 828750301493461000) (lf 17249067257) (lf 17249067257))) (node (node (lf 83572884127876) (lf 9150539907251877609496) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 1008918473160097844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587295) (lf 1130494775330652172) (lf 17114587295) (lf 17114587295)) (node (lf 3178801) (lf 693635712381304852) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 1117009263874179126) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930564976683) (lf 1130525562998865952) (lf 59930564976683) (lf 59930564976683)) (node (lf 3285391) (lf 6494001601647080685604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 1867915) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 981886979388424232) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713499443340) (lf 9371954905720602493000) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783975) (lf 1130525565414785092) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433745) (lf 125358553784404) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 8265096202707324796972) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769369) (lf 1035953273654001760) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 91268592222216) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 15033172008) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 125359358738484) (lf 12953559213) (lf 12953559213)) (node (lf 17181712544) (lf 1103473178103300116) (lf 17181712544) (lf 17181712544)) (node (lf 3359035) (lf 747678907909849108) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293663) (lf 136352327729216) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 1144050653250650166) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941709) (lf 16845668388) (lf 1941709) (lf 1941709)) (node (lf 3375485) (lf 792723700276658212) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 123154362794024) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 116555346772008) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1026943874033778764) (lf 16040845519) (lf 16040845519)) (node (lf 2089211) (lf 138004682096728) (lf 2089211) (lf 2089211))) (node (node (lf 2214731785) (lf 10200989720) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 125355869159468) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868826) (lf 1130480481410842632) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162383) (lf 101164197281800) (lf 3162383) (lf 3162383))) (node (node (lf 88520954912905) (lf 126455380754476) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117039) (lf 954865381221548086) (lf 140200686117039) (lf 140200686117039)) (node (lf 9003074083391570215076) (lf 1130512368188047382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 122055723565076) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453079184) (lf 13691076684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 8265096210403906191418) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773452495) (lf 134701315194918) (lf 140203773452495) (lf 140203773452495)) (node (lf 83571943735320) (lf 828759099599880230) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 548899) (lf 1105974) (lf 882802289893998640) (lf 548899)) (node (lf 29139809902627) (lf 139653010145376) (lf 29139809902627) (lf 29139809902627)) (node (lf 1477229061188648968) (lf 8265096213702441074752) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2056439) (lf 16443113520) (lf 2056439) (lf 2056439))) (node (node (lf 1155211) (lf 102263909990454) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 94565113954348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632852) (lf 8486511196778003169364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529086) (lf 6051207670890045292552) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 837753097467363352) (lf 10403111059) (lf 10403111059)) (node (lf 12886417560) (lf 125357210992692) (lf 12886417560) (lf 12886417560)) (node (lf 140202833862875) (lf 1130514566271811592) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 12349177868) (lf 3227941) (lf 3227941))) (node (node (lf 120409073868947) (lf 13690830902) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 1117002666804314166) (lf 106115691323553) (lf 106115691323553)) (node (lf 2040039) (lf 1130534358689366042) (lf 2040039) (lf 2040039)) (node (lf 3490145) (lf 6493992592248802672672) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 14227767307) (lf 12751405118) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 112155286732840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 9150503904843137646664) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 138004682702958) (lf 2007269) (lf 2007269))) (node (node (lf 918813498284261508) (lf 1144019866924613643) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 9150422824656682041388) (lf 11879702699) (lf 11879702699)) (node (lf 135254830104726) (lf 9150593986731289870426) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105593) (lf 6493992579054663139336) (lf 2105593) (lf 2105593))) (node (node (lf 116558434312324) (lf 9371954879332323426328) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399583387) (lf 1144026463994478644) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051105) (lf 1130500272888872972) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 87970862596116) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 125359358738486) (lf 6644392003) (lf 6644392003)) (node (lf 58830516477995) (lf 1103475378200330276) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 91270471270436) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 1138794) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1144016568389681192) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9372062992111659581512) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 16845946950) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 1144034161180262490) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 9150539918246993887276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398212635) (lf 9150621011627589025888) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 7305676339897124077576) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 16643981352) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 126459138850868) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 16442884116) (lf 6913024035) (lf 6913024035)) (node (lf 3506491) (lf 855785094202769428) (lf 3506491) (lf 3506491))) (node (node (lf 10625756950164884619280) (lf 119860189937736) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 1026926280639512634) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 1103475378334548006) (lf 15906480301) (lf 15906480301)) (node (lf 3473789) (lf 12349374500) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79790579942186610048679940) (lf 126452897726504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 1144034160575987752) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933443) (lf 9371954907919625748556) (lf 5704933443) (lf 5704933443)) (node (lf 893021) (lf 6493884492663606050824) (lf 893021) (lf 893021))) (node (node (lf 10805715085) (lf 112160387203096) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 9150620983040286703660) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 1130485978969063432) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 107761266884616) (lf 3293455) (lf 3293455))) (node (node (lf 6789122479188201341064) (lf 442420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864796144299262110) (lf 1035930175722176566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65427854647335) (lf 137998776336406) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244363) (lf 6493992586751244533782) (lf 3244363) (lf 3244363))) (node (node (lf 2885984291) (lf 123159530176596) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 981886980462428218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958065) (lf 1103478677137915946) (lf 1958065) (lf 1958065)) (node (lf 900803497418096664) (lf 855785095410728998) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1071953475720118320) (lf 1204357)) (node (lf 125905692565667) (lf 17047519358) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 9371900858127027437632) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 1130525564072607792) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 123154362794038) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 900814488306368556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134154714497220) (lf 1035953272848695380) (lf 134154714497220) (lf 134154714497220)) (node (lf 141304358756543) (lf 7010438362724686807048) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 7748434236364146507923) (lf 7527109335172172431384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 981894675969933364) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321375) (lf 137997836812296) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 891789697939456012) (lf 3309863) (lf 3309863))) (node (node (lf 981886983751221386) (lf 1867830) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115557105825) (lf 1035940071326974006) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876169) (lf 1130500274231050272) (lf 1876169) (lf 1876169)) (node (lf 3457383) (lf 96767761055776) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 13154058308) (lf 2483101701)) (node (lf 95668720124038) (lf 136347495333928) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982089117834) (lf 9150539933640156676168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 16443228222) (lf 8121147495) (lf 8121147495))) (node (node (lf 139271) (lf 125357748445256) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 8265042159511796252716) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 1117018066544164954) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 7453223270889304653832) (lf 2105537) (lf 2105537))) (node (node (lf 10256632915856673923078) (lf 426024) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 102816351084699) (lf 1035944469373550644) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 16442818572) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424565) (lf 6493992585651732906004) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 126459138850870) (lf 15235326147) (lf 15235326147)) (node (lf 109412288167125515646877738) (lf 134702523777060) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408249) (lf 7010528450110397169700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1117002666804314152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 138002265997386) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433759) (lf 1144037459715145824) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 8486484153190006341676) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357961290) (lf 1144040764491153510) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 7231916385199915925512) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421454868) (lf 102266124582956) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216705591) (lf 126450951569460) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 1130491477466808342) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 999900282278887444) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 13422641224) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 9371810782835944980538) (lf 112713432342661) (lf 112713432342661)) (node (lf 69826438324303) (lf 138001058676774) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 107763145932836) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84122371432581) (lf 900814492802809900) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532859376786292772) (lf 136354743648296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 1144039663368912972) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 630578720528236552) (lf 2056381) (lf 2056381))) (node (node (lf 11879587985) (lf 15302066200) (lf 11879587985) (lf 11879587985)) (node (lf 102266595197074) (lf 123151745204276) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510321741) (lf 1130493675550572552) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 1071931485487562760) (lf 3227927) (lf 3227927))) (node (node (lf 828750302635278472) (lf 13690830900) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1144019871287591070) (lf 954868679756480566) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16040911075) (lf 1130493676758532122) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 792716003695263766) (lf 3391829) (lf 3391829))) (node (node (lf 3422904355) (lf 136353669906516) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 125356808683578) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007735) (lf 1130511270018580522) (lf 1007735) (lf 1007735)) (node (lf 1035911486239457304) (lf 882796792335859750) (lf 1035911486239457304) (lf 1035911486239457304)))))) (node (node (node (node (node (lf 155653) (lf 1138728) (lf 792726998811541546) (lf 155653)) (node (lf 11476983971) (lf 14630600794) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 1144016568390074426) (lf 15503794375) (lf 15503794375)) (node (lf 811091) (lf 1130525563669954602) (lf 811091) (lf 811091))) (node (node (lf 900803497552822404) (lf 119855827861556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460059277) (lf 837764092583641132) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 9372062994310682837068) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 6493920521460625080328) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 83566507917336) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 139646432886836) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701903) (lf 1130500272620437512) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 7305649320498383061004) (lf 3244315) (lf 3244315))) (node (node (lf 10404224882845061103626) (lf 15435874356) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926223028256) (lf 1116998268757737526) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781959) (lf 1130507970409906202) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 1071939182068957206) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 12885426187) (lf 13289062470) (lf 1597575)) (node (lf 125355869642884) (lf 17046683754) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 9150593972437638709312) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 138001998348358) (lf 1728691) (lf 1728691))) (node (node (lf 9887797105876965343236) (lf 7113981963) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 94565113970732) (lf 7449485359) (lf 7449485359)) (node (lf 14967005335) (lf 9150621005030519259220) (lf 14967005335) (lf 14967005335)) (node (lf 9445881521099733975230) (lf 6051252706886319079432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10182981059645284720658) (lf 9150485864056349065240) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 11585104751532957909034) (lf 1144024264971190324) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070879) (lf 1130491476795719692) (lf 14967070879) (lf 14967070879)) (node (lf 3326251) (lf 828744804740546580) (lf 3326251) (lf 3326251))) (node (node (lf 4228128799) (lf 105565599039546) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 125358553333814) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030211084363) (lf 16442982432) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457387) (lf 10738139168) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 1867783) (lf 14898937944) (lf 4630814725)) (node (lf 26940786663461) (lf 136347495350312) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285601103884) (lf 8486511190180933402696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114800375) (lf 16443277380) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 1144024265575612488) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 9150503889449974857772) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 1117012562409242714) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 828753600028393480) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 13690830888) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1035947767908483124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101313184) (lf 1130485979774369812) (lf 15101313184) (lf 15101313184)) (node (lf 3424567) (lf 828753600833699860) (lf 3424567) (lf 3424567))) (node (node (lf 14966841503) (lf 15302393920) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1144040757645852726) (lf 15235375299) (lf 15235375299)) (node (lf 7315497005) (lf 1130512369127571492) (lf 7315497005) (lf 7315497005)) (node (lf 3539321) (lf 7010555471708161441828) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 109960223064104) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 1008922871206674472) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 1026940575498846284) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 16443490398) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 10200875032) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1008900881645305900) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 138000118751274) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 855785093397463048) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929289) (lf 119858310889516) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691405487) (lf 1144050653250650164) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789605) (lf 138001058545686) (lf 15369789605) (lf 15369789605)) (node (lf 3547567) (lf 108861583835156) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745617040) (lf 123158993305676) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840311429) (lf 1026932877709377594) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114718439) (lf 1130514568285077542) (lf 17114718439) (lf 17114718439)) (node (lf 3539327) (lf 122056797306916) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286731) (lf 425995) (lf 101166881636400) (lf 286731)) (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 9150485886046581620800) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 1130507971886301232) (lf 2056437) (lf 2056437))) (node (node (lf 221195) (lf 15301959732) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 1008900880973856812) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133264076821) (lf 9150566961834990714964) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826975227967) (lf 666607517547266056) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10403094675) (lf 774702702415675416) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 954868679756480564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658228184424664121374) (lf 1130507969201946632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 765688908372852748) (lf 3244321) (lf 3244321))) (node (node (lf 102815008776339) (lf 12482723894) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 1008916274136809526) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 16845586458) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 93468823470106) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 13690830859) (lf 1507416) (lf 1335443)) (node (lf 56628540153895) (lf 1116987273641295912) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 1144019866924957760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958549) (lf 12349038680) (lf 958549) (lf 958549))) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 8043618180232095678508) (lf 4228243495) (lf 4228243495)) (node (lf 16577716375) (lf 9372062998708729348180) (lf 16577716375) (lf 16577716375)) (node (lf 2105599) (lf 87970057289736) (lf 2105599) (lf 2105599))) (node (node (lf 116558434312338) (lf 9371900836136794882072) (lf 116558434312338) (lf 116558434312338)) (node (lf 105016045559963) (lf 125358016397364) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161129118) (lf 1103475376589717516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211569) (lf 6051252713483388846100) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 119859250413626) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 1035947767908483126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030076801099) (lf 1130534359092019232) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342703) (lf 828753601907441700) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 15435874311) (lf 13221568645) (lf 13221568645)) (node (lf 1333091880732508196) (lf 125356808290344) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129756131049612) (lf 1035953272043389000) (lf 129756131049612) (lf 129756131049612)) (node (lf 2089207) (lf 1130534361507938372) (lf 2089207) (lf 2089207))) (node (node (lf 1695889) (lf 1035944471588290644) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 1026937274816430124) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426767385) (lf 125359358820448) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 747672310840082440) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 1867816) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565801365676) (lf 1035951066443415604) (lf 105565801365676) (lf 105565801365676)) (node (lf 1859683) (lf 1103478675661520916) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8191102047635353419796) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293657) (lf 139650862661696) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342723) (lf 7822284280641524072506) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941677) (lf 134701180977188) (lf 1941677) (lf 1941677)) (node (lf 3391869) (lf 855785095276511268) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40134925950981) (lf 15301148679) (lf 40134925950981) (lf 40134925950981)) (node (lf 26941055131685) (lf 1117009263874179112) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 8486511192379956658252) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056411) (lf 1130534363252768862) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 102264782405656) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1117018063457157164) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331803290) (lf 1103463281693196296) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 1071957875511640072) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349909) (lf 11543593004) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 981886979388424246) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892455) (lf 1130514567211335702) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 828750302432985110) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453030032) (lf 136353133035596) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412634141899923931268) (lf 1026937275755954234) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144045712428351662) (lf 137999850078246) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 83571943833624) (lf 7305703377987562766374) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 77978150488493595035746308) (lf 442379) (lf 108863462883376) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 15436906598) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 1026937276158607424) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 16845766704) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 105557411676171) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 1116987273641361452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726246480931749908) (lf 1008922871877861460) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902398014) (lf 6124994647185017716744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 1116976278525083672) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1116998268757737524) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195679) (lf 16442785800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407))) (node (node (lf 837756402512576650) (lf 14227767350) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744801) (lf 954875276826345526) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892553) (lf 1130493677161185312) (lf 1892553) (lf 1892553)) (node (lf 3514795) (lf 828752502127362080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 14228217940) (lf 130854635290686) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 116553870114856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 927853687049044106) (lf 9371864833728054919240) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 1130511271360757822) (lf 2007253) (lf 2007253))) (node (node (lf 7527046280383705464964) (lf 918844284206678088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 7822284272944942678060) (lf 11879702695) (lf 11879702695)) (node (lf 135254024700054) (lf 9371954915616207143002) (lf 135254024700054) (lf 135254024700054)) (node (lf 17249018081) (lf 828752500516749320) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 1117018062114979864) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 981901273039798324) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 1130507969470382092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326257) (lf 720657310145576980) (lf 3326257) (lf 3326257))) (node (node (lf 10805829783) (lf 12483117114) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1035951066443415606) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609034) (lf 1130496975964553252) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424627) (lf 747687704002871332) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 16644104312) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 954868679756480552) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161204) (lf 1130525565549002822) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302663) (lf 125359359058016) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 9371900847131911159852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909905947) (lf 1117015860944126048) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 765686709349597192) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233365) (lf 17046683688) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956087) (lf 15301689396) (lf 69823350956087) (lf 69823350956087)) (node (lf 13060772241828601151522) (lf 16845537300) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3522875) (lf 891813891221798932) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919787536) (lf 123158724870216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182403) (lf 8486367067296275890234) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 1130496976098770982) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 101166076330020) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523944) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 125359358738472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 1035953272311824460) (lf 1745107) (lf 1745107)) (node (lf 1711434936395595868) (lf 7231754255613330292744) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 116558433779736) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 1116987273641803820) (lf 3959840787) (lf 3959840787)) (node (lf 6241869909) (lf 1130488177992351752) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 882780299661443080) (lf 3195157) (lf 3195157))) (node (node (lf 720660063086346376) (lf 12482723892) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019871287689390) (lf 102261695397942) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 13208400242012121219142) (lf 1130525562327777302) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391821) (lf 828752501456273430) (lf 3391821) (lf 3391821))) (node (node (lf 6644080675) (lf 15302557780) (lf 6644080675) (lf 6644080675)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 1941681) (lf 1130500274902138922) (lf 1941681) (lf 1941681)) (node (lf 954846692946640920) (lf 12349390886) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 1335429) (lf 12482723851) (lf 909831590682116158) (lf 1335429)) (node (lf 125905692565637) (lf 15435907174) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514207752328) (lf 8486484164185122619456) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056403) (lf 1130534360165761072) (lf 2056403) (lf 2056403))) (node (node (lf 24740152582149) (lf 15301926966) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 918828887084285996) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 125358553514068) (lf 134154714497172) (lf 134154714497172)) (node (lf 140204310388959) (lf 82472499068936) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1220629) (lf 837753100688637976) (lf 1220629) (lf 1220629)) (node (lf 136352328261784) (lf 1008916274136809524) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862863) (lf 1130525561388253192) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457321) (lf 5903633724897170210836) (lf 3457321) (lf 3457321))) (node (node (lf 8043618172539877081226) (lf 15435874358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 112157300195382) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711983305) (lf 138001058627616) (lf 16711983305) (lf 16711983305)) (node (lf 3539303) (lf 792721501253402656) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630585349) (lf 15033171975) (lf 122058944790596) (lf 4630585349)) (node (lf 1035923583015338118) (lf 139646432870440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 9371900862525073948744) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 16845881406) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 1035937874518523976) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 9150485875051465343020) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1144039664308437082) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 90169080578056) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 442408) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150620029098) (lf 1117009263874179124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457348640) (lf 16845471756) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3473717) (lf 828752501322055700) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 112163071557696) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 15301689398) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176132714901618730) (lf 138001058660388) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424633) (lf 7305676355290286866468) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 17046683659) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 954875276826345512) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 954875278302806092) (lf 7449731143) (lf 7449731143)) (node (lf 17249018041) (lf 1130525565817438282) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695903) (lf 126459139121254) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 981879283881033772) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357961242) (lf 136354743648362) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 7305703361494888349704) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421438472) (lf 105564659515436) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 96111964126363120197550110) (lf 1117019159478976564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 1130493676490096662) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 1071957876316946452) (lf 3375425) (lf 3375425))) (node (node (lf 106113677861009) (lf 136352864600136) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377215173) (lf 7822320309438543102010) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324271) (lf 1103486373450989606) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408255) (lf 882795692824231972) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110511187435657) (lf 125355869397036) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 139653278580776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 9150621000632472748108) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 5534689829625983565832) (lf 2105589) (lf 2105589))) (node (node (lf 792721505079361672) (lf 126454038577176) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 29140480991253) (lf 15301263412) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820749) (lf 1103473177297993736) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 81373255860236) (lf 3277079) (lf 3277079))) (node (node (lf 828750302635262088) (lf 14227767348) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1144019321196232862) (lf 981890277923356726) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007367) (lf 1130494776270176282) (lf 15504007367) (lf 15504007367)) (node (lf 3473749) (lf 101165136805910) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 139652204838996) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 1117018064396681274) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974947) (lf 1130512369530224682) (lf 974947) (lf 974947)) (node (lf 1116976279532273688) (lf 108862791794726) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 7305793452179133595690) (lf 286725)) (node (lf 12013854883) (lf 136354072559706) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 9372062984415078187066) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 1130534359763107882) (lf 679987) (lf 679987))) (node (node (lf 900803498022609030) (lf 123154362794036) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511141) (lf 918828887084269612) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 828743704423596040) (lf 1941693) (lf 1941693))) (node (node (lf 5570224147) (lf 837753097467265048) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 1008908577555300404) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 134702523547656) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 7453223273088327909388) (lf 3277083) (lf 3277083))) (node (node (lf 10404368998033136959498) (lf 868404) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926222913568) (lf 918844280247222326) (lf 175926222913568) (lf 175926222913568)) (node (lf 15503777959) (lf 1130511268944838682) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 6125057707475405668378) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 12886040640) (lf 108863999901766) (lf 1204363)) (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1035953271506518080) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 138002266783818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 136348502523958) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1116987273641377836) (lf 3154468903) (lf 3154468903)) (node (lf 14161600663) (lf 9371981933915436531796) (lf 14161600663) (lf 14161600663)) (node (lf 9445881521099197104318) (lf 6125039683181291503624) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 117108257235091) (lf 8265096191712208519192) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 954875276826345524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 1103472078054785036) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 7010438369321756573716) (lf 3440941) (lf 3440941))) (node (node (lf 6375612447) (lf 109963645616186) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 1035944469373550646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61030211084331) (lf 16845635616) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506539) (lf 1071944679627096096) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 1867911) (lf 15972810840) (lf 9463472261)) (node (lf 22542605918217) (lf 139646432886824) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1008916274808094792) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 16845930564) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1144034160576118874) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 7305658325498614562824) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 14227767336) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559227) (lf 1117012562409111604) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668512) (lf 1130491477332590612) (lf 140752589668512) (lf 140752589668512)) (node (lf 3473719) (lf 7305658332095684329492) (lf 3473719) (lf 3473719))) (node (node (lf 8191210140627843104918) (lf 126456722931776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 136347495776310) (lf 1613893) (lf 1613893)) (node (lf 1639370194860736556) (lf 1130514568150859812) (lf 1639370194860736556) (lf 1639370194860736556)) (node (lf 3187075) (lf 7305703376888051138596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 109960491499560) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 125358553333800) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 8486484170782192386124) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 16846143582) (lf 1007707) (lf 1007707))) (node (node (lf 2214731789) (lf 94568200896536) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 9150593961442522431532) (lf 12953460881) (lf 12953460881)) (node (lf 120410684874907) (lf 138001460928574) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 891813890416492552) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349911) (lf 123156845821996) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691405471) (lf 864793387331960886) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676901) (lf 1130507970141470742) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 111060607123476) (lf 3211591) (lf 3211591))) (node (node (lf 1008894837821472912) (lf 15302492236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 918836585679126586) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718415) (lf 16443031590) (lf 17114718415) (lf 17114718415)) (node (lf 1138695) (lf 7231889380094826070054) (lf 1138695) (lf 1138695))))) (node (node (node (node (lf 286739) (lf 1138740) (lf 7305793455477668479024) (lf 286739)) (node (lf 8338730055520019054755) (lf 15033253984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 7822338327135587500096) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 1130512369932877872) (lf 2007251) (lf 2007251))) (node (node (lf 352267) (lf 136348502523956) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 125355868717100) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 9371927890719907987540) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 8191020976244990836744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 6862963498122637312024) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 981890277923356724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357382577569822) (lf 1103489669972656136) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277089) (lf 792710506137124876) (lf 3277089) (lf 3277089))) (node (node (lf 120407194820755) (lf 12885426230) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389089) (lf 1035937872303685686) (lf 106115691389089) (lf 106115691389089)) (node (lf 16711999717) (lf 137999044771866) (lf 16711999717) (lf 16711999717)) (node (lf 3408225) (lf 6125057710773940551712) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 13691347020) (lf 130854232637528) (lf 1597587)) (node (lf 56628540203047) (lf 3624304680) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 9372062987713613070400) (lf 113813212455107) (lf 113813212455107)) (node (lf 958517) (lf 16845832280) (lf 958517) (lf 958517))) (node (node (lf 112711552835717) (lf 900825487919087680) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 1026922981165056044) (lf 7449468967) (lf 7449468967)) (node (lf 135254830104774) (lf 1026943874973302874) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249067233) (lf 720650713075810312) (lf 17249067233) (lf 17249067233))) (node (node (lf 954846693886673028) (lf 1026943870544117784) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 112157300195380) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 1130496974353940492) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 6125039689778361270292) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 119853881704502) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 1103473179177041956) (lf 61030076801067) (lf 61030076801067)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508168) (lf 102261695397928) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062962225558880396) (lf 9371981927318366765128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023655) (lf 1130514570432561222) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 1117009264881107028) (lf 1302667) (lf 1302667)) (node (lf 26941055115281) (lf 8486457131592242069548) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 1117018066946818144) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 6494019600652427411464) (lf 3416479) (lf 3416479))) (node (node (lf 48930482233367) (lf 15435874344) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 1117015860944044084) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1103486372243030036) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 6494019607249497178132) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293649) (lf 112163608428616) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853827) (lf 8043645209526441345082) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676941) (lf 1130525563267301412) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 891813892295540772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 15301926952) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 1144030862041055272) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1008918473831350348) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 6051162634893771505672) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 105563317338136) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1144039661221429292) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 1130484879457419272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244303) (lf 104462731952136) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 136350985551916) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866543) (lf 1008908577555300406) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029808365607) (lf 16442900502) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457353) (lf 720658409657204758) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 139651667968076) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 9150539925943575281722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958125) (lf 1130525563401519142) (lf 1958125) (lf 1958125)) (node (lf 83571943850008) (lf 7453277330577507614758) (lf 83571943850008) (lf 83571943850008))))) (node (node (node (node (lf 1106053) (lf 1138742) (lf 891809489148756016) (lf 1106053)) (node (lf 29139809902597) (lf 1867882) (lf 29139809902597) (lf 29139809902597)) (node (lf 110514274869385) (lf 8486457142587358347328) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 134701986283568) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 109960223064118) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 1144008871808237612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400518164) (lf 9150593983432754987092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544365527102) (lf 6493929528659879837704) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013756563) (lf 125354526556184) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 918844280247222324) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321423) (lf 16845438984) (lf 15101321423) (lf 15101321423)) (node (lf 3227943) (lf 882782498684698636) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 14630469686) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 1008918473160097846) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999689) (lf 1130494776672829472) (lf 16711999689) (lf 16711999689)) (node (lf 3309923) (lf 6494001599448057430048) (lf 3309923) (lf 3309923)))) (node (node (node (lf 872488965) (lf 14630469639) (lf 1071961172301512766) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 119852807651368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982156300426) (lf 8265096218100487585864) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023543) (lf 1130512370872401982) (lf 2023543) (lf 2023543))) (node (node (lf 918828891648401546) (lf 954873081225707592) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243183) (lf 8043645201829859950636) (lf 12819243183) (lf 12819243183)) (node (lf 135254830006422) (lf 1035953273251348570) (lf 135254830006422) (lf 135254830006422)) (node (lf 17249018049) (lf 7231862342004387381256) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 1143997876692402200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1008922871206674484) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800609) (lf 1130512367516958732) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375413) (lf 6125057704176870785044) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 123152416636982) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261609002) (lf 1103478676735262756) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3252619) (lf 6494019616045590200356) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 125357210992680) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 1130534361642156102) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 1035951068658057312) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 8265123224305089069100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 9372063005305799114848) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 8781415865796572561416) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 11543150636) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956079) (lf 136354743648308) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 134700107235348) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 12349243412) (lf 3244351) (lf 3244351))) (node (node (lf 106113677910169) (lf 15302459464) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 864793390150582330) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438324327) (lf 1103478676869480486) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 1071957877390688292) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605864921497911300) (lf 94567060111404) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 1117015860944044072) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 125358016643148) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 7305541231908302716936) (lf 2105595) (lf 2105595))) (node (node (lf 10805715081) (lf 119856968712216) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 1144008871808679980) (lf 12550824099) (lf 12550824099)) (node (lf 6241869901) (lf 1130491476527284232) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 108860778528776) (lf 3162391) (lf 3162391))) (node (node (lf 828750302635278484) (lf 12885426228) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1144019871287689374) (lf 1116994970222805046) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 13208400242012121219110) (lf 1130534358420930582) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457357) (lf 747680007421476886) (lf 3457357) (lf 3457357))) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 1026943872825819194) (lf 56630151028807) (lf 56630151028807)) (node (lf 2105521) (lf 138001058709546) (lf 2105521) (lf 2105521)) (node (lf 1008889888475185176) (lf 101166210547750) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 12752191550) (lf 1597573)) (node (lf 94569074278532) (lf 136354877866086) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 9371927879724791709760) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 134702926594110) (lf 2056371) (lf 2056371))) (node (node (lf 42334217707533) (lf 15301263371) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719403) (lf 954857684640120876) (lf 3288719403) (lf 3288719403)) (node (lf 1098995421161226388) (lf 1117018066141511764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203773386943) (lf 675614716802023432) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46732801122323) (lf 7822284261949826400280) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 125357747929140) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 1130534357481406472) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 6051207677487115059220) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 868406) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1117004865827602486) (lf 141300197695665) (lf 141300197695665)) (node (lf 2040009) (lf 1130507970812559392) (lf 2040009) (lf 2040009)) (node (lf 3359083) (lf 101165807894560) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 15033491552) (lf 130855037943876) (lf 1409392645)) (node (lf 126455045701766) (lf 102258474139688) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 1026940575230410824) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 138001460691006) (lf 8523800679) (lf 8523800679))) (node (node (lf 647175) (lf 109960223342664) (lf 647175) (lf 647175)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 1035947768177016922) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 738665111585325064) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 12482723880) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 1144030862041055284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457315872) (lf 134699570364428) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522869) (lf 738671708655091732) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 116561118134336) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 136354743648310) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 1103486373316771876) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 17046790270) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 981896874993221672) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 1130534361910591562) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1695919) (lf 136354743771256) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 9150566939844758159404) (lf 12953460911) (lf 12953460911)) (node (lf 104576584816600607743361050) (lf 139653278580842) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 7453277314084833198088) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929301) (lf 109962706092076) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251527134608856825886) (lf 1144040757645852724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 1130494776001740822) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 104463537258516) (lf 3408193) (lf 3408193))) (node (node (lf 123705863905425) (lf 139651399532616) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853765) (lf 8265042167208377647162) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438291535) (lf 1130507971215212582) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441023) (lf 108862657576996) (lf 3441023) (lf 3441023)))) (node (node (node (lf 684626317392527492) (lf 9060139060) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511147) (lf 136347495776296) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728707) (lf 9371981929517390020684) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 5903624711100845686792) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 10201415704) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 126450682740788) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 6051225687487578062860) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 14630469684) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1008911876090232886) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1130496975293464602) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 855766398478565398) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 123159932829786) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 1144039662160953402) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974931) (lf 1130514568553513002) (lf 974931) (lf 974931)) (node (lf 1143997877296545816) (lf 11140792358) (lf 1143997877296545816) (lf 1143997877296545816)))))) (node (node (node (node (node (lf 548869) (lf 11543863340) (lf 882798991359115306) (lf 548869)) (node (lf 15235080355) (lf 139652607492186) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 111830139851395718072385586) (lf 138001058758704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1138699) (lf 123154631229492) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 954857684640104492) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369429) (lf 1026940576035717204) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058959936815292) (lf 7010429355525432049672) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 5570256915) (lf 1116976278524985368) (lf 5570256915) (lf 5570256915)) (node (lf 65425170161703) (lf 125356808290356) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825364451407) (lf 138001058430984) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 738667310608580620) (lf 3178785) (lf 3178785))) (node (node (lf 10404369013426501148682) (lf 16643981364) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691421881) (lf 954873077803057206) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143297191) (lf 1130512368456482842) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 6272631660065350516762) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 13422878792) (lf 13557497930) (lf 1335435)) (node (lf 30239321546787) (lf 94561490010152) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 125357211336768) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007157) (lf 2007224) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121270128132100) (lf 864793387331960843) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228243499) (lf 7084387488397454164012) (lf 4228243499) (lf 4228243499)) (node (lf 16577716423) (lf 1117009263874359380) (lf 16577716423) (lf 16577716423)) (node (lf 9408965512754617893054) (lf 6493974564656153624584) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108257235077) (lf 1026937273474252824) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957843482) (lf 981896874993221684) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17114587343) (lf 1130493675819008012) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 675621313871790100) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 112162668904506) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 116555346772022) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930565173291) (lf 137999447425056) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244397) (lf 6272640672762163413028) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10000343173) (lf 1867787) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 900822184887795752) (lf 26940786663433) (lf 26940786663433)) (node (lf 129756131049668) (lf 9150593976835685220424) (lf 129756131049668) (lf 129756131049668)) (node (lf 2040055) (lf 134703328460868) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 125358553751636) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 8043735273822407524396) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287234073) (lf 9372063002007264231514) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 7453232278088559411208) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 14630469672) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 1144034160575987764) (lf 12685107373) (lf 12685107373)) (node (lf 140752589668512) (lf 1103472078591655956) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522871) (lf 91269397528596) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 12885770304) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 139646433312822) (lf 46734143692867) (lf 46734143692867)) (node (lf 1941733) (lf 16443015204) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 7453277329477995986980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 116557292929064) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 1035944469373550632) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 9150566957436944203852) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 16846274670) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 10200973336) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 1035953270164340780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1126021967331868874) (lf 138002266234954) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 12349145096) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462601) (lf 15302230060) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117051) (lf 918836583665713206) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369543845) (lf 1130511268676403222) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 9932832788) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453079192) (lf 126457528238156) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172896167502018) (lf 9150503897146556252218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114718383) (lf 16845684774) (lf 17114718383) (lf 17114718383)) (node (lf 10201653272) (lf 93469628776486) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 548883) (lf 442375) (lf 107763951239216) (lf 548883)) (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 8043735284817523802176) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219))) (node (node (lf 614411) (lf 102258474139655) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 1035922479140732972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632900) (lf 1026943874570649684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902529118) (lf 5903633718300100444168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 1026915283241369624) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 1008911876090232884) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321435) (lf 1130512367248523272) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 855785093665898508) (lf 3195173) (lf 3195173))) (node (node (lf 120409073901723) (lf 13422362678) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744825) (lf 109958276907062) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023753) (lf 1130525562596212762) (lf 15504023753) (lf 15504023753)) (node (lf 3440993) (lf 6272631663363885400096) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 14228185172) (lf 108864402407486) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 109955995041832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 7822338331533634011208) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 138003608961118) (lf 2040053) (lf 2040053))) (node (node (lf 774698310208405636) (lf 954868683179196480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 837764095804915756) (lf 7449600047) (lf 7449600047)) (node (lf 122059885166742) (lf 8486511200076538052698) (lf 122059885166742) (lf 122059885166742)) (node (lf 17249067201) (lf 6272631650169745866760) (lf 17249067201) (lf 17249067201))) (node (node (lf 116558232961156) (lf 9150593950447406153752) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 1117004865827602484) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051161) (lf 1103478675124649996) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260721) (lf 828750302298767380) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 15302344762) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1144034160575987766) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130494776941264932) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 7453232293481722200100) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 868363) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732491784) (lf 1116994970222805032) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129756131000460) (lf 1117002666804592712) (lf 129756131000460) (lf 129756131000460)) (node (lf 2039929) (lf 16443293766) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 1144030862645379156) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 954857686116761644) (lf 35737416605713) (lf 35737416605713)) (node (lf 52233044189211) (lf 1144039664711090272) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 7231889363602151653384) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 868392) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 1144037459110920244) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 1130507970007253012) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 792714904183635988) (lf 3473723) (lf 3473723))) (node (node (lf 10625612834976808763408) (lf 116561655005256) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747289283) (lf 8265006138411358617658) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 1130534359360454692) (lf 15906676909) (lf 15906676909)) (node (lf 3441021) (lf 909828290805055524) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40134926082057) (lf 15301959720) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 119853881704488) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 9150593979034708475980) (lf 6107603027) (lf 6107603027)) (node (lf 1007725) (lf 6272523563778688778248) (lf 1007725) (lf 1007725))) (node (node (lf 9731940489) (lf 109961363914776) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 1035922479409578028) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956382669815962) (lf 1103464381204840456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 855758701897170952) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349897) (lf 139649520484396) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551866527) (lf 125356808290358) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029808136231) (lf 16845553686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 6272631657866327261206) (lf 3195211) (lf 3195211))) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 8486484160886587736122) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105583) (lf 1130534359494672422) (lf 2105583) (lf 2105583)) (node (lf 837753102634795032) (lf 792724799788285990) (lf 837753102634795032) (lf 837753102634795032))))) (node (node (node (node (lf 1138821) (lf 12482723847) (lf 11811881008) (lf 1138821)) (node (lf 10773096719422698307588) (lf 16644866168) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512009) (lf 9150539929242110165056) (lf 13490512009) (lf 13490512009)) (node (lf 2023603) (lf 138000521166896) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 116557292929078) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 837764092583657516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 9371954912317672259668) (lf 117112149942421) (lf 117112149942421)) (node (lf 115457101795695841518534718) (lf 828744803935240200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14161240211) (lf 83569997692952) (lf 14161240211) (lf 14161240211)) (node (lf 16644513944) (lf 954873077803057204) (lf 16644513944) (lf 16644513944)) (node (lf 17114603743) (lf 134699301928968) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 108861046964236) (lf 3260711) (lf 3260711))) (node (node (lf 981886983952621706) (lf 15033172022) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171361) (lf 125358016397366) (lf 106115557171361) (lf 106115557171361)) (node (lf 2040037) (lf 1130496975696117792) (lf 2040037) (lf 2040037)) (node (lf 3359079) (lf 828753601639006240) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 14630469643) (lf 108864805060676) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 123151745187880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 954873079279550536) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523817079) (lf 1130514569895690302) (lf 8523817079) (lf 8523817079))) (node (node (lf 918828891447050372) (lf 1008916276754251848) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468655) (lf 7822320301741961707564) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568218308758) (lf 125358956167258) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105569) (lf 7305649318299359805448) (lf 2105569) (lf 2105569))) (node (node (lf 10256524826167014998022) (lf 11543085096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 125358553333812) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348696) (lf 1130514566540247052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391797) (lf 6272631656766815633428) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1117015860944044086) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261412394) (lf 1130500274499485732) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375481) (lf 828755800930730020) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1116998268757737512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1026937276963913804) (lf 7449731147) (lf 7449731147)) (node (lf 206716307144792) (lf 16845979722) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695879) (lf 1117015861950873696) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681310224) (lf 1026940573351362604) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 50033349713947) (lf 1117019166726881382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 828759097586614280) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 11543167020) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148527) (lf 139653278580788) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 1130488178931875862) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 101165002588180) (lf 3277119) (lf 3277119))) (node (node (lf 123705863954585) (lf 126457259802696) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840344261) (lf 9150449853951027707962) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076833871) (lf 1130500274633703462) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 7305793448880598712356) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605869320014209030) (lf 900814492534374444) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 126459138850856) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 1117018065604640844) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 76974940848136) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 123155503644696) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 109955995058228) (lf 12550824083) (lf 12550824083)) (node (lf 6510321749) (lf 1103472077786349576) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 9127526408) (lf 3211543) (lf 3211543))) (node (node (lf 828746454143238280) (lf 13422362676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371810785588751483038) (lf 1144016568389681206) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012120989734) (lf 1130491477735243802) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490125) (lf 96767089967126) (lf 3490125) (lf 3490125))) (node (node (lf 3422871587) (lf 14227947604) (lf 3422871587) (lf 3422871587)) (node (lf 12027628456416746422278) (lf 9150593969139103825978) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 140753462198448) (lf 1130507971483648042) (lf 140753462198448) (lf 140753462198448)) (node (lf 125354527219736) (lf 107763280150566) (lf 125354527219736) (lf 125354527219736))))) (node (node (node (node (lf 1204359) (lf 12885426183) (lf 104465953390654) (lf 1204359)) (node (lf 125355869642914) (lf 139653412798566) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829174317131) (lf 1026943873228472384) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 138001461477438) (lf 1859795) (lf 1859795))) (node (node (lf 42334217674757) (lf 126452897726518) (lf 42334217674757) (lf 42334217674757)) (node (lf 3288719399) (lf 981879282806997036) (lf 3288719399) (lf 3288719399)) (node (lf 134154714382484) (lf 1144039663905783892) (lf 134154714382484) (lf 134154714382484)) (node (lf 9445881521099734106334) (lf 6051225685288554807304) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46732801155093) (lf 7822320290746845429784) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 1035937872303685684) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070927) (lf 1130485979237498892) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 6124994653782087483412) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 16643981366) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 1144026463994478646) (lf 141300197630113) (lf 141300197630113)) (node (lf 136354878750920) (lf 1130512368859136032) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391851) (lf 107762877497376) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 15033171979) (lf 8781650085962545086532) (lf 2483134469)) (node (lf 126455515504774) (lf 15301263400) (lf 126455515504774) (lf 126455515504774)) (node (lf 12249124504285601153092) (lf 9150566955237920948296) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523800631) (lf 1130525565012131902) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 8265060173910305767468) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 9150621008329054142554) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 8191093033839028895752) (lf 3187075) (lf 3187075))) (node (node (lf 10671562903) (lf 12885426216) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150619963546) (lf 1008926169741606964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401323098144) (lf 1130525561656688652) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3359031) (lf 8191093040436098662420) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 139653278580790) (lf 15235342531) (lf 15235342531)) (node (lf 7315742797) (lf 1130507971080994852) (lf 7315742797) (lf 7315742797)) (node (lf 3473785) (lf 765702102512386084) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 9060122664) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 125358016397352) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 9371900864724097204300) (lf 13893198023) (lf 13893198023)) (node (lf 2056315) (lf 2007128) (lf 2056315) (lf 2056315))) (node (node (lf 7600842271574581133446) (lf 136354743804024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 1026943871886295084) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 1144050660095803512) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 96766150443016) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 112161729380396) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251527134608588390430) (lf 136347495776308) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1035953273856082082) (lf 1130496975025029142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 855765298966937620) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454617) (lf 116561923440716) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377247941) (lf 8486403096093294919738) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438291503) (lf 1130511269750145062) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473791) (lf 891802892078989348) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7379382255801213173892) (lf 109960223064116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 1144050653250650152) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 1117004865827848268) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 6051198663690790535176) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 7113982004) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034767) (lf 1130496974085505032) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522841) (lf 6272631652368769122316) (lf 3522841) (lf 3522841))) (node (node (lf 50031738740763) (lf 15033172020) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 125357210992694) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911047) (lf 1130500273828397082) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 108861718052886) (lf 3539285) (lf 3539285))) (node (node (lf 12013838499) (lf 15302606938) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 1035930175990972474) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 16845717546) (lf 974899) (lf 974899)) (node (lf 1105960) (lf 1071947978161979430) (lf 1105960) (lf 1105960)))))))
set_option maxRecDepth 524288 in
private def p32690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c3a451c386a62dca8e0c2ed05f946fe71b84571c814346049866d04ca098c01580d921a11b363668672a37b06c487550e78372439a8ddc0930cd619b48db51b9812619ac33680371a9e46de0858198a36b0bc41ac8324a36703c489c47d78fb21f5c86251b18c520bb486551af9afa16bc6c451ad81ea058c03e5065a0ca33ca8d5c29d053e374a8d4c4690a55460e22c84552305469e334866d037e0dea8d2c1bb06f544d60779134a1c3031c06690e0a30318b48c05197a32e0b0c334866d06f60b0c30886690c36036c0df81c3234717ac8d0c57f096d467e03181bf0281467633485eb08a20b52892c2c3053e0174334912508a217ac2b5908b22b1466e33b85f6a3030bb48c0519980ba1bbc38b80c10bba08da8cbc2c52291463e12b80c122221c728b9d18f22e634b28cac0ef00f9464e3358dfd211e37ea35fc05d0546030437486bf0e5219b4334837306fa0b5a8c8c243048e33e28c7c27304da36ca8c6c16700f9462e38591898f6a1b6a8b8c05d048e45c28c3c05b026d4616335845708b6460e6f1908f1bc11b1602d86c4a3030bf485a8324a2ff1f643a4517d876a113a8bdc0db06f545e6335908f1ca145de07680eb19e945d631682fd2176194a8b9c26b1a4d05a60238168a2e300dc038516f8cda19a40da837aa2db378c2b78e4c8dc31f1c37050e3a1c60b4a82ec66b1af636242b7908f1b0d1b56303867320ba1eba349c6d50d2545ae31486d5218945a672884a91cc9459e3e3871ca2cb067c06080a322c71ba43e286dea26b024489a516188ae116c726515f8d960b4a8aec05d00be37828adc1ed04cd45660fa8230a2af15bc8aac3af07fd454e335845708b6383c8478e0ca2a316bc1d784d50855439e04990e6a29f423c729514d9b0e423c6c4514b80e2000c09a51498cee19d42fb5147a1d636028a2c04700f91cc639880c08de31bc406051438f6a1be2398c6f90f6a1bb2378c6ef20fa04d2362c0c10dda1b1437c813a85ab030437882d50d971b2c39851418b5e35aa89fc08b011a35f289ec0eb1a2944ee2ea8a8ea273024487051378f8a1bd289ac045015d441e02d9106a2670afc898c065047144be3d48704a25b15ac1ff512b8cda19a41c58372a253059c259512785760dea892c29f00ba19b433490e522470df41b950f7a1ee1c4a890c6bf0dea04da88fc7c50e254476336866906f5446e030807ca2331f1c38051178cf219dc33682950532025415d9112a22b0a64889c1fd04cd44463e386eaa21f06d43368669056a0e441bb510d8e0e0742881c10300b6440a885c37b056a0eaa884c0c705cd441e08191058182440e37691018d8a1be409b50ff809e02ba87ec109028143ee37d87a90e2d43e609a80710dea43de3e286d68de71f1c37950f58cda088e04a8222a0ef025c83b50f3a11e12da878c7db21df1f343cf50ed8e32030436586f0a1cf19b433590e684470aec131421f843e006c11150eb8cda19ac0cbc093032d43a60fa822ea1cf04440cd50e585a2438e06087290f8a1ba2870c04d015d437e335845908aa437672a908f1cb9436e336866921b3031c064837a8107018404150d78c6e1a4482a8650a1ab0074017821ca1a718f434886d58fae1b543e4c7c90ce54346336866b219f024c0cd50578c6e415a1bac61b0c22101423284b086e70dd406c8372a19b1aac2f186a08e8f18cc1ea84988da71b4c3a350cb864a43263a486d50f6e194a85ad0b50e911b46319865c840f081410386248cab12443be86550da21f02863c6390ca1431631b90b8a15b42b43a450bb8f721cde3e687368d9f1eec367875f070114ee339853b21761f2a3adc6d50eb5430e31f8692a183072c1c150bf87060c2c85ec75b0e7f1f6439f50bb8f9a1e3285cc6610d251ce639c83830d9e1d7a85bc7d7216b1f6439a50b385fe41e633990790e7142c6175822b06111ece3d98606a15f19a432186a08f031e04856c7d90f6d42ae3678743061542a6336833d067e0bd413050a78f7a1ce216ec2e505ba037a852c02b005a157a851c20b057a0982850c2b904c1427e2e683df088d427629b909b8f761ef43c750998c7e0d4c1845097803200b41f44f159e2a09cc80841ff83fe07f48435095867a421c04a81fd05760982849c3670679424603080f700f9423e04b845f077610e2846c15d021204a2845c2d321131c4c3e28728868319b41a38340a10f19b41a050858cd21abc841c3490d0d420606580db03c941fe033864d080905a603080f502d201fa83ec7a90df5160e202857b0b06189283dc0d101ae00c283cc7bd0f9d08060ff82010c4912be32684af00ce117c202507788c210e283ac46901bd41ce309861f096141c607a806102de01f20f5c0c501a607a20f3c1eb018e079a837c62f0c861972836c0d903d141ae334866d180541a603080f70101419e0308419010112d625a8615095d419668884d51a35418e0db81e303ca1aec34350498ce60e043e587cd0eb91b363e786cf0e721f2c36687b92091418627a8665084616fc26c905f8ce61e0482ec7d90f91416e15e82628b6f19942df84230b6d416630d860d0ba21a1a82bc6530d2241563db90538fb21f5a828c1170329413e31484c50cad4136314863b0ca9412e23b84790061412632a85ff05f9411e33382f1069e0c8a120c20305720902328c6290ca1) (ReplayFast.packedGroup 6 0x6c4873819d019a19ac33690c905562914865814b239d43e606c80cd0cda43a411790d1a2b6365a522c0591a8a1e2c38c822f001a001487c400b81fa06c40de819d01b2033402c866d21a243241558a45001636a40a58d450f161c64874822f22b6380a6a2c0590dba1bf48a54a45a1a2432415580fd0362067406c805901d2038c69191bb23d635146cb814701fe43a487d81348017434486482ab01fa067406d80d900b219a452287a90dde1c5c1178235001615ac06085eb21bf117486f4a45a1a2432407e8669240e29140d8920aa19303f40dd81b1033a01648dc8d9d01d2052c8648070a1a305f40cd81bb048a43448e692031b7d473606c90d10362091490680fd02fa066c0de819d01b601648e6808d03ea47dc3d492090b5e484c90882871b9948260d892072411485633586690cda2ebc1a88b6aa42701640d88245241a05f40cd80d901b606740de80fd239a47dc3d481f5011a033433586770b5e48444538e5aa4230aac07e81b1033a0164335845d01821bb43da8715046e15bc903920f9b42423c6cf52078df6067402c814b027147369078dc8a1a306c4122920d06fa481c8e6920f1b660b84868520fa31637fa6c9cd972316364a906c0e91b49473615580fd02fa066c0d881bd033a036c06c805923ee1ea437d875706be47346d4920b8d1a48262f88daaa39b067406680590cd619b40a591cca40f03f40be819b036206f40dd819d01b6036406680590cd619b46ce8dbf01d2052c8c58df723ee1ea437d91cda39a04d207ec1bb01fa48161828e3aa407462c6fb80db01b203343358677050e17c472085af1c6e229e21a917d087103f60d881bb21ce016433c86690cea19b46ac8d6501d20aac07e83a723f2091c1bf9201114e0d644585201a1ce06c46ac81bb1aca0dfc0de8d7323fa06748dbc0c103331ba43e2872905ad03f687381b1019a19ac33680fd219646da07ed0e71a86347c01a81bd1ae647f40dd8d65055606c46ac80e9033a016406c91ff01821bac3e386c10dd21f1436b86df02fa066c066866b0cda01c411380a38332439c06d80cd0cd600b407e8439002635ac21080a29a87439c0de8d7323fa06ec6b282ab03623564074819d00b203648ff80c10dd21f1436b91bb1a8600dc0a88071048a35c46ad51ff811a02246af91eb1a3d47f6335845508b235ac8478d68a3af475c13351fb88aa03028fcce0b060a35828fbc2a503ea023433486ef0e2e030411b856b0bae17ac86f8e6aa34b19a433682b5234947d68a18702a3e741ac5ea51118026030488886c09b6f19b46db8df322270254889518b83fa462a8f8c4391c1d47be0fe8294a3db17c46eb51e78212467a14dc29b23d6374c15491e6a3d70244336827f04c547a68c291e78be237ba8b1d16301814796027828103fa08728f1c39b063546f607491bd1b29478604a8d18a3bf353c1c2518b8cda025413d8264a197051c8654935a316073a48bc935122d4776081814b234d476e1908182a3b3040c09a51d7805606628eac08d04a91e0e3148782a3a70b2c1c251d186a20e0268cc66d1a3146de8db8d42a39f46dc6a251cd81fa06628e5c7db0e971f343a551a780b203a40d081cf026a451e8a1870aa28b1ea439050cb82a23562864c6d70f8a1bd409c46e78f161b9a703c1b703d1369e6bc828781e60a1c1734d71812203cc14390fe9a9f1eec3af4d1984060ae41334ce5930a30ae47e811f13ed2f1615982389777194c5c0c6730f721f343e54b598e761c6e3d6871a85e7161425b419b933a066c17983590cd2288a57fc6110c3612b249ac9351ab2055c6784935829e053467a49179ae2369c0a58d188e93031c06991448cab18a423784c309e619520cdc19b05e719b44d9419b8e92066c179891717020e2c49a82c3229124d633486110cda186c8d3837b038612c248bc7491b0206ec8a347499c3e0bcc57f8ce52392066c1798b810cd22f1c32f82ed064a1d243ec87350f6e0bfc3c18bc5061e245c0a48e3c8f0718dc329475b8a9214aa305c7cd0f050bce30582f30cbe1d6c3a042f385e218fc32f830b02660bcc86187db0eb71f343a591b48c170bc432f86690c163384314863b2195182e178866916c218b40cd86691856253c32f866d064a1d243ec87350c16387c6c081bb06f60afc15a8b611bb2381c12182fc8c17182c334861b061e2d8449a82ff0236047c24d8ca88337197c334866d06fa0dcc8e48ce50266066c17883250e921d4c3ec87630f6e1f8c5dd8d4f0eb6165c66e475b8cbe0bc4192874d0f7a1d0c3a487d90e6a33944a7875b2132090c11582fd0b222d626a7c65f0cd2338417990c2977718ec32948a38c2207e630d84b0833719b4334837d06e6387c6c18093239204cc33581f9122e0bcc71f81bd033600640858d4f028a051c6ce90711a150bce308861b239907e63348bc71146253c336837d06e6472409986110cbe186c0a18bbb178a4324192832703f20bcc8e587610ec61f8c86291cd89fa12c28e5c05b07020e0c16582c90342095c09a91430e3d43263348bc70c6e19b41be837319ca43225ddc59717751eee3de87baa393360c8738d648ef31f343bc51c58c5a0bb417f51c384ce37da835c37d0cda47148e1906aa38f017433690e9045e456c6be51c58cd247141a78359185547163348bc706a22e023add1b50702)) (q (ReplayFast.packedGroup 6 0x117435f4daf848e366c8958d988e5f000c39781d31b1b06dc0e18d9c9a53101420380748f631f343d8860696f719a43368372922f43e438cc7190f161bf409d48a79c7e45bc6d4472f86fa0014001800b05a21bd438b8e648dcf022c15580d9019a016433683211c06099c13191eb03da09a469f822f01c600d405086e70e311c5e0458305055604cc0ce80c701b2016403481b7122e476437d87a90e2e1c8487c8247048a36646c982e703ea0c8413482548deb363c0db8d7685ab0d444d042d189fa074e09988a2800b000c099800b01b219ac308861b1af636548b781b71bba37b40e98005046719ac334866d242a0d3c1a98bf283a7000c6ca81b71bda432406c916f1bba002c6bd808b033a036c06680590cd619b40e98dd304ce098c01782690872378c26a822905c2375c07582a105a908a633586690cda2dec60e83591799074e0018d95036e37b406c813322de37740058d7b0cd61844336861b0642074c0028bcc83a703640018d9522de377415381b71bda43240e98dd7073637620e9c00b1af6022c0ce80c7019a016407582d504d209b41358d2921fe36ba002c4d521e6378a001c23305a2000c002912b1bb1001616881c301b6036433491490bd604cc308861b2341000e0e1814b01d2002c0ce80db019a016433580050e5e074c385870d0f6a1ea436186db0df21bbc0018071048e08a41138d7f1c32022c08180c1002611541d691f08007052c0ce8059000604da0e9c72f01d2074c37a87c50e52229c709829f05ad229e1238e1283a70674074814b03a6070c0058059114e363c2998d8c914f067408181368e5f070c0a580e90016067402c912b1b0238bc081872f1b764484372472f80163604045814b01d2067402c918b1bea440c15280c108aa11648bc8e24800b002c0ce8da723ba35fc6c0838b00091b9602c8245007201c2168c2d10466052c372800b1b151b9608191a685a348141688ddc86af462439642d18dca34a40058d7b0466052c074819d01b2033402c866d039e0a6c386835706421ea46e9872f04ce098c8f581fd04d2375c6d7824905a11b960058d7b011608cc0a580e9033a036406680590cda073c14d870d06421ea46e986e5114e098a14dc10301164402119c6690cda0df41198373240a0a6a890d1210dad454e06c80cd0cda07b40fa91c285370df4336866904660dcc6ee834f06a60a6a880c1831a8b4404381429b8cd219b44db423386fa052c074800b033a031c06c8059000a35ec04591d90dea1bec3e287a90dbe1b5c3778233018235146d7803900e209246eb82e7053609a46e7c0a11a51351607480c7019a01646a28071006600d46948d71015e375c14091aa9a8b002c6bd808b06fa03a406380d90592375c6b882e71a52229e1348287806a0282119d0c91bda070c6ee837f23d2375a002c00b033a036c066866b0cee0a1c6d380051afe066c1198d79231617c46c888a7235d08ce0a580e90016067406d80d900b219a412281ef148a3514156878b1b221c641194005833a369c143814b01d2016404591d90dea1bec3e287a90dae1bbc38b80051a62454c01a824500e1369e0a580e9048e0a7c522400580b2052c0ce91d90df61ea438b86f50f8a1b5c36f828701d2036c06c86691b4e373c5228071055a001401c8db3046708cc8adc56b0bd5373e07480c701b2016412282e704d2456c6e782ad0be236ca8adc08b01b2033433681ed000a099c0508d2c9b9f1bbc045819d01821c5c06d80d90cd208dc2b585eb1b66175c8cc8a229b6738148c58dce9b4f01640a5819d23b21bec3d487210e2e1bbc04580e901b6031c06c866903ea0a9406082370ad60b9c2f5826904ae09548fb85d70642070c7204287829603a40ce80c701b201646d3808b23b21bd437d87c50f521b5c37787170e42456c123824522a647ac173828704d236cc0fa82a50be2095c06082370bae373a8a9c19d01b603643348db703ea0a94060823722a615ac2f58e1aa2b7052c074819d01b6036402c8669148a01c414f82a5055a001401c8db7046647ac2b585eb1c09369e0a580e90016067406c8da7148a0a7c1528d7f23d635f26d3c00b01b2091c1228da71afd452e153829d1c1543a606d80d90cd2114c22b8e531cd60bce2c385ea80170bcc0de800b1bda4784701817d0336036c06c80d3019a19ac11c802f01fa10e473590cb8b5e396a179c00b01b20334335866d05e6432c8eb8dd2a197002c86481bb1bba46f40be819b033a036c06c80590cd2023415380c10dda1ed43b390cb1bc616bc6f785eb0ad645542bf8de0a197002c86480db019a0164335908f087237841d683b507ee102c6ef50c98cd6460a6acc2af1c09350e1bf82d685e706f487380d901a6184430d82f3047d347e20583f8912715ac11d40fd81b6036433480a38b0217aa005c17d033606c40de81bb21ce067406c80cd00b219ac33680fd001635646b28d7301d20aac8fe889323fe350c0608d1f0dd21bac37680350f8a1f1c3da86df0d821c5486482451ab6462c6af81f50145432606c80cd0cda43a4117915b1abd224e87381bb0016359415581b11ab203a407e80590cf219d41d38d61048e0dfc4499200801706c4034800b219203a48bb8d98a193002c07e817d033606c40de819d01b6036402c90c9048e09146cc8db723ee1ea490350c981fa) (ReplayFast.packedGroup 6 0xed47194d999ab2358a286c68d0a19347e00180350016478489f8917033a016455380c11a3e363a6c9c1b71479363e48b80350006002c06d80d901a603343358c1d0872224c1da8d849a3f000c8f08dff0016000c8f0913f122e067402c8035154e030437587c70e020c840c1800f1a3e35ee2068e609ab301640a581369a53162c1104d1f8016000c8f0913f122e067402c8035154e030437687b50ece036406983f90ad608fa673c37d05cd307600191e100162dee0cd91af1b2110ae2d7842a8537002c00191e11afa067402c81c11abe052c8ec829b069e073a553c2a71ab128f61f986110c3612da449c6ed0f6a1d9c1d6802f00b2102c44983f8922f00d4458c45b1ccd229e8958d6285e719a4179472f854e0c8400780110312109c12c46e782960a6a11cc02f04710d8622b866b0dce11741b047178206060a1b0c45b036e0d82389d08f1cb50d7e8b08e5508a639721adce3f03823592181c6e9018106661bf8321154d03f68a4803581fa000a002d14b054237da001cde701b200d41ad81b3000a033402c866d000606646d480e90e2617c470c837f1b5e07b40fa82671c05066618180db01b219a401a85eb0ad60d6c0d9800b033a033402c866b0cda1c4c0cc8d7701d20d7c38b8267005e07b421c8235011e362238bd13f1afa07d411a435f8cd6115422c914c83330d6c0d98da501d2022c3898003060600d40ce80590be21c5c1af80c106fe066238bc0db01b219a42f580cd0cda115422c871706fe36bc0f681f504ce464a38bc57f1c191c4e123835f806a17c470940038606036c06c8669006a17ac2b5835b036606fc0028003033a01648e48d9d22a638fc04580e90e2608d4123835e8e2719ac22a84591c6e423c71a4303806a0d6c0df830305560a7c1afc5f11c150c0e01a835b037e377415091ec806b0d6c0df803503a7074c15682af1bb9074e6f782ab1c8100d6733835f06b606fc002800b0cd600d46f68e3f1b1e074c70183210606115c22d8361a29e396a181c1d31c0607d40058d8f0116067406d80cd00b219ac06086eb0dda1f1c3da871d0ece09642d78e5b211e10e472983ad076a15bc68f8e4883a7002c6c7808b033a036c06c80d3019a0164335866d04ce00bc0f681fd0872373472d82450072115c11a80c10ad615bc3748e530f8a1c4a01ac35f06b606cc0df819d00b219e433586690cea117401a83a703a60d8404580c10dda1ed43b383030e2e36546ee8de31bae1a34397471781b21c5c12382451b6d1cbe1bf84d518391c5e22e819d00b2022c06086e90f8a1ca433a8679037e06cc1d388a70d1a1c5c3978da109aa08ca453c0d9019a19b46fb8e0b04c61d5613482d28e2f1a34397837f0e2e08ca397c08b08ba19ac3348c1d1b761c5e26a8e0e86c319d433c835b037e06cc1d3845d001606743348d7b1b0635dc6bf868d048e0dfc4588dba83a70d6c0df81b3006a1174005819d011a074c6bd8d831aee35fc123837f1b7500d622e835f0016067406d80cd00b219ac1b0819b1af600d489f8d7d235e03042d7908f08721bb482e8d87075a0ed43da8d850ece347a01ac00b033a036c06c80d3019a0164336826723d6462c01781ed1a4235e40448035048a030411a86e90ad615bc3e28d870e271b5c694436188ba0d7c0ce80590116030437687b50ece074c18186ef0f521e2437487c50dbe0d6c0df80d9019a19b4389868d06c213546fe826323d609a41438d368e27022c06c80cd0cda37dc13191eb04d20a1c6994361833a1432183c66b0cd237dc6fe868d09aa3302181c0db01b2033402c866b0cda107421c802f075a0ed41338df91ba60c1c8c941d388ba0d7c0ce80590116030437787a90eae1bac3e3876f0e020d6c0df866b0c3218440e9908f0b120c0a183c56f1a3d0c0e1ad81bf08ba067402c808b01821bac3e387010ede1bbc3d4875703a619a43368e3b0d1a0c8460091790ade379a0e9c08b08ba06741818e3709aa16bc0e943038cd6197c334866d0d1a0c845f983611806135426984cf0b5a16946f18ce7060e0c0c36a46f58b5e2fc21afc35b036648321adc005114508d6876823083a710ac0078184800b000c0e08d6e8007000c002872f114e08d40e942d1833a1c620e9c30503a60d6c09986f505a20d7a37ac19d060a0aac0e9835b020601640db89168dcf19ac22b845b241d0d7e1a6800b0cda07147178e1907361b9c5b242358006001439788a7060a074c1ad82ab00b20b14075823505a21bd41af8e6a8deb0c140e9835b069a19e433a81b7074e1c5a1afc08b055619b41af8e03064228f21afc19d01b60364066866b0cda099c131802f04d210e487284571cb508d606d80d90cd217ac2b58b7b04690d6e155800b033a036406686f5238e1c4c38a87c50f6a1ca43aa835f0d1a36442f88d7f01d60b5a0e9c00b1b16091412383050556067406d80d900b219a4336808b03a636649068d9303ea0c845bb835b0eaa1d5c3da87a90e2a466411b915b1b55074e0db81d2914f229c71d4dbb855a016407591b69b5f0a7c06d80d90cd217ac2b5823116f7422416b48a781b2000c6c688a70e5e00148b78daf16f636ec14f82a51b32365c864c2e121e936ee0058d770116067406d80d9019a0164334866d1b360e2c6cc80eb1b7636ac2f5856b05ae1cb43da8715046245648684dbb9b32))) (q (q (ReplayFast.packedGroup 6 0xe46e780590ade091411a42878dd21f1436f808b050e349a69bc2af011606a402c80c10dda1ed43b38dfd1ba636446fd84a91a6d364602c9156983b060460e8e669b1f10347344d8d8dda1ed438a86e90f8a1b5c70280951a3237bc1a681d3000601643368db3056209140f786e504ce08bc0a1802100560c140a08d74983b19a42348c1d1ae70b040514c1d88d206a42f88ce7183a359c2548d1f1ba638046f98d5f029e091c522c3051489359e7288d5988a6395a673c2a10556375a60ec5f108d206a404580590cd2030437687b50ece1c5460e8d591bf6339c15e915a9ab311a40d4808b0952347c6e98d378d8a357a68fc669057a15fc2f54ce780b219b46f08dfb1c1a025415e8267048e07b41184c1d8cd211a402c8e57075e0ffc1fb856b081a17ac15e8e008d8b040c18286c4830306047324c019bda39ac30c86110cda394c553c589122f15bc5ff48a3856247aa3b7c0030cd219b4893476984b200340c147578ade0ffa38bd12b1c511c1e01c80748a17443c6d241818a160602373c0f3089d142e335908f15fd10ae02c8def1caa386c72582470076102c03a429b9cba186430886690cda16248b68c008473102c722419d9a6e0a540ccc26d0331060626a8e5681fb0b0c1bd4035858638ea005c66d012a0af4133802f0cd6118c21c4003800606dc0d988a280074834001800b01b603643358769006a361c84782f3183900d63b4800b0006478489f819d01b6036402c8181006a06cc0da81b70e0e347c06086eb0f8e1c040c2829b1b2500d60c087690016000c8f0913f033a036c06c80590cd619a433680350386070438380fd19ce423c11c829b0e021f1c37580c11a8a46fc1908bf317e21b9c2ec8daa853706140c381030642359211cc0d901b6000c3b481c30e0e002c8f0913f033a01643ab829b018103f606c80db000600d41798ce6806b000c8f08239006a036406d87690e0e399c15480fd225637d211cc035000603f43b48d1f0302002c8f0913f033a01640608239225606fc733800b0006478489f819d00b2030437587c70ede0604335850b0e2e423c48b800f020610ac6b549179b36002c00191e1227e067402c80c10dda1ed437c8d988e2f1da4711450b800647846fa42398dd61f1c3b78701227e06743358187030a003c11c83211c6a3904847842b1c6d08e637787a90f1237dc6cb8e031c0a1a3428585331c0106063b4800b0006478489f819d01b6036406980cd00b219ac0c081b3036a06dc45387071126347c19080c10dd61f1c3808239211e1c5c1b0cd7309aa35aa1aece6b09aa245a11cc66b1ca613547268239087106063b48003033a036c06c866b06ba070c0e0870703022a9c673908f05e646fc1908d450dce0d826a2cd7508ae35aa373c0590dcd339e0e081c30ed2002c00191e1227e067402c8d9f1ad2339c081814b1a892a9e8f08dfb05e61d5a383c707054e0aa471a82f31c811c1e8f08df71bf60bcc553418186ba07040e187690016000c8f0913f033a036c06c80590cd6030437587c70e021c74673908f05e60a6c0c08183001a040c12c91411ae906061ae829b0dda1ed437c81c309fa06740c083211c92367214dc6ed0f6a1be437487c50e0e070c00191e11bee0a6c6cb4ce79ad237ec71a810323b50d861b08daa8eaf464c22b8e0486bb1da4005800323c244fc0ce80590cd219b44498d1f06ba07143ab8e670552030437487c50e0e339c6b98d671b51339e00191e10ed2224c005835d0eae399c1548d1f227e067433584d51ab2423c6d08ce71ad535663b4800b0006478489f819d1b3e35a4673c14b220d1d5e07e800300160714895876901b603641798e2286bb000c3b48d1f23c2224c005913f033a016433581bf114e0c8415380c10dd61f1c380871d006a060c006825504b209a41ae8e531cd6423c865435d8016000c8f0913f033a016406086ef0f521d5c3b480fd018e036426a89170d1a339c1ae4d1f81b603643358a3d21be394c8748712947b0bcc72849178cd64372453c66b1c6a38fc84784d51c6d224e8c984d51c051da6005800323c244fc0ce8059006a245c3b48d911afa363c15480c08ed3347c01a800323c219ac3368d59114e1da45f88893038637dc7208db70b5e38da449cdbb14791da66ac88a71b76347c0ce80590ed2070c6c686e71ac91da66ac8dbb122e00d4005800323c244fc0ce80591cce224c06082a90ed2364e0818d5e9127224c6accdbb1b25229e6dd8d1f122e00d4005800323c244fc0ce805920ba229c0608d591479229e6dd8d1f01fa002c00191e1227e067437587c70e02061408188a71ac941766dd8d1f122e00d4005800323c244fc0ce80590302417406087691ab3070c6fb82a91c811da600191e1033a036c06680590cd6399c1548d971abe380c26a8d591bfa1bec21c87a9075a0ed43b483f7081637e282ecd1f033a1bb43da86f9112613f40e18d8d1c9335641ad48938dd21f143838dbb01fa002c0ce86690cda07148958d9b1126359e0a59123039d224e6dd89170006036c06c80d3019a19ac6b984d51ad610e444983b51acd36ee68f8917006a002c00191e1227e067402c8133037e0d6c6fb8e410552030437587c70ede36dc8a88e369b6f002c00191e1227e245c0ce80591a3e00d47208df70552030406d80d901a6033433584391126) (ReplayFast.packedGroup 6 0x46fa1ffce67006a0fee0078e3a81fb074c07e42af8cd619a42958675221e152207ec0070302003c04580591c6a12a46b28e3d0206069c0a79104806b000c334866d01f9001e0348a4d000e1d5c8a44007949a4524526866b00d20ffc0038453006a102c157809708720ed4722403580d22934007803507fe000c02c86690cda17ac2b58e3b1bce384c5238377048e0fec1be873287ff379c14f8e12800f2934334800300d2003c02c866d000e103471e82c306ee17ac1be856b148e379c70983ff048e1cce3b582d70eb21cca523c3ad075e1e7c72b4007949a01a40458059148e030437486ed0f8a1ed436b876707ee0eb400383af0f3e01d470782471bc5291e007817f1c2600d4334866d0bd6164c52382471bcd293633581810cd2000c034852b001e246c5264a518cd219b40cf837b1b39293633a85489237443c71d423988b60fcc02c8239075a0ebc3cf916d055e0ff23cfc66b0dcf025c21c423988b601641fb83ff081a15bc6f54069830211a433a86770bee000c33480dd0cda003c71d8377071638a2007c1810006003c07080eb01c6384c05d83211a760244034806d0dce45e411c4769860a0a1e2d78b72847313f43368e570d8a379c18285f116e616bc733406d88ca3942034c00f01c634ec04880eb1c2602ec19080e1000601a433586190c2219b41f9806d0dce17c41438e670b1210d46f384450ade08e420d8bde8dcf019415980de80db0604230806c850f17c4008ce571cce16bc00840bb9a76228c6ff406d801e038c07580bb030201641328e571c2634ec1d788a31bfe0c842d782590f8e1d941fb866d00da293212cc7010e3a0a1a008c3f30c3218443368aa71bcd003e007917904b20604334800f08c2004422d8e671ae61af604b866b08c210e41da83ad005a008c2f8808b000601646f38e131c8a07d4123803b081601d436b87c50d7a004c08081031aa635bc0a081611c5115c604b866b08720ed401184350cee0acc37380de84b3003c04b866b0302118421c83b5075a0044153808b0352016406086ed0f6a1d9c8bc805904720fda007c011064206a40c0808b00b2003c6ac82591c9a12a46b58e590206053c88042f385820bca12cc1810022003c6ac84510642115c21285711cce0b0412c45718cda19ac334800308a214ac3b485f10ae237bc1828b728ed30d3427e86790cea19b48358bd5074e077c48d86c5029e3982383c37f17a9096633485eb0afe3942007c011054e06a40c0808b00b2030437586ed0f8e1ed4380871d0df2003c12c82871c9a12a46b58103026e053c72c4259801e0044153808b0352016406086ed0f6a1be40c082590eaa1c1c3abc6691ae51d5602c8571020604dc0a78e688e0f060400882a7011606a402c80c10dda1ed437c84fd06ea1b7e21586c5a2d235ba2b8ce55095235d2215c1a901161b1212cc46508d23952007c011054e022c0d4805901821bb43da87670dd61f1c38e87010642096414382af001e0fda157c40d1cb1003e380808b001d0a1e19082a70352022c2d78768801f003c0c14259830219a412c82871cba11a46b9428780220a9c04581a900b2030437687b50ece1bac3e3871d0e021cbc14382c1055d09662158011054e022c0d4805901821bb43da87150dd61f1c38e8321030213f432f86690cda1b7c6f18e0f03ea091c12c825522b217042a685b30ae21e7c3e687db0d1e294236fc011054e022c0d4805901821bb43da87670dd61f1c38e87010e5e35ec1fb428780220a9c04581a900b2030437687b50ece1bac3e3871d0e0206043978286885710ac2f88e5c88570044153808b0352016406086ed0f6a1d9c37587c70e3a1c040c0872f050e0adc157cd8f07ed0a1e02c866904ca0fdc1ff840d0ad617ac734426588d2399a008c1a90302022c00882651bfe002c458917884cb19ac230809708720ed41d68023005e423c1a680590cda37fc68c800b04ce074c15880c10dd21bb43e287b50dae1d9c21582650eae3782132c05907ee0ffc205856f1bbd004660e801108ae395a008cc1d055e06a40c0808b00b2030437687b50ece1be400891e11bfa09946fd84a91abe040c09b814f1c0109968f083af00b20fdc2068e008023307415781a9030234dc1438011030206a4157808b00b2030437687b50df209941bac0591bc212a46ae8103026e053c6f54265812a0abc02c80c10dda1ed437c86e90f8a1ca41a6866d0dbe03543ab84a91a4e091c1ba875504c90dd637687b50e2a1ba43e286d700b200bc0f681fd046208bc2b5830506ea356c20387069a4f01648fc8e171ac2053c09c4757812a1bb43da87150dd21f1439486d7055e000c02c866d1c1a091c3ab826904ca00ac0f681fd045e370c18286e51ad2050c0a04757855e0b4a36fc095000619e433586690cea19dc336826304ce09a401081fd05321b7c232852b01be03c42a446df8dd21f1439482af1c1a091c1694011855e022c0d4805901821bb43da87150ece0fcc36f8de322da383c123823100220ffa36fc08b00b2030437687b50ece0ebc36f83f7081a37aa36fc3af00b2030437687b50ece1d5a143c095011601640608181000619b4158918b1146098c1338269004207b414386df0cd619a433a84650a56037c07c85488dbf1ba43e286df0116370c69a803901410a1e045805901821ba43e286df050e)) (q (ReplayFast.packedGroup 6 0x1e00380950cda0ac4133802100da006c07b80df0802020201ac0f7006901b62f8800700da395c33b88a30896184430c85891cce04dc12ccde7046f0c146b74137814a02ec6f340a58cd602945d540bb8ade3942052cbc108462e62036c66d000e02541588267030e03dc01a8e2880d3184430c8589000619ac3348cfd1a3a343c83283fb1a3500d6010801b231900468b180a4800f1864308866d000e17c45bd81a9034e099471b8ddd1bee399c6b284a90b5e162471a80350ade05fc5ff4007a27e000c33586690cea00442f88b7b1bfe02ec0038d0b1c6e399c2d78e1f00d201b43ad83f30cd6229c501406981ee0e6c0b781e2800f001c334866d064201a46f18d6b1cba01740fa8103060a2ddc5b985d501371c6411b40698642001c335866d063e03dc04d806d026e2fc403485af060a37ba09bc321063e03dc04d866b0cd219b412a852b06ea37bc6ae8deb0b5e096402d810320d61f1c6ec8bd50dee0e6c09b814d1b290dd619086750cda0c140348d6320d62f541cd854880db1194036436184aa0dd40c483fd073638c212ac4d506c20c146f6409b864219ac336888f11222dac5b9842500d216bc21381031bde07d4215813b0df61ea4363872100260954019809b04d202bc6a040bb802202ea21ac98b06a6268a1fbc66d060a35a46ba8069122d0c7e001866d19fa33c43b48d1c860f19ac3348e0311260a6e3468bae801b3814671866b0c32184432f86690cda37ec2c4800d16e22eac5e18bc104670c7c26b84d10d1616ac2d186d482c7000c335866d19fa33c46859065087100466ff85f116f600440b184a907e619ac1198e37114e399c2d78a0284672dec1198e5706420fcc099866b0cda16bc5f884d50d8908ce19084a907e619ac336835d1355058e183829b02c6018c119429b8c2218642c4829b07ee38da14dc66b0cd219d419084351cba0a6c346875b1cb510d633586690cea1d6c1ffc3210cd219b473385af18061a3460040119cae18442f886191bfe01b4254858909fa00441fbcddd1c6a399c2b785af14350046099832100221b12036c46b07e6395c73284d500d90c1e001866b0c3218443368cfd1a16344468e83210b5e2fc483284a90b12245c6874233828200648d641878006345207ece050c3218446fd8589001a0c1a003c007054e0a946ee4007800e37da071c4d51c5d02fe234875680d301a46ba40bb8c22186c2594005a29600146f940698b5e357a006ce050ade374a003c2ab1ba5000e003800321d6362a003c00d01d6384c003800d01d203f201acddd1cce19ac30c86110b1238d42b78cbc800f000c003800d01d6038c01a866b0c321844334866d1c2638ec73380bb06420ff45f88bf31cca16bc2ea8e5717de423c23083f70b1100d600680e301d6038400380030cd619b47098e3b1a7602ec15b8321012222a406f846908ce2bfa006c50b00d200340c3803508a202fc003808b0cd619b470987571bce091c8928a4904a629ba0c3c1870a1508a61bf8bcc830f061c0068451000e19ac3368e3b0eae0c846f382291ca2423c72b8455086a1b12114c00d08a21d5c22984591cae1af47324189846608a20c3c50b001a37fc005c4510016347c6b3400d80d200348a440358ede37fa006c0350a160ffc045805908b601a40c391e1000a030437587c70e3a1c042868e3b000e022c335866d064222ac0c4800d02020954134826d04d6354c69d8dc90eae014c06580ae8a1b47846ff4187830e142e034914887ff06a471d418787fe116c003866b0cda379c0c38e3a87ff116c3368de71bfe38ec1558095057a098c0d4826907fd116e0348e1288730c8421ac30516d5061e123818687ff022c02c8007048e08cc87243fb8d1a15bc660418786422922034c00300d20acc0c3845107f628f4733845707ed0fee228845307ef15c472b418780d20acc00181870352246c528406d80da0fdc6ff83fb1c760dd41fec66b0cd219b4190868d17e50fee73383f788ce39420c3c71700d247840038059011638ec0c38dfe86eb19ac3368e531c0639ac84783210dea396a0c3c321054e030437587c70e02061a132c1a9035638fa034c0030cd219b40348239856a0dea07ec0030cd20ad433683770716443c6cd40699c76001c001866b0cd201a407e85f11162394484784a91a8a399c8c28305175e17645d640fd88a219ac2f890df1cd6116c22b871301f901a60d4808b00b20fdc13285f103a6030437687b50ece1be4034823906ea0fdc13281a9011601642f881d301821bb43da87670df201a411c84fd0dbd01a602c87551b1e01a2132c0070cd6186430886690cda034406e846508d21184132806d1bce395c2c4856f197a2fbc66085af06a234dc60d82e104c50fde0d4808b00b217c40e980c10dde1ea43c483f71cca06a4003850c87ef06a4045805901821bac3e38701000e36341908186855f025415880de8303025c21a40fd8cd619a43368e531caa1a345f988d1064237ec158866d012a098c051c2e301bd01a61f983f707fa0eb41d7879f22da3972007cd33114637da003c00f000e03a40758e3b0a16384a003c66900d2001c52683fb057e028c8a44007800e060427e83ff01fa0abc045866b1bce384c72886c5048e423c0d38e5708ae1afa157c0fd0302000c03482ae81fb0ffc2e98007001e19ac71a80fd211e) (ReplayFast.packedGroup 6 0x478409b80f1012219e433b800f03f60a44057400f8582019400741378006340c68886790cd619dc336829519d209b45578aab089608ca05fc005000e478403680651bea000c67f80f51bfa37cc33c867702de029403e8291008a012c69691731bf202ce226843d12bd00d601a8e2480db001c002818700d301940f680f905660194132823e801f160411d40059c7619d433c8255074e001c8f08065000619a433680051a22383c6d08dfd033a0dfc190804501de2f645ea8259017e39742ea826517a5001612a9149000e03f416082550cea19e41d3800f03524784002913f00ca19dc3ab80d1019611a40348dff026e011403686eb0dda1f1c3da87010e3a1d9c3978189010208ec20c81fb088e02ca0c4c0fd026e01942b58189080e02020c4c18907f23942007d1e10006340c11480bf001d0956003818701ee0acc032823f04ca07b600d8bc483a7100c259418988a639420b1c0c10dde1ea43c48508826f017c72840fd88ce0bca003c0071b1502ee04a905a800f001c71d409b857a17aa01fc0610092020201ac66d064202ea005c0950cf219dc336911504c5001e33a80070016466a007c0030cda347467f8cf50b5e0c84383400b800e000c33c86770cda003c04a82bd04c6099c00d802103fa0a6401a803f0016344409b8e24807f19dc33c8007001e025415e866d04c6099c0fe8299006a03c40f6802119ce19a406d85eb0ad600fc14381b3000633f48c88cf100ba08c4081830505a1002e33b8679000e003c04a82bd0cda098c13381fd053200d407880210036339c0d4808b0016037c234846722ba03f40b1813701c6026a0b1c66d057a025413381fd04c609a40018cfd227a464487140fd8006340c0e98e18806b003c33682bd012a099c0fe826304d2001c67381a9011600d46f18e0f1b8a368402e824306fe03b400590e4806b001c0078095057a19b413381fd03da008400d8669006a031c06d85eb007e09940018cfd19ea45dc8c8805d06fe36ba01fc0210036000c1328d02806b19dc33c8095057a19b4131826703fa0a640f68021003609a467381a90116000c005803f08d2037c07780351a0500fe67381a90116384c01a80ef01be119c8ae8de7011606a4673806d0dda1ed438a86750cf20e9c01f818909aa09546e68243045d00fe04581a919ce01b437487c50e5200fc26a8199013500fe6d48dcd01da090c6a14035800633f467a9177232201741bf90e4801f06a40038669007e036406d85eb0ad6003c6f18dfd01fa06cc01a8d6a81fb000c688866901b603642f580c701a619e433a83a71b420a1c0ce400f8cd200fc06d80d90bd6031c069800f036606dc07e829b050e058a14dc0c701a6000c1438cfe81fb001c14d80fd02c50a6e33c8677052a000c3358cff1be6374c7018d5f09aa0c1404d8a9f014a45ca007c669007e036c06c85eb018e034c00386790cea0e9c14d81c1001e37fc1908287000619b467e8d0319ea33c41bf830516c9003e01f80d3018e036c33480d90bd60a6c0e0800e853719d433c8007074e08a40348287808a09962c98080807f00fc72b42598cd619b45e6866917b219d472d85010a8a2f3a0cecdfd1c1e19e433b866d033902ce14880b2846f1bbc060419982ce4652034c6790cee19b414a8dff064201a411b84d51b52066469f42378cd619b45e68aab06fe09b469140698cd619b40348e188453000c335866d19fe340c67a9065064208a201fc007030e00fc11b804520e238a211bc66b0cf219dc3368295089637fc1908e131a7609b45578aab0467108c55441d389aa026c09bc16f232903f633c866b0cee19b414a8dff064203f47098e6504da135455540fd8cf219dc14a866b0cda34c469f84d5155645cc04d80a5809241c204dc6790cea0e8c0c4406d9c26369473280ed23f500fe33a866b0cd200fc335866d1bfe0c84732806989aa26aa01fc4690eb5001e0038d8a801b06cc25840079c76395c2f881d3001a001c06c80cd0cda01a404d81b7014a462c451826700da022c001866b19fa33c468e8cf519f233a402e830508ae00fc072899d22ca108c4ca40a580d217c405240bb8b5e47ca052c66d01760c84052866d1bde35d4182898a817719ac32f86690cda38146718dd31abe0c144ca898b133a08cc4d0409b80d217c400683f3000e0364066866d038a026c133806d000619ac3348cfd19e234748328d1b060a0a6a04dc0bb06420d8404d40bb9c0a374c6af8305060d02962d789b2813719ac3368b7316d616bc1ae4069800e07042f8800d01b20334336818700d201b413340699bfe399426a83fd1ccd00d61828103055601740fa809a801f19dc2258dff06420964335866d16e62dac2118b66801b022c003915d0be20d7c0068e371bba399c71a9153075e15bc01a8d65020601a42d78df7001e462c6df803f026d01a63088ddd0be2399c71a856f0c32162450d40359bba17c47338e350ade184430c85890cd604cc1ad84d51401003672b85f10c2218642c4803500d2228c733800d1bce0c141fb83211abd0036336800d06420a1a034c6110c3216247338de70cee112c11b80bb014900d600385f101b2033433c86750cda06cc0e0806907fe03f41338035074a062426a8e6481fb03f47014007800e38ea09bc0130d821f1c3b29154800f001c0c3406d81ee008400d84170101)))) (q (q (q (ReplayFast.packedGroup 6 0x3c406f41cf80320872050c1cf0dc202823dac05101611ece0c0917d0dcd1ebe02982208f5b18c411047ab8f564054207900c8f57102c20690108f53011405847a78a3e1e8e23d83a88f3b06e408881928f33138418f47978c9610123cac0f70f27012c833479182c2050209ac1ad060a04d23c5c47b0a1e0ea23c4d15f0df91e1e01c80588efb157c312477781b2078a3bac2890d0d0ef61df83bd0c4901f6182807d21f6029a1cfc39f07321a1a3b9c47306bd1dbe2f283fe8edb0ad407c839105cd1dae237822e8dcb07bc37290f7014d1da620983a08ecf03cc89c476580c606fc06f4763872a1a1a3b0c64b0d5a145c1fe475b80a61ba23acc1c102811d5e2fa86868eab13c426b47538d5e101239ec1c306e11bb60e1873c8a1307c412b86ed042d126e0e8850909351c2623987468dc31b843844743876e0fb239ec2c320e91cce17683228e5f0bf439b875d07011ca61008220851b41f424d428b851a0a2c343438f871e1a1a393d147230d0c0e181910c8e4307fc10e471da30e47d40c247138e260dc238cc14303c51c5e024911a8e2b0dcc1b8864b0e270b0c1ff471184d202ba387c64b07fd1c3608481408527069c0819186851f0a4c342828e8e0f013c078828b015d1c1634e82c306f11c062b383ec8dff0df418946fb89da1a8c1c143b787720edc31246f98d5241ba37ac6ad0c96145c1ff46ef8e7e1cd2376c6a50e3d1bae27a84e88dd3042436fc161025104ee081813a846b017411a46938cc21a4a36dc63b2361160e0338582895f12bc25846d18cc245aa364c66120ad1b1e33690948d8b06846d346c38cce4602360c667236916ee33090d68b73198486140758cda424a02cc05900e901c602c807080e70164039407780b201da2dac6630b7516ce33185b889b3198c2da44298cc616ca117c66509b1060e0458182814f017411740898112029a12bc08d04ad0616045818481430224050423180ba08c209dc05b027504e602d8138826b016c09a408f811e10a217fc62d05fd0c063168300892b18ac24a44938c56124a248c62b09210bf631682fc8ca718a4329468f8cc21a3a191c6670645137633284dc89b7199426d43298cce0ca2193c667064d0c9633383248caf18a432b448f8c56123a348c6610d211a5e33086968d2b198434a46bf8f7a1eca35ec7bd0e8513a63e684e88d4f1f343b944998f6a1262352c7b50e210c0e3e283028d471d8c3b046a18ec61d4a34fc7630e791a2e3b186fe8ce71e4c3c8465f8f261e1a32ec7930ef9181e3c987768b8b1eb43d145af8f5a1e622b8c7ad0ee915a63d6876c89a31f6426845538fb21e72286c7d90f2d142e3ac87aa893b1e2c24e45098f521c32277c7c70e1d13b63ea867289d71f4c33944e98f9619ca273c7d10ce5135e3e7867289a31ebc303449f8f4e171224ec7950aa5004e364801289371b1c00944998d86004a0fcc0e900b207e20cec19f033911ae07780452235116e31691c088b3191c36844538cd24332228c095214510e604a90a0816f024405b4433812e10ca21bc097086d08f6032823c8477019411d423f80ca08fa133c09504cd098604a826084c70254131442b8cd21a9a213c6690d49101633486a0867b19b419e43ff8cd21a7a1fec6690d450fee319849a87f319ac27443f78cd613aa1d7c66b09d90ea633584e68743019c202414180c6050203fc06100fd021603080848163024405840af812202ba05ac09101690dd6318856886c318cc24f435f8c6612621aec63309390206030808086b718bc32e43438cda0d0a19fc66d067d0cee336833a863f024c8284195812606520c9c09303250c1e33584ee8067107401942f3809241a2120c06504810b460018d108537000c68742878006340a132c00319f909660018cec84ab1ab434342338b9a1a1a114c063036605940a041f9926a01c20aec1b300c6057487e419d811604040c1419b8db61ed439682d683331cec3d68726826f03ac8b840fd8d6e1502071c349052103062e88290817f011403181988167090c169407d8352017418291d880db14ac23d84ec80d345143824035875219fc1d04033800a469400286690cda0dcc86480330336001415a912b0cd6280c00286690cda0dec0e180e2806700148958d81000a00cc89586690cda0dcc3358df505c226ac12989628067001415a86690cda0dec0e1912b01c500460249090800b001400881bd0c22439c0fc4011a1d60012007c0031a0d001e2ce8312800b001c8f080051b122dec07e8d8700be114c1d78255001e35fc6c18d81000633cc07a91e11afa0a9c89f806502de029403e8d79003200cc022804b04d604dc6908d851aae039c21e81ad0021003e8f0913f1b0635dc0d180fd1b0e017c6be82a71afe03b406086ed0f6a1d9c1bf82c100ca003c0fd912d0475003e6bf80fd1b0e017c16091e11afa44fc6bc826b0b024672002c00f1c3e003c0038005006a382c0018d0b01ea47846fb8e3700ca19e433b816f014a01f46df8291008a012c1358d33016638ca01ac00300d2342a007c0bf000a001c007806d033a07b401a8e3083db0b040328581047d067607a867502de079c0f18189836e1502036c005001e03d4003806d00ca19e433a83a302de021403e801b00ca0c5c2ca823c826f01940d98140801f02fc190806d000a4524003800f0036) (ReplayFast.packedGroup 6 0x35de6bb91c49b9f091c1228fc09b9b218c6e4c895045622ea6e2c2470fd1370e00a8dbf804208826ddc29f046906a60d381a9217d36de30f8623041936ce1a3833c9b5f0114077807e9b5700740118029005e412c1ae4da988ce0e823b7c6ab0edd138627090ce8277069c09d4da781e202ba6d2c47d078618926d0c42f0f4d367e0d38103028a1c726cec0ef0101366e1f2805306e9366645386569b2f07842a34d9588c60f0c2194d938a2e1ab42a04d918b8a10a26c6c7b30895362e2a987349b13260447c811f13e5361e031806103be05ca6c1c809023e20ba436c86d042622226c0c66d068a1a1a6bdc5e30c920ffa6bac6bb2105011e02380828bfb17f42ff8d7a911711ec1d48bc1096d21760da8cf290a313c4280822e90930d4c1c1484180a202da04ec62d01392076210827184e22072419c4c5218d20a6320854d0da9114e324845284ef0d34202427184e209dc42b480d84e63c22403c62b1a4509de0438d2c84e3205440382711ae620e413b863b0c52199c6b5882d09ea2eea2dbc7b90ca509c64038271108220cc35c85b71ad620b22dbc27705e218a433384fb0f92154c4288253093a0d341ac885d1b1620e423790610b6e13f42e9842684e3201c40a8271109235cc41c84f10c52199c13b84e90f7213b434f880d0c764714328811b098a2dac41442778b822142138c087102a18ec31486670122025441984f70976203432887b90e6e13a422d827704e23c22043c087111535ae2e48d8c9acf0bfc450c69f0f861942445c421100d21be2e984049007024400b8095004e088414b47e58122025414a828f0b9e359a210c349012202541708d6a883f0bac17f4087810e20720e9c64d03a50c86853845a844f18a41ac86c8813f18ec31c88a0810f2094043838d07360c8204ed07908b5021e41282691b0e005c013821d1b02222c6ba8d83019e009c89880970122021c04a86b91b1217242e3885110de3ed47de8eff1f4e3e3c7b7829f102a1f94401882d083e108404e809f0342040c11391109b03222c6c180cf004e44c404a839d071636242e3886f1b0220526c7c7b90e6e116a6bacd83012a024c7c5488b870e0e54190c269002e009c10e80cf2262024404a8815100620341098d751b020c84780826d1f8521be445821310dd363604b80910895362e04b80930a220fda6c4c687002e009c3d68095101a200c428821304a636c26c3c0cf019a025c6c2c66906f600126c1c25310a136067dc8f6f060a3e9a6bfc4bd1afb11bc2484d73812e024c6b94d7b892235e617f8d778d3e1dfa6bac091012a024c77e8f8704da3e226b9c475075d209641288570b2e21222bcc5790c4935be3588d349ad7172c14a474f8b8a1d3a6b4c2971acf005c01382209123224426c4d658616356c3294d61812e024c183c47b0a420c1a690c66709d112763338d20802712740094d5f88de140483048259a8a209441c4d418c76357a412cd4114a220746b08815026618ec17886290cce20cc412846f09e60d3c18587410e961ec427490470b4e21426b0c0cd004a20740a081331ac21aec0ef85451ab213f440a863b05e221741ac90c51ac742ac3ee4d619a82207440a8a510c760bc43148667108220cc40684f108de12ec82687b90e6e1de43d884e908b6123c2a585bd041e0f141ba88489abf0c2c6aec6511ab71b4c3e14d598a2e15126abc2ed2165354e28084da9a8b025c0498d4388f60eba6a0c80d0236207417688151a7f18ec69dc2ff1a4f1a7c6934d378c760bc41a790be9a6b191c1ad4d338d7e1f72698c34905c20eaa5d5cbab091d34b632386b506b5349e3e186529a4719842e085d521a534862e082530f9245fc19146758cf619d4104c209041618923b4c3b30ed1347e07c839b05cd34760dd83370325346e31e86909a3306d406f4d1581f206dc06f4d11856209823ebc7d70f6d340e0318d028e87015c3a14d0f99e6037c04990869a17051c0aa8f789a0f0c441ad4d0380ce12d267fc46707fd33f6029812c8307069c081818299f30ad41b84cf5856a0b9a679c0950576037a678c75d070533b602d910499d3145c1b94ce785be0d242e88ce381560a52660c3750b9a173c05b4cbd853a07c413582569783117c5e0413983421cc409c478f89ee1e3c29b4c1d89b2306e1a6825106753006853875e97ff413482a90b897df077c2a44bdf84563fc25ecc6b50d0d04c60858192825704c400c812a97ab0f142474bd388ea1d1a5e6c2bb06f12f1623a835e97830eec1d043f18b8e1a1a1f3c3e7003a0fc25d7c6b10d0d2eb6175869f05f92eae32e84ea97331404278853896f711d41fd4b7788ea0d72193c351064d2dce1ef835c96e312ec3284b6b87b60d825b3c6bb0a812bfe35b854895570bac1a9830a954f139c2e285b294a311cc1fd4a4d87be0dd2524c4fd07f1291e1a6833c947b19743e08650926b18dc328491b8d721a1a3c7c78d0f1e1de43dd84910bfa194248bc5590aae00c2468c475075122c623d83f881470b6c05148ab868e1a1a26ec4f309b922a62f380de914f353c1c148a386561a1a449c64b07f922462e284e6911f13b42fc86508fb314841fe47d585c217da3e9c2ed06511f460fe82608f9f19443e6c7bb0f411f2e5c086508f8b1f143c247c786521d343e2c7bb0ca1137623784dc8f7b192c21546e18122)) (q (ReplayFast.packedGroup 6 0x1c060f78dba8dcb138c0ca453d80ce018c30684ef8c1212da1aac1a119d907e610e8374814307440d080ff0e4d01f607280a080071e3c07f8dff0536046c203806500c6018403e840d0816051c6fa81f91ffa40e41aa81731b0e000c80b80eb026e091c14f86d7226e447c6e18fe10dca07bc11884ef1bc6410a001c00301aa01942f987571a3e0a1470b87fe86ab101c0fc829b00fa103420580651bea1e3c0a380031bfe035435b854906aa405c2f987570fd2347c1428e1686ab01947fe81471b8907e614d81f900fa10343c781471bfe046c03180610fea1fec0b981eb00ca3ff41cd9017048e21ca0fcc78f00fa0a6c205840d0236101c0338063207212d427e83550e0214f432b87c10f8619cc35181f886ab018c03384b501ae034c1aa453d80ca3ff4380886883f301947fe8fe1048a07e429e407d8f1e046c388807d11890d565bd8ded0a5501f614d871108120184778878f0236101c03e885300460054528886680fb101c14d87110812018477880651d921e3c0a4811b01a6019c031801f097e233425a8a510a2e13f43f98701119e05cc6c38ebb1c521e0c0e388af032a07bc1aa87c31d4201f435182430709231652887f5118a12e425f88d699db03b467647af8d561a1a388c0611ded1b760d086d981fe461a277c1af230d0a6e71e80670f5e384c71e80670536404c722878f1c7a03ac723814709de3864123829f026e1b74365871089df391c0a3803700ce386412381370db213bc6e18fdd1e2e07bc13982169c8f019c0318f7e9c8b38f40338e448537019c2f98e4f05353916820840f206d0a6e0338061053603543ab8d1f050a38647ee82450ffd384e7098e448e23031400a87109c8b019c7d04e4186a238a271fc2451f89384e71e878f02a2046c03180611c2538f603080671de92336033806316f612d428787f5118b231426288cc9c77187c1ae47758b821f2a362c3050d891d8e2fa8774873b0e743b14e3783de029a71ac253208d38ce03380630c3e38c630984b69c5f188c712c617096d1e3e3c78e2389fa340a701d0bb05fd37fe0338e230f5f408c206902a8f1f38bc3d7840d1c061e3c35b8e25205537d66ff8e468f5f380c3c78e2f0d6e019c03180211c3238c4207903720463dfc3d7814f0a923f740b58df49c63019c71290249c5f1e3c7018e230d6e3892714c7d70f0538962a4816b1bdd388e0308ee68e57085c16984ef0e5536ee1218dba9c3f349c20f4dff80460054319863107d90b463cf803380660b426bec4f31af9236645091c4913309147e8486990d23f823c7ce030f1e37fa442c5ff05fd1e3e3c787f511ae37b444288d90f06226470dc7b90e6e107a70cc06700ca3fea701ce0300ce3d8a709c1730fcd21a612288689c07380c0308e889c1f194426887b68f1f14b43c74e058c3e184c259478f8f1e1fd40308e0f1ded29161a4891a8f1f38140108e13081a38643c786570f721f043e187370ce61a8c29e853709e2291410787af0602220c5e28880948b019470b81f981d201940318f811ffa410c7f0814b034200e40f7807103f21b5c1be911f1c360e041558a449c3701947fe80631f020a7c3628de304613866709840d081638143fa8065004240e470c87af8ace1eba70cc8731c2f3f841228ffc9c271fd470780672081383e26288529c1b1ae46c04e0b8e6e0c02702c0671ec6380e2068f669c03102c8104701804600543804dff803e005409747118e220b4a6e1c5671b850fc631883f09bfb052c7934dfb866a0be26fcc47316e537de31b868e9beb09143f44139860a0aac09c4df386a243126f7c01f002a04a20d3c1a7220d37b63258d0a9bd71ee439b82fc9b9313c434948d58442234e2e78686916b047c24a472f85d61cba44bc5911175219e2cb83ec90c33eb41248fea8feb019c03280610c8e1fd44338861112e3b247fd840d0b3a342c45a48cb80ce018c25948978b2e167445c84b911a5219e323886910ce167443148678972342c433486190c2225c2c888d50972342c46548978ad608ac46a84b91a16225a430c5910b3a37223facd030fea2182438c243048a3b82430c0651ffa005401085970442164403088611fc2091477b486190c2378c4384de786ae0b4a6f1c0d300ce018c7c09041060a15bc81887052089377e06b80d300ce018c6ef852a9bc33a540a48e8290bf191c68547f58c8e3784032806300c2007c00a830f10be1fd47658f750b2e1fdc0a38f491a1604b23fac01f002a342c096887b0fea1fcc25c859d0fe121ee032806300c221ec74981551e3d21ee0328061029e0524740485f8c8e3784187885f10f6342e0338063116f11cc259487b90f6165445b87f50fe612e43f848b79a16130425e88b69a17231426388b490f721ec68588d5097a232c115889691ab226411588d49a1721a425e886690bf018477b8de11bc60c3c0338063003e005432384b308e604b4793885f0b2221ea42fc06302a23db41cd8d0b048e217c08f88669bc70c3c06980c500ce018c00f80150b2221ec0a3814b0c8e12cc239812d03ca3cca43dc7e910f61fb26f0cd0301ae034c03380631a6a1aa429586471bbf11ec2594ddd9dd2053474b4dd9828a3a5a6ebcdd7029605447914dd79e5e051c7b54dd386a616e41c08d838d461f8a43dc22b0ff121d66c187e690db21b443a821310f5) (ReplayFast.packedGroup 6 0x282450c8913096e18d44ff8a17133214045ff500d837e36cc7f5c617095909fe13f917c867300f437383b50672113a5d7c62f175d13be00e8220867300f4373802d032a06c40dc833902fa007409783b507860f041a3866d211e10741408cc11f7213bc33d86b11f87189431a89f313fe282450b84dd12261f127dcc6b70a8d1e063c086529f6b1aac1fe8f8f8c121a1a277c4ef0d0d0d961a3825d0d720b847c586e7004600b41da8f8f06ca113a7d6c57d01350d961708f8b0cda025c05580df148a0d947d0c60f1b653e3e19b819503620e9a7c5c463115d3e1e01080d504cd2f663178bd88fa71f4c85a845a9f03028c14c403d807a22c27b4cf690b691f5e3eb86509eff17dc13e86868b6b15342ea85b49eb707f41ba4f5984ce03540184e1b9c3641323efc7df0d213d46453904c864f0f8c10d8374807b0c9c01e468d9ea23d6c3468f589edf1eec3c143278d6e0c9a7b4c6bf0f410c9e21783271e613d56314862b16753cc636d85470362064c015801f04ce0abc29e4f098362037a77fc2e1115d0c9e272842f086219ac04b83470322097c3438327065200c40558547089e03e477f4f018baa162c5a54eff80ae0a6277ec4e905071ee43c14135823e23da01ec283026a00f2553c663154d21fe001887e8f9b1f348274edd897212ec4ed4e33897212ec62741359c66113c09a8ea18cfe17d474ac567053104d669c86e30db61e7435c81350d620c4c0ba8d891ea939a66ff82989c67097c0c8844f0862025c71983d707c600c4413c003104d38ce227867f085e10c404b8e3304be06442278431012e0f6442280309c670fb400a80571c660ca201ece690db634e401e4e938396239a735c2030572099a69cc01b0032099c06c81928db7032406382670056064a01ec42f0cd600f4318868704fa1b6a68ec64307f91b8e085812e8db7025c4638893011317dc15e858b0bd500f604b842f118e0a0c2278e6909ca10c4335843b07da00f413e8893011104d60d881e8811317dc2c9809a807b025c463879d02fa1a1c317860907fa39ac01e8d1d05c226a44fd89f9137a264c1a886da807b231c3ce82691d260ac4133802b040604bc69c8d51007a047c08e80890dc6450c09a4e93853238e60fe8220826b379471c81351ad939ae04b88c70d0e18241fe88c7131225cc4b883591c7139a614184e5085e10c43358097068e064412f8687064e0ca4018844f00ae38ce1718298864f1824588428389ca10bc218866b012e0a042228283015a02ac46383271c6619ec41e832914120dd4309855510d20af42158a0d135a284450589970baa0d648194e338cd61a1c3188a088a7b0af42fb432984ba063c06f432785020c9c29e879d13e60dd430985550651347630483fd0bee0af48d148c7857634740dd801f01bd14f604b819104be00c44638e3306e90c9e140832706ea15541058613012e38cc0188111065316644454327850609fc0be8251064e14f401581910216063413382bd115e07a448989af0bee0bb435586b10652286450b8e5d9cba1d3272dc4910c0a0bfa29ec12f0a7a19ec272817d0cd6094404b86b11cb6064c06981b10062244c1048635135e285c3e3c2ed0f8d396e12e818f108a037a29ec4e50cd6025c29e86869beb198431b87ca9623018c03384b68aff2e0432b453d9a3a18241fe85f7057a17ac2bf853d0f3a12da29ec25f0a7a00c2193c27f09ca05f43358251162200ac0c881110216063413382bd064e17da489ce5b207614cc7cf43278d721aac35881e912262d5419386370c762c0a588c27f1a3a04bc6fa85f70f7a19ec0be8251012e1ae435888090062082412d825f0c6a037c3ce81b112260c9e5888b550ca21ee43a58b07064e2d5a489c9131cca05cc20b84b49beb0a0c15e8d1d012e39a433d86ab0bd620246fa4e698d0e18241fe85eb0afe14f406f8e67837212da732c4b909762c82730c6610cc62d8272ec7bb1269396e2468f690a663cc2489c4bb097a244a6fac0310c9a082236dc6670db537162e38dc49bc718846fa4d7f81f2378a6acc4f31afd1ab63568d588d9318a43644e59840a08f2372c1bd0dc934c635c8d309b3b0d4c2dc470583861c1203ac34500e9361633680d501a6008c33580d70dce361208bc1bd022d1ace3598d349af71aac6bd4045808a367272bc30f1a591e660de87989cab1aa48574e4b816201447254e53876a0d722d9c54d0b6539461fc8623210d3936045808d0fa5392e00e804d16ee10da724c469057a037a723ce471d72091c7e34e478486091476e4e458c2e0cea71fc11b060138f63dd86529c33143c2a04e13856608fa6ffc02b003208823a9c64b0ea537d619e8343068e11426f6c109003200b452883ec9bc70e6c0f44dc58b9229441f341fb83f608f26e1c64b08f614842564dbb8a4222c26c3c053025d347e27984fb13c133b647988ef097e23fa270d08704f61b1a08bc11709c1235e0f782ab014d1ea607787a8919f11d41fc48cd837a04c2462c625076e15762ae8030915f1ae42fb48738afe36a221cc203087121a6104826690cf192c256486190c2091c71f47e99296259c10989808f1f0074094475782121e42393c1bf06f11b5602880ae80ff012c20c807e888313e4220429b85d61b52001c0630536000c393840d1f011c9e03180611d351c46279846f091d))) (q (q (ReplayFast.packedGroup 6 0x287284ac5bf0cc618ac84a8a1f1416428631b9056a12b18ac13f47cd93da278c4f387cd1399424e35b88aaa0cb118c2fb4b53890606441fc48678c2e01d2301c47b20c917ee01e8feb0bf611ec43345fb84a200f47f5841d16a611ec2fd8602954f18b471e46038c5a315c64d827f20ca32622fdc47b16a6094401e8feb083a180c25686090c8e22ac35b85fb19b612ec665460393ca2854316866304fe16fc55384eb0c06197424783c913aa42462c98a12a0fb18b43e5427f8b7e09fa2fdc9e5141216fc2fd4b53868e19b45d7803d1fd62d4c733c6b71156183430484ac96a700f45aa8b3716a618ac73384bb1691399e7338df516ad3fae1dd845f0865399e2df8b2a9bd7118c2f5403d807a0d8c84783471cce00f41a38363211e37ac84386231fd5417e72283fc9ccf036c37383c11ca339440dd81bf1c4b38948434e5186760cfc30b8e669bd719b41a3803d06c60a2c0ca802d05ee1b9c19d80dd17fe0de2145c3470cda1ae41708291052a3e2c14586e70c1e00b41a0833b162306ec0ca4363807a0d8c04b8347086210bc7288191031e340c522c0a3148a08641484363807a0d1c728818f16220d8c6f580d520be0de419d505f868e3944033806309ca38926f5c097007a10bc1a38e51031e2c444c0866d175e028c148820f1432285c4cc87831b7f0bac6f54a45814600c4056829486c710bc1a3866d012e29141708ce70c1a183c148829507f20cec056818f06c636fc06f4b118cda0d1c217803d012e0ce43558fb506da22ac30686091622338e0518ce301bd3dfe2aa864d0c4922ae33688aa9edf057425a47c78cd21f1a798d1c505fe0bac5b7418d831a2fd47b787d5211e18cc23984ad06be3cc4308844503fa3dfc33f85f5053140ee04b87d51cd2412c7acc3df06bd2fd612f8097031a1f54734904b17e9394e04b80310252394a798c709012e0d7c25a83e1076a37b40184bf5831a097c5fa4e6987c202b42274d3981b60de25fac7d5012e1d1c1af83fb07c20ed40188109095d231e29c909b0ca11f1e32586248db7065406d86e684fb0d245ec420b8c522d520c6c47507f241f421786db1f0e082c015818d0216099c157835d057a0f7c22285f70cfe39a2105c66b0c66291423a83f920fa025c69c88c702fa10c41288f590e8e082c0fe8209149a18d413e86b70d621f1a13ec47507f241f469c8747086210bc319866b012e3d64104863503fa082c5268a45118e05f412886871e6209f481d87c79302285c4ea87c7199e307c82f8bf48f8f13143e389aea077191404d85f6918f11d41fc907d085e10c433580970db634e44639091005640ec13350918c66025c7ac864b041142261a78f50a0fb10bc218809720fa0ca2841c003118541f623a8747104d41d600188bea0e30d4c7a848bd800622f2194c19104be0ca401880ab07c2113a687c34704ba1f543b783fd0dce0ccc1b783b51a1e02ac22747cd8f9a16d2837c11b05fd41ae08f82fe8cab18dc32a47d580461f52834d1df0ca1310666484bf0b26310232ac11f0ca9419e31f83530d213a8631d86528fab035c37341c5814617da01ec03d038a1f5475050658c9a12b27b4c64d0b11355e331854d0c721ec42db49138c5a355a3eac91313e6244c3ea9065083a094431689ff08de28644d782ed1ed2284c2c9859113aa285c25f893520ba1ee46c4874b0c161ccc7d083511412270c0ef8fb89ed3198c2a6863d1ed141964898a14a0bf0d443c190ad0e6541768e290bb0f051f567b786ab0f7a0aec133802f0dce036c3ea83709edf118c15e8f6e9d43071401e898112273a8406e86e707860ed44894ea18b3218c4133801b005e082c0fe86e706ea032c231844501023a842fb827d030e1a1a81dc2bd0f793dbe133802f0dcd1f163e28fa0988b3dbc3ee47df897612fc62247a58c7a17542da87a50b8a0d343ef47a588de198c2a6863d0b6a1e843d286bf0cbe0ba481d84dca0b706e40888194a0af12ec3e54e5b8ca21ee439b87791cb541466f586568e731ce420f4e3d8cc23bf2661cce1198619848194b718c6e38f43d045fb8cc618b42748aa7142e1ee42fd8b70a08b13a426b87b9214e22164428652a0873694373503b82fa36ca819d05f1f41409632384aca02b1e848538300a027047c480500d878200b43238141096d09fe2a68aa6838b00f413f81c49c17382c3dc4fc3940611bc42887850f761e0c5104fa188de21423c0c46f10a218dc3c04f8f80620bdc23f86249d2b190c3b7427f88c610b406d80cb01ae0d1c3368bff04fe0d948478e9504ba0de417b8db3022212d274ac365032a3a52719c48f1c66283274ac25d0bea19b41a386870c1e3a525ffc76f0d563e3a13fc66d068e2ebc1b2825f04ba423c04b841d0bee19ec35586b703d209fc2278281015a00c45ff83750c3e184c1bc82f71b66044425b4bff85ee09745ff8e9586f236ca718c11f11d92ffe17b866d02fa1b8c18f81111c623f0a13fc4451d2a0a6402b8220838b00f40e2827f0dcd071601e86e7076a0f0c0e2891386ea2176140844e838b097c01e86e7003a08840e243398cda0dbc7da41c5807a423c373802307820ed4016801d025e0ce43368347175e0a6404b825d0156037c0e283470cda1adc7dc868710ba3e820e2c347053202ac0e2885d036638946d941c5a01a07141a6836f13e6) (ReplayFast.packedGroup 6 0x2b5c27b8cac95af281456b8cad0b8212ec87250a1a25a428472d86630c5644ac8198b4ca2571e044bf50a1a25a396c331862b167e42845a247cd8f9a337a63cc4f309ee27f23e2c08918f244ac01e87c49c6713cc4fe4d5f869a0ba419d47c5883a1f14666862b1972357c63b47c5999e1f147198aa68f8b18dc25d87c518c644ee2df90e4a25731e4044912aa25b13cc27b8b3ea25710745a0cb4116a939161288e44999f13cc27d84f718c12d065a484bb0c6e1f145a04c798112262401e8c78996713cc27b8cb298f3423c21b83c119be31e46675127823e17f263cc4bb09ee198c63c85bf20fa18d425647cd8cc6347c3e68a108bf712ec2fd5125805e09823bac2510ee9448e0fc83e90dcd43e687c8fb89b2f0d1435c80971b2e38347dc80dd01b63e2c307839121520cec0ca91218056098288dc4bb176143e686186e721f21eca88ac6630c5633345758cb922231704819427f98f209fc66c4d978dce00743d98d97015d43e600e8da68eeb05f4174908689cf06541bc833e8113022427385c713e5180e1098a6489cf02242e38a1501121724301867d0d021dd427385c7142e35ec2e485c70b7a43e23bac66d0c86347474a83ff086636541e083f9066a1892301c0890b8e180c50a44959af21252301c0890b8e17243ba84fb083a3fac30147758112171c2e489e489cf171c4c040898cda1dd435584e713e61dd4355866d0112139e31884e70d0d443627b89968b8b14343db44e78c960cae6dd832b07f902263ba8089142a228c2e9841d130235ec331862b12ce284c4cc85c10a9a190417584290f42171485386bf09ce122417f510385d619042684d919b22107a451c6ab0cda1ef41ff86150c12228c1fc4e5b8b822a323bac0890eea440c2cc89cf13f625844fb85c10b2e27e472d841d0c6e131432887b921de432c2c589f4a2071dd44f9477f8c5a19843bf50e58cc218dc83e477581fa1dd282bd0ef21951dd604490570c623834315841d0eea27044e389cb12b613dc33185c109ce17145b0d0cb100b162c4e24775a0ae165c3ba808920ae166420e8b61100a19c427b89d3141e283425f86370ca21ee487790cb0b16282a402d0e5100a12fc25d89d2a1cb1984315841d144225b42e084e70b8a432c2c58a1c900b18dc32887c30d461ee439b866120fa20142e0899d06a6435c13a8380900b18dc32887c30d461edc39f90530f721cdc4b5880512ca255c1758353220641c25b0c96f1422289451184f70cc617042c590e48eeb415c730898901fa02244aa89850b8218ac20e897f09ee1dd427385c5219616344c14775811225fc4c3862b097618dc4aa877513092d765a78b6309ee39843158a95169e2d842e084bb09ae1eec863858b16b9415e07e9056a20f03e43bb82e6a193474c4a84bab8c562eaa82bca1520ae022420e90c8a20b154c86550c98cc618ac5048a171432259c27b85c109ce17148645103a0ce0c2c17f8381039644062ed85d901fe0d5282bd057142936fe6df904ca0af022407e86630c56282450c896709ee415a3bfc6370ee91a2e27b897e82b71dfc345815a95fb431c8268afc82b31dfc3458158a1ff2d8c2ea8b5aa1fb44ec54a50578c6e170482b50fb8c860ffa87ac1f921e943e6331862b13ca284c4cc84fb0a9a190417584d7053641f4853848705fd36466c8873aa1ef18e432950f587d210ca879c3c1204943b616290eb8ba617da874c9eb21cf289450e85bf219943963158a1f142218e482b50df93da432c4f350dd897641f2864d0cb2191435e17582fc8c07198c315844109ce171450c90cb0c06284a869c6631586320c63d90d18b82433627385c52195430e06590c283f300bc00e81f887d3037406583e8a19715342ea8428950b17042df8a84975b2eb427650c98b22284a63acae90b8631d229ec5c10b7e2b02158c2b10a79430e35880dd07d30b9c83241f987860ed40fc436386ea16641f4408986c6022285fc003112942d673389df09f227c2733c4fb09ee278a728c04f016102267f580891ca2277c27c8e5b81fa27c2728c4fb09ee399c4f14089807a3fac6e180889a530b1414844e5897617f2044c347007a022469490b509ca3fac1a38e448bfb17f472d4e459ca212b41bc8e449dfb198c3158b4d169e2ca42df8efca16b032406e82db08660a5400e80b09a531ae4170906505220a54219804f005e02c40648eff1a5217aa272c62309ca0d02857c58b13051ce61a98738a12b17548334e338b7e31a2419c5bf18ed1f3625d84410bf718ac2bf44418b7e2792044c5fb0c62022435588aa811300f42fd8597011218c484982510b1627dc20e84410c5a1f3462e827f19451f36316841d0f9a09fc4fa47cd883a317c62a8c590b6a16643d08c2f0f7620ca220cf55164a09fc59c40898f9a288401e85fb0f9a26143189093068e38cc4f4844105c20222220ca0d0976288c31b89c70ca21ee43e187370d4e1de43518441058a0e041a9899c888310742cc84409c6700f42fd87cd130a18c48498347083a288c4f48a0d0c6e12ec32887b90e6e1a9c3bc85990bea110650689d90792110471980990c0a0a6410782fc8113419404447cd8bf618c4849803d212a1f32851c54d13ad42562c5841d04a218ac84a90a2a1574194219509584a210742c590948f9b094420e858b0b321f344f550a384fe)) (q (ReplayFast.packedGroup 6 0xde4847802f10a2098486186850676185c26e48518d6218bc3d2c5cb11550a2e2df8c56807b00f414586eb8c62171c70644e1953e09821b2c5c7030210dc2318eff03f10a2e01e827f09c21bac64e80890b920a2c6cb827f0fc218b43318ba30c76194c3dc8acb0b8213a2145c5c906ca0a2a375c27f166d138601e827f0112060464e897b174618ec23183390c5a14f433186530f72321c3758c568673172c77f403d811200f4355833909c209fc6094339807a1aac3e6827f011221442e387810672060421b84630ede0f0c1da87bd0c6a0dd41a6820f20ca0b1439787a51751214613f89f28fc32b644f747a5a0ca0b14367c6cf0ca500f613f8089083a2ad42e387e10f4a303c60c8c110a02214401e858b156630542e087c490a3107460685bf0b161f1460a47a581122ad43d287e18b8e1adc3f047a5811209fc3e68ab50f4a171c20e858b10a2322c6558c951946140401e87c50b822b42428c62d154e09fc044841d10a219c456384f10efe3242563c6710c6e321464487cf8f8a432c29787ce90a3171c316866304fe0224847841d007a07e43c086e70cfe037442885c109d21f243ed85532196324464485011b3a2e92428cac9159a2b1c280868f0fb6182c87788510b6a11b47224aa78b8e198c13f8089191a325c278803d15a617042c58ca50c722eea3d2c5c7083a10dc1e183b503f2162c2cc83750f4a083c5538c8b1956325462e8ca30a0216fc3e24aa78c5a198c57887830f721cdc30582fd0c0a2d042df86eb154d2d06629885118a92bc63318c8d192e317c6528c3b09e216fc31c84c520f92ad607e8ab495bb427449a4ad989e227c255ac08904fe1f3455a85c9190e327c64e8c13191e14042788ad90c6e18b4349835317452b662e0803d15952a9e6298c85191a13e45534ab5990e327c64e8c8f18ae13c463847e18f4a1e023e6c27f12f51f1686590f10d1d13862e38781068e0ce40c0843701b61dbc832802d07860ed430b819509c20dd23c0c5c722450ce62e486ab01121f543368097068e22ac5ff8fb5067218241b68d0f19c51dd6355834506ce109c82f84630bce4494373427f811209fc847864b0ede1b9c26ec3c109590fa6865898284ff022484783e90d0a172c2e48181086e0374017826104fe3ee41e0802d01b613740ef81950282389226ec02d09cd09fe1f480890b92171c2de841d199e09fc66e86610c5632dc8198cca84ff02241f485c9086e060423184dd0b22172c06e802f04c2171c1da86850b7a107413f8663199e1f142ce87e108de1dd46648c4b079212e45d5427f8b92171c34284370302423c2c880db01ba333c016841d156a09fa26ec08907d2172466785c70b7a107426e8cdd196e1e0466544dd883a02241f485bd0b96171c2e487cd09ba2d0256ad1310b1113766208ccf154d0fa61f4859709b92ad672b900c951743cc21b43e981122a2c35b84dd0f4a07e43738d9707d1137626e8a14953f15647ad47818c561e046614a8b8112137420e8a8b09ba288a545cfc31419137626e80891516165c54f8d9721f12a7e20e86630c56282450c89ff12ce13dc888477588de198c315854d0baa18f486587750f421f6c35f8d5f0d212a2e26e8a898d6218bc45547e1987a306c65a47c598c631a463985010c7a1dd43ed868e8f4b18c484944dd81fa1372366c1c70a8509fe315827f04a2139a26ec0890f8a18c43668e0d03f21b9c2c580db01ba10741f4867f0f4a137433884f309ee32bc658877f96e2432a26ec41d0cc618ac26e877f0fc22b948688cd08fc3198c3158fa10a02197c3f0868f15e21704275477f8cc62b748688cbe89bb107454486630c56025c3bf8a8b153e1704275865f09ba05f41bc90a8953f18dc57082830eeb153423786630c56182c87787b109ba1dd42da4a8b8cc62b548688cae8eff1e0425d877f0c6e2ad456c85d50ca21edc8299067153d2a26315912d15122a2c7d085010f02197c5ad87e10d1d2a2e3318a8b21a22d2a544c663151243445a147a58b162d745128cb30f4a12fc25d859918911e963d2866320fa2c9e31c863b17851e962e0896e8d9b1f143188e0d0f8a198c3158089083a1b3459387a5187e32c4279803d18de16fc2c587c9220a334261fc62b0112107401e8181086e118c1da858b0b3230fc2378fa10a02197c3f0868f20c231ea347c5d50c7a1a3a61fccbf18ce30fc60dc5d5079240f23d2c08918ca38cc63283470c560224847841d007a060421b80dd0782162c2cc8c61183616fc87284bf188639143d24c1b88de0d1c3158c6b0f4a175460d8d5698c33184638c5bf154d31961a38089083a13dc25d8781007a10dc1e183b50b160dd4107913b126a1ee48778c6520a217542da8c1b8d920ba460d4b278d9a1f14044841d007a060421b8463076a162c2cc8b27168a2d3459790ff164214041e4903e964f44b477e84bb0f0224d45938b430f7216fc82b46cd8f8a198c0448cb3131200f42cc86cd190631446638cd50b7e0f2425c846f17551b360448cb3007a10dc1da83c306ea083c2cc8663195a31c462485bf097e1b32656c03d011212ec331843707860ed41ba820f195a16fc366c62b0d9932b682882eb173d310665c84f322292b5e1758e0e8f8b1f14044841d1432428456b84f3222a13cc3c086630c562b7c2e087c921ca154c8658c4095af) (q (ReplayFast.packedGroup 6 0x172455a84e70dcd1dd601e8475031a1dd457ecfeb20492ad63588e0d1156430a3bac03d031a11d41fc86330d6219b42e48687065e1d1c5a98bc507c211d4319809710be1dd432288c48eeb11d414dcbc1204906360c6829b10890fa618b83a48537063414d803d14020fa42e486330d5622ac3c08a1687d3063401e85c90eea2fd436d835f14020f7c1f44a65941e13c45024775807a280414d818d03f2285a14dc03d031a0a6c21b84e7876a0f041af429b853618a40c68663007a18cc2e48a0101fa139c3558d7b11561e042318e5b09d21ee45a48afd098a1c2458e44e7807a28040c68a65005600bc37380dd01b61dd41a3825f09cd299601e818d0eea0a6c4c085c920752916843833d057609823bac03d14020a6c0c681f9130115fe314857e88c725fc278897c853706343ea803d053628040c0843708c600bc016801d07820ce45328775148929967dc81df1ca5291650083650302118c19c8437005e037413083c3005a036c1a2908f032a421c30b8ad515b2280423183390a7a198c31484d70f761e0c329863919b1280631985c91c190a6e0c6829b108b10dc1da83c106be00f23e7c62917751b6e31184790db62c441a0429b807a063407e85c90c52198c31987cf0d5635ec4558781158e27fc5048a13133213c42a68639053611b43a388448f9f063401e85c90faa18cc04b87cf068e39a45fa88ab148a18dc50083e90ee528062e483df0bea2802522c5c91cd21f5404b8a1907be162c50f85f50c7228061488653041e086450047cf8f9e00f433181f9158e1c244224a01a0961ee41ae87371c7d1f3e3e78851937e13c44e047cf8ce2107442884f113fe281c2c586370f9e2802428c41d141228442c58a0b10a20d4c4cb48a38c521f2a36dc62308ee11e436d834287d30d1c2e483b5088a1b9c14b80dd01b637fc27341f98b921e041ef81f90cfe113c37380dd0196036c27080af0032139a0c6c3e9007a06343198e0d0b8e285a1f4c03d031a18cc70685c7130206341f4803d0c6638342e385bd0c5211d433184d7214e291c4cc43e98d7215041f4488588ea0d7c5bd83b5085301541f543e9807a18cc70685c90b8e2b62194c11b083d063601e818d07d20ca455a89870b8e198c319841d0c5a10a4455858b0d5643a2214c62d0b8e198c20e90f50d56162c87390d286530fa44c3803d08ea0fe43a3842f08620fa40c68b53012e10a483a832888532214316858b0b8e198c20e896d143a17042a687c90aa6432c2148a651449221623a83f9085e10c45a98097110a214c1944885939211d41ef835d02361074442858b143a153433885c7148a228c2e98d91133d29162c58a1d12da19c45128b610f8a1d7429890c8910b171c1ef847506ba2214338811b0b1610745728a45202a33442a6842914ca2d02522c21314e90fa60c6803d07d22d6c5224b278c6e2c9a5b0c58b0e6e43bc1808b61219625a4109894c96c325bc109895294cb174c4514a45807a2d4c07e8bab0b8e107453290f50d561f342c58b71148929962e384750c6610741a388ab0b161aac52287a1214e0d7c5bd83e5076a046c5324a458f9a19c486f90cb09f2282a194c5c7031e0d1c1948a4496b711d47ac43e9807a11d41f48f59031922167dc91b3089d0fa6314818d0b8e00f423a8663083a03f45ad83e9110a43d435587c91396154c5b04885807a11d407e8b5b0b8e18cc20e88ab0b161aac4e2877f13950fa601e847501fa2d6c314866307d2135c85387bb11090fa601e847501fa2d6c31485c70cc610745ec90f50d561f244c485530b160fa25ecc03d08ea03f45ad85c70c661074455858b0d56260c4c4885106a625c25adc5c70c6616fc2e089bb13c6257c455858b0d56279c5ad89ed17b21944262835f07b627325ecc5d50f6e414c8338990975b08645d6488596f6046c4424bad84be0a5a5adc6370c7231f20c6c18d142d2ad607e8b42831b063455a8981007a2eb45ad84750e8e27542628bd90ca2431c31b8a131af628625ecc7b90fd21cdc86b89989787084c5394bad81fa2b625d5c0fd09b92ad60c68981156a00f456384750e8e198c422c9d5108a13145adc0fd14112b1e2e08966956b00f455a8980908b439483e8a190c7235ec509418d958e172c01e818d085e11d41fc818f0b960d1c04b884516b52d766df899896b7028c14a844506bd2d0e4f584f9141d2d0666a90cb19a12b1e5638980948f291c20f4ac78b9600f4319909315b22b1a380c0ed0e012bc61a9904d20e21edc29890530b712b6650484f913c92b1e01e8ab58c5a198c220899909ae0bac85382ff1567046c5bd4aa793822a2627c89ba94cb10cc180907b0196083c12f8e4b052d291e08d83fa8f9b284427c89ec89bb25fc27c897884ff43140be8a46807b09fc01e89f68517171c0fc40898c5a2eb201ec03d0b2e0a2c01e8089068a19b42e48bd881131f3426e828b007a09fc04485910b921ac487c87e10c5a2a2468e834d0c5a198c6098acb14ca170454fc2cb20912a2664f8c1319322e8c56583531a45137614585c9151200f2145c03d04fe02242cb84dd166e060421b802d08c6164406e8339068a165c1458e9501b6025c20e8c9f153e2a9c428834d032a42a2553cc8909ea316254fc62d0cc6327c8668c9890a3175486590f11a351376044818101ba00f474a80db086e) (ReplayFast.packedGroup 6 0x9147714d798ab235e2732cc110bed0b6e14b829905b6099a72dc1b5179909e612982789ca7143c4584dd9945e131451b4dd79bae3aa46ec8e849b17094c61a8d8b09b1392e1768e0e842b085422d4c038cce198c6014bf38cca199c5f94be58b8617045f245ff8bfe42e2722c093012a421a64ac351192938fe7828fc704da3ef26bcc5c71af12036800880d1f6d2f7604b8bdc9c67070c19e4e259c4a400c786826f1f913896712826b04e63c2a712cf0704da3efa707c35106490a1e14391970009382e06180cf05cd37f603683f69beb0a2c2194d9781ba365a6e7c0d92211365e06582e697d30a2c37341b9837204440a047d384a61f4a0e7c02b039d2f761da803097b72f6c5ee84bf17d12f6e25d8bda9b2310dc2ab83b506e935e600d802f06c535666ac8f331bfa3a2a6afc2e1053135666ab8e9d02a23db26abc145028e3ab25afcb5f15251e7e3cf80049aa7119c25a4b878c3e0dd2494c929098a2e1a269c74b0f62134c1924d238c5a3d5268ec2bf0475346e5e08c4b0959343e16185ea99c711941d04cd58c7e2aaa5e4cc05069e2f22655c3510705325659a8c0108b53146218844698931eac76f4b9198960eba081c10306a92e2e86b86ef15552e1e5c38b8b09762e4261ccd1b1ebd2f5e6718bd6924324847598dcf1f55092e109824a97b713145ed4c358426116a611c1c3096929c6536871114e1306e06480c706ed2d7e584825316bd2ade55c84bb156d1f2e3148b270f95305e55d8ae509722b42608c0c9019617aa5fbc6291aad24865fb8d0e923f248448f84c91869248626184bb1241302e0e5853f89f214fa5ebcbd706b22e0a491cc1b124630e464a4c09895605ca2b8c5bf0ae12fde12482431d852fb65fb8bed09722f825d4cc51189230425d0cba117512da625d8b68925f24bc6058c170972308a497c92f097e12ec6044c5198a232ac25c8cd4989312fc25d8c4899c3419c67086909a37346c7be437fa03e402c1bf8f9c9a37051c7774d0f9fd2373c76b43b785f20eda5e5c05502592de65e5835916f1338e1a98ce186a22dd266cc6bd0fb9043e086810f0c49334617682eb16d9333e6c78782998f08ac84c4cc58c4a330e08984b2997f31146fb4cb789fa150265ac481086510b622587b3085a41da249c2fb09252d1e259875909592cc659884f5168d32ce0018876996303240638378995f0ad41bc4cad86a60e02651c3670ec1325e78a8fda9923360c3484c8b86da179c20244278a36109a5b8c36d16e20cea2aec6b9074d156e17583fb02362eea26dc64d0c4a156c2ae427f8f721edc305905304fe136a1f4c6b90f6e1f048298673218a14e41a681c707d11f5e31b87d699130bac31f86be990f17242274c858d561012640c66510892b5e31d8ad698ff0bac8354c7d85ee291263dc1471ef131d66ce90b721ad31c62e48bae98df19943318ada98db300417f4c69845615d221fc423087d14f629e8c7498cf01340964495823e12525b0c66d16c130e62638c3898cb174c1a68e5498c718a46fa4c6188c2060262ec6051639316e08f8d791ab12f368438bcd0679315e1658dd297570d9c5d54c538cc2198c670469589d21f6c34a4c4b88c210ca623c66309d1310e08f8d5898830bac5dd4c3f83fa344261ec4c3224d2cb627e83fc8ef7192c5ad457188de108c25c83c9091e10fc2b8877a959f198c4224a3d8c7628f43884abda13a1942548ca910b8616fc5674a9198b6170455e4a85950a2cb45484a8b8cc62a2a447c88f0d3e0bf430085ff0f952b8e2378d52957f2b8c2df85c1157d2b8e63685c315c5306e60d8922987712ec25f84c31241307631d86391749306e25e84c1188d304664b84c51875301e64b84c912552e865db84b917212cee175863b061124be4978c10966b0b2c1c04b17962e2c845a684b916752c5e59a8e65098a2c5a59acb1b097e2cd2497c4c5180d24a65d084bf1715248e4978923097224a23f8c0030fe130665fa833a965b170c5964c0f867a0cfc04a8bf4981b024c04a833e97ff11cc3e34bf585ea0bdc0184bd98ab208325d5c33f067a025430b8baa977718b4859486790ce2d6a5d6c34d07f9223e3e1888e97571abc1b390a9067e2dc615e840496c30cec228862496b71abc1b383fc8f5f18c42e387ae96a718dc6b34af58c6219b417a85590c492b1657a85bf0b822b1257acaf50b8632025a0c54d0baa307468d4af395e616fc2e08ac295e72bcc2e18c7e963b084c17e4b1188720cfa57ec20f22e92ad6100821c951719843328cc4917b084c86b48458c7641f23eac4e90eba0e123c0c3b5086d1b6e35490fa8537382c32b41f983f20a6c42241f983f2063450a44e789e2280a0fcc03d0536280431984e70d5607e2273c7a50f0107e62e4829b007a0f7c0fc8e6906be1f5404b86db04be412a0fcca0103f10a6e07e803d09ce11d457e84e7007a11d43a385910535139e01e818d09ce18cc70685c714291dd671f8b7a89cf06344c2803d031a139c31987750d5628542e388ab21e91dd601e818d09ce2d4c50a80970b8e2f141da83db07ca10cc45e80310196392c3ba834717591dd65e283db117a0ed404b83e50062156423a866d0c660bd43128635144228343ba84c513b11dd6511896b13d219842e184f920f9139e0c6803d16b628520c6c18d007a1dd48478a8b0c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c8618143006e16140398c692186050c31783131f420df41c6819b026d16160758e1083371b5c89b86d91ad904de7048ddb01d6091c09b829f03350bee00b827f0c6643244e74017a1a6101c31786090c1a12cc318859f0b0a37948698407218631a4001862f04fe18cc58b800d0c12183425884b308ca005c17d8603071a0e6c49490c90c4e091c53584c514c5189e70483051ad9180e8698407218631a4001862f04fe18cc58b800d0c12183425884b308ca0c4c00b41f783de07dc17e42fb8c1a182413f862f096618c42cf858518d2430c0b78cef19f60c4c0b7862f0c660e3449483051a11005e08d86830d0205dc07a8045218e02046dc8017009638842468f810c0509fe63490c321a2182430684b109fa12cc2328517211e31a486188cb03ba075c0ef86310c6609fc17d8c13193e31d45d142fb8c6218bc3198c9d0c0618c430786830c6623246098c9f01be38a41a6835117d6097419d427f8c1218342588517211e18c4243848b04fe0bec8598a190f061ee427e86310c4e198431b8cbf1c7a1ec42d08a1484ff42cc304860d0962145c847848b090e143c27e86310c1e1a0c50c89ff0f0609fc66789aea1bf18ec69390d6a11f31a486181dd03be046c31790d3062605dc304860d0966105c040804b1c42123484750d398d2430c868c1651c4d2f0e5e18ade98d32bfc63446038c0618c43198aca8c0718c431986028f371b4c3cd50c98c5e3b7450784bf13a5431e3188049044207f410f86830d0201141798294a18b18c43f450c38c6218cc6c450b7881e390a118c29f0461398e05582989b47368c2998e6298d318c43178c69142d42ce318862f142d1b660d686d8a14319ec849c1d70a321512845c67b2115423e3188633166d229e31d88a697db149c3b74bdb97b62fb2006c6090c1a06dc006508b8a2a150283dc9f9023e261a634c6310c6627cc25d8a089197182430688ca96b31904634424b96b2092a694c1b70362219a286c2eb0c8208ac58e85750a1a1cd226fc34f208e0e041288d2887830f0426f86e6a0eb0d9c1d1506b875e23341d442778ba609da830c589040e44ca82fc25f06813aee75d840d1fb9415e02680b6856f11a415b503f8c9614a41fe4d5b86b218ec30a8d5b0f0538ce0de8e328c2b08ac30a503d853a08da81dc633206719ac34350258a0237da3cfc79f076a001236fc47314a21b7c1af4a3d897628f280aca5100aa0d7a806c35905e20c8a073c27301ce422a169c72d05a53dee15e82669b0719041158efe9093360c4244b5584262d526eecafb04262a820a5cddd02ae052c7bd500b805604a2801c10f02511b7e08480550dbd400602a81289fe30bc41924fe9837a064a1dbc02f005a0eda7e3ca0b11f6072c4e24cd793ba274c28089d08573080c15c91308e9304243a481409933332464c84bb19ad3f0e23984b09f7f272c50881cb12013ef622e85369efb016c02e830c81c7172c071428d861a3df402d828c9f6b14441fc4fa1858208fa6f3c11b20b92b5e0758de700b1187e3168ad68787187c1fc83af0786312a7bec309061a06b48c34d339a6642e27b6c6230c2e12c27adc5d3067115761a482e10ab92f7602b8bdc971718fc5c54d638c7e358c2dc48339066336a7aac20704791b96080819f0309044608886e4836706cc0b281e487270e4c1c486868fdf1fbc3ae4f158b964212596c34d16593c3607580589e1713dc272485985da2d4a06bc64701ae07ac41e885910a6132425d801f002a3c2c0948a510fe53c2e0318061062605e2701d0b723892376189901e90b3216478548b3869e1fb242cce2310b121de27c84e890b3035c410864b0c6a19443db90531022367442c47ef8e961fb2082c10501fe12423f6c2ed06491856178830887d305f436040d787d21854323864b01ae034c83a8d030a562f141ed88dc8c2b0fa4325864d01ae034c00186151176340c2958bc507b6236a30ac6150c960fa43f6835f0006192c3f788c30cc2225441e86151c0622cc27c855b1166008c00a83eb018a16f42e18877069202c42b38d5e9c07000c1ef88b88fdf192c06b80d31a062944295811b178a0f6c44d82eb1c0643da3f6c0d701a6340c2958bc510fe0f6c44443e9907a3c2c7868d0309fa192c32386351e2a1fb43f987fd09ee12ec3eb865106b21fbc1a283e89e2b3c540318061003e005409781729e2b340c0e384fd0c6a231e41784f70976231a786c83d1e16034c062806300c2007c00a8143099204b40f28d589e17191c4294f078c96019c0318f0588f6148425b4ee5a0ce336484c44d18cce0bb42684ec39d8615bc7724eff85e20d3c1844efd9c760dd2645c62309651b760a286dc98f31aac64547af8cd21eba3f0cc790fc10c9e2e88326949b17345264bf38cc22fca5f7c6611805082e316820a9053198c414413980ba04e2378c05b0de106a60cf81a885bf1aec5f741a78116069a16cc2df05b2037a649c4f509ad2dc620282bd16e20cfc08a8194914f229c32948a98bca22a228dc51b0edd0ade15b8d1486d70dac1b480de98db07841d34c3798da32aa3efc7df186e13146494eef9eae3ba40a38f7a9dc714042dc4ed78096020a756c091012e113274ec093012e0eba74ac4b31d17338c25841198c2a185c08c4c2da21e00125d0c4fd0a8924a64948ba097932f246164e699fe2) (ReplayFast.packedGroup 6 0x13f42909053138e37cc511517d8b7e26ca6cacd950751425e2df8a20807b45dc21d847b068e425c60983b5007945e66df905105da262a8bbc599179145d62df8984a2e70d443eb517188f614846dd864b07fa1f1c0dd8fe8961f2c145878df3169d2f262df8a1496ff2dfc5e4516f8c9a191c2cf516d81ae377a8b5c64b22d31e74258516588f614846dd864b11a21e747f584b699ff149c67f516386b216e288ac125024e00c2854cc0d215115d631e857498d310c463442798b8209e2644c6611911410635c911481c70b84071474982be1d226afc5cb1abd2fb63258beca02b11cc80a44d38cce134a5b8c36d16e10b6e2e582da9a0f1ac4683488f8c5a223a1b1c5c706c532263168c889aaf05246ab4d5f8692357a5d5c345175515c6279857095c713cc5714f8b8b923e2a81bc0f10f693bd623983a903293bc62719076924b3bd4492840d08123bc277ad041206e103c77a5161857e08fa8afc5211b863fac468515d8c821852292c5250edd0936115824ca2b7174c65f43dd824e0f741ae4fb984be421a71ec6291c7922ae2e888aa91a718c446947bd9f72172435b81d703ba22a41ff87bd0bee182415a83711f72172435b87a503f2111c225915980a2369a884c6332211455e6a78caaa2ab2a1445151538dbe12ca5bec3490d722df2073c24301cd15d62a685d50ae9068e0d281a30fad4546046918ea29f11d4528850f0f160ed4257815d0a850ef66dc83bca29b12cc0848b469a67370c13f8bf117891e461788d3287d711cc528835f00aa0fac01683b3095a12cc0e08790a17b42f4184514b8c761f3a895c36722562d6a83ac6af068a41d2872c66705e21ec2249c7790c5a124c3d847338c5a198427486d121ca1d7429983828a5f38a429785311b3101a63998e0f00d232f28a0c35118c624d43eb87c30a6245028a3c2ed0cc20fec08d8c370a6a2eea8a2c3510c6e44fc85c87d70fc614d48a0c6a3195544f66b187db0fc61cdc3a586a3227a471289fc4fd0a6222c40be8136955718fc1a982eb0c5a198427484ed0d262eec3a0875d0d421404555913d9956367c707513b9b1e24d286ec4f721b944de7d58fcb060a3dca899c4f90a6d44c608f89bc95bb13142818adca25b0dac87a88a88bd317a41ff512b8d5e0e941d182b708093bbe2308eeea24f0264136880c8eef03243bb512581e202d2891c99113da0d4c4dd47138e260ff23a7c1b503d203241b844d989b21d3c19151158692172c81d4f9581e23e4602680b09f1b3efc0f38f9c990b192c6424ea78c92190c2cf4ea58976228a751cea31d4a3a9c1228f949d4b09241218ea49d473e4475182471f1944460248082a21f1724884c6b70d0d424e31690489e4719fc8494eef876a1b9a74bc1dd0a851e3e016878e9d0b3bbc7428f2302aa3a5a742c14f02923a125bec2e10745052e0a58b7ca20b11cc7ac50ff8b9e0dd283cd079117940e607690e280d301a40c24d1984a64032524ca490fad0b0e1618d189ed711143c0410b82160652786c91f1ead3bde0b983109a1f019c06f802907412fc61d98bf0994f0fe43734c8f84ce36cc1304c23848e3c3246bc30511ad06fe0df8c2298770ef41d04c29989e334c25c8ca69803018407b80de816709ac05943c188c20f020c1c69d1a1d04ee09d91f5030515e62be857897e3104c4394b35966a300458e4bd18d5622a42fb4925a072102c77b49238cc62fc248fc923123e30ec26584c5124923de47988f7097623fa5e7c4c30992323a5e4cbbf18520d3c5fe4b7f97922dfc1ac8bd097930d4c1a88b6e8b0f161c7d04b7d9f3a3aa40a78f6a96f32f5c5e44b6da09a2efa5b4cbd716f20d445b6835316d12de65bc84bb16fa0d645e74f1b829e05540ab8f1aa1f711ec25850c9868e4322495d013125543e64728961023e255287ac6ab207d2fc6332866717e13d967b2843d1df543ce00e83a0a1e3372c0068d46854f023415343ef80ae0fba01ec433189610dc06d803d03260fe2874c055025d439e026812ea1a718bc17090d18626389a675c16b001a33aa682c62f06263412864c34103760cea861c1d70a8542ce47d89f5023e260a809d0131311423e84788e296db0d441a98b6ca15b13dc4a2508f9292072c49f4fe9822a064a7c3c0f71f03012c0404ecd81ee0212416c4f510593ac604b809501260d0c31183ae9bfb17346fe4eada09a42b48234dfd87be3ab262dc2ed18b51f5631487d4909321246ce46f187b61dca066c66b01a2033404b80931bf90a9e15386f09ce309bc1368f389cdb0d147224c3785da30da71dce3b1d6239b41358e709d6309b41378eb09cdf02540498e6e9d5f02540498347067d39be1a2833e9c7739bc75782731d9938865e0844a9b7300bc01682f89aff172c5d74cef87be38ec5264c9f852e0a647c382ae992326b427b89a898d300b42408c13875e3fa41d44beb93f213dc50748cb89ee27ca464c9ab09e626a212ac66904a91fbe4d584f113591b661a3862704be3062313c0310322303a301c29701e602c2273c5590432293217dc4e7141909fe290870e83370d446488caa826f0d443f78caa80e7183c3418681012a0244722829504e10036861811b0c12183486982fb001a05dc00bc4170965003613f8c69002e00346bf401798d2430c0b78d1305f6434c30686090966100c33d86810bee)) (q (ReplayFast.packedGroup 6 0x19741a489c08cbb11ec2ff83f909fa0d241a38feb0cba1a4c6228b0e8d271974330847b0bfe0fe427e8347007a25cc6f983510fb61b4434984dd12f61c244bb84c5228119761a3865d0d2a13e427b91451352269c38489a5098a2bc44c546958cba11ec2ff83f909fa1a546f982ed22e61f6c39b82ff0236122c5bd89f08d2b0d1c4d6465d807a38f22ffc347007a05f432e84fd119a17fc34a8e3d06920d1c360897f135a27046f991cb1c951b063608b7b11091b0627b86c116f625ea360d14516f6324234ac3470cba23347f58695142213dc5bd89fa8d2b0d1c7f589b7068e0d247f589cb068e3fac4c48667007a0d1c7f585ff0c521f248bf817d05aa1fb22ffc34700d23fac51283470cba233427e817d00d20d2401e8b7b0cc2348c5f584e90f921f6c8bf89b513920d442ff8e0e8cbb0d1c3ce90fa8a0b261c044898888bf44fc5554289851218ec32887b90e96117c4db88b31395117e3608af113450a264c589a10d862632082c34f1fe102264b9914112e901a61a380891fd601a2044c64708f6394c287916880d30d1c034803d069204144b98349068e00f403481050cfe117c3168c91136e268c40d89ad0cc21f24829873f13160bac6ce808906a6426449e85030a0a424c37d822b0e01041633f86850cce117c14484dd131225fc405897b12ea0d4431586930df641243e484eb0e821f6c0e5917f0cba25c41788d9d0c7e419c823830b0a0614cc154810506a90a26333845f0c5a0a242ce86e5013a1f24276873f0d461b9417686950dd21f1450889971292474412190988f8b12e44ee8aab131d1ba64dc84b913811b96733869488bf191c23d877314a211643748c2920d60fac22f84030ed10a26176862d0cce11ec34a8e670f9213b42758bbb0e7e45fc35186730dca272c4e0898d0a6e0d6427e828913851b963728a1912a626842c68d83143d1b9673384cd1c9632ac0be8d9f07f2335427e8537132d1a564ef89fb137a27c44c984f915551a4e315868b09d108de4428351192101a61a48347007a164433f8e190b3a3684634864708f613341d08c29095a12cc27e879d1a86107403489cb138a1f142cb8c2680d310744458069130a260c3e2898880d310744588069083a27dc3e289f480d32fbc46e806909ee28343e28a0a80d30d44176862d0f9213b48bf86a30d3e02748e28e4b1c9a474465586930d2a04740cf86e501da0b2431e8069225e212c2ec823691bb26cc3e289b09163165c50c488b92a625343e2894e910b26f427b89c08e63193c2cf46c39cba392a16ac34f05a912be8ab893487d318fc1ac87d70ca213f43dc88b10e960fa20d7c9a9023e23aa01ec885068e0d245cf84af007a268c7f5867f1c32165c2cc897305d626a436182ff035e26ca361c69f1b2a1f0c6028ba9209906be17589b7103626b44da881706a63b746a085bb0fae41c40d786dd0bb2176c0e68730807b12bc5cf834706923fac1b988850cfe00f436183591c32165c2cc8313125e407a361cfeb139500f62578b9f068e0d247f58373110a1334342834f007a0a2427e850f077616642cb8ba911b90eee1a782f1227a3672144c47b11620ea40be879d0d8612c483984b5041e0eec22f907f08260dd201ec4af069e2e7c01e901d05122ca4287888a85130d1c7f59097173e165c257888508f619fc70c859905122d3458b8a48a12f2f6c5a7501d868e3fac4c484af173e00f44bc852d0b2e221423d859905122c5c1fc84fd1b3a1f743dd904d130d12be1a3898b068e3fac4d08349131a0d1c01e8885173e40744c883510a5a31a423d909707521664257509789fa165c2cc899f12521f5a80ec67f1c32265a5cfcb9f13312f6e28780fc973f425c80e8bdb04d2448c27e8d9d0fb61f743f187370d7a1a8c5cf8980a2470d1c4588289135d425e1a489c2851318fc1a3879d02fa31a423d867f0d0a0d6436086a10fc616e434884fd0ba60ea425784b50bee104c144844ea03b0d1c50c8feb88f614848b58dba97b719fc3418347007a11ec7f58bdb13d93fae1a4803d137600f44c8803d12f209a46ca8feb09fa36743ee87e30d7a1a8c5cf4feb88f60d1c701c8b107521e747f584b49b2b0d4c31f867f0d0a1cd439b90530eba1a44876838097b7148413f8d9522e12e7e17590d706a633546e9838321320bfc36e80ed04860a7c3c4488588f60d1c33f88850e122e7c5288c2920d616445e04b9f86920c4c1a4834717b619fc5cf837316fe4072699c47b20d629425cfc5211b76192c1fe81bb0e2522165ed803d068e19fc23d835f16f634cc08d906b110a104c6148b9f13d530a6323915308b12e7e4bc89a705da417469d863b173d2f6e01e847b068e19fc37886e9178a0f4c1ef916514a241ac25784fd069227ac4f691231c512f263da828e807b00f45bd847b068e41ac5e4803d08761bc41af83d3189612be23d88b10f3a12ba374c6f108f6191c3b98a5108b20f941e9906b0dd216342578ce3096500f65e48597179200f46148347111616642878bda985300f45e485bf1c06222c2cc850f1851380e1a4888b09fa143c2908599125e39045d4488b88f60d1c45883a90f3a12d425883bb08be166483f45099c0637ca1e1c29d0a1100f68bb9175179216fc21d834706921a1401e858b212e45f41e1820f22f10f0e1ba861307861e7432b888b0f6e) (ReplayFast.packedGroup 6 0x46c09980a1862605d2044c0890f723a82044c03d0026046c0508a510fc20d3c17886670c7618a4134874b09d2411c7f88101035202241c18d370ebe052414986bd0dee0c248b39119054a07d412b85a709a60612044c03d0026046c0508a510fc218a433384e90c7614cc4f88487011102861a782f1209a3d446a087b90f8605140d280ff0dba1d2c3519143208e3fc41c0870b011a0a746cf80ed06aa13fc0e840898e96439482385a71419004e01e83470692004c24880890762040c33f80a1069e05fc2a440a18236294433f81b517e6261c51280690286348c1a782f10c7e02846558137033621243ae86a3140a133c26984ed0b422882050c34f05e214b40e3854509fa374c6b180ed03420282081c08900260ec41a782f10cfe0d241a3810d036a124424d898705fe1cd439b90530e7e45fc3ae90471fe23934512863f186e33846ce8cd523a21174154814d0205126e044801307620d1c33f8349036a122c31d834f114e194c0e387b70a8a414c27e8df31311122e1788d3e87630d1c009867f069206d42488089136e26d41a983b109fa38a21d8c67f0a8a05fe0e388a68113004c1a38349007a0434248898b0cfe06d45f989a1011213f44b8817f0a12267a0bfc9710a5a046c52882ed1a460d444ca8813101e267c4c986371be6130c245846f023a04843ed87dd0fc61afc39b874b0c161a8c17e822f195647441d8817e836b192c28b83fd0d5a06d4389449189220d1c1a486b30cfe0c4479182370ec222c2248c67f196e004c33f84911092071c2a444918b2e266222fce87029e3c9222ac14d1cf510d61c18d4f0f050fa64fd84bf13b90eee80989fa864b16744d242d5805a007409741c5802a007c03082d480270d241a38013064a0eec33f81c514a2046c6c989c905fe1a7c3e1878313950eee17582ed16c90dde6718e04864b0d244ba41c58ee611cc32386b318521b7c20983b30962164467140138112043401e83490a2e004c4de88ed139613040e2859d1371004e28b8349139619fc1a483470a92145c19289c90d6605ac4d18349007a19fc4e483470a3208dc28b8bf309fa06bc4df8823131a25d440f89bd127e3d7423784f30c7e18b408e8121002640341dd8377045e1e1435e8615138a16344e143bb8c7e1e421bbc5b1138d004e31f874d0ea21a8485386bd1912197c3f1845b0c2a08bc34b8211076216ac009432589fa0d1c1a483151c5105663278312821b043433f8549038e150427e8d93068e3c8c1a48237064a05644db8849131505660ac89a1069e40c2192c9a3139626341ac9030862b06bc21a42d5825e05da11bcce90e29058e04584d508aa058a0d7c2d513960d644c6413b835e2442086c3470692043409d8d93131104ee33f897312ea0d4434485410a9214643bb83772061043601e834706921a0c33c867f064a1a240448519021a306c0f18548821b19fc2a48347007a022428c81970cfe19e43418349064a08dc0e3810d025604ec1dd815986a240c209dc9ab119226a40d7813b08de12440998158821b071c28a867f08e60d7c80a8a51023604a408683e91852117c18a898b13460d4c80f43e988e61a0c33c84a707d2189222fc2ed186e2d4c4e443bb937e26f489881f08277268c0d78f271ebe3ca41a9813a864b0eec1928d93136d0eee6c98a06864b0bb42a085170a2a0c944fd847306be4054528811b02520bfc084810d0d3e1f0c1dd8625116e0fa62bd8768877718d4323865114490c9680981f0846f23ac11b8d93120108de11b82898b2e23e211bc8ed11fe12bc8b981c7174105fe076817e83e335dc6be417f864a0c8c0bf81f1093507164df89bd139225d432a88ec811319fc2a04069a0f623fa01ec67f1c320d241a38069007a11ec11b83bb051219840e283e90112117c4c583530a5e156a22fd1472281022604484c512ee0fe6378898087d307141448349068e00f40348237077625d44d1898d0cc211ec1f4855b098a1b420e2c28906920d1c11b81c507f227020e2c28906920d1c01e8069038a0eec3268b4b160a2be46ad8a3687f333444cb8b7b1b2a41ba144c3471fd628441a483471fd6272c1a48347099a11ec01e80691fd6071431a823707760a2416a89b6851326244e589b71342199c176855b0f9a1c244ee84c511b20a247a88d9f1a810eee7f58a25141e261c4e484cd077626d422f899e846f0714326863500d20d241a3803d0a3e3fac1fc85050bfe17ec11b85348bff2fac4e489b51556267a2fdc6610bf613dc25d87ca8bf726a44de91450e6514d63308bd716d21f2a282c9870a0a12ec4bd451f868e26b40e2834700d200f47f586350c9a0fe45078a0b132e356c4a443f994222894601898921ba27ea0e2c069068e3fac01e81c507f228947f58a11136e27ec33384f70bf50fe61a48347007a01a40e283f91fd6294408d89cb068e28444c489b71342199c8e282d505da18ec5dd87371ace14d467843f99fd628920e2c5ff00d20d240e283f913910eee1dd89b487f311ec1a3806907f213f44da84cd0777261c1dd899e838b11ec2ff83f909fa00f43148349068e3fac330865d0d26221427487db1bee174c291851f1d3a19fc342916d03891a4e32e8349068e268c55986930cba0d2434a84c512ea0bb436086d195121c244dc46c18cc200f45dd46958cba0d2442c89748d27))) (q (q (ReplayFast.packedGroup 6 0xe04149822d0f11017e08d91c50e6e1d741c1834f133d00f604480bd0206287401e8a05068e26d40098a0f03a206144a8805f133d040685e8382817b08bc0e881f30cfe19e43418347020604dc0c28101053a02f42ce898e817b056c05e805f064902f62ce89d680bf0d3c23782eb0cca18b43208d8304561d043a286d30d7a1cdc3a587b10b5e1f8c3af90d705fe085472690470aa2153c2a68ee30702047465e82c90e3e1c8c24c850b017a017c2f0857682b716744a041018cfe04040a1822f03a207cc01e80130cf21a0c1a38103026e1f840c281b5127a20044a2894d12760bb41a784b902b619040f887410eba1e3477f830b023a0e041c1822d06aa13fc29b41b58cfe074433c8683068e040c09b811f02b61d042cb8999135e360c509415b83e612e4117846f0cfe199401e80130cf21a0c1a38103026e1f840c2862d04d21de42748d7d0e22048408e83c70792165c4cc89af1086211c509864121ca15442a681b4823f165c4f9410183e600f4009867f0cf21a0c1a38103026e1f8432381d1030a0d240f3812b04ae047c4d488f3098e040439b91c50247165c6c4410183961d740808122823f0d1c0c281d10cfe19e43418103026e07cc11782a900260d240f3812b04ae0a2425c81cb00de310c08f815a855324f44718c5b1289095e12b81cb053a12f408f8f32853b16744e742578b3a23ba117c03d03eb165c4ff41f3807a004c1a3810303a206144fe867f0cf21a0c09b89ad0cca27c4505846f03e6265c8e289490e6a1cfc6c141f3907e20ec176862d024204744cb8641069e25246c187410d7a1cdc3a587b10ebe435c82385510a9e153424c871f197a0e020e8c089069227241a48597138504de32384730ee630a409b83b70826338a0c2c1a90309066e2ce8597033504de3238473026d06a62cb89808337191c23987731852116436f83eb079e3a2a0c2c089130d05fe3428d8c826f116436f84b0824726a465589fa82071644044858b142d02ce32583b319fe0e82044c0b30112040c2458013132e02cc0448103238a1a7c3e1904f0166040c044848b0246263c3788998824702240598123007a004c3f084e50206273c8e2869f0f8643dc2c989f4824702cc08180890026471434f87c321ee282c009859313a5043631490448207004c1a389ad007a0d1c00987ef01660224081810d097626a2086c3470bfa26a2081c3470166022408184c5134a1bc44d74103821a1ee439b810305fd0436826898a82070bac4c540b3802625fc05984c5097625dc1fc897a816700f44be801312fe0d1c4b9834912ea118c0cd89890c9602cc08188e6816719e434183490112004c1a38973007a25f44ba897f0336262432589751272193c4b883130c760d3c82687b90f6e1f0c3bc873f0d4635f477f838112f6090c2398a511fa6049c1af85670e51022e07a803e8113022c0448970811702241a4898d0236022c52880b30b3227ca059c08b0166004c2cc8a088207072c09b41018f1a1d740e58123218102ce08f80b3020212ec27b909d0cad040632580890236193c0098347069219fc27e83fd11d20c4c389874f027e05d2059c11b0026040452880b3142212ec4fd40b382362944059803d020612ec720850113dd040e31b80b306a200f4009811b14a21f8417686290f06199c3dc87b70e9613a482983230d221694506410181660bb43338629002600f41348101020620ec50883510c6e12bc8b989350b76141c89d86c3033e1ee43e184cf0e9613a426986a3064607cc2d091d1053a03b48a84103816600f4009810103360bb408d8a5103a227ea080c2ed106a20dc4fe8a0706a212bc8b989350a061b0c0e481cd0f721f0c080822f0309022e05982ed007a040c086817f023a06a40fa8351095e45cc49a85030d86066c0e481cd0f721f0c0458185106a08be3a586a3225e0c8c81e91d083eb281c0e8ca1908de195c82887b9041e1de438883c521fe15545118bf7143d06a601e8089132a05fc090811d020600f4009811b14a21f8405982ed0cce0224237865720a215fc3dc820f0e961de43058e4d0e220f140d483c7079207444cd81f50aaa43fa0faca1508a635ec1a684fd064616a411741d18cae083c3dc862904d218e45fb87b10a9607cc87f8843036b126424f41a993aa43fc4ec855517ee275a0cdc50122e505fe08d8a510112264a09bc6570f8219cc33f8d9902472cb429c410d8236294400989f10026040c01e80b305da27f423786570f721de43889051078a083c50490ff141a15545fb8a0a8207046c52880130206274c25f89f08207046c52884bb098a273a059c347131602260098347011202cc08184bb1359040e0598089007a0d1c00989ad135625cc51e866508de36fc1e2861f041e26bc2a590fe81670d1c044811b14a226a2046c54d16b1022600983490112046c0468a51138212ec4de408d802600f41a4808910a2199c31d808d137e25d42378dbf0c3e1944107854b0f72270c3bc8bd521fd02361a48089023629444de408985e218ec134834f0112040c8268f511a821ee43db87c3028a03fc0d086dd0e96182c39f86a30dee1bf48a190471fe20c241c091670de61b2c385808d1b3e0a940fa80ed06aa095c0e8842509e208bc23780b31b7e048a081c34f0236004c1a48a51114e0bc431d834f0c9e054c47b8d65038e) (ReplayFast.packedGroup 6 0xacc1484387870e0e3a289c5130a8d1b064ae85c313991afe50584f913cd1ace4b485c313cd1ab662581f88d43394414a46979dd23d5c0a88f9c8d2b155c0c246938196036c0f44689a14a043a32fc4fb13cd19762df8423219917ee5bd85fb1789196e49684bb124d16c633385b088c3233c230865988ea41aa32ac79d07ed11de24586c685cf11dc173853707c20d82313c44b075202a415342d185a2452230ac48513dd14f629e84e88bff18dc278850115790b0e0ee82c28bf70f3429b45e989e627fa2f0ce2b20f916ee330866319b916c63318bf88ab7419c8768cac822f156c4e840d781ae045c61745ab85d62bf22d4c7370b4b0ca452845a18e7e2cea2cdcee317320d340e3855c8b2b14046e4429d852a080414e458d85ca17da2bdc64b0fb115be23984da8ab713d44e6455193a613e44e6454f819241b229cc52701bd10f67889027087a408228ec64b0a4e17a2117cbab037a148411744278d5e14742138c6d0a05109e17286af084d0dde5f68376884f0b74281842683e3101430b81f0845f1e640ca82f716c1044608884b2816b03cc05a4003800608ba12bc00304ad0aa600182a8854f000c15344838006120a164c00305910fe600183f88a6f000c88a40bd800602f229ac0030f79136e00184da86ef000c1bb452f80062f72161c0030585147e0018bd08a23000c36c450b8006189a284c003122d141e0018f8e8a0b000c60c42d980060b621b5c00306d5140e00188a8856f000c15b44ff80062fd2272c003181d135600188c4855f000c15744cf8006345225bc00319e5028e00180a286f3000c370433780061bb216ec00305b9037e00180de8063000c01842e78006412a13ec5d3069a321210ec0030a2e1d8437a836f1d2e22a20e2cda9096d04b62888fb5196a0fda06bc4fb139903162e8827c80eb099c7bd82bb0809019e2e480fd0a9210b40788da700be007483b40218c962eb200fc66313b100562e6844e800f0cdc0cb40038042000c0038897000e00842ca859b11b5001e00380210ad61674033400780ea005400380211cae007c42f812d10ea071203ac021000e395c062406780063732032c40b1fed018e175811b1a75008601087fe80c317240f94021904e00841bc8f070042035c41e8d0b00c62234440887d110612ec82687b90ef21c441e2806700c2106a031c85310223a84010807506f2019440c80630c7618e444d858f113d018e3dc87371c4620f40318061238a046c0b981c7118d01d63f3802101ae050c685802100e9034e1218cfa80eb20f44298875105e13dc272880880cb034c00f8f07032a192c003806700c6322c03a4021800e361435d82e700420d2417085cb221213546f7887500ca0184267821d1d02090c741421d848a09247a0402189fe0054173801f0252008410e80071b0a16642f9886d0a0621d46a3839d1e75140e0038d850c660e7c57f44ff802a0b9c00f8129004208742cc886d099e294443a44d5800e0d246c2801500421eb446a44cf80ca018479a8e7f048e3ce2248cf411d06091479c43059f5e3fb41248ec685cf0b7c00341c580ca21ec7a4415998f63d3a06ac155029e3c82062c59d0fe1008e88f86d71845001e001882101aa031400a8021000e2254431887f004632cc10e82e704260b2c0e240238006001c44a8159117e008c43f41c580ca018c7b8872f060a3ea2011c1c50cb61964410800300ce018c011801510be004c7028d03096613f43fa851720b2230c63a820f06c622e2242c6651925118e2e0882886f3035c03380631bbe12d2003c007038905660ac81c5904e133c24281c50fe61bc43fb41eb8c76387a0e2c1eb038a0de441384630236019c03186f1116e18d469d82eb11350de641386f1111107ae030806302f2118c0f58379111a071c08d88211b26238439c88a4890b124426787eb090a0712248c06300c2124408d8177090a21d2074c0e901d641a20e2c063038912461bc84cf090a018c24881c50ff5124668184fd00ce018c70284851e1620f428b81c500ce019400f8015025a1ff47a98f4309221fe42b78cbe899f018c030814b01a6031438c44af895e3f321bcc82101aa034c2ce86f906f2133c2c884d506a6420a26ac00300ca22ec5ef8862899f167485f44bd9f9a3eac257c56f1fa9129e35b85f6893f16fc2bf449b84923b2a248c06700ca456c7b4448b88ea0c7a241c34506ce303489544818c7218ec520446380c2018c0bb44598b5e2d621fcc6310cda2bd47c743eb8dde0c321d8c64b016612ca1bbd12d06d632121a8c8cb14110c965e18b488647004c148425781263c220d6c257219d03fe07f81ac862b0d1c19d42ff8c563272164d11506b90aa63358625054f120c2408030835b06b4153419b8d6216440cd41898312152214ec04f04410a4e27c8948851319843338c0484af06541a1422f812a3922116c1bb066a3fa20d7c315035e26da10acd8f0ca107ce319868683e30d9c0e8c34506750736826905520cd06d60fc88d0830b0ddc839415b897e12ec55c41378d5617da08bc4fb139d040e7388efa817b0dcc5fa8bcc8113045c46683fa80bf112c36a8446807b2bac2e08cda80270d1c13480130112040c0c281d1017a283c4da8a1d05da00f44fc8a510236471439a87370e7e45fc3ae805f039607344cf8641069e04141858eff1b06)) (q (ReplayFast.packedGroup 6 0x3fd41a68e13047e153c1bf46cf808a1e5414c44e7868e3914367853685cf37f427382e71eb11c6e1a386ce8de718ec32987b90e6e107c4ba46cf85ea097c84390c90215093623a8b91119d03a612688fd049a03a426189f701d2132c12689d90de22852126c24d11d2093407484c3132603a4265824d0d9e1bc44c746cf849a26622d4c63b0cc61f3a126c0e9049a16a4473863b0ca61ee439b82eb083e36243278ced11e6163c2438bf711f516a62d288e6849b03a412685a90d9e130c4bd84c30c76194c3db873f05d634ec0a48cd51b2627ea367c4c3137916a612680e9099618ec33186530f721cdc264877314a21bc4882914f0236045c20f86f32295132631d88430ca509f608d8850849b03a426484c313e203a431d86530f721cdc13e824c8b4b18ec32985a90f7109f626484cb0de2169458d424d899218ec32987b90e6e294408d841f169103a6074824d1339093e12f8504849b03a431d8651049a1ee439b824f130a435c109896a849f03a44a7424d81d2193c18c824d002618ec32887c10ce61ee439b898521ae107c107811b1856285467785cf10a61f32126c0e9138d05462e683d118a103a607488e9049a03a413e893b12ae25c432b87c30d461efc38d82cb23a6084c1278151053509f6074827d133225c407486cf0ce230f44c946cf81d2198c2bf87390fe61adc33583858026234a13ec64f063209f42e5838484fb079c327831901d21fec7ce424d81d2263209bc63b21ae1b3c1218b3a81d3212c43180e9026e09f4473863b0ca224e43df871b04991cae83b81f8849b25544bb82cb00de0934857427d81d218ec32887b90e6e107c08d872b117a294487c4137826e03a6074864f063209f441e89390c7619443df85af215e15345ac81cd107f174c37a8988907b18ec32887bf0b5e1ee439b841f0b161cac2d490b30a9a2d640e685d3107a1bd4495483d98fe1bd44fd472b8e6e16a44718c7f128909f631d86510f721cdc4ba85c704fa0e16009885284fb107c7189131123903a631d86510f861a8c3df85af0c9e0c6407481370e5609f43fc91d3070641c42c58a8f069a2a542a6883d16b109f60f3863b0ca21f0c35187b90e6e193c18c90d70b1609f41c2824304923e5c754823d0036020a395c1e7211e3e7209bc63b0ca21ee439b893f12ea22f44ad40e983ce193c18c80e9041e04dc86f883e826f03a4107863b0ca21ee439b90d712e903a60f385c70c7619443df85af0c9e0c642c580e902563d5c7ce90b3211e1534115857516b23fd47df85d31c2604da074c58b03ce171c31d86510f861a8c327831910da03a443a87f900260e143958f9290eb079c31d86510f861a8c3dc87370c9e0c6486b827d002621d213ec63b0ca21efc2d78fc70a9a07341158b591f7e09f43764875870a1cae162824305220ae47cb40e983ce18ec32887c30d461ee439b864f0632423c00989391f2609a431d841f070a0e0c02082c505420a4414c82b908d63e5c75481ef01d21caa436c9750c7619443dc8737083e046c677849f954e198c24f89ba90c71664425485f9c263e842fb42bf847e3e8415f8c848f8b091c3e248539c5a4422425c63b0ca21ee439b884b1b12214620f8980909718ec3288843906a1ee241fc7f91f3920f62e98c849077367c18547cd91fa283460589e88d7f1f340e686be906f1aac3d248358e6e16944c045398a5214e2244c48917ed20be2e085bf153520a66478342904f16fc4af482197ca2aba3f3c7e713c11fee3fd898c831700940c5458d8b921632268c62d09a117ee6b985fa800f06ec00345198a32430a40fc64b19fd0bfe31482fe81cf0a7c07348198cc62242283c66d0a0d204627b8ea4901303645b84801858a449a285ceb10a151ffe3169102813b199c04e47fd82b6305a288ceaf0a21141660685048ff7265c0e588e88ff33a4c4bf47f78d6e1e920adcab702b6131456447f58b964422230c6590866036c09884608da319ac6a286d08fe7264c2798994833b35f45cc819d15c51fc633e867f052107362ea81cc8fdf28dc25d8a328fdb046c5bb47eb93ea13dc50547e789e2278a32fc65f13e91f764bd84fb12f11f664fb84fb13d11f5e0bd810902f11f2e1a38bcc8f8b0a7c56b470f8a521c3a1fbc63b0c722ee20c7c18f0f8a0fdc3118e328f8b063c1d744e5814609ec864418b868e00b400c850509ca09740c580de8ecb192c06f87650a5212c23dec1db05ca01ec07d479d8d5640fc2818c848f230dbc87a44278d3a109a3c6cbb309762e923c4c19118f91e164a185bf129d1dde4c885bf1339196e5e7865a8ea311ec701474f805a11f45a34745937a13ec4dd4739a21a264a149c29312851cce4f984fb13c9144e0ec85128e5f170466e4723958e285238cc99109f2265a37ec6610df91c2e3308663178d1c0656585c119351bf63318a228df7264c27d8990871f0e3c4a246d98db242b45314695827a1a5237bc54d08de187a379c5bf16291bbe078829488bb07341a9845d0fad1bb66ae8b3a8adf18cc2b746e98a6e2942372c9ff09ea2792370c4c514111b7631885cd04a91b6627b89488dab13dc50846d188f6136a350c6a1052111762ed904d0f861a8c0e6845d20e232b40d290388d97132c25f892685670904159468b8d1625ea363c5210f451b0e2e78d74871f13ec4a142b38476) (q (ReplayFast.packedGroup 6 0x288c6428133075a192c29081c48393041c0cf81a3130a437c107863b0ca61ee439b841f0236173c0e48361078a1efc2b4864f141a2764262858b0822253c189824506fd062e08382350fb2041c506818b13ed08d60d1810701d2144417d914b0cca280a0e4c3db1df9068e0838a14833f041c4e3418b897618ec083864f130a0c4c2f0415b897611bc51e861f078a152c1ba4107893e08dc0748143031644140ad81a300ce067c4b089650c76194c3db873f0f72198c25d8811020e25620cfc63b0ca61ee43a586630b8238d4648914a820f1d2c1a781052112067c08341a381d208dc24f818b02b6146426482690286072400985c9035e229c0e38aff0c76194c3e186a30f721d2c4bf81a31359072631d8663102212ec32987b70e7e1ee439b81af114e072408389731036205c4db813708b9041e3a5863b05e204142d3830b020e11bc38e41a390a2437a0adc18b046e127c074823509be019c8828599086a17642e0815b034625522ecd1050cc618ec8a588110bb21a2a21ad1050c76198c2c584350f9e17040ad818d0cc625a44aa86f712c5137e88280670c76050c26f8663086a1f3c2e08960886b1f840c6c6c70a42063211ac0e9046e062c33686310c76127c32987b720a6004c8878519046a10d42ec8b4f1e02419a2ecc1a3097e11c62cc89d2886b18c43368013221e172431d86530f7e16bc2c586ab17da1e442d1820f21be28dc5a588870a9a028c8758b58846b03a411b849f0316146431d86530f6e414c25d84c9034626241a98d9d1dc613f44be81cd83f21e8a0d1c63b0ca61ee439b90df083e0474090858b08e2437c175863b0ca61f0c35187b70e7e414c3dc873706a632b421a9067213207340d1813701da176c2ec81ef109a08d2238c58b0c76194c17587b70e7e050c42d8a1f17ee11c44a9821104560a322d1c0130b92168c048c09501220a5a2d1c0130b92192c5f6879118f2028c73180de8a3344140a184c909bf18ec32987c30d461edc39f90530f721cdc418897b13f6107c1a98cad086a419c8808cd48993004c3d7418b846e062c033863b0cc613241a88ac70f9d062e0c58237093e1724009863b0ca61f0c35187b90e9626bc2d184de831703a411b85c90c2a1fdc28c8aff0d6e2f6c07e860f2142434c84581dd0bee1c143e5818b0329185611b849f04d218ec32987b70e7e1ee439b84c913e618544c086910f9a2862348c63b05d63df45048847143212ec22e46158026146c2e4864b17da1e4463c80a301be02ac14c85a3841e437c4c045a1815611222adc709229e1dca29ec1670969127e11b849f138644142cc853d00cf1adc5ed80668a7b193c49788850cc6256c2e0857e893f08dc2e4864f0026270c318849f17b603f4887842d0b320c4c022800e893f270c11b863b093e156c4e586530a7a16822add1050c9e18ec2c5855b0b4219442cc892e8b431efc2d78805011a24fa2adc6ab0c9622142e98c8507fe0d3427e855b0cc618ec32987cf0f72168c30585a10ed62c322d0c7b70e7e201443a8b3a8ab718ec5858c1514a6194c11585a10f6d127e4e180130f5e18ec32987b720a6272c24f853d035e1a4224fc47b0a7a127c6fb453d8baa201224fc4fd04fb06341d4423784fa127c331863b0c521adc35f82370ca61edc3dd90530a7a185436686f31a3e162c2ad46f38cc61ffc8a546158c76194c3db90530f721cdc6c98a510a82046c27e841f1b3a2a14598914a8a7b18ec32987b90cc618a429e88350e65156e30a8c5f212a316227dc54d0baa2d6213ec27d0b9e18ec11b86530f861a8c3db9053093e1adc35f81890de613ec366855b13d91bce31d86530f6e1cfc3dc87370f7618a4366861518be2c943e68a5a8c2b16fc30a418983121dca366c5170ec20d3436688a684fb198c13e87331055146635b85188a37172c401427d8b9618ec32987b9093e1dcc13e81898f02062228cc5190b96004c37a864b0a2e1d8428d87130bce150c74b84b7043a0de46b446bf8f16143c0fc875088b343dc2a685d508b21efa11bc2370e8a198c31d886d0f9d08de528811b0de5062631980130d6e44243fb8189046e001224fc49f0cc61afc85a914b0b7e277c25d89e28d7f18ec32987b90e6e198c23986bf229616fc4f186630c76194c3dc8737093e11cc35f914b0b7e131441e8599139920f6331863b0ca61ee439b84730d7e20ae220914a893f127c331863b105642d442988a309f617044af482ba09a1ee439b86630c7611cc35f88a30fff170441346bf948e137224fc63b10f6198c0748143093e42d445185bf12f241343db873f0f721cdc331863b05d6437c20f80410b16277c08e882b1286279c108854d0ffe08ac238828c893f193c43d831301d2127c31d80130cc6144441e858b0d7e228c4bc85cf002641343dc873721be107c107811b1b220d8481485a3205a17c414c87a9206e05ea35fc7af0d7d21ee43d89e484fb1cdc13e8b7a90f7198c2df8ad9229513ee33184fa90eb08ac49f486d8b7e26ea288c5cf00262dec8af903b178a35cc092812707a600c4230851104be218e65885f50d41214e54887ce90a3083c26f45a78c7618a475685a721c9212e2df8aa890871a1477e44fb8b7e13ec8a5483d8c76194c3dd86630c5216fc242914b0ff713e44fe47cd86a604da376cad3117a29b21bfc63b0dda) (ReplayFast.packedGroup 6 0x2e5463588bd217643da010c5a1150a010432b87b90e6e1afc35c8541157e257c32b87c10ce6162c2df913309fa2bbc55186570f6e1cfc31d8e1f02362dec56d822b0bfe2cec0108ac48d8b15044b246bf8b86170445e8b9a8d47349c45e469192ca131400f855122962a6230fc213117a1c6444745a18a82162c24085a105261e143e786650c02198c69d811b16f629ba2d0c2930b42182e3e78663130915062cc85410c3e03dc0428f810c16020230fc54100820b7c2e386310d76193c18b800f073e1522305c12706c1150602082df0c9e0c5c02086bb0c16364c32783170b8e010435d88af0a82174c0f684fd124232fc4a9415983b2056230ac5cf0531182e76b8085008e03d442183aa8c0f2ca42628b148c07452c5d984c5171917f658f84c5169517a659f84c5163117863dd84850f72198c3fd84e88bb724044c488b513f517662348b668b6b11fc3258cc30f8d169e4bd8961117a264a2d1c21321bd168651885c3144d05d67c080f502e9163e1398f1886af12ec1ab454b8d6e40ca29cc6bb2065147e5f185c3155914664108be51095144651485c314bd13ce7348fca8553142415444e58be21392008c46b00220a52275c8611d8a090c76d44e581f6140a26fcc771972108c66d449d84021df213bc253093a09dc40c423b847615fa03ac669041201d224cc1db0a7108ee24c87ce816b02d42fb419381b6064a111c47b0f8d067611d8d1d033902ee05d8223080913467d28fff1df23e0c80c86c5206913360818f36899302bc079843e898744d4225449f812e030c02f449b8daa27ea24cc6390c761e3222ec96109e6258a0e5c9c90396283a21fcc11094d10ee06c8261086b0cec0dd9086885b170c4f243c781ba34e20c5d14b03150f0e1a9892e875b180c148437f80822de21abc4c312610d563338bfc830319ac33b80050f3e06021a7c0f108910c362b3859e85470a8c258427d84fa3ff217dd0171dbe103c80742ef876641fa173c22b11f50ab67b0840b1ec50aae7b28f60854b39fc1218e808547036c38641b7836e46a214dc781000a445c86d8e50851b171c2ac83748347068c815427d9d92103c7fb427b920e24144818227121108de11b88711d7a091c7e442379fde126c7d9415983c2140a0a3c147048e05620a3cf49028e3dd210ec29f043908d615282ad1da90876075824700e30b5c1ab807080cb01947644181889e06020f2c0c901b20792108c27b187d01960328ffa83e7103c20687ab04923f5a0d7d0231c023b9a0d1cee7081a408a0cfc5cd03e5063606e917a83132e9c534822b1941056e4168838823b13e427a89fc821b25f4279897a81d3251c2798944813f17a44f9408f898a14fc84d904e8083023c020899c811f023c0868041033e03a4047815b00820474033882f0cc6027a08ec15b0b8e023c318864f00260c4c08e8bdb221e03f4007842d026f1664022411d81d20104047815b0cc61ddc04fc58b0d6e06343e7809f026d0436020815b011e198c8828a510ee61bc408d914f034604342de8189105d04360868e3d0239068e4c884f51329067e5ed87f2833b0b04202418d9c7a268208ecd931605023e047819f0082063408e8738831b056c047819f00821ce402080e907be0484107899709e225c44ca87ed053504866fe8cef149a04940938508823b265c26284f1132a2f4c4c7408f8082265c0d1815b0082198c327808f023a15fc3e789290976163c60e411d808217044ab408f8346010404784bb1325023e02089710082067c0d1815b0026195c3db90530f721de42e68631132617f44078813024204742cc898f035e123c1e283c70b16266c2a68bf705d20bbc24c87030e3e1dc4047863909a1023e40a86570f8219cc3df85af0f7243bc305877904d2262c336808f132a06744d0864b0b462fb43c884e52086168428f408f887613340c689a115ba17542ba808f0d920aac8ea85b4835f11b423789950b161ebc4cd89a10baa1a3c36484fd04fa06ba0d1c19f220a056a0cfc0410e32056c33180410422068c0cf85bf00821f3c31c858b0f190846020815b0346084410e8b95098a2dac5c2421d96f62dac1b083c5132e198c31485bf09d6181c262843f17110846331811b042216fc5ca84c50b322e12108c10d15f213142cc8af68347010433187770afd067e5c984bb1729062e88d8ba282b701044cc4137843a1d8428b90c30e29041e4fb84f7141901060838041130a18ec32987b90e6e04164b588bd129d01061348107130a068c318819f020a01043fb89b2808318ec32987c30d461edc39f87b90e961cdc86f82eb1a7601041a79047070204dc1e141058c76041c0cf86530f6e1cfc3dc874b130a437c10782eb1a7603a40c581a305ce17444fb8a0d097608444d98667069e0414844815b1075084608380e9031626140d182e713ee283425d84f705d618ec0cf8d3b023a213c32987c30d461f0433987b70e7e414c86f820f0286168c5119067195a335483882a31f7a0d520e4c6672295062e083819f0316285431d86530f721cdc4c282eb0f6e1cfc2c5894f143604dc663834d0ec2288a0e2c0450531062e0c58107033e18ec32987b90e6e26140e4866f0346173c20f90df0082083c17587b70e7e03a40a1884f141a27dc0ad811d0b16280c4a78a1b026e08441158cc70b3211ec1a6830d051a))))) (q (q (q (ReplayFast.packedGroup 6 0xeaa26ec5c901be3e2c02f417789ee25820bac17502ed12fe06c80db0bd5124e02583ec86af0d5c60343a5a2160e92246c317035d122601784ee890f087c0474485897e13144f8442d885a35ac2e48427115e017c21782dc89073d6c81241e58b2634c40f290810bd60ce2240c02d032911de31d85ab08810d56330835488e307ac5d8444380260d2a220c08f0081047608e87e6885b1aec28944278d721632208c6630cb907263118476835735ac29a40c38186189a0b1c1ab02c5062e2aa869481ef062c2bf408f882203dc0718d5f000e023c0e483390bc60fdc00385b115b2110a1bcc63317fd023e21083490672109c04741c986ce09742ae8d2906f2179419c40f7800e03dc56c841108c210b42888a4b039228fa216c00715b211c4216863b172e2a846ee8b6f0b860272216c00715b211c42168ad90f9e1804220442d95b210b4238ca8d16562bec58385c303911186327845986ce39bc1a286af0c962fb41bb879109060b7418b81db074d03de07b84108883199c556442d8a3e194c17687b90e6e2c744b34411882210b40038ad9088238f2221c7cf0883110450a442d885a110c327831716fa0d347ad86c888870b842e586bb03be15741a690eb0d9110b60038a19000e259c22187830f721cdc31b8661085a1f3c4a589810dca084c3ba4443800e1ccc2168e3c8823001c50c43b59b7236921c7cb8706bd0c167f5852103690b2623982c8852721842758eb684cf34cc5bd8bc5076a1182128c365185906263668abe82f73644002406ba06e1572003c00700d6264c2c580071af208f42e380410c6210446af87a902f642d41c7865f1aea08ac132417b82f601ac003844302f601042088d5f0b321ea4170834904a201ac2c580071af208f42e386310c9e421471e8c5f0b16171c3188ca519522ea4115854b191a0d94211830482f71e142c5800700d6307432987b70e7e1efc2d780410822357c2cc87a905c209441498d79047a193c4908317031216fc6178c59098a13ec62a817b18bd06260c487df04ce2cea208c2510526162c003806b183a10441c786a312c11046035800715221044221c5a914d110462cc80070b1601ac1288293152238f44fd8c1d0c9e104430087fc8823001c6bc817b00810a4e035858b000e35e42e380410c62193c59c8b2505260d242cc8b170a962ccc4c2817b0b7e108c3bf8b3c8527001c0358b250fba162c60e8a870b86182a128c00700d635e402082511abe1ea42c58041128a0b8411e823684a3162c003806b183a19443dc87370b4e2512035c06b04a212fc2cc898e84a3001c035858b1af208f4020825105c2357c3d4823712750946128800700d61bec2c582930b3226441e4898e85270a4c3dc865107d318e44cd42938e6e1de4247893b18ba255a128c97100d7162c0038d79047a010403583e904a20a4c542898505c2357c2df87a9046e28c21f4c06b000e094414987dd0da90a4e25d897e84a3001c0358d791272162c4c1822b0c7601044c282510ca21efc2d7808d0aea20fa128c9850b1612fc2cc8a2f163e08ac0bd8b230f0617142ba406b8c760bac03586530f721cdc86b8d3b0ce219bc2c580071af208f40208785117a09442cc83e9104e25aa128c63b0b1612fc243848d0b32124c85189d880d7001c12890b50b1635e411e8041052616640358acf129d01ae1be806b07d30b846af8045046d01ae26e895d12ca01ac4af4293897e12ec238406b89ba01aa128c2eb0c76162c00382510fb2197c2448d3a84a3162c0038d79008209442cc8c6302f618ec32887b90f6e1cfc3bc89dd12a6287c4f683c9045613742ed8b3b12de099e0ef834d0ab909462c58041097e16644eb894113b205ec22c83e882f7328c37a85e701ee099c07140f78a2e1bd46518271011f05642a1407d8a421dea035c3c900d5018e20c817b0fae43a2003c599000d008607b8298800f00842e78041069215043278629000e09442c58d5f01c61ae41709041008a0ae44908317052601f41d3834d00c6023c2628b85171a2e3c24090f6811f18a45ca86f3176a120432940638c760bac32987b70e7e0c2c099806302e501f681b8f951df901ae27c86570f8219cc3df85690f721a9c04791330822110c0d2806b00de01f2128c9710a820104010863b0ca61ee487782930c0e162c07190410bfa09442f489850b7e108c2d94293800e01041498020890316fc2f042939abe038c1708045057208da003c53f1282131449d802100824104003854105261e142408c8114b912063c2858b0902194c3dd8021008241043148485128d14fe2a08948800f15041498021008218c46ec8a37145a28c432b863b0f822af433984fd0a7e071c07186b92082157451a80070bfe28ec43384730c9601d226ec63b114222f2010c5410b42162c010861f09ba1a4430085f90c7218ec38c86028c03194c3dc8737117a2c7438c86010f9d13762a0861f004201042c585c70c6217f431c84dd0c5243dc3e787b9003e131435f461f8c3e257c30f86c509f2195c3e08673226613f4010861f0afe198c3338aaf036a31ba30fc0210b42150430f86f08de718e431d8bb28c3f195c85d861e8de3150426e80210dab18a432b87b9188e261235fc4dd1a42383458240218b1616842a080210d7e1b042a084c512c91afe2e186070d7e1b3626286c08d7f) (ReplayFast.packedGroup 6 0x17ac729854e840317c43828281040107fe13f85c90bee018406181f908623bc404b8e0d00c607fc6588cf483ff17240f48c8700c2030c0fc84311de2025c7068063039a13d41ec85c9190e17dc3ca85c91fa20c4c2c88e2103fd0a0625481ff8b8627520f4c0c303f2018c222913503d212a4492841b13a907a603185c900c244d406181ff03f210c477880971c1a0a040798cf50ece07a477b91371bae05c448a41e988623bc40f4428180c617240309135018607fc0fc84311de2025c70681cd0bee1c1427a80a9009a08040f4ce5303d1080677b91371242375c0b8890283ff030c29181f88187018c06181cd8b92127a061c6c70b92112c031806100be03cc2fb81cd0b0207fc1d48db7018507fe2e4844b088e0144030806300be03cc2fb81cd0b020a5c0c8857d0cd61e640ff86870fd2371a0ffc683065e13520e6c5c90896017c05ec0f31cc9025e341860f210d0186030832d0d06025c0fc83c100c619ac05e8709039a34448b78208839b19ac21783c10e12187c22885790c4a3a9c04d40bd812e07e429185c900c20d14341809703f20f040318431085e0ac404a866b04c2006c0158209017a1a6c7d640bd825e037c2e485f7099e30040798c8707da16742558c090082054c4994061812e02f46dd866b00c2172404b8063017a1a1c0fc842f18e2394c3078e33067a12dc27e81cd084e2f320e6c5d30136164c062860f067a0d3450b86c9175216ea05ec4e303f1025e2e4866b012e1a1c1988d42812f018c2e4860d0c660ebc0c88097089a43a43f490f0815b00346e540978c1a018c1d485c900be111c06480cb01e602a42e485f70c66098401783ed0b26148404d40638b9219ac1a381cd012e063c031868721a602b414c82910156000c2fb40ad812e17241a3866b00c61a1c1f881cd015a0a0422540ada1a6183c1a3851b0b920a5418a80ab066e17da031c347012e063c35586b7019a197c05680bd032207fc15380a30182018c0a8856880c70d1c0ff867b012e1aac35b80cd0cbe063c0e682a70146030405680bd0f32172433580630c9a0a72031c66b068e31c435b86ab0d7207fc33d8097019a197c055818f039a0a9c02080a3018202b405e81e90b920c4c11082010b3e111c384841900c61b8c74288fe8a5f287451285d514f90a9e04b87a683ff025c35586b7019a197c1a3818f015609743d380de817b0d1c1d786231f720a9a04bc1cd068e172433584e3085e02f40ff80970d0d07fe1a3860f21a638cc6d99087096e02ac32e4097885e073404b81ff0a46028a0ffc0bd086207342718097068e172433381ff006214bc0568c868ccf0d1c14c87f1015a097c01840bd839a10c421784e3012e0d1c2e4802b00320bdc2858e33210e12dc05180ab0532199c35c86ab0179199e33583f11bfd197e2e4844a8cbb0d1c2e482950532321c12f852e8c5718c436146278822261230fc5c90bed186e1158ff28c2b3cfc7a582451d19181e7618eea89b318b483c449b9d3e3e141238f8885e328ac53e8a4f0bd21f4c51c42538b82094c17884d886a3004c30a413b82760c020c1c46903050c9e2b0810e86433e040bc42798d52190c36d873d080905de1098c94820f09e41908724818b0d4430d90b50b9a18c41938beb0d6a360464887e10cd61a2c06281770c0e126c39c81071a321d3485388bd0db10c9e30d87e10cd61ae41f8834902ee42d42e6868b0c6238346488607064e126a30dc59700822faa195c67f0886148419546078db21aac3f0866b06a20fc42c587eb0d161ce41158607068e0d140bb824b1109181e7f587e0864f333c10986d8852f0ebc6db82a6826f173c09b82970ace217214bc6790c3a1864308861b0b9e181c1eb86cf030d04de30c83270cf219ac2e78137052e33040608f6b0f2a00ca09bc5cf0ace113c09b81868b2b18fc1ac85948c1718b469046078c620dd433b86248c03180425646038b2e27522fcc5f91dd916ae31485990b1616ac3608b808c0312d423f8228899b25442e1821312d9040e08184cc8bfb006c80545f9881a40ba2f4ca7916aa2baa2ddc5bb1c5215fc3978aec850f00cc14345e1841e333a2dcc63f061233642dc43eb85d608ac1f588bc8bb708ac125c8bd0596092a2e2c5c11b1516a62d48b7c89b30d6426c41998596084c13c81991869170e75d8fe08b6703d43c945b189f626122d5c6530f0618e462645a9862e0c4c0ed855c8b4f267c50e822b12a1068e0d189da8b430c4c2c6c92112a115a610d8219006113d627f834285e716642e382f306ea1e542fb42f385e617da245c55d0692122a118c29f048638da0f7c6250ac637fa073c1ef01ce090c118441189ea1042119c6310465080625184ab0401115606480c706e103be077844882a7356478d84551aae054c74744559e36115473e44eb9eee05347cc445f9da64024205900685cf07cc27584091db1055617388e88043172c01041499872117c0aa81491d310ae615c8e13051d150672d8db2804311ac0108084887710ec0ca8a4489d713ac7e2453fa2c23e8472a45358482347419d451f8b9e156410c837489171bbc350439f8916042c1fd42518b8e18c41cf866b04a1144e0f0801587be005489c8df88a2319843328cba89ef18ac3168b3689df0eac14a417782ee2592081cefb020609cc7a642ad855a3a221d5c67d0d0a)) (q (ReplayFast.packedGroup 6 0x18c415440b588321b3a054c00313a9008e01c80230461025e6d78ed7089d022e526800680db007439540679442281421189ea80c3165c189405f930a17545b14057974a299c59c88bd1599003e22e80e9021a168c3f9400395fe171c31886b70006159c0078c870e0e1a1c36e81370185003e001859901161adc007825100c20fc41cb80570d6e171c007859904a2000c04581e11ca2018431590d521560fc41cb85670b16017c03383a10f1610f40d786c1022e38f46194067801e1adc2e382510bb217da030c66b06ca0a1a02fc0030b32003c86a85970b16287412886310b8e383404585670d6e2d9c2fb8ce30ba62494025cbe1189e2aec5908a59007b15342e2400f8006162c2e386310d6e00f42fb800f0f4a08647bd804b087e004c350404b801e18c42e3801304a9003e00186b70b8e00f42fb85990116159c2cb8631001e179412a90d51bea1c1c439805f0636012c21e80411861017e2f385e5038e07740eb892504ae140c00f88650d8222b443c812d1182056c16587d4801f1adc2e3803d0bee000c2cc808b0ace165c86a8873124a007c4ed800f0b562f1408b400f8b32003c4ed403d807a000c35b8599011608440c383f1050a1db42cb834b07e20a146cb8dcf0be2162c2cc81cf21aa06541d08041015100f63c580030d6e1664045818707e20a146cb8df4801f035c2d540038b2e03f4036800f03be075c0ee858b0b8e1adc05a805f08d2060c00182b70b32033c50e8067019a44940c083f10696143c04b8d2300c200f40ca8de306ea276c3b485b3099903362c5805f056e000c06640678b16003c0eb806d016a0774001805f056e019a067c00700cf019c066c5c7064502d600785c70d6e17dc05a800703ae145406640b58d6e171c2cc85f7001e075c2c58515019a02d46718769077e0dd2066cd6b0146019a05ac6b70b8e17dc00781d703ba1454157850f0b32077c6308c2d07e2004c221876d1c16025c0548195007b062c01e40a98b320d0c310831305e6068a04bc39f071e0f941e984f480db145c00781df0d6e06ac003864b07fa0ffc3b788570585018e2ab837480c32cbc5b18627168901363168410801f01348f18061009a441c009804d0c621adc07c85c70b320214007406180c2013407c807f0732171c31886b7001f003c3434061809a0e441cc86310b8e152c17080f90d6e0dd430c86130aae17c4119910920c610ac21b80b5000e04ac03482ab0d1a320a026c5c70c621adc2cc804d03b20784031808500c2015c0038d6b1c1a17dc2e9809716fa01b426e8513190e0b040958da71242006413d81411d09025e007839280db013403186b700c2001c6b581e103b20e8c5be84dd22b203745ed817e80c7171c31886b7071a0e5c2a583f10c3200141ba8781088a41943d940618b8e1adc2fb804d0b320784042806105821632030c04d0b16015c2ec85ea80bf033c06885ea80af41d402b881d02b1015e2e384a6809b1adc2e385f70b16364c2e3843f097e078a025c567063606ba01ec019005a073c1b1401d80c6015c2e480610152017c02586b70d56015c030801d00361ac435c804118a6018c33f804d1a4603140fc84fd1de22914174862100da00f426b84e9214e1f6c2f482fd012e28946ce8b12815302a4643406d8b92162c14b8374809b015c5bb8061009a321a030c0570b920184223405780961adc35580cd00ae0f841e780630cfe0f7c1ea806d09fe1ac433d86d10b3d01b6015878880c3012c35b86ab0d7219fc18a405780c21e8c15380630096172435b806100be032c225805101e244d433f818f0bde17d402b83f3018a1aac06686b90d6219ec33584fd02a201b427f85050a1611ec0c8820303fa19d436884ab0082287414e82ff07ae0ac411b852f09a10bfe62982ff007a1f24829855319be2d0466d42b192520f0c5d4429d80820a741eb90310ffa24a45d4892f0bf2315c52c42a780c6012c2e4806100be1aac35c8cb080c3012c2f7805707e61adc03186ab0d721ac433f867b0cd610c40308314853b031417f829c80c3006c1f183d90b3e07e477883c1148a185c310858920c22c4202bc04b00c61ae435885f5054e0f8c02b804100c20c4c2f48aeb13920b2c7e042a7854e07e43d182a7854e012c2fa80630d6e1aac35c86b10b920cb40a8c04b0d561adc33f80630d720ac42e4805f019217bc358802f02a20ecc1e583b90b3e45bc56a432d8cfe19ec158818f0cd6017c065806d032211ec06280cd09fe00c426d8769065a141421c81fd0526010450e8a5714fe28ac53e8a6b14860d4c403432d9962017a153c04b00c61adc35580cd0d7219fc2e4913508960a9c0fc431583f20ac606682a78a4610c477884ff17990a7601e8aeb18a6272454f89508097012c03185c9043e18c4706858b0b2e0a5e02081fb050301841898a1d0c36025a100c6311efd030e2e485670b16321c02784c88097172402586311c1a162c0208597143a0c4c2e48061012e08ac42f8ff2812f01044cf406180822542025c66b0b920184061843103f23bc404b8e0d009607e41e081cd012e080430b864522c20d0a100c5911ea907fe6ee8a3e8097018c3f4804a83d329ec576821316ad07360208a16809707a42e48061018607e42188ef1012e38342178063039a321c0ff870509ea0f6402a804b0082080450b85910a42) (ReplayFast.packedGroup 6 0x1d62e5807481e32ef46668cb919be16545fd40d59246010437287cf0b7a01d6170848a804b0f341ed8473004e0094606882503a601d406a881d008101d6239863300e9035632388de80eb0be424e403387b611cc1ee80050c6600cc32587290e1200cc8af864b079a0f6c23983dd000a004c31980750802100c06a851b01e2032422a886901c503c63da8765056a0aec14740d58c96004c1b7851b0316065406640758e1200cc8af864b079a0f6c23983dd002612cc09e905b00ea146c066c03109fe417a03ac0330c9611cc25686990a4e12cc0df83dd0e12004c3198075104a0eb452886df211a03c422a8cf9179100ce3848413037e033406a818d0065035620980cd14a20f6c009851b024a06fc1e6847307ba001438480130a6e13fc12f856f075a035436f908d01f217cc1d540f9996232bc5e440f185b20eaa06ace0522c20832066ca51019a104c0df83db08e60f7406a80f1031a0dcc16f852a81e31c6c11040d58e12004c31981170bf607f42e5904110c61e92066c413037e0f34384801308e612d4256861714a21d6c7b780cd036a139a066d0d9031a0dcc11c87b5096e13ba019d0d904721ed425b828e800b1c2400984730cda19dc334866b07f61dcc3c08005031a436c0668f91053200cc64f40cd8cd61e0400286690cda033411c8033806610540df40d18ff225d2063c0691e5d03060e588fe8163148432a8f048097012c50e40a381460d42057c4ed17761a7c1768301149e084c55840878a663f8a027c04f0b2e252a041c47301062d1a027c591009d02161098ac0809f16740278d2d061e046c5288122810711fc1fd404f8c8e34b4187862f009e14fc7d082411cb208f48b081fb047e384c00d802b005e17f40e880c901b20374041814107420b4425984b514a211ec5f9808501a2040c22e88e502a605240d585bd010e2a0454183591529021e4898c41152d021605780b100260302027c6471a5a0c3c317810f030a05140428259010e03540e4804f168e12cc089814c809f013c6b88d2d061e191c0a282590c5e188c23f8473027603c41cb8349015e031c156814102a623ba078cd2d061e1ad40788229233e0e9a078cd2d061e191c0a282590c5e12d415688ef02a603c40d540d59a5a0c3c3238145010a0564696839504b217cc5d740879a5a0c3c3238145010a09643a7862f01aa0e541cd838b010e068c2cb82e50f3a03e4015855f038503e65a381af08f611cc0aa8153038218542a18cd701f23d9a0d7c141035d068e2cb81a2838711fc66241a385c2087a06acd2d061e191c0a2808504b218bc0ac80d50392075c0e184b5095a188c0d141c39a5a191c0e4830f028a07740e181cf03b1070e35a86470ac6159c696830f0e9e18bc00987e50a3e086c14a83a70ad2141c15d81c30b6a0dea0eecd2d061e37fc0ecc759035d075e3238d2d061e18bc0d58600839315942e5821e835f054c0aa41ab872e418a0d1c62f0c8e1ad4696830f028a09640a6847f0452467c1d383490b2e087a0a6c1ef168d03560a2815904b2031c06a814108fe044c0f740d581aa055209dc5670e85021676680850106444406380f5003205040aa813b04863cac79e814d1e3906163238d2d061e068c0d5818483471e3c09583a119c611cc15141858c8e068c2528d2d035e07240168184839334b41878229233e15720d7c30f0372096431781af0282467c06c80db07420ef41a290a8835f0964317802b005a044c31285970abd068e0878d2d0346054c1cd80d581aa091c74441a3821e34b41878154821f191c696830f0c5e068c76b8265035e0ecc7a3810f200106be696830f1dae191c0a28e811e923d1420688ef02ae053c7968f1f073608a40ac85671bd9068e3238d2d061e068c7a38145828a04aa0d1c1a30357021404180cb21e5068e13e88ef03460e8467180db1e8e04ac3868fc2834700b43c78e811e92055c0a78f2d04523c7a043cc0d010d067e23587170531063e2078fd8831700ac00c90a50a0d06164398338821f04240c2810e830f37fc67e41818866304a0bfc337074d056e6d5835d0c4611e47228569087607240fe8434828f140c06f8405056a17da06ac0d51bc23b8206ac0d5028d056624882a50492091c79a415191323b9a0a2c473229904ee2758f9b1ef205147a7412d903e30ea086cfa31d56103c7cf40fd84863ad2074c5f11caa0ad413c4021821a16fc0ac80210882054448c402191f20564010812d11d500860ac82830e6e03f4074864f0a5a008418d8599123e40aa010c8e3026e239c32783490d72067c010820f199e04ea010c349026e1ae40cf82e10b32038c010891f1cd608da074c8e7121e243422d905d041e046c07490f882b323e4318810d0b7a383402041518bc2239a086c2830c52198c086887711e10436141852d0cc6239c086860b018a23e4096c8e71bce37e2086c62909d213c409688ea81fb0544296831d04d21e0c3db905301fa1a3c086415191d618a42e0866309d213e427888f1025b007447a40fd8a0223d431b80fd0b6d045e23a874704cd03f687780fd021b23ec2c588f881fb13f42ea80fd0b822434113890a81fb18dc33190cb0f9e107446880c481f3131c26089f080ab01543c78129064e10a2074ccef000d01b603686ac81af04546fd40d183f60ae2067c2251c2d0336335829a8187))) (q (q (ReplayFast.packedGroup 6 0xcc2c5859912460474003820f047606240bd86390d6500ce019800480eb001432586af06ce10145ad8631068a08ba002c07502aa364c0618461017a101c08c83f7000a196c6c486510f721cdc3bc8f3101a101d605e8075000b00140ac80bc80eb01d422081551b2605cc06180bd047e118440e8407023219943258bed06ee028c17287bd00f6174c05580e3046e252a071c0c50c9e326407184bb0e0208ea071cadf199625fc4d6803d14e501d66c98173018608fc230881d2226087c6ff8d8706ee339c0ed833900ea3c5434e8e5f001a368c0128d4881a335f459b40c38b2602f639880bd0bc60ce424340bd8e62114c1b3881d0bc61924357851d014502de52886ca816b19a41da86e681471abc202842706d5025623a90d5039e043c0c9824c812315ec1118335060d00862cb800b0042162c14b408386260104041408b960208ac51c40218016162c2cb80a30082173c1a380210a3e0acc14040218b9e022c0518347012200742cb858b00160f441ef83e3016a13fc04a80210e361b8c29a833d00820c4c5e683c7143a3fcc25f8769095e181c12289508043028c2e783470122022c1f183d109fe02d41ef8597001602dc2cc8003017a030c18d80c701f23e347868ce51f3a1a5c47980d1004204d2061c0030016022c05185cf068e02dc04883e307a213fc05e80b5003a165c061905b062605c2061c0030016022c05185cf068e02dc04883e307a213fc05e80b50b2e0d0419e825d06261c9c0b840bd868e153c34982570a8102de1718e628147022c05b85cf0b16025405180bd0bea04dc1c240bd85320a3c33f825b0bee37ac22540b78146004c16d40a38b32011404581370b9e18c43b1858b0b9e028c12087f110bd028e2cb800b0082168204ac6ab011616642c585cf0c62004c3258bed00d6025404880ab028d02562e7801301222fb43558351014617c4387408b8b2e002c18985cf0b16166405b808b012a3e1c0228350816f09040f68e130fe217da04ac0070b2e25440a88ff28117162c28f823d0b2e002c18980070107169c7f9400b8672162c05b809501061ae41a482bd0016159c1f884bf223a0512005c5990b9e1ae417080b7057a0d24318808b008a002c343408b8116020c05b858b057a249423385ea8117174c05b858b0482165c2cc80831282263c0458b7d1fe60d341158a1d0d923132045c5970b9e020c05b858b057a025400186310116026c706818c81170c5c210855d0b5206dc0ea808a816f020c17086b90692173c07182950b1602dc05e8e50816f173c3188349026e246a04ac6b90b9e18c41a49032811706cc6a980de810718c478a40798cca1d52033c2eb1669018e4bf8cd315ca041c4d640558d5619a4318864b08f635842bd827f060e01042c585e7037608b406f837104462bd40c885571a3a030c2cc85970b06158c2f88313168e254403c892080971aac2e380330c96012c195903a80a70f4c031404b8b2e2fb48828df5006601041898094806711cc025856107b6162c2cb830d01160f7c1f280b707a618c4029864b17da116401983051a36215c4c3806b05ba25444b68067042638fa029c04b07b6162c02986ab0166192c041405380960f6c1ef86690c62014c325805480a7012c1ef85970ac20f6c2c5830d0116215c1f280b7092e0ddc35582e503b603ec3a483b080970c140c285e50032192c5f482710b32427c1b084730bca174c2c585c70c62165c0298375051a001c2ab82c900960e84023848c80a7014c0c041858b8e05cc27086ab030a0d9c0f8418584e2171c3558bed0e1e0b7445741818cd22ad20bdd155042a14642bf417386d2179c3a941598e12121a03ecb270ca50066357864b068a1dec5d5836700fa20242948195224200620aac07d1fd503c60788302827303c409c415381e2438a0a6c2130fa5052660a84b9184105162e7813702f505061e48b96825b1aa432186690c5e04b2035cbed0cd243d43c8806b037d04f633480131afd04ee0278d06824b130424a41238b820bb413b411993a216644ff4117822e09bc1398df0822f36c41368db482272034400826f1f81043e86a81cf030100966648a7304562ec200cc197032a006401240f98b32000c48f40c78636030609581e70182031a078c0f101f20df402040f981f2044c07840f981f2043c078411381f2227431d865301e1043e2c590f7109903e641188470dd603e2036c28b00d903e640d87b90e9603e2081c12b0c66400a07cce4d101503c642a8597108d00d686c803481ab12d417784b0812b019c813406b877a0e82019c64b0cd211cc319809504120d7c1db86e8804b1414240833e800b001403586331e2900160358033004a001400987f5062e0792044d1ef053101ae019877307b60732019c773004a11cc3238a5108264532012c7730e1200cc012808900d6357a044c033079a11cc1ee80130112093c08b87090f020224012803307b611cc1ee8005002618cc06a82090b960eb206ac4410c8e192c07c4089879a0f6c009851b0dd1009601983cd07b611cc1ee8013004a38e42824025800a0f6c23983dd0c661ca408b8025027a049408c8089032e12d40d8841502e5009632586470c6a1c2408b8781002600140198025079a0f6c23983dd006207f410580d5106603c407ccb790626137c80d40f18c8e192c1ed82df01e1) (ReplayFast.packedGroup 6 0x266401d802300721c8c002801d06aa26bc50c82270ba610b403a403b9332007c002898100760b7c242809f0a22008c391884480770b7c01c8981003e29443708a010236001470d8bbf10b22dba01cc4870047260400f802300721104107803b098a437c5d8403b8882083c5ae4039800a008c4c0801f007200ec2d28bbe8077007c01d80230072010c82080168087131449a87b720a6120a01dc01f1302008c01c85a5176100e65048485000a286449a87c10ce61edc82985d10692266401c859b002d00e6006866b1235008e0028a191302266450a82eb0f061ee43db905308ee00343a586370d760d2431485d1004614e44d78017044e458c1ac900d0b5a134a00bc1f5002d00de010806d213d005e50280170081008e00688aa802f27fc0278a0512fa002c4ca90df12c6084c4a3401181da06940a9400d81a6008c34086831c4e0034318821f00921eb430680a9011202fc30484b10046389c3408683001a18c410f80490f5a07f4008816d014a010c01b400d802e003472f4017806e005c71380230c12183420b9129004602a431886830c5e18cc340846b02560a640514037804602a434186810072071401b4039a18e008a01bc023008a008c713803702da005c01c803b015a005c318862f0bd100ee0548d471a9609cc77d40398c5e25b201bc0171c4e008c05486310d0618bc3198681222236bc14c80690072028a00bce270046005c0b780f5015218c4341862f0d02067c235807f0636113c24340178c66003c2e9803709fa005c65f83bb006e005c08d803b0087008c03d8e2702ce02a4341867b0c5e0284039817e8077005c0068023015218c43178e150b3e0114863856b0b0234f46e580e71bd1005e71380230cf618cc00b801f007605b46aa8549090900ee01186812222025c2204017806e13f4319800f1c4e174c33d80391aaa005c65f854906ad005e713802302ce008c304860d002d00de01b80230c12183420b84ac8073008c319816d025500de01b801f0c66121472f40378cf61512011c0a90cf61a042fb808f0046030c2c981828047008c31780430152008c70480711bb60a7c68480eb017a030c20386310c660df416b872d2312308c3c38077006e36f40a181871a99008e34180a90cf6008c64285e7011a0e9c1d1808f015218bc18b80730931008e30780390d060cf401180a90c1219ec317860d014e0e9c1d1831702ca12ca01cc08f0072008c304860d022100e606180f7007218c4319868100b201c405a80390186164c04780a90cf61a042fb84690076003c04d40598912479422583ee807718c43178a788073023c0de80c30b2618c430786830c1a034c2e98183067600e407d808f09fa02a4341868119ee0a4401d403981f21a0c0618593011e1a0406981830ba606f427e80a9021e0a4401c803b1b6900e604781bd0d06183c19d803900b2045a01cc037007204c46a34059853e02a43418681052201c405a80c30b0a05f42c98407011e13f4318867b0c5e18cc02c87c50dae02ac88f80511b4e152401d82f11b9601f43f7411780e202d406184071bb637441508dad007209ac56b410f8d06183c19d86310c1a03ee6ff8c13035903e606180f78046106a069c0a90cf61a042fb40a78c622dfa038c0c30cf61a042c9885e807718c431785e9001e00ea011c02301521a0c33d8071014e0e9c68240a7818619ec05486810bee164c0c1808e80e302a433d8681018617dc2c9808f0306008c68b80a90d0619ec3178d05074633ac18b404386263872011c0231cbd00ee65f81e88047030c20980d3004602a433d86810b0e17da011c0c3080e18c4011821f04d200ec02180a6807700ec72140438f8a3792011c62f0086029c0118de502ae087437f8e268047030c20380a90b0a02d402c86d7223e18c431780a71bca371c6b6829f0f8a235c011814f00e209a445385e881a712a404740c38186397c00f8d13081a393a061ce5f003e344c054867b0d0217dc5f890b680e303ac03840bd8152376c1238e08811f023c72f40a781523842047c6090c1a023c09984b0811f35b4047800d1aa1023e0848633014e2f2c04740a782c2389a047c0a90c621a0c31786330d0233f46338e271b8e321c14c831b011e17a203ec00f21be029c03e90bb03ed02d605a80bd19ee091c6d640bd8492034a05ac0a91a0236d41228dd4815702a408b8d2f1a4a09ac6954043815634340218cf6815700ec01c8dc0810b021459540a98c62434c10f90c51b8d028e2f48d46811b18bc868401f8c0602a44ea801f13b6263c31d86530f721cdc06289770aa20ca46fc401f811a276c00f898f0c761f3c32987b90e6e25742e08985117a2502046c02113a901d606280f6801f0104002c00f00160012007c0050b32003a019c9850b8203e4513400f82aa192c002863100ea2fb405a80330b9a111c002803300ea09c405e81550c9618c45f680b5213e003c49186af0176173433483c507a20f8c061858b10be028c05585610ace174c32887b90f7e1cdc3bc85af01f60ba404680d10afd0236007808d0afd03ee318862517b211fc018408d81c625ac4b18711153a023402b40f9930a260c0468a8081c7170458e898481a324dc2e0894e8187248c32787df12521ff42e0914a817b1abc33482330a2e1d841c48546815718ec1f44033800a000c002815500ea)) (q (ReplayFast.packedGroup 6 0xa411b400581fa1aac0028fa122c21e5a002c03d00160c4c07e80051fe500f60428007007a018e02580f4807b18b407e80f30a9a364c35580c50c9600f40488123010d00f632580bd01fa03cc2a680630b92084c03b80a3033200f408380b10ba60b14457407781fa03cc3558641117a1cec39a85af0e7e42c41a6886f16b1018e07e80f30d56018c061808d014a034403b861b0626002c06788bd0e6a1cfc8ae834d000e192c437803c80ef03f415f406381fa1aac07a85c710be01dc07a80210b32007c355804b0c9602ec07e80f300ea0f24031808b01de3f942b38fa680c703d40108599003e364c07e804b00ea0f2403b80c501e6001c2a68079015a029c4d68cd10152018c32081250a1a053416682c707d6175c0d3407981ea0084025859900ea007c0038571002e03d4010807880ef03d40108599003e364c025800700f6044410980a900ee02aa088c0fd01e603d4010804b041e35e411e86ab0c9602ec04580ef1fcd027e04f808b1fe501ee07a80210b32007c02580071b2602b403d80778ae22fb403b8016821f008407e80f306263fcc04580bf013f084c30d809e821b172c2fb41059f763c0c1368fc481fb16442c580f481f7008407a400b801603d207cc00301e9001600285a6811700140454063800a018a063c005018d030600280c081ef001447f40af800a02ba02fc00500bd03d60028a1681e7001450e40ef800a2d7a076c005051103ae0028c5281cf001457940e3800a299206fc0051685034e002885681a300145ce40cf800a2b0a061c005165d02fe0028950817b00144b640b7800a2c2205ac005160102c60028b82815b001453a40ab800a2b42054c00515c9029e0028bb6814b00145f340a3800a2dd2050c00516c5027e0028aa4813700144e44095800a26d2048c005149d023e0028a24811b00145304089800a2a4a043c00514550216002898680ff001451c407d800a267a03dc00514d501d600289f8801f00140058832800f2884002c007001e286450a87830f7e16bc03a8005133213ec84840759296001e2cc800680bb233c00b40298b2e364c0278591005225fc03d8adf183e176c5d840298972047a012c21f17da101c32186a91b2619a469a859100b21da429f8bc1074204b4014802d00ae0efc1748c79001a037c070807d00ba009422480ef069e0b540ca810d01e6391c77b823705f612a4044829f048e021c75f8163093500962c88d93043e01d4042807f0049022603f8324810b033c7ed8ef304863004808407580ea08ac63983c913e501f62c8853f043e01f47fc8fb313e60f2404280ef04f901f629f821f00fa07fc7d8407d9b2601f40a48089049625fc25c8b3881132b8425c8acc80fb364c03e8089117a2b2c25c8ade8113364c4bf807f897227ca03ec6410e761cd42d7873f0aee3194184407b8b2e332203cc64b0a4a01de6fa858b0c961aac33580b104fe015c2cc8da88067172435c803280eb05045d1407380e601d403b826b1fae10347ed4077a00a103422f407580e6103c205845f04d63f7a039c07500e609ac76984091da101d675a826b1d9d01c6624807100ea3ad41398e7280eb01cc1398e79081239d2039ceb708123af2038c071081e102c2c78fde80e3325c2068fd704e63c4a035cfe11fb210247ee406580ca08dc14982e703e6102407e400d801a0242034c00d0d110166006806a80af00341de4049801a20da022c00d070d010e00683b680830034706403f801a0e7201dc00d040d00ce0068686802b00343124007800a007c0018015001e121406280210cae1efc2d780070aaa00ec4c28e610afe1704019403b890a195c3df85af0f721cdc062800f0dfa15fc01d8105133900ee2e08041126d001e002858b000a008400a800f003e000c24285c7164e19443df85af000e0dd4107803b130a260c49c898909f625c201dc485001e2c9c32887b90e6e00ec86b893a807712140078b270ca21efc2d78043090a003c59386510f721cdc06288bd0e1608ec2e0899c800f007c0028003002a12140078b270ca200841e28567000e00ec00e8021001e2fbc59386510f7e16bc3dc87790e6e000c062823b01a200fc247860501c6010e4b5804192de25a427d8956806700844c290fd006500fe3df85af0f721cdc0078057132600fc2d88b3c807f1efc2d787b90e6e003c11586ed117a15d44b5403b8f721de439b87bb090a18a400b871113e201e401d803f0b82038c4c282eb174d00fe00785ff15a500ee00b800f0bfe29c200ac0050076011400a8041000a00ec02585c70006007c0038043023a00fc26281891c7a284201fc00500760104003856721aa011401f86b9003e016410880491249016600285c70082000c01d804b0b162c9c003820f00862a2c08e817b039e435402c834520b606540de80db086a0e84717405980820014001803b0096162c5938007041e171c0218a8b023a05ec1a285670ac61c846cd815a8093171c43985f6808b010435c80050076012c2c585c705ca3992021c00d1c1a025201dc021000900e67368270800b0014020402381da054a002c01f1302008c01d86cb000a00e43dc87371b12107c4cc403b8046260400f803b099602dc48a811b03d500e649a8b6c804700e4011803b9302294408d8e1b133100e601d80230072260400f84c516f6046c2ad84708047) (q (ReplayFast.packedGroup 6 0x764248dd30037068401140118da61af43f1875f21720e0c00883808007191c00140198d62000a006c00d184d005e0068a54802b00344e14007801a0c44003400f8b2e000a006c04f0005002e0d48002800f35bc001c003010a02fc007800b000e084c05e400781f2003c005800d018a001c04e8094801f026c07d8085017a0014047800d001d001e07a8021000d003e04a8177017d003600b8015001e0214002807d01d6003405e84d9017d005e3368015068a00ca00ac07d000a021417580bd0136023c1a98b35017d001e00385c10179004e175863f0201000e01d8a510006159c3b94003807a066c2398013000a000c2e3858b00a603cc00b87731d2a008400a80290626006406a907f0036032411f809f0bd612f200dcf811c0e05e200cc0cb0d260c8200ac013007a005c01084730b8e014c2c58e950c2e1ae402080390a6e005483f80dd10be098c5ec4015833600f40098017004200543b985c7017e1ae4420847300a6162c74a8611024e050c079801902d605b401f804510be3a8c11b8293005a009400f80e51d363b2409c8eec8033171c0208005003205a47c380350101006635c858b0b8e05e4128885f1241005e00a85c70b16000c009803d033603dc02383170056052c35c825110be248405f40158336162c07985c7000a003408d803d07be048414680f7062e0084003803701d6025c11e8017003a027c7594013802600bc00a855900610056009802f0ee60f4c09f8127021211cc00a809307f212ac00c8ef4802b066c0038013005e1dcc1e98127001a006c3368109023611cc018802705ea2bd40668379040212ac07380f300ba0054042804d011d00563318015018500c63b983d30336034c374402f821206e48f3870d01b217f409483e5105218841ba90ff0d0a42a200dc03700270424239801b0d0a004c029802f07be04840dc870d0eb2438406d8ca7089900be2c5819b0036004c08d800501da03cc00380e70a9a00bc316800d015d006e0cd801b02c20c5a00dc19b0ee60f7c412810907ca142401090570e92162c018837902ba04a409f804b06e60dfc0248f0f1c26090400d80bc80971ae41d2404986e600a41bf84f280632094084877307a60f9401885090c3a0814024870d0eae057c1f885f5124200a2024c6170c3a04fc081403d8b3200ee0cd80f4805f001c05a8089014202dc02f8252805b3c5c0128e76802f021c2e0801700fd00ae07b81e70632052a014c597017d007e1fa801e804b103400f401d80de007a00dc09902250066010806c802f18b4057400f801e039a00acc4101a1003607c80f501c6037c062800708ea2dcc08d800d0ce200742c580950cb203cc20e90cb0f42429c8e28084801b023c002c00d002e001400a8019009203f42cf806d0c96149402a40178b32167407a400d800a005407e86ab0c861674292800d1b85005600d80170b2e00541a68019009203f453b8bb915ce30940338b508037005c2ce801f0092165c10f80fd0a7e190c002801506de0d3400c86ab0036174c2f8869d004a0fcc5f8812d05d20d6c6838f6d02661d5c0b383610052253c49d854d0c820c2c3cd8572804b005c32180191a0e1aac1ad801500361a7429e80170b3a007c024859700a1006e00b859700921fa435580170c860ffc2ce801f0092165c10f80fd0a7e001400a836d06de006400d83f301662f042328ce31a1e12a4096802f01c20d6c68380d70666050c015816d06c20092015c27d1fc2063c75c8e9f1d2208d47608457034d006e00b859d003e01242cb821f01fa14fc00c84bd062201ac00f86ab0b861e540b68dc50bed005e00a80fd0032458404140158d56224c00a8059190a03d42f68bed00b2006402480fd0b3a066c10f801f002e006c03583f3004b00944a5401b803e1da41f38eef0986170a00bc05900921fa200ac64b0056012400b801505d2006c0cd806280371be46c980c5009203f407980071a4601d423780bd08c601f200ac0050d5610146f18c79009219a41a1801506f21f4413084a308fe006c1ad812f01ea00646c9828d0b3205d4063402b802e0064002804901fa364c35586690126416c3cc81bd032a042c015802d05ee41dc02b864b18f2101401e803b002a098428185970096043c2b180e1000e03047e78fcb1e7644dc7db8f730286109407f405780b206f407e8669007a1a6c02b40598032018202bc0191caa0c4a00cc04900320012028c21f0fd2170a024c0490009010e4cc894b0456284a006c3a117820efc006403d832a0c7c08a803c800b0014321813b000a167400f807b00ee190c2cb80fd0d5619a469a807900b21c4c02b806900ca12cc412816702ca24946e2804307da014427285f680cb00142cb859d0c8603f402c801f00ee19a4355871300ae04f410f807b08fa019424987e900d50196002859d0c8603f402c801f00ee165c33486ab0e26015c09e80bb094611f4034821f09fa01e429f8d3500f63fac00b86651b263bdc03281c707da01440148a29043e13dc0628e251c761034082832509721c0429d4069800a167432180fd0b2e1aac09e80790a7e34d45f6807b02da19a4034807080cb12840328c4900e628a2038c21f003e439c16a90e9074201940388a2880f7066c002405780ae338a03cc07701d2001203bc04f000900f68528014807719a401d819c8053) (ReplayFast.packedGroup 3 0x1e000407e8a128003000400780148003003c005856b008626641758001000a2862000cee50baa267400085d5130900062ea8003001e00042ef85dd000e15ac021400786a60bac59a862d0cc2426400985b90e821af40d287370ebe435c1c082cf04ea13a4298800710d6050c078400185d617542e9800100060d4c66386bd0ebe0e04162800f15d200640864003801e0032000c001001e005a000c2eb0bbe18f41a9800300b6000400480b91efa2e2c35e82170ebe1a9416983808007000c1a982eb0c5a17742ef863d0cc2004484c8cd50ada04cc00e84fd00361d743d8846d0961006e1c1801b0701)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32690 : (runProg 6 (evenMask 217) (s32690,get4 s32690 0) p32690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h40 h50 h64 h78 h84 h90 h91 h104 h107 h108 h110 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7633 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R (R Z5031 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1796 107),Z5580,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z2944 57),(R Z6480 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4274 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R (R Z5193 u90 90) u91 91),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z5749 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6735,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4750 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5325 u90 90) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨Z3443,Z6950,Z3443,Z3443⟩⟩,⟨⟨Z618,(R (R (R (R Z4946 u14 14) u50 50) u78 78) u90 90),Z618,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5439 u91 91) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),(R Z6256 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3733,(R (R (R Z7283 u40 40) u104 104) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4070 u14 14) u78 78),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5052 u14 14) u78 78) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1877,Z5633,Z1877,Z1877⟩,⟨(R u121 Z2962 121),(R Z6538 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4352 u91 91),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R (R Z5216 u50 50) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2226 107),(R Z5779 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3259,(R (R Z6774 u40 40) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z460,Z4842,Z460,Z460⟩,⟨Z1461,(R Z5361 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2439 107),Z6040,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3522,Z7042,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4965 u14 14) u78 78) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,(R Z5466 u91 91),Z1653,Z1653⟩,⟨Z2720,Z6328,Z2720,Z2720⟩,⟨Z3805,(R (R Z7469 u40 40) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4096 u14 14) u78 78),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u1 Z43 1)⟩,⟨(R Z969 u91 91),(R (R Z5097 u84 84) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1946 u40 40),(R Z5687 u50 50),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u57 Z3033 57),Z6600,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4508,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5262 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,Z5831,Z2257,Z2257⟩,⟨Z3319,Z6805,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1498,(R (R Z5391 u50 50) u90 90),Z1498,Z1498⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6100,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3574,Z7096,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4984 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5499 u91 91) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6370,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,(R Z7512 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4130 u84 84) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5146 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z5725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R (R Z6676 u40 40) u104 104) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z334,Z4730,Z334,Z334⟩,⟨(R u120 Z1223 120),Z5293,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2334,(R Z5871 u117 117),Z2334,Z2334⟩,⟨Z3373,(R Z6835 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z575,(R (R Z4927 u14 14) u78 78),Z575,Z575⟩,⟨Z1579,(R (R Z5414 u90 90) u117 117),Z1579,Z1579⟩,⟨(R u116 Z2589 116),Z6192,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3619,(R (R Z7147 u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z804,(R (R Z5004 u14 14) u78 78),Z804,Z804⟩,⟨Z1756,Z5530,Z1756,Z1756⟩,⟨(R Z2849 u56 56),Z6424,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3885,(R (R (R Z7557 u40 40) u104 104) u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7669 u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5036 u14 14) u50 50) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5591,Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z6498,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4290 u50 50) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,(R Z5200 u90 90),Z1116,Z1116⟩,⟨Z2143,Z5763,Z2143,Z2143⟩,⟨Z3211,(R (R Z6743 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R Z4767 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5338 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2423 u43 43),Z5994,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3470,(R Z6972 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z625,(R (R (R Z4951 u14 14) u78 78) u90 90),Z625,Z625⟩,⟨Z1635,(R Z5446 u91 91),Z1635,Z1635⟩,⟨Z2665,Z6272,Z2665,Z2665⟩,⟨Z3754,Z7309,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4076 u14 14) u78 78),(R (R Z7755 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5067 u50 50) u84 84),Z922,Z922⟩,⟨Z1893,(R Z5642 u50 50),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z286,Z4390,Z286,Z286⟩,⟨(R u7 Z1145 7),Z5224,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2233 107),(R Z5785 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3291 126),(R Z6783 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4866,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5366 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2446 107),Z6052,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3545,(R Z7064 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4969 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,(R Z5471 u91 91),Z1657,Z1657⟩,⟨Z2729,Z6340,Z2729,Z2729⟩,⟨Z3823,Z7490,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4100 u14 14) u50 50) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5107 u84 84),Z982,Z982⟩,⟨(R (R Z1972 u104 104) u110 110),Z5692,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z3055 121),Z6620,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4568 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,Z5270,Z1187,Z1187⟩,⟨Z2261,(R Z5838 u50 50),Z2261,Z2261⟩,⟨Z3325,(R (R Z6813 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z550,(R (R (R Z4914 u14 14) u78 78) u84 84),Z550,Z550⟩,⟨(R u126 Z1541 126),(R (R Z5397 u50 50) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),Z6118,(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3589,(R Z7103 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z768,(R (R Z4989 u14 14) u78 78),Z768,Z768⟩,⟨Z1723,(R Z5508 u91 91),Z1723,Z1723⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6384 u40 40) u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3873,(R Z7518 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R Z4162 u84 84),Z141,Z141⟩,⟨Z1076,(R (R Z5153 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5732 u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6700 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5299 u50 50) u117 117),Z1235,Z1235⟩,⟨(R Z2344 u110 110),Z5956,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3382,(R (R Z6844 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z583,(R (R Z4932 u14 14) u78 78),Z583,Z583⟩,⟨Z1588,(R Z5421 u91 91),Z1588,Z1588⟩,⟨Z2611,Z6208,Z2611,Z2611⟩,⟨Z3647,(R (R Z7164 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1760,Z5544,Z1760,Z1760⟩,⟨Z2868,(R Z6434 u108 108),Z2868,Z2868⟩,⟨(R Z3978 u84 84),(R Z7578 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4062 u14 14) u78 78) u91 91),(R Z7708 u108 108),(R u1 Z17 1)⟩,⟨Z866,(R (R Z5041 u14 14) u78 78),Z866,Z866⟩,⟨(R (R Z1844 u40 40) u52 52),Z5610,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2954 121),(R (R Z6514 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4316 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R (R Z5204 u90 90) u117 117),Z1124,Z1124⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R Z3233 u64 64),Z6750,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4785 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5346 u50 50) u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2430,Z6008,Z2430,Z2430⟩,⟨Z3491,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z644,(R (R (R Z4955 u14 14) u78 78) u91 91),Z644,Z644⟩,⟨Z1640,(R Z5452 u91 91),Z1640,Z1640⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6292,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3762,Z7400,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4083 u14 14) u78 78),(R (R (R Z7787 u40 40) u104 104) u108 108),(R u65 Z34 65)⟩,⟨Z940,(R (R Z5077 u84 84) u90 90),Z940,Z940⟩,⟨Z1902,Z5661,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4467,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),Z5233,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5821,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6795,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4888,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1481,(R Z5372 u90 90),Z1481,Z1481⟩,⟨Z2458,Z6060,Z2458,Z2458⟩,⟨Z3550,(R (R Z7077 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4974 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R (R Z5488 u50 50) u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2738,Z6354,Z2738,Z2738⟩,⟨Z3835,(R (R Z7496 u40 40) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4108 u14 14) u78 78) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5114 u84 84),Z1023,Z1023⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6636 u40 40) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4646,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,Z5275,Z1203,Z1203⟩,⟨Z2304,Z5845,Z2304,Z2304⟩,⟨Z3337,Z6822,Z3337,Z3337⟩⟩,⟨⟨Z557,(R (R (R Z4919 u14 14) u78 78) u84 84),Z557,Z557⟩,⟨Z1557,(R (R Z5403 u50 50) u90 90),Z1557,Z1557⟩,⟨(R u57 Z2522 57),(R (R Z6150 u40 40) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3595,(R Z7128 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4994 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1744,(R Z5515 u50 50),Z1744,Z1744⟩,⟨(R u126 Z2818 126),Z6402,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3877,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z162,(R Z4170 u84 84),Z162,Z162⟩,⟨Z1083,(R Z5171 u84 84),Z1083,Z1083⟩,⟨(R u57 Z2091 57),Z5737,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3191 62),Z6720,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4740 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5305,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),Z5964,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R (R Z6858 u40 40) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z593,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z593,Z593⟩,⟨(R Z1600 u91 91),(R Z5426 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2633,(R Z6220 u108 108),Z2633,Z2633⟩,⟨Z3665,Z7204,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5014 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5562 u117 117),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6450,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4002,(R Z7588 u28 28),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4066 u14 14) u78 78),(R Z7729 u108 108),(R u65 Z21 65)⟩,⟨Z897,(R (R (R Z5046 u14 14) u50 50) u78 78),Z897,Z897⟩,⟨(R u116 Z1860 116),Z5616,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2958 121),Z6524,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z247,(R Z4342 u91 91),Z247,Z247⟩,⟨Z1128,(R Z5210 u91 91),Z1128,Z1128⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5774 u50 50),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3247,Z6755,Z3247,Z3247⟩⟩,⟨⟨Z436,Z4815,Z436,Z436⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5355 u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u107 Z2434 107),(R Z6016 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,(R Z7018 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R (R Z4960 u14 14) u50 50) u78 78) u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1646,(R Z5459 u91 91),Z1646,Z1646⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6308,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3789,(R (R Z7439 u40 40) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4092 u14 14) u78 78),(R (R (R Z7808 u40 40) u104 104) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5086 u84 84) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1923 u117 117),Z5670,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z6582 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4490 u50 50),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),Z5251,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R Z5826 u50 50),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6800,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1490,(R Z5377 u90 90),Z1490,Z1490⟩,⟨(R Z2477 u64 64),(R (R Z6082 u40 40) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3566,Z7084,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4979 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5494 u50 50) u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2744,(R Z6362 u28 28),Z2744,Z2744⟩,⟨Z3859,Z7503,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4118 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5136 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3106 116),(R Z6660 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4670,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5287,Z1210,Z1210⟩,⟨Z2316,(R Z5856 u50 50),Z2316,Z2316⟩,⟨Z3352,Z6831,Z3352,Z3352⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4923 u14 14) u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1566,(R (R Z5408 u90 90) u117 117),Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z6176,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7134 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z794,(R (R (R Z4998 u14 14) u78 78) u117 117),Z794,Z794⟩,⟨Z1751,Z5520,Z1751,Z1751⟩,⟨Z2839,(R Z6412 u28 28),Z2839,Z2839⟩,⟨Z3881,(R (R Z7541 u40 40) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z178,Z4208,Z178,Z178⟩,⟨(R Z1098 u30 30),(R (R Z5181 u50 50) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5742 u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z6727 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4745 u14 14) u50 50) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5320 u90 90) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2362 62),Z5976,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z6880 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1604 u91 91),(R Z5433 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u116 Z2640 116),Z6240,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,(R Z7244 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5019 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,(R (R Z5573 u50 50) u117 117),Z1788,Z1788⟩,⟨(R u57 Z2938 57),Z6464,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4030,(R Z7608 u108 108),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z7639 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1799 107),(R Z5583 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z2945 57),Z6484,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4282 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1110,(R Z5194 u90 90),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z5752,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),Z6737,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4753 u84 84) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R (R Z5326 u90 90) u91 91),Z1352,Z1352⟩,⟨Z2409,Z5988,Z2409,Z2409⟩,⟨Z3445,Z6952,Z3445,Z3445⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5441 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6260,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3735,(R Z7289 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4071 u14 14) u78 78),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5053 u14 14) u78 78) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,Z5636,Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6544 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4355 u91 91) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),(R (R Z5218 u91 91) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2228 107),Z5781,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3260,Z6779,Z3260,Z3260⟩⟩,⟨⟨(R Z463 u14 14),Z4847,(R Z463 u14 14),(R Z463 u14 14)⟩,⟨(R Z1469 u30 30),(R Z5362 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2440 107),Z6044,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3525,(R Z7043 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4966 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,(R (R Z5467 u50 50) u91 91),Z1654,Z1654⟩,⟨Z2722,(R (R Z6330 u40 40) u104 104),Z2722,Z2722⟩,⟨Z3806,(R (R (R Z7479 u40 40) u104 104) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4097 u14 14) u50 50) u78 78),(R (R (R Z7843 u40 40) u104 104) u108 108),(R u1 Z45 1)⟩,⟨Z971,(R (R Z5100 u84 84) u91 91),Z971,Z971⟩,⟨(R Z1950 u40 40),Z5688,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z3045 121),(R (R Z6610 u40 40) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4510,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z5266,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,(R Z5833 u117 117),Z2258,Z2258⟩,⟨Z3321,(R Z6808 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z546,(R (R (R Z4910 u14 14) u78 78) u84 84),Z546,Z546⟩,⟨Z1499,(R Z5392 u90 90),Z1499,Z1499⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6104,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3575,(R Z7097 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4985 u14 14) u50 50) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5502 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2792 62),Z6376,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3864,Z7513,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5150 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5726 u50 50),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6678 u40 40) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),(R Z5294 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2336,Z5906,Z2336,Z2336⟩,⟨Z3375,(R Z6839 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z577,(R (R Z4929 u14 14) u78 78),Z577,Z577⟩,⟨Z1581,(R Z5417 u90 90),Z1581,Z1581⟩,⟨(R u116 Z2590 116),(R Z6196 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3620,(R (R Z7153 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5005 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1757,(R Z5536 u50 50),Z1757,Z1757⟩,⟨(R u120 Z2856 120),Z6428,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3886,(R (R Z7558 u40 40) u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R Z7693 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z5037 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z6500,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4292 u50 50) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5201 u90 90),Z1119,Z1119⟩,⟨Z2149,Z5766,Z2149,Z2149⟩,⟨Z3229,(R Z6744 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z418 65),(R Z4769 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5342 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2425,Z5996,Z2425,Z2425⟩,⟨Z3471,(R Z6978 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z637,(R (R (R Z4952 u14 14) u78 78) u91 91),Z637,Z637⟩,⟨Z1637,(R Z5447 u91 91),Z1637,Z1637⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6276 u40 40) u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3756,(R (R Z7338 u40 40) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4079 u14 14) u78 78),(R (R (R (R Z7759 u28 28) u40 40) u104 104) u108 108),(R u65 Z31 65)⟩,⟨Z926,(R Z5071 u84 84),Z926,Z926⟩,⟨Z1897,(R Z5649 u117 117),Z1897,Z1897⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6555 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z289,Z4392,Z289,Z289⟩,⟨(R u7 Z1146 7),Z5227,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2234 107),Z5788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z6788 u40 40) u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4867,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1476,(R (R Z5367 u50 50) u90 90),Z1476,Z1476⟩,⟨Z2451,Z6054,Z2451,Z2451⟩,⟨Z3546,Z7068,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4971 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,(R Z5483 u91 91),Z1658,Z1658⟩,⟨Z2731,Z6348,Z2731,Z2731⟩,⟨Z3825,(R Z7491 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4101 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5109 u50 50) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5693 u50 50),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6628,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,(R Z5271 u50 50),Z1193,Z1193⟩,⟨Z2262,(R (R Z5839 u50 50) u117 117),Z2262,Z2262⟩,⟨Z3326,(R Z6814 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z551,(R (R (R (R Z4915 u14 14) u50 50) u78 78) u84 84),Z551,Z551⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5398 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2507,Z6126,Z2507,Z2507⟩,⟨Z3591,Z7104,Z3591,Z3591⟩⟩,⟨⟨Z777,(R (R Z4990 u14 14) u78 78),Z777,Z777⟩,⟨Z1739,Z5511,Z1739,Z1739⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6386 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3874,(R Z7522 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4165 u50 50) u84 84),Z157,Z157⟩,⟨Z1077,(R Z5155 u84 84),Z1077,Z1077⟩,⟨(R Z2024 u104 104),Z5733,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6708,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4737 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5301 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2345 u110 110),Z5958,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3384,(R Z6847 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z584,(R (R (R Z4933 u14 14) u78 78) u117 117),Z584,Z584⟩,⟨Z1589,(R Z5423 u91 91),Z1589,Z1589⟩,⟨Z2613,Z6212,Z2613,Z2613⟩,⟨Z3651,(R Z7192 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5010 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1761,(R Z5545 u50 50),Z1761,Z1761⟩,⟨(R Z2877 u117 117),(R Z6436 u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R Z3986 u90 90),Z7581,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4063 u14 14) u78 78) u91 91),(R (R Z7713 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z875,(R (R (R Z5042 u14 14) u50 50) u78 78),Z875,Z875⟩,⟨(R u116 Z1847 116),(R Z5611 u50 50),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),(R (R Z6516 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4319 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R Z5206 u90 90),Z1125,Z1125⟩,⟨Z2161,(R Z5770 u117 117),Z2161,Z2161⟩,⟨(R Z3234 u64 64),Z6751,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4797 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5350 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2431,(R (R Z6010 u40 40) u104 104),Z2431,Z2431⟩,⟨Z3498,Z7009,Z3498,Z3498⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4956 u14 14) u78 78) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1642,(R Z5454 u91 91),Z1642,Z1642⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6296,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3763,(R Z7401 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4084 u14 14) u78 78),(R (R Z7790 u40 40) u104 104),Z35⟩,⟨Z941,(R (R Z5078 u84 84) u90 90),Z941,Z941⟩,⟨(R Z1920 u117 117),Z5662,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6572,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z296,Z4470,Z296,Z296⟩,⟨(R u71 Z1161 71),Z5237,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5822,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z6796 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,(R Z4892 u50 50),Z493,Z493⟩,⟨Z1484,(R Z5374 u90 90),Z1484,Z1484⟩,⟨Z2461,Z6068,Z2461,Z2461⟩,⟨Z3551,(R Z7078 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5489 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2740,Z6356,Z2740,Z2740⟩,⟨Z3837,(R Z7497 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4114 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5117 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6644,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4650 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),Z5276,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2308,(R Z5848 u117 117),Z2308,Z2308⟩,⟨Z3339,(R Z6825 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z559,(R (R (R Z4920 u14 14) u78 78) u84 84),Z559,Z559⟩,⟨Z1560,(R (R (R Z5404 u50 50) u90 90) u117 117),Z1560,Z1560⟩,⟨(R Z2530 u50 50),(R (R Z6152 u40 40) u104 104),(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3596,(R Z7130 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z783,(R (R Z4995 u14 14) u78 78),Z783,Z783⟩,⟨Z1746,Z5516,Z1746,Z1746⟩,⟨Z2825,Z6404,Z2825,Z2825⟩,⟨Z3878,(R (R Z7527 u28 28) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z163,(R Z4182 u84 84),Z163,Z163⟩,⟨Z1088,(R (R Z5172 u50 50) u84 84),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5738 u50 50),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6723,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4741 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),(R Z5308 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2354 62),Z5968,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R Z6859 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z4938 u14 14) u78 78) u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1601 u91 91),(R (R Z5427 u91 91) u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2634 u52 52),Z6224,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3672,(R Z7205 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5015 u14 14) u50 50) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6452,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z4010,(R (R (R Z7592 u28 28) u40 40) u104 104),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4067 u14 14) u78 78),(R Z7735 u28 28),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z5047 u14 14) u78 78) u117 117),Z909,Z909⟩,⟨(R (R Z1866 u104 104) u108 108),Z5627,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2959 121),Z6532,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z259,(R (R Z4346 u50 50) u91 91),Z259,Z259⟩,⟨Z1129,(R Z5211 u91 91),Z1129,Z1129⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z5775 u50 50) u117 117),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3254,(R (R Z6759 u40 40) u104 104),Z3254,Z3254⟩⟩,⟨⟨Z440,(R Z4822 u117 117),Z440,Z440⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5356 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2435,Z6020,Z2435,Z2435⟩,⟨Z3512,Z7038,Z3512,Z3512⟩⟩,⟨⟨Z651,(R (R (R Z4961 u14 14) u78 78) u91 91),Z651,Z651⟩,⟨Z1649,(R (R Z5460 u91 91) u117 117),Z1649,Z1649⟩,⟨(R u116 Z2706 116),(R Z6312 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3792,(R Z7440 u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4093 u14 14) u78 78),(R (R Z7809 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z5087 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R (R Z6584 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4494,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5256,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R Z5827 u50 50),Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R (R Z6801 u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1495,(R Z5380 u90 90),Z1495,Z1495⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z6084 u40 40) u104 104),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3568,(R Z7085 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4980 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5495 u50 50) u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2745,(R Z6364 u28 28),Z2745,Z2745⟩,⟨Z3860,Z7505,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4119 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,(R Z5138 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1996 7),(R Z5713 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3115 116),Z6664,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4674 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),(R Z5288 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2318,(R (R Z5858 u50 50) u117 117),Z2318,Z2318⟩,⟨Z3353,Z6832,Z3353,Z3353⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4924 u14 14) u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1574,(R Z5410 u90 90),Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6180,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7136 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z801,(R (R Z5000 u14 14) u78 78),Z801,Z801⟩,⟨Z1752,Z5522,Z1752,Z1752⟩,⟨Z2840,Z6414,Z2840,Z2840⟩,⟨Z3882,(R Z7542 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z185,(R Z4230 u50 50),Z185,Z185⟩,⟨Z1103,(R (R Z5182 u50 50) u84 84),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5745,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),Z6731,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4746 u14 14) u78 78),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1296,(R (R (R Z5321 u50 50) u90 90) u91 91),Z1296,Z1296⟩,⟨(R u62 Z2365 62),Z5978,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R (R Z6896 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1605 u91 91),(R Z5435 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u116 Z2642 116),Z6244,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3712,(R (R Z7253 u28 28) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5020 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),(R Z5575 u50 50),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2939 57),Z6468,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4042,(R (R Z7613 u40 40) u104 104),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4055 u14 14) u78 78),Z7660,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5034 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5586,Z1814,Z1814⟩,⟨(R u57 Z2947 57),Z6492,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4286 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1113,(R Z5197 u90 90),Z1113,Z1113⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R u126 Z3208 126),(R Z6738 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4754 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1358,(R Z5333 u90 90),Z1358,Z1358⟩,⟨Z2411,(R Z5990 u28 28),Z2411,Z2411⟩,⟨Z3446,Z6953,Z3446,Z3446⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5443 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z6264,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3737,Z7307,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4072 u14 14) u78 78),(R (R Z7750 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5056 u14 14) u78 78),Z917,Z917⟩,⟨Z1885,(R Z5638 u50 50),Z1885,Z1885⟩,⟨(R u121 Z2964 121),(R Z6548 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,(R Z4362 u91 91),Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5220 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2230 107),Z5782,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3261,Z6780,Z3261,Z3261⟩⟩,⟨⟨Z470,Z4861,Z470,Z470⟩,⟨(R Z1470 u30 30),(R Z5363 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,Z6046,Z2441,Z2441⟩,⟨Z3530,Z7044,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4967 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,(R Z5468 u91 91),Z1655,Z1655⟩,⟨Z2723,(R (R Z6332 u40 40) u104 104),Z2723,Z2723⟩,⟨Z3808,(R Z7485 u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4098 u14 14) u50 50) u78 78),(R (R (R Z7845 u40 40) u104 104) u108 108),(R u65 Z62 65)⟩,⟨Z973,(R (R Z5101 u84 84) u91 91),Z973,Z973⟩,⟨Z1957,(R Z5689 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3046 121),(R (R Z6612 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5267,Z1182,Z1182⟩,⟨Z2259,(R Z5834 u117 117),Z2259,Z2259⟩,⟨Z3322,Z6811,Z3322,Z3322⟩⟩,⟨⟨Z547,(R (R (R Z4911 u14 14) u78 78) u84 84),Z547,Z547⟩,⟨(R u126 Z1530 126),(R Z5395 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6112,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3577,Z7100,Z3577,Z3577⟩⟩,⟨⟨Z754,(R (R Z4986 u14 14) u78 78),Z754,Z754⟩,⟨Z1712,(R (R Z5504 u91 91) u117 117),Z1712,Z1712⟩,⟨(R (R Z2795 u50 50) u56 56),Z6380,(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩,⟨Z3866,Z7515,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4144 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5151 u50 50) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),Z5727,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6680 u40 40) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4734 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1228 120),Z5296,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2339,Z5918,Z2339,Z2339⟩,⟨Z3376,(R Z6841 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z578,(R (R Z4930 u14 14) u78 78),Z578,Z578⟩,⟨Z1582,(R Z5418 u91 91),Z1582,Z1582⟩,⟨(R u116 Z2599 116),Z6200,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3644,(R (R Z7158 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5006 u14 14) u50 50) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1758,(R Z5538 u117 117),Z1758,Z1758⟩,⟨(R u120 Z2859 120),(R (R Z6430 u40 40) u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R (R Z3898 u14 14) u78 78),Z7570,(R (R Z3898 u14 14) u78 78),(R (R Z3898 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7705,(R u1 Z15 1)⟩,⟨Z859,(R (R (R Z5038 u14 14) u78 78) u117 117),Z859,Z859⟩,⟨Z1827,Z5598,Z1827,Z1827⟩,⟨(R u121 Z2952 121),Z6508,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R Z5202 u50 50) u90 90),Z1121,Z1121⟩,⟨Z2151,Z5767,Z2151,Z2151⟩,⟨Z3231,Z6745,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),Z4770,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5344 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2427 u43 43),Z5998,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3472,(R Z6988 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z638,(R (R (R Z4953 u14 14) u78 78) u91 91),Z638,Z638⟩,⟨Z1638,(R Z5449 u91 91),Z1638,Z1638⟩,⟨(R u116 Z2694 116),(R Z6280 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3759,Z7398,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4080 u14 14) u78 78),(R (R Z7765 u28 28) u108 108),(R u65 Z32 65)⟩,⟨Z935,(R (R (R Z5073 u84 84) u90 90) u91 91),Z935,Z935⟩,⟨Z1898,Z5652,Z1898,Z1898⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6556 u28 28) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z292,Z4424,Z292,Z292⟩,⟨(R u7 Z1148 7),(R Z5229 u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5817 u50 50),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3293 126),(R Z6789 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4883 u50 50),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1478,(R (R Z5369 u90 90) u117 117),Z1478,Z1478⟩,⟨Z2454,Z6056,Z2454,Z2454⟩,⟨Z3547,Z7069,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4972 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5484 u91 91) u117 117),Z1659,Z1659⟩,⟨Z2732,Z6350,Z2732,Z2732⟩,⟨Z3830,Z7494,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4103 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5111 u84 84) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1975 u110 110),Z5701,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6632,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4582,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1194,Z5272,Z1194,Z1194⟩,⟨Z2295,(R Z5841 u50 50),Z2295,Z2295⟩,⟨Z3331,Z6818,Z3331,Z3331⟩⟩,⟨⟨Z553,(R (R (R Z4916 u14 14) u78 78) u84 84),Z553,Z553⟩,⟨Z1553,(R Z5401 u90 90),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6134,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7107,Z3593,Z3593⟩⟩,⟨⟨Z778,(R (R Z4991 u14 14) u78 78),Z778,Z778⟩,⟨Z1740,Z5513,Z1740,Z1740⟩,⟨(R u126 Z2815 126),Z6392,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,(R Z7524 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4166 u50 50) u84 84),Z160,Z160⟩,⟨Z1079,(R Z5156 u84 84),Z1079,Z1079⟩,⟨Z2083,(R Z5734 u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6717,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4738 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5302 u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u110 110),Z5960,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3385,(R (R Z6851 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z586,(R (R Z4935 u14 14) u78 78),Z586,Z586⟩,⟨Z1594,(R Z5424 u91 91),Z1594,Z1594⟩,⟨Z2626,(R (R Z6214 u40 40) u104 104),Z2626,Z2626⟩,⟨Z3656,(R Z7198 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z811,(R (R Z5011 u14 14) u78 78),Z811,Z811⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6440,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R Z3990 u91 91),Z7582,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4064 u14 14) u78 78) u91 91),(R Z7714 u108 108),(R u65 Z19 65)⟩,⟨Z878,(R (R (R (R Z5043 u14 14) u50 50) u78 78) u117 117),Z878,Z878⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u121 Z2956 121),(R Z6518 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4322 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5207 u90 90),Z1126,Z1126⟩,⟨Z2162,Z5772,Z2162,Z2162⟩,⟨(R Z3235 u64 64),Z6753,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4807 u50 50) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5352 u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u107 Z2432 107),(R (R Z6012 u40 40) u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3501,(R Z7012 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4958 u14 14) u78 78) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,(R Z5457 u91 91),Z1643,Z1643⟩,⟨(R u116 Z2700 116),Z6300,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3773,Z7412,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4089 u14 14) u78 78),(R Z7793 u108 108),(R u1 Z36 1)⟩,⟨Z942,(R (R Z5080 u84 84) u90 90),Z942,Z942⟩,⟨(R Z1921 u117 117),Z5665,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3018,Z6576,Z3018,Z3018⟩⟩,⟨⟨(R Z297 u78 78),Z4474,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),Z5239,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5823 u50 50),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3303 126),Z6798,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,(R Z4900 u117 117),Z514,Z514⟩,⟨Z1485,(R Z5375 u90 90),Z1485,Z1485⟩,⟨Z2467,Z6076,Z2467,Z2467⟩,⟨Z3563,Z7082,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4977 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R (R Z5490 u91 91) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2741,Z6358,Z2741,Z2741⟩,⟨Z3854,Z7501,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4115 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R (R Z5121 u50 50) u84 84),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6652,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4654,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),Z5285,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2310,Z5852,Z2310,Z2310⟩,⟨Z3341,Z6828,Z3341,Z3341⟩⟩,⟨⟨Z561,(R (R (R Z4921 u14 14) u78 78) u90 90),Z561,Z561⟩,⟨Z1562,(R (R Z5406 u50 50) u90 90),Z1562,Z1562⟩,⟨(R u121 Z2535 121),(R Z6154 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z790,(R (R (R Z4996 u14 14) u50 50) u78 78),Z790,Z790⟩,⟨Z1749,(R Z5517 u117 117),Z1749,Z1749⟩,⟨Z2836,Z6406,Z2836,Z2836⟩,⟨Z3879,(R Z7530 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z164,(R Z4190 u90 90),Z164,Z164⟩,⟨Z1089,(R Z5176 u84 84),Z1089,Z1089⟩,⟨(R u121 Z2115 121),(R (R Z5739 u50 50) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),Z6724,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4743 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5309 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2356 62),Z5972,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,(R (R Z6864 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1602 u91 91),(R Z5429 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2635 u52 52),Z6232,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3675,(R Z7223 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5016 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R Z5566 u50 50),Z1771,Z1771⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z4022,(R (R Z7593 u28 28) u108 108),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4068 u14 14) u78 78),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5049 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z5631,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z6534 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z263,(R (R Z4347 u50 50) u91 91),Z263,Z263⟩,⟨(R u7 Z1132 7),(R Z5212 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u110 110),(R Z5777 u50 50),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3257,(R Z6760 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z450,Z4828,Z450,Z450⟩,⟨Z1447,(R (R Z5357 u50 50) u90 90),Z1447,Z1447⟩,⟨Z2437,Z6028,Z2437,Z2437⟩,⟨Z3519,Z7039,Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),Z705,Z705⟩,⟨Z1650,(R Z5462 u91 91),Z1650,Z1650⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6316,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3801,(R (R Z7449 u28 28) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4094 u14 14) u78 78),(R (R Z7811 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5088 u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1931,(R Z5681 u50 50),Z1931,Z1931⟩,⟨(R u57 Z3029 57),(R Z6588 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4498 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,(R Z5828 u117 117),Z2255,Z2255⟩,⟨Z3317,(R Z6802 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1496,(R Z5381 u90 90),Z1496,Z1496⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6086 u108 108),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3570,(R Z7091 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4981 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R (R Z5497 u50 50) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2772,Z6366,Z2772,Z2772⟩,⟨Z3861,Z7506,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4120 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z5140 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u108 108),Z6672,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4686 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),Z5290,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2320,(R (R Z5859 u50 50) u117 117),Z2320,Z2320⟩,⟨Z3357,Z6833,Z3357,Z3357⟩⟩,⟨⟨Z573,(R (R Z4925 u14 14) u78 78),Z573,Z573⟩,⟨Z1577,(R Z5411 u90 90),Z1577,Z1577⟩,⟨(R u121 Z2548 121),Z6184,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R (R Z7140 u40 40) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z802,(R (R Z5001 u14 14) u78 78),Z802,Z802⟩,⟨Z1753,Z5525,Z1753,Z1753⟩,⟨Z2842,Z6416,Z2842,Z2842⟩,⟨Z3883,(R (R Z7547 u40 40) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4254 u90 90) u91 91),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1104,(R (R Z5188 u84 84) u117 117),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5746,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),Z6733,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,(R (R (R Z4747 u14 14) u78 78) u117 117),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5322 u90 90) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨Z3428,Z6918,Z3428,Z3428⟩⟩,⟨⟨Z599,(R (R (R Z4944 u14 14) u78 78) u90 90),Z599,Z599⟩,⟨Z1606,(R Z5436 u91 91),Z1606,Z1606⟩,⟨(R u116 Z2644 116),Z6248,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3713,(R Z7261 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5029 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),(R Z5576 u50 50),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2940 57),Z6472,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4046,(R (R (R Z7623 u40 40) u104 104) u108 108),Z4046,Z4046⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4056 u14 14) u78 78),(R Z7663 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z5035 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨(R u57 Z2948 57),(R Z6496 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z194,(R Z4288 u90 90),Z194,Z194⟩,⟨Z1114,(R Z5198 u90 90),Z1114,Z1114⟩,⟨Z2140,(R Z5762 u50 50),Z2140,Z2140⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6739,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4766 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1359,(R (R Z5334 u50 50) u90 90),Z1359,Z1359⟩,⟨Z2415,(R Z5992 u28 28),Z2415,Z2415⟩,⟨Z3469,(R Z6955 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4950 u14 14) u78 78) u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1633,(R Z5444 u91 91),Z1633,Z1633⟩,⟨Z2658,Z6268,Z2658,Z2658⟩,⟨Z3739,Z7308,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4074 u14 14) u78 78),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z919,(R (R Z5057 u84 84) u90 90),Z919,Z919⟩,⟨Z1888,(R (R Z5639 u50 50) u117 117),Z1888,Z1888⟩,⟨Z2965,(R (R (R Z6550 u28 28) u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z272 u14 14),Z4371,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1143 7),Z5222,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2232 107),(R Z5784 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3263,Z6782,Z3263,Z3263⟩⟩,⟨⟨Z481,(R Z4862 u50 50),Z481,Z481⟩,⟨(R Z1471 u30 30),(R Z5365 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2444 107),Z6048,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3531,(R Z7049 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4968 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,(R (R Z5469 u91 91) u117 117),Z1656,Z1656⟩,⟨Z2726,(R Z6336 u108 108),Z2726,Z2726⟩,⟨Z3813,Z7489,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4099 u14 14) u50 50) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R Z5103 u84 84),Z976,Z976⟩,⟨(R (R Z1971 u104 104) u110 110),Z5691,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6614 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4566 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1183,Z5269,Z1183,Z1183⟩,⟨Z2260,Z5837,Z2260,Z2260⟩,⟨Z3323,Z6812,Z3323,Z3323⟩⟩,⟨⟨Z548,(R (R (R Z4913 u14 14) u78 78) u84 84),Z548,Z548⟩,⟨(R u126 Z1535 126),(R Z5396 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6114,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3579,(R (R Z7102 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z758,(R (R (R Z4987 u14 14) u78 78) u117 117),Z758,Z758⟩,⟨Z1714,(R (R Z5505 u91 91) u117 117),Z1714,Z1714⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6382 u40 40) u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3868,Z7516,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5152 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),Z5730,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6688 u40 40) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R Z5298 u50 50),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2342 u110 110),Z5930,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z580,(R (R (R Z4931 u14 14) u50 50) u78 78),Z580,Z580⟩,⟨Z1583,(R Z5420 u91 91),Z1583,Z1583⟩,⟨(R u116 Z2602 116),Z6204,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3645,(R (R (R Z7163 u40 40) u104 104) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5007 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1759,Z5540,Z1759,Z1759⟩,⟨(R u120 Z2860 120),(R (R Z6432 u40 40) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R (R Z3974 u14 14) u78 78),(R (R Z7573 u40 40) u104 104),(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4061 u14 14) u78 78) u91 91),(R (R Z7707 u40 40) u104 104),(R u1 Z16 1)⟩,⟨Z864,(R (R Z5040 u14 14) u78 78),Z864,Z864⟩,⟨Z1833,Z5609,Z1833,Z1833⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4313 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z5203 u90 90),Z1123,Z1123⟩,⟨Z2157,(R Z5768 u50 50),Z2157,Z2157⟩,⟨(R Z3232 u64 64),Z6749,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4778 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,(R Z5345 u90 90),Z1439,Z1439⟩,⟨(R u107 Z2428 107),Z6004,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3489,(R Z6992 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z641,(R (R (R Z4954 u14 14) u78 78) u91 91),Z641,Z641⟩,⟨Z1639,(R (R Z5450 u91 91) u117 117),Z1639,Z1639⟩,⟨(R u116 Z2695 116),Z6284,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3760,Z7399,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4082 u14 14) u78 78),(R (R Z7777 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z938,(R (R Z5076 u84 84) u90 90),Z938,Z938⟩,⟨Z1899,Z5653,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4430,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),(R Z5231 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5818,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3294 126),Z6794,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4887,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1479,(R Z5371 u90 90),Z1479,Z1479⟩,⟨Z2455,Z6058,Z2455,Z2455⟩,⟨Z3548,(R Z7072 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4973 u14 14) u50 50) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5487 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6352,Z2735,Z2735⟩,⟨Z3833,Z7495,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4107 u14 14) u78 78) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5113 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5703 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3071,(R (R Z6634 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4586,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R Z5273 u117 117),Z1196,Z1196⟩,⟨Z2299,(R Z5842 u50 50),Z2299,Z2299⟩,⟨Z3333,Z6821,Z3333,Z3333⟩⟩,⟨⟨Z555,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z555,Z555⟩,⟨Z1554,(R Z5402 u90 90),Z1554,Z1554⟩,⟨(R u57 Z2521 57),Z6136,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,(R Z7124 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4992 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1743,Z5514,Z1743,Z1743⟩,⟨(R u126 Z2816 126),Z6400,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3876,(R Z7525 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4168 u50 50) u84 84),Z161,Z161⟩,⟨Z1082,(R (R Z5168 u84 84) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3181 62),Z6719,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4739 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z5303 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2347,Z5962,Z2347,Z2347⟩,⟨Z3386,(R Z6852 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z589,(R (R Z4936 u14 14) u78 78),Z589,Z589⟩,⟨Z1595,(R (R Z5425 u50 50) u91 91),Z1595,Z1595⟩,⟨Z2632,(R (R Z6216 u40 40) u104 104),Z2632,Z2632⟩,⟨Z3663,Z7203,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5013 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z5561,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6448,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3994,(R Z7584 u108 108),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4065 u14 14) u78 78),(R (R (R Z7723 u40 40) u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R Z887 u50 50),(R (R (R Z5045 u14 14) u50 50) u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u116 Z1854 116),Z5615,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2957 121),(R Z6520 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4330 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5208 u91 91),Z1127,Z1127⟩,⟨Z2171,Z5773,Z2171,Z2171⟩,⟨Z3237,(R Z6754 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4809 u91 91) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5353 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u107 Z2433 107),(R Z6014 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3503,(R (R Z7017 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4959 u14 14) u78 78) u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1644,(R (R Z5458 u50 50) u91 91),Z1644,Z1644⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6304,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3784,(R Z7413 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4091 u14 14) u78 78),(R (R Z7798 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z943,(R (R Z5081 u84 84) u90 90),Z943,Z943⟩,⟨(R Z1922 u117 117),(R Z5668 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3019 57),Z6580,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4486,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),Z5248,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2241 107),(R (R Z5824 u50 50) u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6799,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4904 u14 14) u78 78) u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1487,(R (R Z5376 u50 50) u90 90),Z1487,Z1487⟩,⟨(R (R Z2475 u40 40) u64 64),Z6080,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3564,Z7083,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4978 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5492 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2743,Z6360,Z2743,Z2743⟩,⟨Z3858,(R Z7502 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4116 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5125 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5711 u50 50),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6656 u40 40) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4666,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),(R Z5286 u50 50),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2313,(R Z5855 u50 50),Z2313,Z2313⟩,⟨Z3351,(R Z6829 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z564,(R (R (R Z4922 u14 14) u78 78) u91 91),Z564,Z564⟩,⟨Z1564,(R (R Z5407 u50 50) u90 90),Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z6172,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R (R Z7133 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z791,(R (R Z4997 u14 14) u78 78),Z791,Z791⟩,⟨Z1750,Z5519,Z1750,Z1750⟩,⟨Z2837,Z6408,Z2837,Z2837⟩,⟨Z3880,Z7539,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z166,Z4206,Z166,Z166⟩,⟨Z1095,(R (R Z5178 u50 50) u84 84),Z1095,Z1095⟩,⟨(R u121 Z2117 121),(R Z5741 u50 50),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R (R Z6726 u40 40) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4744 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R Z5315 u90 90) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2360 62),Z5974,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R (R (R Z6874 u40 40) u104 104) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1603,(R Z5430 u91 91),Z1603,Z1603⟩,⟨(R Z2638 u52 52),Z6236,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3677,(R (R Z7243 u40 40) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u43 43),Z5570,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6460,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨(R Z4026 u50 50),(R (R Z7607 u40 40) u104 104),(R Z4026 u50 50),(R Z4026 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4069 u14 14) u78 78),(R (R Z7737 u28 28) u108 108),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5050 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1874,(R Z5632 u50 50),Z1874,Z1874⟩,⟨(R u121 Z2961 121),(R Z6536 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z266,(R Z4350 u91 91),Z266,Z266⟩,⟨(R u7 Z1135 7),(R Z5214 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5778 u50 50),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3258,Z6765,Z3258,Z3258⟩⟩,⟨⟨Z456,Z4839,Z456,Z456⟩,⟨Z1459,(R Z5358 u90 90),Z1459,Z1459⟩,⟨(R u107 Z2438 107),Z6036,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,Z7040,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4964 u14 14) u78 78) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R Z5463 u91 91),Z1652,Z1652⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6324,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3803,(R (R Z7463 u40 40) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4095 u14 14) u78 78),Z7816,(R u1 Z41 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5096 u50 50) u84 84) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1945 u40 40),Z5685,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3031 57),Z6592,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5261,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z5830,Z2256,Z2256⟩,⟨Z3318,Z6803,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1497,(R Z5390 u90 90),Z1497,Z1497⟩,⟨(R (R Z2480 u40 40) u64 64),Z6092,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3572,Z7092,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4983 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z5498 u50 50) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2780 62),Z6368,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3862,(R Z7508 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z5142 u50 50) u84 84),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z5716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3124,(R (R (R Z6674 u40 40) u104 104) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z333 71),(R Z4688 u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R Z5292 u50 50),Z1222,Z1222⟩,⟨Z2332,(R Z5862 u50 50),Z2332,Z2332⟩,⟨Z3372,(R (R Z6834 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z574,(R (R Z4926 u14 14) u78 78),Z574,Z574⟩,⟨Z1578,(R (R Z5413 u90 90) u117 117),Z1578,Z1578⟩,⟨(R Z2556 u117 117),Z6188,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,(R Z7141 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z803,(R (R Z5002 u14 14) u78 78),Z803,Z803⟩,⟨Z1755,Z5527,Z1755,Z1755⟩,⟨Z2843,Z6420,Z2843,Z2843⟩,⟨Z3884,(R Z7548 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z189,(R Z4266 u90 90),Z189,Z189⟩,⟨Z1105,(R Z5192 u84 84),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5748 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),Z6734,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5323 u90 90) u91 91) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2403,Z5984,Z2403,Z2403⟩,⟨Z3439,Z6947,Z3439,Z3439⟩⟩,⟨⟨Z615,(R (R (R Z4945 u14 14) u78 78) u90 90),Z615,Z615⟩,⟨Z1614,(R (R Z5437 u50 50) u91 91),Z1614,Z1614⟩,⟨(R u116 Z2645 116),Z6252,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3715,(R (R Z7273 u40 40) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5030 u14 14) u50 50) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R Z5577 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2941 57),(R (R Z6476 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7629 u108 108),(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32690 ok32690)
