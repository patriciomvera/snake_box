import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 855785096081817648) (lf 57349)) (node (lf 12953329817) (lf 136347495776267) (lf 12953329817) (lf 12953329817)) (node (lf 127007083520195) (lf 1008918473160097844) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273269289) (lf 134702523662358) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 79791760605869320014209030) (lf 864774700399067160) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 8486484142194890063896) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 1026940568519524406) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 7305586267904576503816) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 112159246352436) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 1117004865827602472) (lf 12953460911) (lf 12953460911)) (node (lf 2040033) (lf 8043735289215570313288) (lf 2040033) (lf 2040033)) (node (lf 3318163) (lf 5903624713299868942348) (lf 3318163) (lf 3318163))) (node (node (lf 12416393365) (lf 1144024265575612488) (lf 12416393365) (lf 12416393365)) (node (lf 106115691389089) (lf 9371846803936382615596) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 1117009263874359380) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 828750302432985110) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597573) (lf 3391851) (lf 108864000032838) (lf 1597573)) (node (lf 11476967587) (lf 1143997876691861528) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 119853881704500) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 1103489671851704356) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 83572212711448) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 918828887084204072) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 139646433312822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 828752500516749320) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 9329000500) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 1035951066443415592) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002650) (lf 8486529204579442917448) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293453) (lf 7453205258689818394636) (lf 3293453) (lf 3293453))) (node (node (lf 10805797005) (lf 1026937269984591879) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 9372063002007264231514) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 999900282681540634) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 891820485338775620) (lf 1409392645)) (node (lf 55528894275589) (lf 1035911484024455192) (lf 55528894275589) (lf 55528894275589)) (node (lf 113813212455107) (lf 1144050653250650164) (lf 113813212455107) (lf 113813212455107)) (node (lf 2097390) (lf 134703463465030) (lf 2097390) (lf 2097390))) (node (node (lf 253969) (lf 123154362794024) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 7113965608) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 8043735284817523802176) (lf 1728659) (lf 1728659)) (node (lf 17181868252) (lf 7305676339897124077576) (lf 17181868252) (lf 17181868252))) (node (node (lf 10268876933) (lf 126453166161974) (lf 10268876933) (lf 10268876933)) (node (lf 12819194011) (lf 954857684640104492) (lf 12819194011) (lf 12819194011)) (node (lf 15101305045) (lf 8265123241897275113548) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 8191264172823892541452) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 1026940571136852058) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 9372062976718496792620) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788370116) (lf 1144040757645885542) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490121) (lf 828759099465662500) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 8265042148516679974936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104460) (lf 954875276826345526) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 6272523563778688778248) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 981879285827190828) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1026926274868150312) (lf 12819226795) (lf 12819226795)) (node (lf 1728663) (lf 1026926275271098432) (lf 1728663) (lf 1728663)) (node (lf 17249067257) (lf 882780299124572168) (lf 17249067257) (lf 17249067257))) (node (node (lf 13745439023113) (lf 918844284206678088) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070564040734) (lf 1116987273641377836) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913288357382577569822) (lf 8265123246295321624660) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 6125057704176870785044) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 1117015860944044043) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1026926274868150324) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1103472078054785036) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 891813892429758502) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 891809490222497840) (lf 548869)) (node (lf 15101075617) (lf 1144050654123114616) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 1117004865827602484) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 134702523695130) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379382255801213173892) (lf 918817895927611416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940892388331913224) (lf 1008889886529028120) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731143) (lf 1144034160575987766) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 6125012661583527231496) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 119855827861556) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 1026937269984591912) (lf 12953460881) (lf 12953460881)) (node (lf 2039961) (lf 954873079279550536) (lf 2039961) (lf 2039961)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 12416393353) (lf 1008918475777507404) (lf 12416393353) (lf 12416393353)) (node (lf 141300197695665) (lf 8412634126500250615852) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556703776) (lf 8486511200076538052698) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375413) (lf 8191102048734865047574) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3211631) (lf 111063023288394) (lf 1597575)) (node (lf 12013854883) (lf 7527046284777389129752) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1035951066443415604) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291535) (lf 1103503965503078436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887797105876965343236) (lf 1143997877296545816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11068262641749675245580) (lf 94565113888808) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 8043681241621995257920) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 6272640657369000624136) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403111059) (lf 139647037456436) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 125351439925288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350219) (lf 9150620998433449492552) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 747674509326467084) (lf 3244303) (lf 3244303))) (node (node (lf 14832328845) (lf 116555346771979) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 9150566939844758159404) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 9371972933313251541088) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 747685504442744864) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 108858631127110) (lf 4630683653)) (node (lf 125905692565637) (lf 918817891968008216) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 981890277923356726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2097328) (lf 16443179112) (lf 2097328) (lf 2097328))) (node (node (lf 647199) (lf 126453166161960) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 116553870131240) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 954868681233039424) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529118) (lf 792708308187611144) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 136348770959414) (lf 1237015) (lf 1237015)) (node (lf 12752076954) (lf 94565113954348) (lf 12752076954) (lf 12752076954)) (node (lf 1810645) (lf 9371927886321861476428) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 828744804740546580) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1117012563415990362) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 116553870131252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1103472077786349576) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7305766427282834440228) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 95668720124038) (lf 9150485864056349065240) (lf 95668720124038) (lf 95668720124038)) (node (lf 112713566560397) (lf 1035940071326974006) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 630578721601978376) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 94565113888775) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 954873077803057192) (lf 16040583343) (lf 16040583343)) (node (lf 2023623) (lf 9150620994035402981440) (lf 2023623) (lf 2023623)) (node (lf 2105593) (lf 7453376393276635529224) (lf 2105593) (lf 2105593))) (node (node (lf 1261025489527668744) (lf 981894678989979720) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 140200686117039) (lf 7822284272944942678060) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321423) (lf 9371927890719907987540) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 8191102047635353419796) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 1035953267949748324) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 1144019866924613684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805189808295) (lf 1103489670241091596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 101166210678822) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 104465953521726) (lf 286739)) (node (lf 2617548835) (lf 918817891967893528) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1026937269984591924) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801099) (lf 1103489671583268896) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 981868290710913048) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 9371972893730832941080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1144037459110920246) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 828750301493461000) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 123154631229492) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 1144030862041055272) (lf 3691405347) (lf 3691405347)) (node (lf 15101141145) (lf 8412697192288196706376) (lf 15101141145) (lf 15101141145)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033136959498) (lf 1117004866834595916) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231119008) (lf 9371864818334892130348) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101304993) (lf 8486529214475047567450) (lf 15101304993) (lf 15101304993)) (node (lf 3506485) (lf 891795194960723990) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3309935) (lf 130854232637544) (lf 1335443)) (node (lf 8338730055520019054755) (lf 9150359763266782461976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 110514207752328) (lf 125351439925300) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718439) (lf 134702523793446) (lf 17114718439) (lf 17114718439))) (node (node (lf 11611021453) (lf 9060139048) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 105557411659816) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 9371846814931498893376) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 7305658325498614562824) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 109955995058187) (lf 1220629) (lf 1220629)) (node (lf 12886417560) (lf 1117019159478976552) (lf 12886417560) (lf 12886417560)) (node (lf 999920078253867210) (lf 9372062992111659581512) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 882806691430170636) (lf 3178773) (lf 3178773))) (node (node (lf 14832279693) (lf 1144030862041055239) (lf 14832279693) (lf 14832279693)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1144037459111002208) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 891800692518862880) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 1116976278525100056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 954873077803057206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 134703328395332) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 136348770959400) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 126450682740776) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685190164) (lf 8412697187890150195264) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141304358887615) (lf 101164197216264) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10256524826167014998022) (lf 981890277923356683) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356211759) (lf 900814488306368556) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 1026932872340865100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 828747003763834900) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 1144034160575987723) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 126450682740788) (lf 117111747289283) (lf 117111747289283)) (node (lf 56631493189671) (lf 134699301863432) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 999889283538616356) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 109960223064075) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 8265060162915189489688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027404) (lf 981901273039798326) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023603) (lf 6124985639985762959368) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 109958276907048) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716423) (lf 9372062987713613070400) (lf 16577716423) (lf 16577716423)) (node (lf 2105537) (lf 8781541966586139164680) (lf 2105537) (lf 2105537))) (node (node (lf 101715631349911) (lf 1026930675532202056) (lf 101715631349911) (lf 101715631349911)) (node (lf 1144019871287591070) (lf 9150449846254446313516) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114587355) (lf 9150593983432754987092) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 8191210134026410508308) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976808763408) (lf 126450951569419) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670172896167501956) (lf 1008916274136809524) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 1103503963892465676) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473755) (lf 882796793409601574) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 999906881764573252) (lf 1106053)) (node (lf 3422871587) (lf 1026904284635398168) (lf 3422871587) (lf 3422871587)) (node (lf 57729259986953) (lf 1144030862041055284) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355992209000575549482) (lf 1103475378200330276) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 614411) (lf 1026904286984699928) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 9372062965723380514840) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412365) (lf 126450951569462) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130791) (lf 720650714149552136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 126453166161972) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 119853881704488) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 9371927884122838220872) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765))) (node (node (lf 1269907) (lf 981901276328181844) (lf 1269907) (lf 1269907)) (node (lf 4765294659) (lf 8486457131592242069548) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 9150621008329054142554) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 999881587628425238) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3391859) (lf 891817186803892286) (lf 872488965)) (node (lf 55528357437477) (lf 954846689523826712) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 1117019159478976564) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114718383) (lf 134702523826218) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758472325) (lf 109960491499560) (lf 13758472325) (lf 13758472325)) (node (lf 96768634470564) (lf 119852807651368) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 8412634137495366893632) (lf 14295916739) (lf 14295916739)) (node (lf 25502367860) (lf 747672311913824264) (lf 25502367860) (lf 25502367860))) (node (node (lf 10182836929063844724740) (lf 116557292929078) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136352328261784) (lf 1144050653250650152) (lf 136352328261784) (lf 136352328261784)) (node (lf 999919527894007962) (lf 8486457149184428113996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 101164465848332) (lf 3162391) (lf 3162391))) (node (node (lf 120956615032972) (lf 1008926172358901850) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412161093) (lf 9371972904725949218860) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678058756990325784612) (lf 1117018059967381604) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293511) (lf 828753601907441700) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 56628003282983) (lf 9150449835259330035736) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 1035937872303685686) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 16442523728) (lf 1007699) (lf 1007699))) (node (node (lf 1302667) (lf 94567060127788) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 900825483422728232) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 9371927879724791709760) (lf 14295802005) (lf 14295802005)) (node (lf 1153061708850118846) (lf 8191210127429340741640) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10671562903) (lf 105562445267008) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 1008900880973873196) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451407) (lf 9371981929517390020684) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 7010483405318030360596) (lf 3277089) (lf 3277089))) (node (node (lf 14966595743) (lf 123154362876000) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 900825483422728244) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 666609718919331852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260753) (lf 792724799251415078) (lf 3260753) (lf 3260753)))) (node (node (node (lf 40134926082057) (lf 83572212170776) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 954846691000483864) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 116555346772022) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 8191020976244990836744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473609) (lf 9060139060) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 981896874993221672) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1745097) (lf 8412634141893413404744) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 74773770665992) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 1117002666804314119) (lf 12416393367) (lf 12416393367)) (node (lf 175926223028256) (lf 8265042159511796252716) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587343) (lf 9371972926716181774420) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 8191246162823429537812) (lf 3391789) (lf 3391789))) (node (node (lf 10805829785) (lf 1117019159478976523) (lf 10805829785) (lf 10805829785)) (node (lf 98531217785703672605851654) (lf 1117002666804314164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 134702523645972) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244383) (lf 91266445082662) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 999900284157935664) (lf 90117)) (node (lf 15100813465) (lf 136348770959466) (lf 15100813465) (lf 15100813465)) (node (lf 127007486189767) (lf 1026932871938015284) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738633) (lf 134700241584150) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 110510650499205) (lf 900803497418096664) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 981868288764755992) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 1035947767908483126) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 675614716265152520) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 112155286732811) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1144026463994478632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843353) (lf 8265096218100487585864) (lf 1843353) (lf 1843353)) (node (lf 3416479) (lf 6051198665889813790732) (lf 3416479) (lf 3416479))) (node (node (lf 101715631349897) (lf 954875276826345483) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691323553) (lf 7822338316140471222316) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 1144030862041235540) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244337) (lf 7305631311597431685142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3441003) (lf 1071965575314260038) (lf 1138823)) (node (lf 12013838499) (lf 774702702281457688) (lf 12013838499) (lf 12013838499)) (node (lf 12101532530700077023300) (lf 1117012562409111604) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438324327) (lf 1103490771363348516) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 954857684640038952) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 1144050653250650166) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 7305649318299359805448) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 136348502523956) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 123152416636968) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844702937114) (lf 1026930673317609544) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326221) (lf 738667310071709708) (lf 3326221) (lf 3326221))) (node (node (lf 14832378011) (lf 1026937269984591883) (lf 14832378011) (lf 14832378011)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 7181459523) (lf 8486529217773582450784) (lf 7181459523) (lf 7181459523)) (node (lf 3375425) (lf 7305793443383040573466) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 909834882237677636) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 83569997676568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416455883) (lf 900825483422728246) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181819056) (lf 134703731900490) (lf 17181819056) (lf 17181819056))) (node (node (lf 385035) (lf 125351036780555) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 136347495333928) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8265096213702441074752) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 828759097586614280) (lf 2089087) (lf 2089087))) (node (node (lf 14295441557) (lf 9329000502) (lf 14295441557) (lf 14295441557)) (node (lf 12013887643) (lf 981879282806980652) (lf 12013887643) (lf 12013887643)) (node (lf 15101305037) (lf 8412697194487219961932) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 76972793921548) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128261) (lf 105557411676212) (lf 46734412128261) (lf 46734412128261)) (node (lf 134155788370084) (lf 9372063008604333998182) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162443) (lf 792723701350400036) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 8412616101106624823320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495237412451287052) (lf 981896874993221686) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 111830139851395718072385586) (lf 6493884492663606050824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695879) (lf 1008900883591462956) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1035933474257109032) (lf 16040452267) (lf 16040452267)) (node (lf 1827015) (lf 9150611986836148224064) (lf 1827015) (lf 1827015)) (node (lf 2105599) (lf 8191237149027105013768) (lf 2105599) (lf 2105599))) (node (node (lf 18143619768329) (lf 954873081225707592) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575599) (lf 1144008871808253996) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 8412697198885266473044) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 738671709728833556) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1035933474257109044) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 1103473177566429196) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 909828290939273254) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 96764003221552) (lf 155659)) (node (lf 106113677861009) (lf 774702701744554008) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486430125394151096454) (lf 1144026463994478644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 1103492969715548186) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 900799099506311300) (lf 918817891967762443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 9150593950447406153752) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1026943867054456886) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 7305604282303086018568) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 119852807651339) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 1035944469373550632) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101239497) (lf 9150539933640156676168) (lf 15101239497) (lf 15101239497)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707))) (node (node (lf 6789122479188201341064) (lf 1026932874287022156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197695649) (lf 8486421102795223040044) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321437) (lf 1008926170412744794) (lf 15101321437) (lf 15101321437)) (node (lf 3391797) (lf 891813891356016662) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3244399) (lf 122058139484240) (lf 1204363)) (node (lf 15235080355) (lf 8043555118842196099096) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 123152416636980) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 134701181108260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81000834017446539126980612) (lf 94567328481320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 1116987273641295912) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107603027) (lf 8412616123096857378880) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144808) (lf 6494001586253917896712) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013723795) (lf 105562176487478) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1117018059967332392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 9371981927318366765128) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 7453250294686092181516) (lf 3260687) (lf 3260687))) (node (node (lf 10805747853) (lf 1117009264881107028) (lf 10805747853) (lf 10805747853)) (node (lf 14161633475) (lf 9371927868729675431980) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 9150621011627589025888) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 999900283084193824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 999907975907491910) (lf 4630814725)) (node (lf 94569074278532) (lf 981868287690719256) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1026926274868150326) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 134706147819630) (lf 958563) (lf 958563))) (node (node (lf 647215) (lf 9329000488) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 119852807667752) (lf 3154468903) (lf 3154468903)) (node (lf 1531287650685304900) (lf 9150539929242110165056) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 14093884496544902529086) (lf 855785093397463048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30238247673875) (lf 139647037456438) (lf 30238247673875) (lf 30238247673875)) (node (lf 11946770586) (lf 1116987273641361452) (lf 11946770586) (lf 11946770586)) (node (lf 1810637) (lf 1008918473831350348) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 7305586274501646270484) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1117012562409111563) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 119852807667764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 134702523547656) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375437) (lf 8191237164420267802660) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 9371846792941266337816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 112157300195382) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 5534689829625983565832) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 94565113888779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 981894675969933352) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 9371981922920320254016) (lf 1630359) (lf 1630359)) (node (lf 17249018081) (lf 891787498379329544) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462613) (lf 981894675969933323) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200686117023) (lf 8043645201829859950636) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603743) (lf 8412724220483030745172) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 747678908983590932) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293663) (lf 1117018060974129252) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412634141899923931268) (lf 918844280247222324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 1103490769752735756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 891820490707484740) (lf 548883)) (node (lf 2885984291) (lf 954846689523728408) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1035944469373550644) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 134700912476192) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 981868287690473483) (lf 106507) (lf 106507)) (node (lf 10994736873683535806474) (lf 9150620972045170425880) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14966972615) (lf 125351439925302) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7305631303900850290696) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 125353386082356) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 1008926169741606952) (lf 3691405331) (lf 3691405331)) (node (lf 16711950489) (lf 8486484168583169130568) (lf 16711950489) (lf 16711950489)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 10671579283) (lf 1117004867103031372) (lf 10671579283) (lf 10671579283)) (node (lf 1153027620231053472) (lf 8043735273822407524396) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 17248821409) (lf 1026940568922259546) (lf 17248821409) (lf 17248821409)) (node (lf 3522869) (lf 8191246163922941165590) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3342703) (lf 7305793463174249873470) (lf 1597587)) (node (lf 1351717) (lf 83566508015640) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1117018059967332404) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 101166210834470) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758505101) (lf 3624206347) (lf 13758505101) (lf 13758505101)) (node (lf 97318390292621) (lf 109955995041832) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 7822338327135587500096) (lf 6107586579) (lf 6107586579)) (node (lf 1040507) (lf 7453232278088559411208) (lf 1040507) (lf 1040507))) (node (node (lf 46732801122323) (lf 109960491499574) (lf 46732801122323) (lf 46732801122323)) (node (lf 16644571321) (lf 1144040757645852712) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867162) (lf 8043735291414593568844) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 909828289194442764) (lf 3195157) (lf 3195157))) (node (node (lf 87971266199692) (lf 1144030862645379156) (lf 87971266199692) (lf 87971266199692)) (node (lf 42336097181763) (lf 9371954890327439704108) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731139018789) (lf 9372063005305799114848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 891800694129475616) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 125355869642884) (lf 1143997876691976216) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 981894675969933366) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 134703328591940) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 139647305891880) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 7113981992) (lf 7449468967) (lf 7449468967)) (node (lf 14295916741) (lf 8486484164185122619456) (lf 14295916741) (lf 14295916741)) (node (lf 140204310388927) (lf 999900281473581064) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256632915856673923078) (lf 1008911876090232843) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738356211743) (lf 918828887084285996) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034719) (lf 9150611993433217990732) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178785) (lf 6125039689778361270292) (lf 3178785) (lf 3178785))) (node (node (lf 10805829787) (lf 1144034161448697946) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 7113982004) (lf 125907840311491) (lf 125907840311491)) (node (lf 65428391780423) (lf 134699302060040) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178833) (lf 90166933454884) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 112159246352395) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 8412634115505134338072) (lf 26940786663461) (lf 26940786663461)) (node (lf 990904631520952460) (lf 1008922871206674486) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1116987273641295883) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1117002666804314152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966907031) (lf 7822338331533634011208) (lf 14966907031) (lf 14966907031)) (node (lf 17248821441) (lf 909801896888844296) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805780631) (lf 1035937874518523976) (lf 10805780631) (lf 10805780631)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 9371954912317672259668) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 855765300040679444) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884619280) (lf 126453166194790) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 1026930672914726964) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 134699570495500) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490139) (lf 891803991053746214) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 107764488405060) (lf 1138821)) (node (lf 6644097059) (lf 1035911484024356888) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874309) (lf 1008926169741606964) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355992209000575352874) (lf 134702523777060) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1155211) (lf 1035911486239457304) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 94561624227880) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412361) (lf 1117019159478976566) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 6125057697579801018376) (lf 2040055) (lf 2040055))) (node (node (lf 3422740499) (lf 7113965575) (lf 3422740499) (lf 3422740499)) (node (lf 1387172460461703188) (lf 1117012562409111592) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 8412724213885960978504) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 1008922871206674439) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 954857686116761644) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 9371981937213971415130) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 828753601236353050) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 8781650082664010203198) (lf 1409359877)) (node (lf 55528894308389) (lf 981868287690702872) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 1144040757645852724) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452495) (lf 134701583761450) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552835717) (lf 112159514787880) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470540) (lf 123151745187880) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 918839884214009920) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 8781397851398063046664) (lf 2105589) (lf 2105589))) (node (node (lf 10182981044251920580612) (lf 119855827861558) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136352328261784) (lf 94561624293420) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853205) (lf 954875278302806092) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 7453340366678639755276) (lf 3211543) (lf 3211543))) (node (node (lf 120957017686156) (lf 1008926169741606923) (lf 120957017686156) (lf 120957017686156)) (node (lf 55530505183301) (lf 9150620983040286703660) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604253569890156580) (lf 1144039658134257764) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 747687703466000420) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 7527172385566955733016) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 109958276907062) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 134706147213416) (lf 1007667) (lf 1007667))) (node (node (lf 1433739) (lf 900814492534374444) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 954868679756480552) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 1008911876761583680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708849987774) (lf 855758702970912776) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 711652314142883974) (lf 1116998269764829248) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216672815) (lf 1026915279751790636) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451359) (lf 1117004865827848268) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326241) (lf 7305631310497920057364) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 123152416636939) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 918839882200645684) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214755541699262988326) (lf 1103464381473275916) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293521) (lf 792724800862027814) (lf 3293521) (lf 3293521)))) (node (node (node (lf 79790579942186610048679940) (lf 83571943833624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 9150539907251877609496) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 1117009263874179126) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 666607518621007880) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 109960223064116) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132547092496) (lf 1026932871938015272) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2040021) (lf 918844282260521032) (lf 2040021) (lf 2040021)) (node (lf 3227907) (lf 999873891047030792) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 1117002667811340360) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047604256) (lf 8412616112101741101100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17114587295) (lf 1035944469642133588) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 891794097059708948) (lf 3457325) (lf 3457325))) (node (node (lf 12953329823) (lf 1117019160754192486) (lf 12953329823) (lf 12953329823)) (node (lf 12027736546106405347334) (lf 1144024264971190324) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273498665) (lf 134700107366420) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277151) (lf 1071947978162110502) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 101166881767472) (lf 155653)) (node (lf 12953329809) (lf 1144050653854679160) (lf 12953329809) (lf 12953329809)) (node (lf 15503794375) (lf 1035940071326974004) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738601) (lf 1103472078994309146) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 110511187435657) (lf 900803493189845003) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 9150566928849641881624) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 119853881704502) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 8191029983444245594120) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 116557292929076) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 981901273039798312) (lf 12953460909) (lf 12953460909)) (node (lf 2040009) (lf 8412670170690432434248) (lf 2040009) (lf 2040009)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251))) (node (node (lf 10805780617) (lf 981896878013235276) (lf 10805780617) (lf 10805780617)) (node (lf 141300197744801) (lf 8043699245025388494892) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818464) (lf 9372062998708729348180) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3457387) (lf 111063023091786) (lf 1204359)) (node (lf 15235063971) (lf 774702702415675416) (lf 15235063971) (lf 15235063971)) (node (lf 12101424440460528091144) (lf 1144034160575987764) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826438324303) (lf 1103492970386636836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217707533) (lf 1116976278524854283) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 981879282806915112) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 7527172407557188288576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583272) (lf 738665111048454152) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 136347495333899) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1117015860944044072) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 9150611991234194735176) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 8191093036038052151308) (lf 3162383) (lf 3162383))) (node (node (lf 10403094669) (lf 1035944471588290644) (lf 10403094669) (lf 10403094669)) (node (lf 15235326147) (lf 8486484153190006341676) (lf 15235326147) (lf 15235326147)) (node (lf 7181459491) (lf 1026943867457142880) (lf 7181459491) (lf 7181459491)) (node (lf 3408193) (lf 828752502127362080) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 107759119499332) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 1116976278525083672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 918839882200645686) (lf 120410282221763) (lf 120410282221763)) (node (lf 1949872) (lf 16443179088) (lf 1949872) (lf 1949872))) (node (node (lf 385031) (lf 125353654517800) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 139646432870440) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8412670166292385923136) (lf 14698569875) (lf 14698569875)) (node (lf 69826975227999) (lf 7305703361494888349704) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14295408773) (lf 136348502523958) (lf 14295408773) (lf 14295408773)) (node (lf 12752142506) (lf 1008900880973856812) (lf 12752142506) (lf 12752142506)) (node (lf 1843421) (lf 981896876067078220) (lf 1843421) (lf 1843421)) (node (lf 3522841) (lf 5903633724897170210836) (lf 3522841) (lf 3522841))) (node (node (lf 6375612447) (lf 1035947770391609434) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 109955995058228) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099004218327990436) (lf 1144050653250650218) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 891813892295540772) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 8486403077401597247512) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920055308) (lf 1008918473160097846) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023669) (lf 7305541231908302716936) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 105560230330408) (lf 12819226791) (lf 12819226791)) (node (lf 2023647) (lf 9371972915721065496640) (lf 2023647) (lf 2023647)) (node (lf 17249067233) (lf 882780300735184904) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143619751945) (lf 954873077803057163) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575583) (lf 7379562415175108132908) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195727) (lf 981901274113589332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 6494001592850987663380) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 1144037459715145824) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 105560230330420) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 134702523580428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 101166210482214) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 891817192172601406) (lf 286731)) (node (lf 8265006124671624741008) (lf 83566373699608) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1646665) (lf 981901273039798324) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 1103472079396962336) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900803497552822404) (lf 954846692946640920) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 58826892337187) (lf 1026904285038542872) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893198023) (lf 123152416636982) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 693629116385280008) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 119856096297012) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 116555346772008) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 9371900862525073948744) (lf 16711852233) (lf 16711852233)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 112157300195339) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 918828889097732140) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821471) (lf 9150593986731289870426) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 101165136936982) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3260783) (lf 12348883024) (lf 1335435)) (node (lf 12013887651) (lf 8412490000317058220056) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 1117015860944044084) (lf 13490512009) (lf 13490512009)) (node (lf 13503516619794991923246) (lf 1103512761596231716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797121270329483274) (lf 9060122664) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1351104630041640972) (lf 1144008871808172072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933443) (lf 900825485704495168) (lf 5704933443) (lf 5704933443)) (node (lf 16712130745) (lf 828753600028393480) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161207443) (lf 109955995058183) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1144039658134208552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066955) (lf 1117002666804592712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 7453277316283856453644) (lf 3293455) (lf 3293455))) (node (node (lf 14832378005) (lf 1117009263874179083) (lf 14832378005) (lf 14832378005)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 9371981940512506298464) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 7305793446681575456800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 1026904284635512856) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 105560230330422) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958547) (lf 134702925938750) (lf 958547) (lf 958547))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 123151745204264) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685304852) (lf 9371900858127027437632) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14093884496544902398014) (lf 882806691161735176) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30238650343447) (lf 900825487650652224) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465551409306) (lf 1144008871808237612) (lf 104465551409306) (lf 104465551409306)) (node (lf 1826911) (lf 9150593979034708475980) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 8191029990041315360788) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 123151745204276) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 1103489669972656136) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 882795693897973796) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 126455045701766) (lf 7822338305145354944536) (lf 126455045701766) (lf 126455045701766)) (node (lf 120960038027460) (lf 1117004865827602486) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023651) (lf 5903624711100845686792) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 94567328989228) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 1026930672914726952) (lf 26941189365801) (lf 26941189365801)) (node (lf 2023575) (lf 1116998268758081600) (lf 2023575) (lf 2023575)) (node (lf 17249018049) (lf 8191246156226359771144) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268893333) (lf 1008916276754251848) (lf 10268893333) (lf 10268893333)) (node (lf 17114325167) (lf 8412580083304722071596) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 8486511196778003169364) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408169) (lf 909828289731313684) (lf 3408169) (lf 3408169))) (node (node (lf 53330676293657) (lf 1117018059967332363) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 954873077803057204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 1103492968776024076) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 7305793449980110340134) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 909834889216999492) (lf 548899)) (node (lf 3422855203) (lf 981868287690604568) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874311) (lf 116555346772020) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830516477995) (lf 134700912672800) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 221195) (lf 1008889888475185176) (lf 221195) (lf 221195)) (node (lf 10994736874783047434250) (lf 1116976278525526040) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 1117018059967332406) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 720650712538939400) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 126452897726516) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 1026940568519524392) (lf 1466531) (lf 1466531)) (node (lf 16711753881) (lf 981894677043822664) (lf 16711753881) (lf 16711753881)) (node (lf 3293449) (lf 666609716033650700) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 981901276059746388) (lf 1302683) (lf 1302683)) (node (lf 1153027619828400288) (lf 8265096202707324796972) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1153045214564941984) (lf 9150612001129799385178) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359031) (lf 891795196571336726) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3482023) (lf 891817185193279550) (lf 1597603)) (node (lf 29140078338083) (lf 900803493190074392) (lf 29140078338083) (lf 29140078338083)) (node (lf 50033081294923) (lf 1144039658134208564) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 1103503965637296166) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552868493) (lf 105562176487464) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 112155286732840) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 8043699256020504772672) (lf 1745107) (lf 1745107)) (node (lf 1007723) (lf 747672310303211528) (lf 1007723) (lf 1007723))) (node (node (lf 46732801155093) (lf 112155286749191) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261784) (lf 136347495776296) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 8265096220299510841420) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 101164465651724) (lf 3227925) (lf 3227925))) (node (node (lf 120957017735316) (lf 1144030862041055243) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412128323) (lf 1026915280154820652) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604255219359170628) (lf 9150621013826612281444) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227975) (lf 87967910199328) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 30239321546787) (lf 8043645190834743672856) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 1008916274136809526) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 134703462613062) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 94561490010119) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 136347495350312) (lf 7449600047) (lf 7449600047)) (node (lf 14832804037) (lf 981890278997311552) (lf 14832804037) (lf 14832804037)) (node (lf 140203773386943) (lf 101164197412872) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256632915856606773254) (lf 1035933476472012864) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 954857684640120876) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 9371972922318135263308) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 6493974571253223391252) (lf 3211553) (lf 3211553))) (node (node (lf 10805829783) (lf 1026943869403299936) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 136347495350324) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 666609718516678668) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 828755801064947750) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541666164741) (lf 123154362793995) (lf 22541666164741) (lf 22541666164741)) (node (lf 22542605918217) (lf 9150503878454858579992) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960037978252) (lf 1026937269984591926) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859763) (lf 7305577260705321746440) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1144024264971190312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568218308758) (lf 8043699260418551283784) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162371) (lf 909801898499457032) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 1035937874786959432) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 7527172396562072010796) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 1026937270387376212) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309867) (lf 7305793440084505690132) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516225552) (lf 1117019159478976519) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56629748359235) (lf 1035937872303685684) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 1103512759985618956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 891803992664358950) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 108863999836230) (lf 1204357)) (node (lf 6644129827) (lf 83569997578264) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 1026940568519524404) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992207350703931434) (lf 101166076616740) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1269899) (lf 1035911484024225803) (lf 1269899) (lf 1269899)) (node (lf 783720904639398026) (lf 864785690750451752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 1144040757645852726) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 6272631650169745866760) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570224147) (lf 9060565044) (lf 5570224147) (lf 5570224147)) (node (lf 11363716796102272647188) (lf 1144034160575987752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 50033349713947) (lf 1008916274808094792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7453160222693544607756) (lf 3244301) (lf 3244301))) (node (node (lf 1794203) (lf 1008922873824018516) (lf 1794203) (lf 1794203)) (node (lf 5033746499) (lf 9150539918246993887276) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 1117012562409242714) (lf 6778806339) (lf 6778806339)) (node (lf 3277119) (lf 7453250302382673575962) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3506547) (lf 891820483728162884) (lf 2483101701)) (node (lf 29140078338053) (lf 1008889885857579032) (lf 29140078338053) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 136347495776308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144045712428351662) (lf 134702926594110) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 13758734477) (lf 116557292929064) (lf 13758734477) (lf 13758734477)) (node (lf 95119165653132) (lf 125351036878888) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794259) (lf 9150503900445091135552) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 6494019600652427411464) (lf 2105565) (lf 2105565))) (node (node (lf 10268876947) (lf 123154362794038) (lf 10268876947) (lf 10268876947)) (node (lf 12819259563) (lf 864785690750517292) (lf 12819259563) (lf 12819259563)) (node (lf 14832853197) (lf 9150539935839179931724) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 891789699013197836) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 1026940570868416602) (lf 1302559) (lf 1302559)) (node (lf 42336097181701) (lf 1116987273641803820) (lf 42336097181701) (lf 42336097181701)) (node (lf 13134604255219358924836) (lf 9372063007504822370404) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3408201) (lf 747687705076613156) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 56628003266595) (lf 7822320290746845429784) (lf 56628003266595) (lf 56628003266595)) (node (lf 1495239061920104516) (lf 1117002666804314166) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 900814492802809900) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 981890277923356712) (lf 16040468655) (lf 16040468655)) (node (lf 1827027) (lf 9150593972437638709312) (lf 1827027) (lf 1827027)) (node (lf 1153061708313116862) (lf 7305793433487435923464) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1253401) (lf 1116998268757737483) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 1035922479140749356) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913153249393756454942) (lf 1144026463994724428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 8191075026037589147668) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1117015860944044039) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 954868679756480564) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 1103466580496564236) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 855785095410728998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 83572212269080) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 8265123213309972791320) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 1144030862041055286) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 6124994647185017716744) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 109955995041803) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 1035940071326973992) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745049) (lf 9150503904843137646664) (lf 1745049) (lf 1745049)) (node (lf 3252619) (lf 5534689831825006821388) (lf 3252619) (lf 3252619))) (node (node (lf 10805780629) (lf 1117002666804314123) (lf 10805780629) (lf 10805780629)) (node (lf 175926222913568) (lf 900814490588217388) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 9150621005030519259220) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522861) (lf 81370840432660) (lf 3522861) (lf 3522861))) (node (node (lf 15100813471) (lf 1144040757645852683) (lf 15100813471) (lf 15100813471)) (node (lf 12027736546106338197510) (lf 954875276826345524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755017) (lf 1103472078725873686) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 999900283755282474) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 891809488611885104) (lf 286725)) (node (lf 15100813457) (lf 1144050653250650123) (lf 15100813457) (lf 15100813457)) (node (lf 15503777987) (lf 112157300195380) (lf 15503777987) (lf 15503777987)) (node (lf 57731139051561) (lf 1103475377529241626) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 684626317392527492) (lf 900803497686532120) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940888539839889416) (lf 9371927857734559154200) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6375989319) (lf 1117012562409111606) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 675614717875765256) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 116557561364532) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1008922871206674472) (lf 11879686289) (lf 11879686289)) (node (lf 1646745) (lf 8486457146985404858440) (lf 1646745) (lf 1646745)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 981896874993221643) (lf 12416458905) (lf 12416458905)) (node (lf 106115288670369) (lf 8265060173910305767468) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 8412724223781565628506) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326257) (lf 747680006884605974) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335431) (lf 3506539) (lf 999910180299456586) (lf 1335431)) (node (lf 11476983971) (lf 7379472332187444281368) (lf 11476983971) (lf 11476983971)) (node (lf 12101532530700077006856) (lf 1026943867054456884) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438324271) (lf 134701180911652) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887652990688889487364) (lf 1116976279800709144) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1008900880973791272) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 7822320312737077985344) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 738665112659066888) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 136348770959412) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1035953265466703912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825607806998102042) (lf 9371972920119112007752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 828753600296828940) (lf 3211535) (lf 3211535))) (node (node (lf 14832328853) (lf 1035944469373550603) (lf 14832328853) (lf 14832328853)) (node (lf 13624729795) (lf 981879283881033772) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 828753601639006240) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 999907975236288582) (lf 2483200005)) (node (lf 125905692565667) (lf 1143997876691959832) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 954868679756480566) (lf 120410416439491) (lf 120410416439491)) (node (lf 17181819056) (lf 134705074077790) (lf 17181819056) (lf 17181819056))) (node (node (lf 385055) (lf 126452897726504) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 109955995058216) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 8486457142587358347328) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 792708306576998408) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 136347495350283) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12752142490) (lf 1026915279751774252) (lf 12752142490) (lf 12752142490)) (node (lf 14832804045) (lf 9150566957436944203852) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 6124994653782087483412) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 1117012562409111559) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 112155286749236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134155788124324) (lf 1103469878763061256) (lf 134155788124324) (lf 134155788124324)) (node (lf 3244363) (lf 101166076461092) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 900803495471939608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1026932871938015286) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 630578719991365640) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 1035922481624170540) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1116998268757737512) (lf 16040452263) (lf 16040452263)) (node (lf 1826967) (lf 1035933474525855808) (lf 1826967) (lf 1826967)) (node (lf 17249067201) (lf 8781532959386884407304) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261025489527685140) (lf 954873081494143048) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114341567) (lf 7527136367765052981292) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862875) (lf 9150566961834990714964) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260711) (lf 828753600833699860) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843104918) (lf 1035953265466703883) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 1116998268757737524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 1103486371706159116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 999900283486847014) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 104465953325118) (lf 548875)) (node (lf 1335331) (lf 900803493189976088) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1008922871206674484) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757367775272) (lf 134702523744288) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 900803498022609030) (lf 954846689523597323) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10994466657705893576714) (lf 9150611964845915668504) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 1117015860944044086) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 6125039683181291503624) (lf 8121147447) (lf 8121147447))) (node (node (lf 792721505079361672) (lf 123154362794036) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691421747) (lf 1117009263874179112) (lf 3691421747) (lf 3691421747)) (node (lf 16711852185) (lf 8265123239698251857992) (lf 16711852185) (lf 16711852185)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 1270031589404983306) (lf 112159515033676) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1153027620231119024) (lf 9150503889449974857772) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321377) (lf 9371954915616207143002) (lf 15101321377) (lf 15101321377)) (node (lf 3473717) (lf 7305793441184017317910) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3285391) (lf 122058139566174) (lf 1597579)) (node (lf 15235113123) (lf 774702705905336344) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 1144037459110920244) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538181550126) (lf 101166210785318) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887797121270128132100) (lf 9328558120) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1351106279510409228) (lf 3624304680) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933395) (lf 9150485886046581620800) (lf 5704933395) (lf 5704933395)) (node (lf 17249018041) (lf 7231871349203642138632) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 109960223064118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184537) (lf 126450951569448) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 1144024264971468872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 855785093665898508) (lf 3326223) (lf 3326223))) (node (node (lf 14832377997) (lf 1117009265149542484) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 1008900881645305900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1117015860944126048) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 882793493264105504) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 83569997692952) (lf 125355399856260) (lf 125355399856260)) (node (lf 981896882577490058) (lf 918844280247222326) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007735) (lf 1103490773510832196) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 136347495235595) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 125351036895272) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 8265123235300205346880) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544365527102) (lf 891813890416492552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84022336846697872777953286) (lf 954868683447631936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 864785690750533676) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 9371954907919625748556) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 675621314945531924) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 1144034161180262490) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 125351036895284) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1103490769484300296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 891802893152731172) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 1368199) (lf 1368199)) (node (lf 126455515504774) (lf 8043699234030272217112) (lf 126455515504774) (lf 126455515504774)) (node (lf 112713499443340) (lf 1144026463994478646) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1116987273641295879) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 1035937872303685672) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967005383) (lf 1144019866924957760) (lf 14967005383) (lf 14967005383)) (node (lf 2105569) (lf 891787499989942280) (lf 2105569) (lf 2105569))) (node (node (lf 88520954929289) (lf 1026930675263766600) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325151) (lf 864785693569187884) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 1008922871877861460) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 999900282278887444) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293649) (lf 1117018061242564708) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 981894675969933364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 134699570298892) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 882796791798988838) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 107764488208452) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1008889885857480728) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 1117009263874179124) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992209000575549514) (lf 1103473179177041956) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 352267) (lf 1008889885857349643) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 1143997876692402200) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 1144039658134208566) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 8191075019440519381000) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570207763) (lf 126450682724363) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 1035947767908483112) (lf 1466515) (lf 1466515)) (node (lf 1117015867118911640) (lf 9150566955237920948296) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3326217) (lf 8191020978444014092300) (lf 3326217) (lf 3326217))) (node (node (lf 14698143899) (lf 981901273039798283) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 9371972930014716657754) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 82470352060438) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 8191246185913173721150) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 918817891967991832) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829174317131) (lf 126450951569460) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114718415) (lf 134701315325990) (lf 17114718415) (lf 17114718415))) (node (node (lf 11610988677) (lf 109960223064104) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 116553870114856) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 8265060184905422045248) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 8191102041038283653128) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 112155286749195) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644513944) (lf 139646433312808) (lf 16644513944) (lf 16644513944)) (node (lf 990912328639266970) (lf 8412670172889455689804) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277077) (lf 999900281742016524) (lf 3277077) (lf 3277077))) (node (node (lf 120957017735308) (lf 1008926169741606919) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042021443) (lf 9150611975841031946284) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604255219359170596) (lf 9371981942711529554020) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260743) (lf 6494001601647080685604) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 864774698452910104) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 1026930672914726966) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 134703462809670) (lf 1007715) (lf 1007715))) (node (node (lf 1695889) (lf 94561490010123) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 139646432886824) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 9150566950839874437184) (lf 14832803989) (lf 14832803989)) (node (lf 1153061708850118878) (lf 7305766411889671651336) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10268893331) (lf 1035933476740448320) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956079) (lf 981879282806997036) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701855) (lf 9150621000632472748108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321))) (node (node (lf 12819112095) (lf 1035951068658057312) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 139646432886836) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 1103463281961631756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244369) (lf 828759099599880230) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666230281) (lf 83571943735320) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 8043735262827291246616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1035944469373550646) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 666607517010395144) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 1144008872681259052) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 954875276826345512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843413) (lf 8265060189303468556360) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 999873890375827464) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 109960223342664) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 8043681230626878980140) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612319) (lf 9150611997831264501844) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375405) (lf 891794095449096212) (lf 3375405) (lf 3375405))) (node (node (lf 87046201075363972919787536) (lf 1117019160485757030) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027628456416746422278) (lf 109958276907060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 1103472078591655956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 909818391173873702) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 999907981276201030) (lf 1335429)) (node (lf 11208532131) (lf 1116976278524985368) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1035947767908483124) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176132714901618730) (lf 1103486373316771876) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1400971) (lf 83569997447179) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 900814488306286632) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 136347495776310) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089207) (lf 6493992579054663139336) (lf 2089207) (lf 2089207))) (node (node (lf 3422773267) (lf 7113965579) (lf 3422773267) (lf 3422773267)) (node (lf 1387172460461588500) (lf 1026943867054456872) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002698) (lf 9150593976835685220424) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260685) (lf 7453178237092054122508) (lf 3260685) (lf 3260685))) (node (node (lf 10805797013) (lf 1008922871206674443) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 9371900847131911159852) (lf 13356277955) (lf 13356277955)) (node (lf 6778806307) (lf 1144034160576118874) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 882806692369694746) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 8191246189211708604484) (lf 4630585349)) (node (lf 55528894341157) (lf 1026904284635496472) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 139646433312820) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248936113) (lf 134703329247300) (lf 17248936113) (lf 17248936113))) (node (node (lf 7527046280383705464964) (lf 119856096297000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634421388) (lf 126450682724392) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728707) (lf 9371864829330008408128) (lf 1728707) (lf 1728707)) (node (lf 2007261) (lf 7231889363602151653384) (lf 2007261) (lf 2007261))) (node (node (lf 14295408787) (lf 126452897726518) (lf 14295408787) (lf 14295408787)) (node (lf 12819259547) (lf 918828887084269612) (lf 12819259547) (lf 12819259547)) (node (lf 1810651) (lf 9371900864724097204300) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 909804095912099852) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1026940568519524363) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1144008871808679980) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1117019159479009382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 8781397866791225835556) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 8043681219631762702360) (lf 56628540203047) (lf 56628540203047)) (node (lf 12248998395249496195084) (lf 1144024264971190326) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811059) (lf 6051162634893771505672) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 954857688062918700) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 1008911876090232872) (lf 11745452199) (lf 11745452199)) (node (lf 1728711) (lf 8486529200181396406336) (lf 1728711) (lf 1728711)) (node (lf 1148553160883421374) (lf 7453367386077380771848) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143619768341) (lf 1144019867529101376) (lf 18143619768341) (lf 18143619768341)) (node (lf 96114251527134608588390430) (lf 94565113970732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357932668928030) (lf 9372062994310682837068) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309861) (lf 720657311219318804) (lf 3309861) (lf 3309861))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 981890277923356724) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 1103469879031496716) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 882806693175001126) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 83571943850008) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 8412697165899917639704) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1008926169741606966) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 828744803935240200) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 109960491499572) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 112157300195368) (lf 11879702701) (lf 11879702701)) (node (lf 1843401) (lf 9371864833728054919240) (lf 1843401) (lf 1843401)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675))) (node (node (lf 10268876937) (lf 1117002668079775816) (lf 10268876937) (lf 10268876937)) (node (lf 106115691389105) (lf 9150485875051465343020) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 9371981933915436531796) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 999880488116797460) (lf 3178801) (lf 3178801))) (node (node (lf 10805780625) (lf 136347495776263) (lf 10805780625) (lf 10805780625)) (node (lf 13490512067) (lf 981896874993221684) (lf 13490512067) (lf 13490512067)) (node (lf 66527500754985) (lf 1103473178237517846) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 101166479114282) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p37368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c60ea80ea8e5700d41f740cd819a1cac41787fb0ab946be171863ca35b01ac028808aa357147438551a98e56033283dc05120f5469e08a818e8e6f20bc39b51a5892a13d28c4d1170e191c9606691890e4943ee16590faa3471ecc3e2c8510f89468604f82d701d51136050844ca33f018c0668725109e1c3403f800704a5467618380ea88a3028422847b18f62213c3e984a6a33701bc16c80eaa33310742505197839202548cb4769864a1da28cbc119064a43728cac6110e15464e22984a2a32300e4055472d819a1cb43fe88310c5d463623c8063073a46328c7c063231b105c1fc518b81620afa394c7290199462642787d309451ca6394913700fd1cbe39780cc86c31b1c1b0518789b205b428b415180c6058c0a851858b0241c28c1d1370fad1bf603186fca3031c94066425384a6098a41cc8571072198a8bfc06304ea00f403d517da26e1e0a8bdc37505f145e62c084a6a25b1b1c3175107817a0af23b4c063225a1ff43b482610022001c883512d80c61c543a0912c8f3b20bc3ce51778e7a1d2a887c017019a443c37c47758ffa1dd28bac2dd0c7945ce126824f22e3088415d47bb8f421eea8b7c22104951c9e39380cca2230334888818ea2db0e1c19d5071819a129c838872483e344e40f8516b860a0aea8b0c16322c145a603180ef014e01f48b3d1370e39459608c814ea1e701bc879428f812e0a3a8a6c67b2299458e178837ca2c3018c07b81c103e2053c8afc73d0ead4576182824aa2b71f743d087228e431dd43fe8720a2b3041c15b830aa2af21143d3515580ae06e2134c2d904d11a9e35391538d72210c42b88548edf20d43b75151809a06ea354c67b09561aa2879c2d921e5453e8528584a29b1a2c353514b90ca1fb642b87eca29318843214845908e21128a3c72d01991f8642b87e08e071c0c35c51458b32450e2fb906490c3218c43090de810f04240b78086a283125c2be513f843e092a89ec06d03c2056a3b8c84f0ee144ee07c90dc8ecb20fc3b251398eae44de41f8710a1f3019c13c90f8a25301940a850dd80ca44a23c0c6810632437435347738ee61e0417a508f809e423a87cc03b00f51c6e428871aa0cf43e417a470b8cc61ae483388368d9b1c2c36651358cf61c2c86f51338ec644be4288772a24f08241ca476180ce44ba380c1bf019a02a4392884f0e311bde3b087690dee1c0438687b9224d1ed639480cc8dfb033439287290dee1bf438687b5224f449c03f5131907e1ed2897c21704c544b603d8005029d1e064288780a25744ac066473d907e1cf2895c73d107e1ca2894c0cd0e521bf439e81548f0b1c043c2512780120fe239cc84f0e71442e032910aa24b0574043512380ca00f407b816321ef01ec06690f70e194486172911f80de09a23a6c82f0e99440e8818760a23b071c0a7511b909e1d8288cc06b010d1d264288748a22f213c3d85115819a1ca437e87b507ed444e06691118e92443e4288726a21b034c185510b8232442606687290dfa1cf40a8473f8e7e20bc3b35107829e01ec882c7392207213c38651018eaa1cce4288732a107028484150ff8e021da287ec8651043215c41042538ed20334380872c849b093400f8252a1f7085c13050f9819a1dfc87bc84f0e4943d603782e521e7087c134408d80d60232878c4d9028d43be34586cb21db416c35250eb806a092a874c69121cf1b2c385c8610e16214e42986b88f371b8c31886d88e131c243cd50af845208ac33c47078a9642ba354c4cd0fce1aa4383884aa1cb1a1c36050e3816611d2870c68d0bfa1a9286fc68b21a14376421878b90ae1e2a382c8450e0a1e9c1bb50d385d60dda2c3c6b90b0e434c42a50db844a00da86cc6930d99435e0f683788f2b218c3ca50d58b061f84869c8571005434635986cc8f1b1e341bc87050f4d433e43088630f1143362a486c0a1970c6c842c6b9210a1e32864c67b0d51431e29e86c0a18b0c3c12d8326907720ec33147e3908e1f8a861c6970db143062b690b4a17f1f7c3f5c8630fd542f63828799065142ee1a38349062a0a7285cc8470f1942de1c990b586120c0407550b38a9602cc10381b6a16308bc171829ca15f081405981b6a15b199c83650ab85be0a72854c54707be11b2853c583214b211442388048b831a142e050a38dc21ac2850c69306aa0c9a84fc01d00660fa284ec22304420d2a84dc3470696426604f822105c20a7284bc4f309de04ba84ac06b0216021a837c3a720dd424e050848d074e1142848c0710d42102a847c06b021205ec044508d8f6e422e417873ea11303740718036a10f1ae44089085908e2162112c223044a19e2841c48f08a14206320864905ba41fe24b80eaa0fb150c238507b821201ac0c18086a0f304240358185085e022283bc17d0a2d1fde42787f6a0eb150c23a507380d6042c0455071909e1f4a837c0a1091a1122826c6b906ee215442b87a48e072164382878d10aa1c0c421904ca0db152c360506b8d6e10ec28f90698d721fac833c86310a5186e35b843b0c35419633d86a70b6e418e421880f90ae203a830c5430d81417e35b843b0a4941762f38270a0b7210482cc86310c1415e339866f0be217ac1738268a0ab19ec30486aaa0a719ec34786a8a0a312e425d8036a09f19ec826c6a90caa0c62138c22705be09c2352c67b0d49) (ReplayFast.packedGroup 6 0x279e37189e6a513051426d52878b5616a401b528589960ec423a5283833a4a0625e8532a33b0bfc8ce527f8cca1b0293ec6690d8149ee0ce8532a4f318e431b92750b2949de31c80eaa2af455c1bc5275840e07f4075526d904a20f24f8c34f06f1279e4f886b5012a026404b89e724da216442987f3103e187432e85250a7e270a936c0950132025c33f864b0c9a269c30e853b104e270c3f9852493cf49b44f886b510a6207c93389e724e71a143605271830206d2937c6b90c9e4322936c681122d49ae171926984420a72933c099012e497a932c8451045498e8a990c8a4c31fbc42290c8a4bf166c30e525d8de61b0292dc4ab0a49496603387b9226243fc3da800d04c5495e04d810501d5495600e824aa4a714f429b5075889a11441d09074a4a31c6c3d9524f873a1064926c3f92313462403f524b8e721c62924c685049d491e01f80f9050a107c03f52458a8a06ea921d18900f905be094816ea48315bc91fc4bd0a6148f62e5862ca47719e411280370b5209420a7c1cd064a053a91cc0f5008a116c055477385421dca91bc1ad23c948d60ea83830419178e2ee85e30cf148ce0d791e4a4631bac3605165812e0b348885103a206098a39fc32522ca1cfc130522fa3220fa2916c38d0d8148ae0a38549036d48a631b86d6a44f12ac28f5225a13a093a911c42d011148863788390a43f1c3490ec47d0f85486e34f86e50ad61b6a90cc039083a116c03e9217a2ce02a290ac63f0d81484e39e8152a36301b48d852118a320642907c6e70db148361b280eaa417079483f520987320fda903c05f07d11d560f980a90e361d52902d19107d9480e131801507f1480616285cd0c5941fe174907ea3ff1ccc09d51fda39e01ea8fdc45b015147e6217808ca3ef0c643c587a506ed473e8e7870ca3eb0e7c1f451f3806a0faa8f8c7130eb207ca8f7c00907ed457e8af9128a3db42741255177a25245dc0c851eb8e6e005a390c721014d47a60d786c0a3cf44dc03f51e58b261b028f1c051223147861c08330a3bf1a7c36b51dd8242056a8edc1c7023244a28ecc2e923af125407551d587b217028e9c6d505d20dc28e8d0870b75473e39c8150a39b0e7c1f651cb8e3a466639e91288ee70b0c10987730521465e35c87a906f146461d283a30cf1463e0e587c28da30ba43688370a3031c3439c9128a2f71e543c45179835a1b020bdc10902f645a60279118a26b2164896c8090b05448e22e911d8fa22162877c71b014d43663b3908b02a9218e0b1911c90bf00e4053485d891644b2129c06704a51b3635986cc8e0303c438046f780d21bda42dc1c12245215e07d919890ab11f48bc4851858e45ea427c2d1232d211e3599134907f024c8b441518382054241dc47b231d20d6049919090671acc87748318d66436203fc06300fd01ee031807a80fb018c03e408180c6020230fc6b50c3d187635a861c8c331ad430c46178d6a185a293c6b70a4d148e35b85228a3f1adc28f45b98cfa16e22ddc67d0b75063e04a818e84c3019c13040ab812602aa057c093015d0a4e04b82928523025c1484191812a06421fcc06907f1029e04980a6887f026421f43f780d20fda1fec06907f90fee03483fa84cf019c133426380ce098a132c06704c90556032815482a701940a9414f80ca053a21ec099087902a604980a8815b024c056431d8d020c7218dc68106350c7e340831e89a319fc26844cf8cfe133a266c67f09990c663408318852b025c14a46c98d661b22292c6b70a49148635b85208d5719ec35544cb8cfe132a365c6b30d951b3e35986ce8b7b19f42de45b58cfa16d22dbc67d0b6d20be423883a8f33211c3cc4811908e2042405c85710a91f3642b87cc8ef3215c3bc46fb907e1bea39ac83f0e691f0e42791808deb213c37a47ab909e1f0a3d4c7ab0f511e4e3d587928efb1eac3be47458f561d12404c80b10111fce40587f28fcf202c3f347d190161f423e0c80b0f81209641a8824903320d440c47cf906a1f3a3dfc8350f7d204e41a88128dff218c37f481f90c6207a3d0c7a110651ffe3d087fe8fbb1e843ee47fd8ffa20c240ec7fd10391d7e3fe875e8ff720bc3fd4759905e1d6237cc8510df11ebe42887ae8ebb21443ae46b990be1ae242cc85d0d71215642a86b8907b216c35c483790b21ae2331c83d0cc51bfe41b8662802f1bfc00b46fb8df6005a37cc6f9002d1bd637a801683e303dc03181f0a1f7019c87d511d8232019488e51c9837e469a8e3c103009a4462134c06f04d142c604f90b0a157027c85550a38d06428a224c0a1089102fe04d80be8b871a142e1505d80de4172225c0a10895113e050844e84db01bc136426b80de09aa137c06f04dd0a7604f829c881701c4205415b80da056a044c06b0111023e035808e8b8f1a142e345c58d0a171226dc68709b5022e035808a8d631a0c358507380a241ca83cc05320f109c60378270a38b1b94360408780da0134043417180da07540b8815a83e307c403d51c3853e092a8d3c095234d1c46388883f0f060be28e0c78f0ef720d43bd50f981f243e28dfc38b0d8105be03681d502de056a8dec27305e94496026810300d644928b2c1c900ce0c948b251bb8afa46e625e85368f3f1ff43cf47c98f421f228dbc05121291d1e4278746a36b024c07982a70086029a8d9c23b20c9)) (q (ReplayFast.packedGroup 6 0x1bc0368079125e25cc12d8ff91f0e0a140b18fd9070e4572a0bc69700de0064013888310fe3a94a0b824f283250247fc941b84b6226aa0cc07100de106413e8ff2a82f01c4037806b1dd63be475a85cf0c0e226ca048898a82b09ec74f541388323ed2a08c36707253d4e29f86c09cdb01bc0358f5f1ea609f4736515d80de01ac74a8fa904fa3ed27ddc019004e45741984ea580de01aca0894131f7609f4752541380de01ac13b82831d695046037806b1df23fe413a8fd2a1471a5c851540f84f209d47e0540d84a6502e00a83fca81301c403785a70be13f16038806b1d9e09d47e25407a232007c88f54058e261edc20b83f7001201f2a01c2c504a51bde37b8262a8030b4c13151e78942479c3eb53ff809a040c04451f980a647e29fed08908154fee24a840aa4531b8c91453f981ce035c0b9820ca7ef11a49fac3a108914fce08a8190a7e342bc88f53efa0da02fa9f6c51b03210d860e882d506c14fae03281cf228d4fa625f83ad0cf14f9e0e68154a2ef071c08c815f22ed4f96081808aa7c707b49f0d1570d554f7e24883ad08954f7693a93c8a7b720f44128616a7b320943f853d7a0ea41f29eac843101e16d29e9c6310d3a1b5a9e8c68d0d494f3e027808c87e30efc1f884cf0cba19842dd936f06350fc63f287e910261e4c1f853cd877e4f2e2cd85b4a6bb194c32a935ca79315142ca53c78776180c2da53c583ae4bb29e1c61721fa1b229e0c65d099216ea9dfc5a70b814ef62fc85990b6a11749ddc7d110294b162e185c100be4b12232c83d0f9e11929dcc5510a3d4ede05e82baa76b0f3c1ee8036a76708e417882aea7630d541bc53af9d5a3f7c2098fe0a75b3f547f186131fd54eae12d8fe8a753169c20285f0a74f1a649d2c6ed0d614e8e41b93a1a1720c629cfc80b0cb21332881d10300fd4e7634a85a10e151e6e34e879aa73708e42de53998dda4e5e34d86b0a72b028404e93938a7e14d29c8c02d223d4e3e29f933ea71b4bbc2c2538b8a864da2331c66327131f9c2655387813600ac00d809d028e06e29c2c54b08e14e0e1e084ca9f4315447d05381908643829bfc45b08aa3cca9bec13526f14dee343928ea6f30c6c3c99377909a43229bac09b0036027c016824f05794dce3029064a6e3026c04f82baa6df204c3c7536d861e0c6a9b2c09b013a4d92887c131037110e6242872c886b10d421c910ea6d74dac46285f711914dae2ff860513d14da6050809b08e14d9e2cd85b6a6cb151410481b6a6c710ec30b53618876147a9afc4ab09993d6634190cc9eab028404e853b26ad3d167a98e6d1e8a0c9413c8f5906fe3d529aec4cd26b70c6c9acc7930fd148ae04d802b0036027491581b2a6af12dc29b535584020cda9a9c09b013e0af29a8c02d04954d3e92482bca69b20f440985b4a49f1204927534b857a4d2600d802d049d49b69368618a2d7026c04f916aa68f028404e84bd0ae214e29a2c4ab0aa241aa85ed0bd10cd4cce3c99332a687212c82953418aa2148299fc0a1013a46e299ec03900fa459c41a533b813602742a28203036d4ce64178866a66f0c141ca5335a582132a999c84d0d494cc620f82830b662bb2997c2d926494cb602c80bea1d31acc31190e8a65708b41178678a65319e4117834aa64f025c1619146a64b087c135532380ce084437a5321821a0e1c185531f8896114429e9280a63b0a147f4531b85a207443da53198d221b2a98bc10d262b075c0755313821a4c460ec80eaa3c704248f1530f80a20222430c86110814c3683186a4a617166c2dd5309a5da03ac04e834a93174c244b083bf13154c261e083b912dd4c1e22b84551e1d4c168a99052a6071f8c4115243a4860fda980c1051e294bfe23d8417231346241fd47738c261dca97ec03908ae02a297dc51b08794be602d8146a5ef035410652f5838e04640c752f385b60c2a978d18309454bbe4048858a5db027c17080eaa5d7044c08c8efea1df43bc387510980ca4422974c749031d46660e391990e96063a973c213054a0a3a968c0b5057544ae24485cb07f13d3624692d09e973d342718f4a82a707048958152a5cb160c40188050fc2211426884cd0822194c35252e38c324b861a792df85160d1296ec6510d914b6e85c87a6a2f345e41c852d98a9602f40dd52d38b3216da4fcc585101221aa4f3c6ed0d81270e37486b0934f17041d884ca922f19cc2e0489da5a6270c4f389f9134e279c4fc92990a12245c44e52d7869e0e4248bc135122d269e27d89a6a5ab0b841b852d38a7e279c4fc92c98d064b22968c3a708154b3e2da92cd9022208a965c0bd057d0fc618e865f0b750f9e1f3802107e14b2637486c0a58f016423492c587420fa2961c30f0f260c62960c7e710b14afe2a88584a57b210c94952bb8fc2203c2da865d09954a5625b84da93fb02f423a49e7a52a210c4f389fd0cf61acc40552b9833a06e295bc6210d914ad61ef84daa5670c3c1aa8328a56320f4957c8250c394ab633985c30b82017c1d183e8a557207c3bb52a98d0a4a9e37786c0a54b0d3c1a352a38a9a49ea950c8030b054a7e2d58036a53b1544291529b8fce212c8645299812a026492d84ab0fde1f8c2665297897a49ee29f927aa52b279c4fe92938d164322948c84321914a3e37886c0a51b200c40287e1108a1334945c6532191) (q (ReplayFast.packedGroup 6 0x3ecc0a8873b21161c6c389917f21f23f3c804824b053e0adc41a8f3c8b7310742108e8d093a10344c5807111462224355884310922104407881920b216e49268898a4a312d42a392b4a49b41041ef8516a3ef1a84a0445b98b72226c8fb86210c6222a42edc68b0d9116e634685990bb616e413a8876a3ef01c403786a10bea165c2da517790e610742108e8d0936127424f898b0302228c44486ab1086210442587e120b220242c2886f026201c4037806d00c2134444686870a8e13647c78fed1df6437c454915d8dc61b0277dc32505a2054a439c49d1d1a01ac0388eed10e6126c24f8efb02ba06040c38e751d2601ac038806d1d020704089806f1d62038c06f910905a60b2c1688ef11d823b5c36a857d0a320d048bb8e8a90e701ac0388dcf01c6037c04c809510e63ba4745852f23ed3bee0388e8d00d601bc758806d1d02126c24f80df01a23bec749820d07023b5c0e6832505a2213c74581a1033e399473a80930226437277dc40d131601c4746806b0a2e01b4740849d1dde106c76e8ef51cea057c45188890c060f7c44c4e8d881e105c20a849b093a10344c580e301be01ac01480191df63b546e98ee522ba0fa428b815d1d1a47de2be91bf8dc641b28aec415082e01ac4c5840d081e3b9477a8e7b1df63a1c07180df01a213f48ae86f10dc608342be8e9902be3a328aec06b082a105c2078ee509aa374c3604e8d882a105c035898b081a103c7728ef51cf63a1c6e98efb01be03447468e99030e145c8a4c20d0a9246fa77ac18109b2145a746c1c10a32044c8bb91291d1a1cec29787c521b23bd2896c69d2841442e0c3820ca1b30e7421e50c7838e442a7ddc8431ecb1e2c18c4ec9847e16f2736c0df01a205741068ed893173b244c58f650a0a13ec7364fa980e201ac76784151da93dce038806b1f5139b606f80d102ba0834038806b004a00640a38e6d1ee63a64743815f1f5339ec20a8e749cdb00940ae8019028e037c068820d284a258c47d8e6d116d3e1e00a8007249939b609a8e6c9d0f01c4036806b1d0e10547404f7380e201b421084171f2a058c7d94e9980e201ac74c84151d253d962848f6b0d5e262c7b28ec901be034444a820d093a192444484fb01c2034418580250032051c96c4f6b8dd24e5a7b2c5091ed53b267649399065e3d947b5c50511053d969cc832f1d922254376898b0d06127483688889ec7114c1f74ed980da01ac76c4f47882e10748094f458e1a445c1fb4edba4a202a2764c50502ba1bb44c5806b004a00647a293971e8e105c20a8ec9115a13ec0a3915d11793b260368f47082e01ac20a8e87081e3b940378eb90d5a00a400c80271db6502412783ed1d4e13641398e7b1d92057c1c38e989db701ac7a3841500de105c75c815d0dda009400c8f871db6096c27d814722ba24e276dc06d00d63a1c0378eb9127e0c94324837f1db53d1e0ae807100de01ac7a38eb11dde3d8c13b827b1d463eec7624f6380d601c40ae8025003222b427d8147117a04d473a4f4782ba01c4037806d084201e47fa8f731f293bee038806b1df6412c2108eec9df7105c20a8efa9e8b24bc7a2815d00de01b401280190d3613ec4b188fb028e04d47b18f469e8b0574037806d00d6009400c869b09f64e944b188b711f6051c09a8f631ed639c414281631eca0e1c7a24f6391f622dc0358019004e096c4b9940912de093c11d8e6f04fa3d8a7ccc13509a122c619288b09f2745fc386825f0f853e2618791f69f0f23e412d89149eff4dbc18c4f7182c63d5a7aec93d13ae096c4604f5790ee506c43f4ed99cf23b64739806d00d639fe0af8e7e9db301b473c806b1d2139e673c816302ca3d2273ccf5702c23e024c5d12d1f0e14144c58e789d8f43641334e85804a00640a3498b81c6037c2be84fb09ca1a0c76389c30d5e3a14863815d00e201bc014801907d23b647ae8fb51f623ebc7d494230b9e258c4b9940913153d760ae807100da058ca0f94249db301c40358e951df23bac770841128493b1e07180df0afa057434180d1041a3a5e3768f529d0b05747639417283a22da73cc4fb0d36270c282912d0d3601c403684f50ce601bc2f88ed91f1205740128019028e39e47c9816102c63d7273cc06d00d63a1473c8e969db33e240ae80df01a201c40358025003208341c081471ee23bb477d8ed91f313dc60388f9302c23dc47bf8f79064a3e662e7893e9f2701c40368f991f26106413e88b69cf3057c73c4ed980da01ac74283251db13e260ae806f00da01ac01280191d6e3e240b081471ed144b62849149273221fc44a8f87115222041aa912d1061452644a8f870d5e50b443f88a91f761a4c2c1880120b24524364542d9d4a21da436c35510620ddc3d4886ca85709cc764512da25a21aaa14c53f033a06d2a13c78b063550964b6888303da2532a11cfaf083e3ed2a10c07100de18c42f94f878a121a5c2828f87116e505c27d941ca83f3e447cbc4191f2d5076456887700e2009400c88bd028e04d47bb8f7d88323df2a0bc8b700e201bc035802900323bac77c8eb50822173c77084fb118e50241f6515d826a39ea7ecc7e109a13dce4588877004a00640b18161064a13ec0a38f5f07023dca7c3d0a30a1214141988697282e3b1e037806b0032009c752824f049650247c38ef91d6a09ec1828ec69f0f) (ReplayFast.packedGroup 6 0x3fd279ec07100da3e52776c07122c20c9481c4ee982aa086c038806f00da40747f98f9102263ba41b9837f1eee4582774c13100da01c47c8811302ca03dc01d840d01c20344014801906164b64824841f283240f403d83e90e1e131c8ff4ed7a39e43e2762c4d507d13a4e29e84709d17055410d8165026201c4036806b203a062c24f88949c9f393c20f8e569d03044c0a848998a8a4a9a3cfc0710032009c9248e2287130384068838906150556038806b04363b3c0aa8e930f3e3bac2bf806b00e201b474081c10226057c894873d0eae03fc0f9479f80d601c40368e8104363b3c0aa8e930382044c0af91290e7a1d5c77580ff03e6127e2c0849e8e8301041afc0f101510556038806b00da3a0408988991dd640cc1b9806b00e201b474083811dae07340378eb1070e3b14162832502aa1d043cf835f0d86040477490dd109e024c74581a11cc93ba603580711b9e038c06f847d08f23bb4774857d0a523cf2809c0410275163601480190a82163244cc06b00e2164c2c888988be719cc26d421b8be6086c7f6c07100d63bd476e8eeb08363bba77acf751de93eb6038806f1f1f1a842f84f75882a505a73dc54b09b5086e10d841f083a39ec81f4e8d82c63a3279ed2a72291267634f88a890e70a9c055421b9cf617cc10d807120263dd4727903d0842267443992371f5921ce0389013207a11f47ba818100da3e3c0b18872933b01c481e847d01f606040368f8f1e7a26742c0816311293cf6038806f1fda01b47c780df01a208341c0819f1e793df642486aa9cf717cc209841708324112439c1cf0afe140427b88a3111a1aac42187e1099e12bc25591290aba1ffc3a145f38b72009400c88730be539de037806b1d6a03fc7474e758f520dda2f9ce750be63df473b438987121b0273bc06b1ced39d62f9806b082e105473d45f380e201ac2f98e74a1e313543604faf8e5e1f7425245f38be616e27d4c07100da19cc33684f49e971e4c18f45b980d616e47d48f4b1da13ea62dc84171f5116e6038901d00d601c42dc8ece9f4719dc33884f49e8f03e413c82c51def1f0c884870d000a01ea771c21704a53b8616592e69d1b47c403d4e85a6de16f23b0c2cb0ec11da60e687689133373c360486190c245322c6c54307d1162e139940289af00a400c86870d0a0fb210dce8d043601ac7a384d71dee3b4c207818111323b8a26bc21b09ae3a347a38ee100d6162c2c68e85081e3e8c0c08dcb0d813e8e012801921e201ac7724f83804a006434381469d0b3a34035821b09ae3a147684ee180d610542088ee10be63b427a3ce8d09ae086c03580711d9e3a160c08e849d1b086c0388e8d030216e47a5901c8b7301c420b85b89d1b086c26b8e8589ee3a124cecfad082e3eba44cc4d91d0917ce26c85f290e713640c081468be7060474244d7843622644c589df09ae17cc4eb85fd0d1a1a94421878b0fc23a3420988731f4613f44ce84cf0cc20c6c4874e8d9132135c2f989d71316277c2fe821b00d63a3477a45f389ae226410d85f31316277c0358e8d22163bd6772840f1df13a364ef840d00d63bd48858ed48be7103403880290032105c2f98f8309b247dc1f648738302507a26bc21b10e6135c4c5840d00e201ac28b81811d9e3d1c74644d789ae226427e941e89af086c26b8687131601c40358ecf03024b92439c21b2842262c206807100d63bd443954219316086c2068ef51d193dee32a831a9eef0c9481a421b843601c40358e759cea3ddc2108f7a9fb33f64421510b8bfa442a10dc21b082e3df2a0fc89500f22302a0ed1cf22fd442e30189d71ee747dc4ea421b80d63dcc73b42198436086437f489980d615fc24f8899221639daa0dc7b72262422c3da800b2251442e2bf898b11321034038806b2216373c76781810a2e135c972d28f0675442e44c849f25ca10344c5806b1dea442aa0bc4111dc14b9644c806b1daa10340358899093e01bc756898b0052006420885cf1d9a13641f691f713ee4b944d2539990ee415445153978b4e170a95ac1ef04a54936a158eb8a2173b842088ef88e0302543804f5b85a21da244cc8991eb6127c88585f38be610344c58ef5207e45de2099044a07f01c482445f380e210344c5806d083e106495a8ef5030240fc7c784e502c650242f9510b91323d6c24f840d221645dc20f924d256b262c0388ef50302393c7d6851709ae4522926c41f081a262c038806d1dea06047c78163114617f444d5177881a01c472b806d1f2a262c0c0851709ae45247d981631136228c85393d0a217127c2098419221641128a4d28f2065442e44c8f5b081a262c77a4899893e3df444c50e58f160c7a44cc49f00e23dda2f9c8a30c0622622f7c5f30cda17ba819c0df01a2442a7e7c1c11df93e8e206898b00e2145c26c8f839f06107c20990209f07404c20c901a9eb7127c7468f4b883240b2746c0712039127e038806b1d1a127c439cecf0b731084810449f90e61074746840d131601c4036849f02ba16e47a58ef51f1e058c7d64f4b9316037c068820d035a0e2c87285169e7b40cc4278fa28b733a34439849f00da3d2c79e815d081a262c2dc85169e9705940b18f4a9e7b01c40368f8302c23d6a2dcc68701be03448a4449f90e63a3424e849f22ee16e4210807100de01b400c80271fea3e547bd81870226)))) (q (q (ReplayFast.packedGroup 6 0x15f274cc3c126153a5620b8ee89d1f0d2c158909a9d0f35f41e08d568eab00e43aa4e8380d6040c83f4e7784220b441304e69975a0f045ca4e4f896e14ca48ac679232222562d7803690eb1a2c87686c890df1bc432347bf844e42aa3aac0ef21de01ea357c04b083616cc1e446ad891e14bc2be45b9825244f22c6c10d1132083224fc6a10bd5119e0f0837088270b1c080907087eb44c41fb438b8d1a16649ea86a484bb0c3c38541f78baa50020aac1f702aa01b40358e871d0505560aa81f700da105c7cb41f782aa09742098417083207dc822425d82aa07dc0358ef48437152426d42198956132a0fbc25d081a16e40aa821b00d6119c0fb816104323a5426a840d09ae13dc8a44219805200641f691f700de01ac10c838b0b9e3ad21c5c9a5026a245210cc06b1df107de10c84fb0b720864356846704ba0ec40fb807100da223428088951316153427a84a909961f844018588843307dc437846704ba10341d8821b022605540148019114619ec35783ed0a2e223424f90c91086212442087e10f7e0e2c45486b30b1a502444d83f50bfa109c01d8219039e0734430421980c244a439d86f900e201bc0368ff91f6a08642c784a909e916360fb88a3081a1abc26b85170b1a119c12e86a1113617f436085931f691abe0fb846704ba13dc44a9399109620242c4446783ee16e420684670afe1abc28b84d526f60cea357c40d09ae16e401480190d5e13ec79e44678436057c0fb88950a02086c0af81f7112a10340e083b1022605540148019114613dc1f6888d22521d0c3ff849f08ce4324243855d0b17210c2558f90893f1a2434694091135119e0fb821b02be228c27b888d10de070412e83b102260554038806f2192210c42488410fc21efc82c838b11524344364862109120b542f79109113603dc2e58426871701c4036869f0ad613d425484ca87131b2482d90c884bb086c12e815f093e03fc0e0838886bf08442c5425d82aa105c20685b904ba3a6426b802900320d7c1c590f107d10e2e26b906c84bb09740aa8415082e103426b85b900d60e2c73482091c9d09760aa81f70b72097427b84d5081a135c8a4838b882e3a621afc38b2065097620684d7082e00a4051825d00320fa4233835f1d32164c830435f881a145c35786c084bb1034014801907d2152c014801908e20fa20fbc155043616e412e835f0eaa061c037806b03ee39dc747849f00d601bc0c38e8f038205741c441f78a06055410d85b904ba0d7c3aa841508f6061c0ae811300c2142474c81c101fe127c894887513be1cf477d91090eae0b140fb87050d55399e97785888eab061c0ae811300de01ac7798eb51d2a12041ce81c122521d0c3dd83fd0b9e3be21afc35f081a00a400c875509fa0fa23aac35f04ba16e40c3815d0436044c035845308d2399c3aa8e9503823bb23aac21b008209742dc818702ba03d474c81c1093e1d52733c25d02aa01ac73384151cd13bb68e587409d4b19a433284f49d1707047764e8184961712235c54b08e50e260f981c10226457a1afcfed04bb055420c8417043616e40c3815d00de0974235835f1ff20e2407b84170076044c75291fc87133a2c2068413082e3ddc20c900b056e0e221afc41708320d7c7a180f7007600640138e810e761c6c8e180a686bf106420b803b022601bc7918ff906be3f4a791c0f7082e01bc794941d1e4511ae20b941286bf084413a809301de45fc386873922364c8c89483f5018e098a12ec1550b72106420b818702ba3ed40aa8419082e086c089840d04ba13542358151005200641f4845300761cec38d835f1e8509762a5825c9f231f84265425d82aa104c20b806f1fde070407b821b0076044c0718061005214fc2249043013212041ce815122121cec3a186f90f7609741fe4f7789ae394279ed06d07d13bb607e91089daf114c1f44ec58eae07ca235c029003211ac7624e8d83821da608991288e6b07140f94731839e44a20aac15500e21cc4810842120391cc610d81550e62061c39a807100de3a340b0811310de1da41c090330b1e3b5c2108ff3200e411c87c81cf23013b5e0b0807100de01847fa90492012412c16280fb21f2073c90f47699d1a01c40378ed71fea41248049039058a03ec13c87689daf01c4037842128323fcc8039035058a03e43b44e8d80e201b474647358e6a3b5a774cee9083a107c8244ee9a07a10848204ed7870e40cc2c8838723ca40ca727d23320651cd6206807109ae393a398c15500e21cc47d9807108423ec2398c15500e201b4398873503823a367c884211f291cd60aa821b02ca01c4037806d0e6a3fcc7c890071d17044c76b473582aa086c0b280f700e201bc210849f03e61d5c89b873521f23fd239ac07120111cc60aa80f7043600ec038813101c201bc0368ee9093e1cc47208fe11f163a2c0e08e8d0a8a49147e2925d22b11cc6774849f02aa108420e821b02ca03dc01d8131081a038406880710052006479e811303821cc41bf81f30eae0c2c39a92d90276131c1f49040893f15fc24f473182aa3ba42108f7704363cf4089816501ee00ec09880e100e23bb41b9903f098e152409d81bb0e621cdc8ac87390e26053c8bf8fc8a07f103410d81551dd210742108f771e7a044c77683730262038406880710052006482083e925b20c2a7bbc07100de) (ReplayFast.packedGroup 6 0x50fc91486db08a20cf41b783ab075a0e8433c93090d7e02d423a549181d21142a47c7ed254152360108146a91347fc355548599de519c66d547b84022a42a3bc30f063951d605e854b25b206dc098818d06361984292546d87b24072a2fd485152d517609a831aa87f00a4a2e52318d0648c2a0fc2eb06f9244e94b8913053202f42a5828b08664a14a1f945f28ea51dca36947b29125234a47941f1ad5523e34580bd0a9610cc2a890c91086212c3f68809253a16140c681e9036d5236340948b8516472aa44c68b017a10cc2a5946189565182354c1350d5151ee340843328f6472c6bc547b817a10cc2558681239651eaa42c13526ba1aa2a3dd1ff20a6325aa36c54b25921a04219947b28da472c6bb546da8be10cca36925f0a964b242199479283e369aa3cc4ab28f151ee34091cb1b7951dea438299250a1a04145843328f65214a3b91cb1ac551de3458681017a0a2c21991cb19a251c48648233108621348ff82bf0f161ea433082eb063651dc1be5487a8be4ac2a42c6810866472c6cb547b8a964b24340843323963652a3ad29728be152c05e943f05324a149648913086651d4a3d8d831b0235d42a59485283e35baa42c551290a4a749dc818d0cc206e40db813103d20c6c3c888090b0952163f78845229a520e3028b0ca8f7517c942941f28f552060c6925aa8f712ac2a580bd086651eca3f868b28c151fe05e8dbb23fe1aaca3ec605166d51ee255854b259210cc6d78dc528f315449dc87ef0fda1f8c4018585099a51de0f4813125b151d62a580bd287e0a6494292c9122635946c98d9f1b3a1a2ca379470a8e70cec70d5471a192210c8ff878b0cc20c62a37c23b163151b625580bd0a9610cc41188270fc61fcc92d818d037204c426783b1203951ae34983550d9551a634786a483f307e407553d5986631049ea8c2ca87f4f7493f940506821144a1f81b9036e00cc010946583fe051a489c299250a244aa30d0c910861f843f684cd24b604c40c681b8a50b152c34286c1017a4a3c377901d07a64a14a2ec0e308a127f64fe8c14a3ff152c8ff52858a9602841e983e308a200dc06b80e7033206e40db813d041947fe42187e12509244e05e854b051610cc8ff867f28ba51848e58913186a4b24619868b28ca519ca0f8c26a8cf12ac2a594310fde1f8c9425465886618842489075184e50c42a887f310d61b22a30c91328be10cc4fe941f8dde19024fec54b283e0ec44fe491388660a2c33f89130142517ca3054638cca1b5aa30c54b0dc649fca02919d0c8d517e248845107424072a2ecc2123963072a2dc6a10be9516635a85a10d1a20e490c461f8d6a1684348861e9fdb1f9c40a464b9fda192c326861d28af4f642924fed90a649143f58feca8ab0eb41d085c0a8a708bc11085c2a8a31a2c930d26128614c8e412834f2645513e1ec93bea89b0d545e951d3a192210c3c587e123a5512e33084cca8930ec42e254479f761aaaa22cdc51b3a1acca1c53d5a7aa50c2a21c8450d55510642186aaa87f114401492eca87b06341a3543ba582133aa1cd069286150de88f85eea86b1a642f55433875600cc34d815b09e943968728842a86312ac9dc542f8d3e48a2a16c037062e50ae2608678a8471a5c914542189ea055c28b50bf895642fc92d541f984230ac61f941d89564ee485fd0bf099549fe91486e324fd506695d8842a82f130409754138aa22182a03c23b166950161b793dca36718148d94ce799da339c62690ed15c950063f58800a7db008412753e58dde16529eec6e324fe1b6a9eac59b255f4abc3f853d385c24f729dec303057d279e34189e6a7570c3c9ce52ff81ca083230fd2ff0b42188c30f5399844217129bdc7e90f264db299bc825264721a43655157a2ae414a98dc3d908614c5e85c831aa5ff20bc41152ef8cf619fc60b52e583a603aa958c30510dd49961f1847482a701940a952458d6a4ac291fc6b3101648f6421914ca46b055447d5233a4ca4f4290fc3bf2615486642186a4a41f05544b151ff982230548fec67d2395244e48991cb123947ee34b86daa3cf040483351cb8d6a472a8e9c4cd239f198418d51cb8b364ac28e1c6b323331a2c9315181a2a61aaa8b2d14d22c3414c5eb515f8d661ad461f514981f6479a885c1c922c943e6248931e871717dc1c550f181f65012876c5ff2755430e1dd93bca157040417c507f80ce4c6a838c0fb25fd4186244923c8e7f0b4439f4e8381363a0a825c10d2469404e08a901290e7010c43942d985b2501a7bac4191ee9411e0e593eca08b03d48fd504385b64c5a820c119233140fe3778648a07b03d490c5039859a0a3a42ac0ff10a9214607e8850907f00e441f50358a7e48fa819c53b1f211ab60ef86aca03b152c4fe500b8de24cda804c3551061401e0f291d2906b03bc41a4ff98dc64f4a026c04d27c93fce37090c29f8b3f147f980be9feb113422584b70742136a7f9c01f00420a74074844a9fdf175437b4fed8cba14927e9c19d1f9314cc33b834a9f8b035406b829d006a112a7dac6b30d6e27427d9c67106893ec611f82ac9f2f04c418f4f9584124f227c8c19d1c9d3e1e10f911e9eef17ec11c92d29e870b641374f3d806200741274f298d3e483a791c21f04d93bd600783f69de719d42f84eeda20a01f237bcf870ded3ad624b81e50daa)) (q (ReplayFast.packedGroup 6 0x54043f854d9984a50fc849843324b60634383834b068e0a2c3df836525da497c248882328b62114a8754cf8782540c3f284caa903090494b84332a3e5204a6784ab0d6a19fca7d95570b364f6c8fe885305161fac28f925b0d8a0634a6c53c1a7821c2aa67c4330cfe53ec5d49557047e533aa40d5230d6a19fca4094391859520625586b50cfe1a2ca288c270b364914429870b05161fac1869480aa471ad433f91991845547e21995232aa61ad433f951f1b7a2f04ab0c23f106e42e4a7a8ca2aa3f12ac35a867f2ac24f6c8fe951f106e214c1678133108a1fac28f925b0916072c0c7874f0ffa4d7431755618d6a52f43478c96aaa71ad433f8da11b2e2eac381c23f0e05553e32a8318aa471ad4a918c40a9b3553c3855467a4b60634930c3712175090694b82410de20c14a619487089944be48993b684831ad433f9297086644bc930824128ce536466e8da71b1a12ac48993db10a64edc3f582eb2aa6147aa6cc6b50cfe4a5c2198913017a0af41199439299f1ad466b8853103e434aa3cc30d0689519e3458913017a0af4119947084830a7c21994fb28ce369c1208d4ca8cf0a7c35a867f28ce50e41208d46a8cf19fc6ca93451aa54986897929708664984a338c2328f230b2a33c68b252e10cc48980bd057a08cca679467184e4dcc55d54cf983a2ae49b9c59b26e54986219926118663024ab08c22a4c349846138c012ac2306a930c68b29b2166c9308bff0782533c3028ab8a9b31a2c9308c1ca25f1ad433f92970866558c897891329b24edc6788da105d620dc405885321721e943f5951d28e9536648980bd057a08cc33f86b50e0544be35a867f0866113423b912f1b7a357c41b881129b23a62ab0c4ab2ac144be89795652acf04d48e9512f853e1ad433f91fd106e4f6c85c8845059e4d743178829225e0a3c109904eaacb1ad46cb8d55152212ac99a83b90a0e349aab1d297086630d46128c410956558460580bd158a1814a4455618782132c3f288130f9e209474c846324be08cc051828b0579557e01a829caabb5374a6f8450aab706341a45559975250c45d855578d6a19fc6d394391b29555611f94a8aa3f1ad433f951eaaa71b1c8264fbf84b63efaaa8c4910c815206a40834aaa9f0c341a5554d8ce219d42f55145973630546ba8d7b18f2360411f86952289552e34093a2aa9308dc58442d982160b62aa3c4f50a06056a973c28b24bd1c869ad84d084830f0435a867f27b620f48e5862710261f3c74c846308ba090497380f50e41473e85c87e3239d551611d8aacaa871ad4a795541846e2c32157c59b047e185c96682aeaa7f31ec5aa8c7518ee17dc2cd823f0d1a4192a9ec1e913e1450e2cc868d228554ee18786950dfd4f4682993d0a53f171c2e183e3253d434e34086b90f521e4c18c865f061a491430b828b0c420d14322834f21a5507e3d486170c42507c32355399832360c5cf8d791b0a08fc157881710261e4c424904eaa6f181458355358d1652f2a99c605162145d68ba8648aa6307b4733552daa5a3102a97c675213554b68af9522aa571a141ec84750b82171c339866d00ae48ea99ac67f266954a69648db8aa4f323ca7b8bb0aa4b08fc7ddcfbb20a549f60ce927caa4719fca6542af8b364c2c1d884750c821924051862105d6185c95582aea8cb02cc0db94650371548637886e919d9547e41b90b9108a1f8c18f831b0cc2195426785b30d4954760f4837caa3719fca8cc603247d545e62086231871545633f9513a9a24f6aa88c6032799543e9ae8c3aaa1b1a5c36b550b8d2a542633e95078bee1a9aa82cf7f0b754eee23193bb0b75540e2cd9501904a53fea688616a9fb1b5c3108616a9f71a2c35994bca9f30bac32254f7847e53d61878318a9e70f0433f8859106e472c3e8881108c60a9474c4fd38a7e3f4aa5fd4bf063d3d2e7a586b8a9e32f04a738bbaa9df20f441294e6a9db1ba432054eba72e17bc8798644a9d308cc9cb54dd806a0084a6e54df81d2035ca6f54e78b42188c30b54e58c4217aa93ed27d0a65538e1a790baa5874b0c35c54e1847e3a62a6fc30b298553761d683a11d01536e03684f4a9b308ec59c54d5902a205c3c987e729aa0c728efc8431042185c31091dea7a32f3c5e8935d8bee4f428e9d35d23a5535e311946aa9ab198426754d384660af2a68c6210c81533e2da90632299533635a94cba60a2f5a91ed2bb2479532631193daa98f02849da85c10b8e0eb41248036a98b08cc18c54c38922191a969c23b25a5530624e90c2a97f1e443c987e70d721964267438b87820e2a8e7d1cf099d52f63409262a9771274733544da89a30faa5ccc31296f181456054b5874e12342254fb39f661b6aa59c18d0a4552c66068bdd1792303c60b8c190aa20d5442354af9912414c6d054ad8c424f6aa2cc4ab28b152a635a859b210e16da7ddc30f1f754f6e35a859b27b54b468ce92d101d52c9e30485fd164d3e467c894a8a95704fc01b54a9817a0a64a1f80bb0a8e4074a53c0a10742136401b8199037102ee2a383e1017611d2a52c0e706e1528e32990d0a7c7180c9f154a18b0a4294352549f8d3e19e27c8c5471f214a262a383e12511527633d867d1865526e37091faa93305544c0549782aa25ea4a6c1551299455e1aa915692ef05544bb54958cf61a044915493852e) (q (ReplayFast.packedGroup 6 0x4f4e01a93cd06e20d5c3388345051647f29e6c6810d6a4f348cc8d7ea79b1ad43469506a7131ad46bc95351aed477e08d8c1723be1bbc9c493cd02362f247fc8c130d6a542a9c4d1df0dde046c9c493cd99de30429c4d29723be1bbc9c4854327ca554483a80bd27a548cea7385f724654e2608d8c19252e477c97790930866113422780e700660eaca648c130d42551a8efc11b182e4a5c21993cd0dc63fe460991df271230428efc5a123be4d729e6c11b252e52c29ccd4e721fa533a9c4d55d24fe336a9c1c2f11f114b466108c31187a30dc5e986b72a1533be34295568dbb1b8c94b836727061b7493f8cee9f673ecc9e5513b877e4f347d9d389102933be248844c953b08fc11d8a9c82374a5c08d8cef19f749fc9c18cfb287e114401a83a1227618e414e86e320da152c7d9866b280a438c984527f8dc64a5ca1f80a10a961b0493f93dd280a19941b6949325a14e0e37183670dba3ecc24886392abe1142871c54b21c544ee37186d70cca41b267dc6e329bd33be08d929719b750bc2264913a10e4f2a3fac7fd0f711de663793ab1ab11d161b883450ce20d5e88f85f482374a5c08d86e90d06424c360854b089a113c0738509286509061e083bf19f505a66188c2b180e30dca608bf682371de4ab28779252e046c9f74167826a133208dd29704821de437787f5122612ac377843319b630f450093c91f2a07a41018ced152a04d426687df0fd21fac3d487450f26147c1be837902ce05a418d855b0ab20d5c1aa811b2275336e219868b29f612ac61885452192518442180bd0fc24e0c60349138dde1fd46108d931b3a1a2c9e48203150604d486488430f1651bc18f47f59b3e30fc6e293c90406517a3bcc241252e1fd4489868529ba113c8369093122653742278451092253ac07484330d7a1bc4677877919b636bca9094310aa21fcc43592dfa012327a95bc5ab2731336e34592b719b6191417590c9014210cc421884d0fda1ea492d8377031a538a95bc43328a1370661b85ff15811de65d38c21163236743458cd5219221343d488430f161de411b82f128e20c641bb80a3061a0d3c96f82a899df02842198d9f187e37146e08cef0d1a474c8648131108621343f687a924b606340da953d2175244e2199439288a51fcabd92b7122636ba95bc68b0d524adc6d28a892a36141c68e52b78d164adaa3fc6b30cfe46646ce5445a50a36eaa1cc67f2a524a143599439122646646d75439aafa3082942c67f1b3e30fc5df8dc50e071adc3814e758f26553a489c67f28a251123fad29712261fd46d695008feb244c94b82412a0244bc182901d0fea51fa489d297250a244a4fed455089d244e3789297048210cca949579287240743fad297074210cc12089fd017a50fc050912f12260bac15e82331e7a017c01b8315213a0d140c6834f28e2521492d8e750fe951c66ce868b28e155e694b8241086654a4a1c947f9b3e3714255947ea87310ccabc957b2afa50e4abfd4fb1b5d50e6abc86b3287155f6a7d8d9caaf7308461e9451185555e66cf8d5d2aef1adcabac4ab2ae70f0499a55298d7a364c6dd952928a23692120c2412adb4a5cab65571a9ba1144ab7c49129d955b6374868320da55a2ab5d11f0be155a63749500aacb1a1444c55578a8a1b029f7c6ef27de540a120d55704821bbc94b956527df150c9f293d301d2035ca61820906154f4ea1f80a108a241d4010810527de0684335834b27a60d1aab2c2410dde4a5ca805563aa863022aabc2410dde4a5ca819553817a554483a55038dde5402a33c3710691090694b82410d0a540ca6e844f28ce548e2a5928ea8cf424ca6e8451092253aca3384330d6a19fca9195532aae53bc6d555578d6a50e633f9438aaa71ad4a778d98aa4710cca7d9522aa5b0634145834aaa4719fca89951528621544a2887f31872547e43594ceaa2b1ad4a778c28aa271ad4a778c1ea8cf53742289093092253ac07380e90d6a19fc05084332a5a544c6d088590fe6519aa89c6b5297a3276346868f1939543e34694bcaa0751e412054cf8c461a443645285a87e36b494254c7877252062559334a8f336b494b943f250b113c01a8033075a531c9624dada52e4a1448980bd048e0af2120c6b50cfe4a5c8498433048252046d69479299e555c2cd95030956543ca18851f27b6214c64786c5061e1bfaa87c6b520d1540e378867f1752550c9ed8d470c42188c856854b1b324a3c33285eaa5230c3c41c9290a9b30f0495d54cf8d161ad433f9262a8f336b435a867f0866533c6198c23185a4f542cd84ab2862154414587ef0fe621ac5ea88310d260d3ca3c882ea99f1bc42199515299d4b86255859b0d161ad433f94310aa21fbc3f887f3105e2094435830d24be4b8486f54cf8d1610cc60e8c27256f50c42a887f310d64adc320547b847241926d6c6f10cfe10cca6794d91b5a544c6de4dad8de219fc84984332a0651eca878bb3215a152caaa928f27b617dc33286210bd636b2a87c4ab0d6a19fc9ed91fd106e214c16788450fc61fac9ae84cd0a3e496c099854f0aa618bc0c78749105151ee25586b50cfe152c41b88530fc61fac266925b026204d40c6947b0369540e3789501aaa21132a6ccda11b2e2eac11f94a90c0a2c72a67c6f1086630d46128c410b3612aca678c0b215a152c947866b29b2) (ReplayFast.packedGroup 6 0x11d41a581a524a1110608d94750a8e50fc22080bb017a529c23a44418236537c382947529c650fc0508b732a925334991905108814c8e2a3953888834a24219868b0b362dcca6f867b287e1ad441b91fd108a0a2c220845107424c8c9e854cd8cf65332aa4c67b183a30d45f08c27179e1544345954786aa1b32991d2890a8e50fc84980a1086611d426d813f034a00dc1d6953d0c4218d430b9323217554f6a9a86710bea0d5c3df82e5069154e605c83e108e954de0d284daaa6b0d2c1a3952985c20a725b9d4df0a8e50fc1ef94dd290e11d422880b908811c16a3a811b0e0a537c5b953178cf64c5aa8dc67b260a325aa6fc6872927151c94745418a824a9a382d4750e0a2dcc08d4f7b893a160a5b9c44f07420eac2a49492922b3dec35e86408e0b046c34391bf122a16c408d94750e0a02ec05e8f9129bd1c163828b72aa0f180c56c4b738b361ad42a394b10cf619543458b73047e12d4a3747058a8e19eca1f86b508664f6c8fe862105161c149448f7b074211a4a53845101d2039ca4247058cf619dc1a2834f0e09540e11f8aa4aa031984a30491582361a1c8df8914a9c71a1c377906ca907520c1a454dfa76e0af417f94c9849e427418a819527b92456a3a811b122a1a2ca58c6b528f1524e35a8f7a922b151c33d943f0d6a1a1c0509493106e211425a84f91ef64a246938469294e52f48708031062a1a2448a8db6a927151c35a83df096a3deaa48c3df2039521ea6e94911fa1521618a93dca84f04c4a13548385164912353c67b0d4d3dee33d88372172136c0988f7b297951fe8a790c8a8f319ec9315475a066046aa38c30f28df20dca30d0b910220c7481b85baa8bf46cc54d544596c61a3c8d98aaca87304c49b654378c064192a19c6b51b5653bc6d9542399d21ad4a778cf0a83f19ec8cc5317a97a20dc32a93169ab31a2c3468d58a54b08dc58f51458caa511a897c239157540eea7d904f0d5608fc3018b80a06f0ec409884da9af713f454746dd81fa0d7a157c05f00b6136a08dd29702360abc89791450dba55c46c046dda52e44bc8a294dd08a212445cc811b055e4a5c36e912f1afe35ec8a294dd08a2124407380e91aca424c664955d0dde1b8c6b78d830aa231e41b8835510c240dc2e5903aa4ff437c0c692a4a28b51e4897c6dd2712046c1578d75225e30546c094fb1b063fe48a2512f82360abc6c0811b055e1b7493f8d830d1644bca4186a4a25f21343d488430fda1e2c08d82af182a4a5c36e948719923594219912e8dbb4a5c22786dd29ba046c15786dd1736305494b8d650d6e35d411f8c7927cb1a0496146dda52e046c1578d65089e0e841d6844d09221adc60a86dd0b8235d236ed2b119921a0436e8d810dd2508c3238d8318f20bac9e9c35520991b763408837108a4d746bd8ff929f6360a157c6dd055e4e2634186e920d94ade31194e721fa4c625aac6811af255545cf46dda52e1134ab782afa52e0abc37886dd0d0a41b45aa5233a17253d27e8d2b70539336e6068c19181e36b46094b55889a113c24892b129b91b761578b55252e1bc4a4386dd287e424c0508b990922114401a83ad1fa2336a8efc66b251d3f461b182e3068a19ac8364cdb8c7a1bc4324830904d2336c7e5c6710be1336e075829d06ca0d125ccc6f10c812d5615786dd02364a5c8498433089a113c0748491006a00841d683a119b62d546c28d770d024f6c31194371af92d563788f95086603a42488cdb01ae4ac405f825116aa0c3c24880e908664fbc5cc4f258d02202a5ccc68125621ad45cc883721720c6411f954896ab31d463e8c6118e231cc5aa823f0aa23f447e5845b1e4933ee3408c752aaa2d525cccb97173e48cc5cc4cdb8de2303460c8f95181e15449cc93ef18250abe157929719f6336a382d4f920990d8638286a4855f0abcab292970236477c15789fd086635fc1b08d671b0a35c46be8dad8aa24e626bfd0930b4e53ac2e0849107a611421b0c68129f61ad408d9297212636b4a6e8451092253ac6bf868d24c50abe08d929708660d8437793890b360abc6668ccb0d16540c2a193e520da07f433590c91086208492f8617051618841a2864724eb0b6c1b842afa7124a5c1b086ef0236477ca1f80a108664f4c6c295010a864f941578d7d0c82124431a9274855f150c377862329ce0abc4118b9d102213fc80e8d0b076217e49e553dd86e20d129e9d3890b364a5c1b086ef0866540c2a193e503d24f4c34590c910862134410941ea7a70d8437792970236540c2a184332aa654e21b0c11b23be4a5c9c48361199a53ec66553cda14e45321b0d3d30d021ad49ee943308660d849e6482d86aa3e22220c0a101d2039c220803706e20c5c1a243618b361a0435a924527b620dc14582cf108a0d846b9953722990d8634088590fe60d842a8929d108e20a60c6879d869e0d221b0c68110b21fcc40587a5106e42e42e492630ca60d8428f854f0c5d0d86416879d10521d2432986550d1e147c292831b06c247241bc54339ad21a2c2cd9439076250cc986d30d279550e680e8b93047e4194a19c60516094e2608d938923bd44be8979475280b0baca8e53d3a12610cc226844f01d2039c2488035075a4f4c6608ccd198615449cc8cc727df1a841ab53d3a7121a0435a93d327bb359c6c28d710aa2214c82c900918f5))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c1d890a90d661a042a4868525924a3c6ad8d9d19da34b42a8849d08ca161c05181e903da06ec0a18a94aa27168431192e326314b7e96f94fb0d02152434293bf25924a3c6cc8d9d290a43a296fd4fb215251d496f550d8516556a96fc5510d661a042a48685277e4b24a5386c110a6416496f879d299e10ec6ab52df8d661a0442990590aa24b7ca9054f1840a0e4aa55c43b2731529e2a484730b82171c33986752a6e426a854c6810a9242a46d886b5106e21149648db320a63242a48c5490ce616ac2d494ab09b5522e11b8318a90f063482f4cb7996e51ac6325481a98a1712a19c5c12a5e171a854c6b30a921a1494792c92152362c6678d8d28660f6c68794811b124e5c11993e518fd520631185fd10660d5463f5433a59236343458685251e333c9df90c91b122104311905928d631fa854d47521521524a4092c90d0250cc21d91c31a9950ce96486b30d0253ec64793e529d250caa40c549259255fa48bc9171efd51d605080bb091e1ab42be946781ca079485d543f8d0a41b23cec6b510a61fac41e88250aa24a749dc818d0cba194c30e86cd05161e72887c2330f011dee35986b71b3d0ab63408837107a42e43bd831d055a028c887542f826207a40da5423993e2cd4a03c23729e94fbe34794bca7bb1adca4053d18a122a0a991c68d0d1e326298bc2330b4e1712968c3a1089d4b0e370950ca1cb1a2c3478ca09eff136c7b2c13113fb4c5c327865b26f1245683288430cbe3d92286c6551efd02ee08d86870a8251d422080bb089a124448a850d29da30f2286c441017624544fe8c3128ea1134248850d256230ac61086b721ca30fc7fc8c372a162f4a872c67b17ca1a2c2a886c3289a1b32286c441122a51d405d844f075a11342489093023610cca6e90e5187a50d42868168a1cb245422094750176113ca6e8035089a03a41d6849121261a8c9f792d0922b51d4220811b13fa245427d86811b72367435b88372172327ca0394f4922b51d405d844d285e1104a3a844d0922113c1d083ab023643946cf86b312294396a3a844d0922113c1d083ab02361adc48a49fda8ea02ec4fe4b73a1ca1aaa553c23f25851c0e2a886cc817751d4220811b154e2dcc05d8c21187a30c4a4e86b71016210c27c8bf70c06438491f8c371ff230fa05dc11b0a8e1a1c8ae8703017a046ca3a80bb29be151ca1f901d0742529c2288315053203a407393dc8e072dcc220811b28ea1a0455393231b8a367c6dd8703177d4c8e55386b329f62ef46dc823f27ca327a5b9c11b0a8e1a1c36086e328ea046c1ef901d096a2dca220d56d088136b611f946e954f1ba4343906c89a708fc11d8aa68883046c343854128ea134c226942f08811d165d494f7190d1106a3a84d3089e0eb401a844d092203a4220909308661d146118c2d188215449cc93ef18711d16a3a844109a6113c1d083ad0756008401a844d092203a4849811b08661d14958854909b617046d6828b27de1a048fe92451f2316846da4dad81ce03a412782bd034a519a3a2d47509a6110408d844f07560e842a484db028600d4a6e844d01d20a741d6849101ce424c05084331b5a1d147c8834f27de4c8c2cd86810d6a20dc41e8853286620943f5948b29e2434e11f94608e8b00d43a286b50d0220f4412942329e208fc8694dad806a4fbc6d64f918de242ec0cf8d7f866e0e42269c11b0d0e151c8ae844128ea134c6118c2d0236151ca1f90930d0e10cc62085511afe02ec3608f91017a4edc80e82bd0c7e529c10f93990bde30e26bfc44109a630b4a3a8c231882154408d86b508664e6461c93d109524ee43f988591afe52729e8d4df17ce30b46118c410aa22dcca4e880b10ca40245ea44d38236134c34391be89a7046c9e8948709a64072a43d3d1017a046ca3a80bb0d02151c220943f0d6a521c80e83b1294e0a6415e8233210e4c2aa43c11b292202f405d8547287e1a1c2198d951b7a369c2a88f91057a4074a538315044a42741a28689031a0d3c868914b25394f4608d844128ea12d49e85485990e335c1aa8da0a7a3537c34085470d6a10cc5b993d10b36202c41b885310ca1faca4294872916518411f8b7117822d84a71c5512011522e330830f2772328aa43cbb127c6323aa42cc8717524f8e11f93e4a7a336546de8da719c632549c0c551259f1a4caa34b7396e60c5496753239b324adc6d04dad9b2a36f46d38dad1b694b3e2a383df290e136c23a81a50695494611f870584762aaa220d47508821134a17870494831a2c5f18c29183e29042a890a583da51fa61dc58517d3429494947058e0a1ad4a0f94cc8883046c34391bf0236537ca3a8441006a0c5422880e901ce2fa414c93dc97d351d4220803508a2124407380e9062a046ca6f870529c6424c2198c3b17d249441d883d7259e4f4433d951917e94946219831517d200d4228849101ce03a42a3867b212611d492884a90cde19cc99186b52a2a544c83493b8a4a30c5421984db034a522c1a54be997d230bc8fe828b068a0d3c27e84f9148e4f8c5fd4c3b806a114407483150062151c33d86b5014210cc61d868b24a23074613855110a61b343f5834f253a063485d4c3b8cf650fc35a80a1186a35fca958c3b17f6202c9c053d1a90a1efc2f752cf8b36539c2fb92cea64717d43df93dca4a30c542a383df290e) (ReplayFast.packedGroup 6 0x314421d849d21c2117463b83b1277d317e9f78c608b4b564cae540a587be57342d2877b0d02317c42c86b910a61f443f388090f26207c6378d17190e36744e389cb1752351c6d083b9093a0c3c99a84d108ca160c22e865d095a12bc09b80a50906155c18c8235054a1bec30c86270f6931be340885320b221643f995b518de56f469895c51a5931be3408d5b1abe31b43ce86930aa20c3c8d586110d91317e3bd868127de317c8e18c8898bf1a0442c880927de4f7463783b918be569462d4c6f98de313c91f85510836160a2d2c3df0b4a573294dd29b043116963bd868110b21f443f387f32baa323c6a68d1f1b6627844ee95891b1a36bcadc830f07721a4c835870b0876118caad81cb0b4a168c02081332baf063c3a68016abab1decae9c68110b21f9c9f78c6518aa31fcae7c3b9043157363bd86812b9a573c6b491991acd429e85390c8ab9f1a04ae795d19b0234f46ac8d84ab9f1dec34095cf27de31e46ac8c7cab9f1a048e18d3eab9b1decae5c6811ae24c1463955c9a0d256eaae3cbfd17da303460a9401181d571621d9430ab8357049ee818d0762570eacb909b0b8957069a0925b181610ec61f55bf983656f61dc93dcab7712ac29055b99a9a56246c6905f1b5d3f46a9a801f006a0a6c1f48fd0ab6f06d40dc8105017d56d69a0925b1abe10ec6e255b38956417aad5d5931a7e35a4ad58d82ab631f8440586b70cb21ad4ace84caab5f1adc35a8d8aab5b564c69a8d611ade56ae21d864aab53194c99a55a7ab2e426c2e155a5887651423bdc6b50ef5568e119959fa4de1e4c18c865b0caa498a9a0c4ab2681341eacf8d06ab431a0491f559f8bfa17fc574559d9a8a0ee468a559b8ae24a5a1f1c3e32b33152c8ae4b139626522c5d04d079a0e182458555938d6e1ad46b253ab8d1e1a3463b52658a9602e4932523baa5e1a046478dab2b124eac6d750a9862a0d12239c30f0d1e0c9a1f1c3e30a961a1494743e38a960f7c23983d307b20f8c91d90a92b2e170c84d86770ce256541f183d32b25565e33a85ab2a69565625e8537258e06e483b81b6a1530d1c1a4957f062a42a2ac9c54b0d0a19e448b831721121144238809b2aa6037c0708370a8a7051cabc523b88e60f4c0cc854b033a0654a298333247556467d485c2a9b7195436554ab85e20ddaa29c09d0d5a15f407180e9092e4a7c23891590c8948eea1f847307a60f8c04e9453032a0f64a6d94ab247619c41a283710da20b6c322558d97f230e43008ac2ab1336342558d70a9b70f7c08d94daaab7133c6b854db88e60f642a583df0a2e138423881a5034201340c5523b8332027448b93fd29b6556a239d4330a960f7c23986ad08d911ce0cc809d0a961a1408d8473017217042e386730cea19b47d4923aa8cf0364a33558182aa220aabfc09d004655baa29d45321515336aa983448463009c118829b01d542a6ac0955a9d03027406c80db06e255ba64ec09d005a54d2520c11b08d914963458c9c87bf15249648e810a4a15248ae83de8a4b152425b9033033a14dc24790a887bf149474083e507b60f541ef85490d0a4a3c25a84fd2abe52acabf958d14825622a55c685272e47dc35082252ab52906ac6849d148230f46208c2318721544a554a41a99a160c402884522c2438452054cdab1e53342a88bcb1476562c5ef558f987e1544610558d9812302c51b8bc717b6562e0f69156ab132fe45fd8bf717de19ec6ac540188761274a005587891e12449614e818a92457474055858d6e1ad461054018b06500429154918d1e1a9a740c549292212dc819819d1d0152462a484fd0d0a4a3caaf85c10a9212d426d8145027e16ac2d494912112560e06f857d1f5155feabf8c2cab03038414e557f8cf6470c617557daa6a06d40dc801f040a02faabdcc1b1802417c6155579aa6e0d1c0eb81b4a30319ec8c055718a924572ab7c3470692027caa9556d813a027c1a4555f819e0364aaec20d2455556eaa980372aaf0664a9a5553862a0c5c01b554f813a026c0dc55498b5608c2292c54922ba1492a8ac349068e027c3389514a1971a0486555398d020c6ca9c90b90c9e20daaa3c367072154e6340831b26f242e4a978836aa6f06d40dc8105041954be35b86b51b3954ae35b86b519a9548635b86b5190949be426926eaa330b5c14e55158dce0d9c85d834929d30b8c36c54bb868a42c433c5101827644040f954a78dce0d9c36d54758d6a31fc63292df90a61fac82f515d8d0a4572292c5490a4a12dc819819d0a6e123c8548e8189b613940a289172a6a19d474050a987be3d961d0844a9ab310ec3ce49178d0a0c542d586788a4b4b7c8548525122e3d9434086b707b60f7c1d88549107a1f3c6ac92c91abe34c421d849d08b9356627d8dc4922f149448b8d591ecb13ec6d04d598d6e1a042a4868525924a3c6af8cf109fa2a6427c81ed297634c248bd475294d1496a8a891707620f7c34086b50a9220dc42286a31eca3564a5786b50d02214c3f5883d0f9e10ec23180a303720634a5e86530a4935663408837108a1ae43c98d5929d2413a48bc549122d35666ac94bcaa2b1a043bd8837108a439486452dfa5be0f6c1ef90a929f6545435986810a921a14964928f10a64164a8c8d471a2e335c24e953109fa2a12a8cc5510f3a10ec65e900918d95456a7d92df07b6)) (q (ReplayFast.packedGroup 6 0x56bc6b78c8d061e1424544813521951b160ce95af031a1a041f183df262e216442987f3103e347490386c5196f353cad98d8e8d8b1a0435c8793101621943d287970d8a26ec6678c7f061e0d54a3594f520124ec485090e9209a18940e286dc8d8b1a0442c87f310162194255925b20be1484a3a8cb70d8a4b8a991c135063d29c6255905f099a04d453852079ac234d46b9905f08761974a7386171ada18842d39435277e4e5c2828407240d347634095af106e1f8c6b78d8b1a961414ae78d1ca62f4e241f152e38c2209721f1c3e307be04dc052523b901621943644fd186ce54527e4c80b1006067429f8e670b0607a42a681b71f923f1429a4b7f8d661ad46e249dd8b06200c3f0939e826f067429f8137252e243c33b853729ba267e247844a921f3f441a54137ab2e1704ad383dd079e19dc18a83172112112c29b40a587be04dc97780a518461326ac2948e814b0f7c09b84c9182e0f8c604958525de029461e843b1246249c42c87f313ba496a264c3e3026e0f7c97780a50992243a483d3b92b751326ac283df133e1324483843b16fd32469828bd096ff1b8c5bf87ef0fe21f8c4128219076217042cb94fe98d315342c14b7fa4b60634a1983b127b9241eac290b68993241c5fe890510b2214c3f9881f0d3e132257bc5a715ed132621d86e30992063482f85230cba1534a7e499fab0a4c145e9490f87c6029409b83df25de243c4fa8b5316fe19d44cf93dc96ff0f7c1f1813725de2d4cac288590fe657025a9cbfd1ab230624fad1c3187d243e1ef8c0f0956243c488958510b21fccabd89dd831a132249ac13526bd1326ad39433062a0c5c9da423d8c6e190209bc3e3014a08f409b83df0992359a2a9c2e7223d1326a978d9d0d02321c2a9830f10b21f9c49a84c9219524d626881351263141c5424553861e1a0499a939d07624efc6cc43b5861e432a09bc93109561a04a9788590fce4f742668135026604dc5a989dd076a141c51843b58d0254bc42c87f309560ec45bf8837217232449ce893520be0ed483580950aa6063c3a593bf13ea31a249ac9351aad32462838a5096ff0c3418795c3290e31b24eec3b109561a041ef952f106e42e442c87f31a9a27844ee8bb12b720ed4835818d0396570c0c7830d063254e43a54b538d0254bc41b90b928462ef2498c3df2a5e1a04429881f1ae2360469e95d108761b8c32086210c62185c2d08d7c847b029411e868112622dfc35a8b530d0221643f393ef099a04d42838a4a96ff1a046428ba7061e49bc3c98319046e2c625a9c65324c524de1e58cd2926b169ca40493187be1a04ac98b93106e42e437acc71061e0c6411b8b04847b0f8c052823d09561adc340840d10b220dc9f793dd0fce1fcc85c88450762133409981370dea24c4255905f2192413c98b93228deb0ec42d88b530dea24c60c695971262413a37ac935126e496c1cd83c90f5a1bd411a904e95ef101424f499b8a9a1b6a258c68127de470c64843cba1d2188c2d092e2847b1adc1ef83cb047a266c21d84b0933f0ec42e044b18d6e1a7c3408853103e52f432893ab0c2e169c20294e4847b0f2c11e83df0d6e1a044cf843b09622e7c63e830f106e42e44e3c319046e2c424cfc6b713371a045cd8c79061e20dc85c95410631168e2a694b289631a043ce43cb87be1adc3408b83106e42e4630830f063208dc57b423d87be1adc340840d0b62267c4cd8b951ade34d421d8859106e1f443f990b918e60c3c347831b063208f411a85a30cba12c425992450dea0a943d683cb08c5168e35b906b105e417c0e585a3022a575a052c3e3014a0f7c4e38b7f18122fe460b8c230b4a30f25bfc0a507c60f7c4e3958525de2dfc91d948fa60a2f2a9dcc54d26871a7ca53523bab0a4bbc85b923b260a2f1291dc4ab077210dc10c843b0fce4d0c5e9515389560ee424e8437043210ec3f0958f254142de9828bc698bf0b5c1c94b7f814a0f7cac292ef22a6414c5e44b518aa2523c9dc49c798022fc45e68c2d181e48ec60d40a587c602924bec195034642da2d2c4ab087610de1dc849d099611741e1c7cf0fc902961ef80a50b4a317c3618681078654bc40588590d72200c3e887e70f2625f468b8c871b3a271c4e58ba91a8e0ee424e933509a2399c2c1845d095a12bc09b81c5086e158463487f892fb1a0435c879310b21fcc3f38b5109561a0426693dd026604dc1dc83b518ba25f44bc8b7f1a5a41ac82f8553031e1d2c634c6fb046a53d25a8c4ab0d02356c636830f27ba4e741d893bf1aad24c611985c487871a0463483c32b62210c82986812a42314c42c83b90fce132c32994bc878731a425586b70d0256c49ee88590d724fbc42183c307720ed43f387f30f2624c44968c5b16a2133482f906b0266154c0c7874b209e54e611a86fa98d331a46a28c6325371ad49f74c698d6e1a0440593ef27ba210c62783b121c24efc634523b877247ae347929a98bf1a0462f8d4d2b1236346d7923b20d631be2a68ff898bf56bcae945a587be169462f8d0b173a34f424e8c6ea0271a0435c879321960c6411a82a50c9604548f5901298df359c340959310b234f46c0843b0fa211840518c7b061e1ae43c98e6703d253d4a9c82a50262192c0c681b298bf564c62f8c6f27de31c2aadc3b10b8d31be340880b108621643e893ef18f2) (q (ReplayFast.packedGroup 6 0x298c4be8c56a6b7300c973ca7312fa319a8f6ccb9195616946704cb7a3da481c65b8c211a2a2a0c5d392a1826a08fc1f84cb78cfe1ad495092e7093a271c51d8a2b047e32da973cbef18a60ed452f52a197fe29bc1da8c62a40f2f7c52a952b18920ed609a83b4a3db1adc255957309561adc33f8859106e1f9c85c8a2926be4cd409a83bf17d51f062d2843b2a862d92213c8150f82109a8e7c67d08761adc42991cb2a5a344a86ac43b0782086485f87e5031a2094973834a999f2bec85c94068aef067429f8ccf18fe49ec29b95350aea15dc18b844b291a54da514ca73146e28a4a7b8a48a10f1fac4064ff18cfa52a2689c7eb103e47b266dc6b50cfe32de8438e9898ff007c01886f4980b06d40db8ba580aa051a5a8ccb7214529c617393f092fb0c3c96a43e3826a1c82052c0a50a7e4b241f141378d6a2162052c0a5026e1b8c8ae83e30d2e2d445388367294e02747f98505092e48d44be4b5187c643a405249dd8c42153496149c78cfe54c21ffc4bf293d0ebe25f83ff075d0f7e33d91c2814b029428283de926f123c22643df87be02923bcc3b108d90f7e9c48779026e0f7c60046278fd614821efc3df0ef204dc5fe8779026e2ffc33f87790c4e1dec09b8c0b17b61544429905920122f1a487c1ed27191de6313813707be1b163628bf12b7e303a362c77b0d8a193622983cb182a2fb460c843b16a612743268b508797454c1e58bf68d8b30345f78bdf0cfe1274a9885091475189e09b83df0dda50fc3138bf11802303c60d83b9185610ec49b90be8c4f1de46058bff0aa2301c5fe8a710c4e063460286c526811de63bc890f22a6305421d862719b5243e5fd8bf70aa210ec9cc862717e91de66068bef0772142451d8bef0d362ae403c8bcb0c4e4ab460f891704b618041368ff123f23ae21e5c43b0cfe12ac3ce843717f504de1ef83e307961bb4a1f8137033a14fc94b87792a6a243cabe801f006214540a347798a7e067433b8671062e14dc9d2848f065e112c01086f5828e56da09bc3e307961bb43428779026d1b2e3408d151aca2a0c24e813513b910961dc849d21aa086209bc6cb07be0f8c1e58137084a1414376943f0dea24de0c68a708deb1dec34086f51b0634246b2880b0aa2127495046f58ef61a0449b86f4934f1fbc3f18218926f214c3f593412b7a34ba37ac77b0d02567441b91cf026a4f42212c3e30a0a1dec1ef83e307961bb4a1f8c7f0d021dec1ef83e307961bb4a1f86cb0d721e4c42987eb20b204dc0c68199032a189c95684250dea417c5d28661138e2e7a37ac6f517251096340880b1006214c3f59059106e56cc49b8425299e3dec68944258a9a1a6c340880b10061ae43c993a5065e056c27a83f3134e12742128588934f314c5bb940715d51096340880b0f7a1ae43c988370772109499a91cf02ca198450a948b145524de68c83b9239e04d449b46cb87be0f8c1e586ed026e1a1436587798d2e3f441b394a70a9a15e44c5809d12fa1b02365c6ed287e1b2c538818d134d1b2e376943f14e20634365877b0ef1189e34c93bf0c4e4e5a3bcc68110b21fcc35c8793101621949ad92070d0221643f9880b10ca12ac5d28778a6b734fc5d28d32934f1dec3408d5d1a8a34ec635934109560c3c34987ef105e1f8c2cb89a6999f067429f8ccea62f14541984c7f8d021ae43c9959718fe243a971c05903714b5e2848a28a5ab04d49ad935ea56b340453b9271893a54c2903cb8518c653d411b8af8a3db10ec82f85230cba153430b862125850f2e1e583e321d3428c6a4c50906610f2e1f183cb1a7314fc9644c8387724cd2632d3b50b812e963ce8551268210eca678d3887970f8c1ef92c90a960f2c365c699277e4e5c282862780be4ab448b824a87970f8c964854b18ca04dc1ef85050ef61a0440586b910b2214c36587970f4a21943c987f3103e06341e586271a32352466c849d2a6224de2848a868c4f1a043bd88590fe6189c25595b30ef1189e340877b10b21f4435c87931a7e31f45cf8d0d2b5610eca7a849d054a11821e5c68121d247b433a893707962d5ca6b8ba487971a041e5889d19060c3ca7a946b201242849d88237046a189c3128557256947b62e185c121d7017c87583e8a1d31e749a08551087632cc8048c6098cb04dc63283e29ac31334a17938c98ff170c18694c498cb0f7c964854b0a0a1dec365818d18ca360c6ae8d2f298e367a632c68110b21fcc405886518ca4d046a28cd51a2a2e9c642959d093a0d549f28465054e4132632cd651992538c63c4b1386964b541a346c58fe6547a09bc6c507c61b84a1f868107be04dcad786b910b21b2c3c987d1031a43a46328c7f061e0c6411985c7076235849ee8b129ac32e546b095ad0876363e152846298ff31cca3a84ab18fd319669a8c651b1e3502874c6812b5e1ae43c98d6f191a362c6c7d4f527ba3476119955a999f19dc2629535003e514a65bc18724e129c6acb94330b86017c8f646c58d8a29c46d886b50d9529c636286b30d97565c34095a70b860c3411993a28d8b0f8c1ef818d033a56bc36286ed287e333c68e818d0d02202c42c88650fe632dc5388c7f061e1a4c6c786ed2592353c0d192d70d95363e19790cb026a29f26a7c62129d929c634088590fe620dc3f1850914e13476340885910a61fcc40f9206999f) (ReplayFast.packedGroup 6 0x20f4409880b10061ba42828f5916a608fcaaa930b0a12160c9c6841b03da296a5a9c67d16a62fac25590128c9b19f40b480b90ef64e2441e88131966193461f8bbf0a0a34bc1dd8ec90c0e2cda326c16927121b1405c867d0ef620f44098cb30c9a1ba42828f59170216945cf464d8d8a05a49c480b90cfa1dec41e8813196610ecaa186e90a0a3d643268d0d047e0eec9854cb3981635745c8823f0dd214149858f5919fe0efc69f47c182d202e49c486c50cfa1dec65a85511016200c3e08d590a0a3dec65647c18dd214147ac87c1196532d637485051eb21f046664b19847e0bc4155492d861a0d1a362c67d271205a405c877b125a32d4362850516ee49c42848a2a8d8b02e40b4877b271232d433e883d10261b14610823f0a0a34541dd85bd0c0e2c62362c0b902d21dec9c4892d196a1ba42828f590a1219f43bd883d10264ad474c823f0d8932d66a28b8517fe141467a867d2aaa181c57c492d8cfa2f7c65a8cd516d608fc282883d1952204c3e78e991259404e1df93349f9310eca794d518aa20d141a5834f031a1b34689c6530a4133ce340890e98d3154433f880b18d2219496e4ca5826a20dc86587e3289531a62a8880b10a621943f5881f0d9e4d0430c834f2a19319e09a8f4a98c70ec42dd42ad847e0ab2622d0091887433ca7a4be3836a54dc07281d721752f6e99b88689047208c434c59b0c31208e4118825217221a4a6d831a8cab1a043668655219502e6341819d0a7e02e434d9297097a15bc29b8bd908960c5c01095b709f614240a340b98a7e06740b486830d364cfc94b84bd0ae61534929898b088a2f64aa980b924c22e5c97b81b697b34ca4a9a49138d6a244a5cbc141017206e20b4c6830dc241b40b44b83847228325b4ca7f1b261ad4a9849a7a9ea4dbc9b349a18d6e1ad45d346cb8d6e1ad46c945d9a1ae4b6c18d43bd84b61762196c07123ad09062678fed279505a634b80a50a0a05a47e88367294e06340ce8ff30a9a188428489a1065a271c3408b6904823424ac989a684832da43658425077a09046914b699aa235148f68d3a938f2fdc6108c07084a3052196c6b5065a1f2c4e38b691a6e50046b14b698d02269c553d2e71a85271e34086b519f2344468988528f9730446018bf3084a3072196c67d0d6a0cb44e395c716ce12741dd87cb17262a9c63847cb8876344c3e5845c96cf19f46308aa71705271e33e8d0119e610ec9ed49a18dc23d62196c67d0d6a0cb41df83bd0aee26844d3c49d2269268633e8c63154e2e123e8c23f274515de33e8bff093a160cad88802877b269cadd432d8cfa1ad41de857707820cb452f8b77026a08fca5f4577ab9233d21decbeb17de0cb61e0843b217d05a60528169065a30c45da8c93077a1adcacd8d92877b1a0441b90b929ea0ece11b8b28865b05a44e38505014a1ad419684b30d0215dc5b3849d2a620ecc1de8fc909fa29fa1ded59b1ac50ece34086b5093a54c442c87d110a610ec689845d08c202541de83b309f61ad45cb89a118ea0c3c8094b678d02319a2bbc4fb198912ce27d8c10865b2fcc5bd8c570d024f420b4c9c70a0a1a0c370832d096615dc5b4816916ce195c32d93b107763d4c5c6cba7047e54125b3c67d10b220dc3e890b916a212741dd953108ba2d942198b67174e201c5cd4169814a308460a819d0a7e12dc81985370aea10cca5a844b02d20eb4318943496d315dcacd8cd48aef19f435b8577145220dc85c8b51093a54c45b28b6709fa2e6a5b3c23f29ea143c63c4b65945e53dc5274b51971a53dc6354a29980e305424e953113e313f452145778cfa2f945b78aa7189912ce33e939f0d6e566c68a432d8cfa271c28280a50d6a0cb42bb89f1096612741dd8a29106e54c4408930b047e3f24515850f172528a624e86b50cfa54c47e48c0d0a1e28ea4f8c6b50cfa4eac42c88370fa242e44088b67125b12741dd845d261610cc11f8b6916d6201e2a4819d26ad15de0528505138e0cb42cd86b50cfa201c41b90b9125a27c40ce8b51033a19f441b85770a9212dc81985370a9a15d42258035271a54d40f6830d21a6289a4f8cc5329ee2dda2bbc5771a0124b6acd8bee900f19f46548ca717b22d94621853f096e08fca38432d8d6a19f4403832d096612741dd843b224512ce35a867d106e42e424c8a290a1e2ff463094f71705126640587a50dc207b49c6854d13e247ea196c8070d6a19f442988370f2a207c85c9267240e10ec8e78d1323964f6c186818d05161884167834925860d3c2a6906b0ca612cc5ed815d20820cb440588030b064e3407f849903d64442196c067065a24b25edc67d27b61884961854d0d6a4e340f684fb14b9201e65288070d6a19f442c88370fa242e45b3849d077610ec22e4b6796ce53dc622480797b612741dd843b218611745f187cf1ff2201c6344ca58b361ad433e8ca717b232945b28c430a9208fc1878837239e19dca3049c78a0a14244e353d1906e42e4667d4f5046e2bb2633cc671712333c41b53b1ab3635129d5d59b17bd2d4629f8b50a73f316c5be8aa717ed4d6e65b86b70cfe20dc85c9577240f2dd462794f717d51f063e091ed84824f723e0c7c1194a32de1df93dc938f131c0528577196e47b49038d111b2629fc6a1849d0d6a271a8f6c6b723da4d6c9cf85a5093a271c546539f97e6)))) (q (q (ReplayFast.packedGroup 6 0xc464838311014a1b2c5a38bb50d6a4fbc5ad46cb920e0294188959b0d9619ec9828bcf2b3e08dc5674907862202e40528d771b7219fc35a8b7d1fa206340ce8d9520d2241a5bec0a5017230cc5db8db90cfe566c6ca84ab16fa1ad464a830f273a1e6c6da4b7d99c61ad41a7904d0e0b0bc4595431196fa1c14acd83112b5e19f46488baf168a2e842cd84ab16a22d625c3c67d18252e068ad84a0949304dc42987f3103e14845c0861891ab19f461690852a4d0c46acd8b7d0e0a324418888d491af1b9c4708a4891ab268434f88d513422d0c5a484ab1676166c33e868f20a6210c41c830d068e0d140c6828b170d0c464d0834f06ce0c4446ac3130e6f19f4acf880b27ba16cca20431393424fbc5ab4311934219f45a18b4911ae235459e8b3b0956166c34790531086212c426880f0fc220e440487a92a220864266831106260f041db83c50df6005c3eb8737027207b41bd85850b12153c65ac10109453246382959b0cfa1324609867d0d6e202c421935d156a3242264c67d18261322382d59b0cfa02e4a97870519ee02e4acd952f16fa1a7c33e8cff106e216485c88110fe633ec5148cb5047e53dc98583b119e625244a2854b14821b8c2bd90e3210132d660486e3237e1b6c335854d196a0d1a67fc0b92b3654bc3a24cf78172566ca97867d19ee1c165a58b61106e42e438294f499ef02e4acd952f16fa19f43a28837217233dc67dcc3d29ee327a67bd59b06de0db433e952f106e42e4408859b145233cc2a591bf0cd6327467b95551226248c1d88a4121c615e49844cf78dc633dc11f94f70b7625141d8823d21c603aa67bcab5187217ec5614ab58dc62ad23a2c67d184642143a24cf3981253dc6364ce58f561c6265cc6e30db132d60c695ba9967204c7be4c5fa9b2210a5bed59b014a317c5be4c13847e567a5e4cc13179231e43cd953e982719f441b90b92a1653dc3cd8c1298bf564c62f8b9718f1317e5cb8bc919f6300e3028ac8972f19f49824aa995521aaa5c3c7ed104214844348b818a9a188436f4b7dab36564c05c8b67973a2d9c60b4b69a94e065436c857914912d9e11f867d106e42e4a7a8c7a96cb17dc3028b2093f32aec4fc937296a71adc9f74b518d1e4a4255ac6310c812aa68319366954f421c9854a498c7242d437ad4f101d51b161e083bf19ed02e636280b9014a292433f86c5017202946458da5175a1ad437a4a4989f635aa37ac8372172309c95294f48d8b02e433e8a49175e30ac11f86f5191a0c3c9c486c52b5e4e8a362c683033a14fc7e8869b252e12f4284856f0ae646ec5ec83170d891bd605c8a490dea4e246a58aa709f635ba553d5af2aea362a524d3891a7202e40528a4915231ba47ac4a4994922e845c38e6927ba2e52524c67d0d6a20f44098a49152228a4600823f26160efc2828cf69523306ca708d40949334d4607823f0a0a4c2c1dd8d0294531ad47e449f9847e44ba4e3c0312aad1bd694b8683097a067434d8bd9062e566c29f8573267e498406a850909f6109a2bbc53f033a11145cb9552884f083460241698662428a05cc0a50172142421381691862324c546830f0aee13ec6c992d51ae915de3418e9682d3109c052850902d21ad469c84fb0aee1bd435a8681138e35644fc9389154d27e69c48d36938f320453f83b51ac51bd634088370fc6365c548893509f635e22bbcc35183a15442bb4427817205a469c877b138e109c4fc867d0a1220dc85c87e30dea292427d8a28949324d45b24a2998f253dc5cd49f98b3619f428486ed1eb2214c41b87eb0fc627e42a88d59145212ac49a9341031a24b49c48a4894534e245b349f9a17227e4514823f16ae28ac539c30f28b928a685c93a1063e0c3c09a8a4a93f32e4c3678c70884f271c0b48d390ef619f405c86ed084e3084ac7892117a61a4c366834f13f213ec60a49f990a61fac9a0818d271a0d2485d81e918bd109e4e381691a721dec33e80b90dda3d6441e8813084e27e2496c80b10ca1a4c418870b069e24b2213c5510ef619f428485052712109a4fccb43181a27e411c8ab893f3166c2dd83bf0a0a2fba4e3c1691a721dec05c89c70dda3d6433e8509106e42e43f189f914520c3c9d08a53847e160a514ca53126a31f24fccbab150e35a411f9322938f1bb46128f5918324f741df850517f51f2e11d95028deb3214a7b8ba68d9f08fc9194663831a06d22bbc505271213ec3e54427938e15dc2138b408aef15dc33184ab22a644ec3038ab48cc712ac2cd8beb178a43541e08693061a198a2bbc57717dd109e55b8a3917fa2fb424e83bb0c0e01e4213939a8d8b112c01084fb0de919364fc90d08b0755145a644b38b3220e21e5c86921fa1b3a05cc169014a02e43bd93890796160c32686c50aa228a42598c310d02202c4329009192512ce6ac867f0d0212ca514c551180633cc2848a728f834b7430c46c59aaa36ec61a86810a0a349c2d292711af213f4548464d9a86307434085051a2212742848b688b0733846728cb919a235643408be087974e240b480b90ef619f436287c1107a204c32685831ab214141e58a2916fa2aa41dd823b0c0e16f2514c50516a213ec5144b518a0a4d6a514cd0907762c343038ec887971dec5fb83cb1451160e33e86b90f26160c5a88c068b0715442c18b3f19e64b5a2c1c67d0aa2) (q (ReplayFast.packedGroup 6 0x2f5236fc2ab096a13f411786b70a921a1c05c867d104612d4343867d106e1ae43d4882f047e2dc45e08a310d3e07b486b834f29761b7c2a6938c905f204485c831f063204c432f8c6309b5208e5f38c41148a1a7c0f69197069e52ec65c47d1987a166c30e843b29be30223a2c65d2a0108be15580b90cfa08bc1188c231752367411f8b1b09f2345c30394a88b070d9c34f94bb1e5108be11786b30172160c0ce87448b070aac25a84fd0d86152434380b9068e0d2c589957917b20d3c145946702621a848198d99184636743118822845f08bc052824d0556152405c833309fa12d4abc84db09f206748fc8d1716362a142c180791d4108be15580b9045e160c3e6d033033a15c4312c5731625160e3e58c22845f02e415581430676029412686870b060d1ca9a834b069e08bc25a949f178233c46518c4127062ce22c1c19f033a3e9466b81ed150907be15583110c4a07bc3e644398872160c55447ab8fd61eaa3e6c77b0f9a2efc65093e3187d1f363bd867b0b361e7439b955529222f5a39bc77b0e6d1e765d584ab0f391eae1d8870683df07bc118cc9d04611e7633d8b4d16a22d8a39bc605158a2b5c9f18aac8c4b0aac18880a51b063064a998b5486471814a3d41ef855619ec18880b903de1dec191928510a61fac31284ab0e6e4f7486a83b11816152c383ca4108da1534219851e8c4b2eac30ccb87184917d633d880b108645849f78b8716c510e63028aac864719ec5cf8d83183254ccaaa41ef855619ec18881ef055b2efc6098c3e83df0aac18881ef033a0d2c145853f0cf61ad441b91cb0fc610cc29b9035095215346b041ef833a0d2c1458347069e33344da8b9f1362360c60c86b50cf655548fe8853232e41342fb881f03de07ac177843910d10aae18880b9014a2dfc1558dbd1b4e35dc6dc867f055a19dc186866b0cea0c5464a86931016219419185871b2a12ac3ce919518d1161e64a86931b72067429f927b0a6e1534a6786c91b6a1884a9194b52a790c8e05280b9055635dc33f831116fe369c156880b10ca32546de8ce3084e40242a88d94855b029405c82ab1aee19fc6dc8da7062236f45bf82ad1b2a12ac61988370f3a31a4308836519290ab615580b9014a0c445bf8dbd1b4e0ab467189ef04610ab66bb867f101621941568d950aa20c868048c94855b271c4f5819d0a7e0d1c1a59535003e00d494b84bd28ce15bc29b92ed28ca112a155c0b906222dfc46a80b9120e19f41888b7f055a0aac5e08b4b177a166c19086770cd619c433a8b6106462ea425583650fde5564231c43b2a462e3a191c0b9177a23d45e0819d0a7e49ec29b854d28ce15bc219939917760c8c85d834905c61efc2fa952329690c8e47a88f1069e0d8c41880eb10ca1c1c10287cd171e06dc1e080a308c50c8605c8bc116fe0c845d484ab0aa20c8c0c693410fde2d841b2c30f0d2620ba191c34716c20d3c1878693267220c2190c0b911ea08c60ce834b213654d43df819d069608bc01a834706ca14fc94b84bd0ade14dc118870708950aae156890706220aac335830d0cee02e433e8b7f06421f4405c867d16fe30f45ea859b0d260c8c61184ab0aa220bc3f7851f076f10eca918c08864702e461e819d0a7e14dc21995232ac50c86186867d16fe1f4462042ab855a241c05c867d06222dfc40d892d055636742a8880b10a621943f59341031a0d1c64f834f10610aae2cd80b9125a19f45bf8321047e1ae4429883d19ee1e4c3f5881305560a2c6a88c87061e1a4c9e0831c855708fc33e883d10264c2c1e283b7077e214c40f87eb0d721e4c3be859b239618647d882ab0c4a03cc05487190e461d1c3d587dd087a128c2a893410b0e472418f43218b3602e433e8b7f014a2f54611869309561544498818d26822d9c3f787f10fe60d3c417882510d60d1419083232a261b2414587bf187218849ea843b1812548c3338dff1c6a13cca2d49318aa20d1c1a5834f05160f2c3108b98925b19f45bf95611881206e0ce834b0f7e54d484d853f193a206c63f8201036e3f148dc481b833a0d2c117834706ca14fc3838231088614dc3349522855b02e433e831116fe2df41568bc116e22ea42a8880b10ca1c2e8048b60855b2df405c8311120e19f45bf86b90f26206c186892d19f61d1433e88530fd64d040c684ab0d721e4c2cd8a290e16152c3ce8c690d26184c1568bd4925b3104a7b8ca2903702e433e831116fe1ae43c98cfb0cfa02e41888b7f120e1ae43c98b7d145202e4483831116fa324467b867d16fe214c40f880b10ca544c41e88130fd61ae43be87a5125a06349a08c2319ae08fcaaa930b077e0f1468b881b05160d141a790d71261206e11f8b191f620aac30780f301521c6c40d492d81720c444838b7d19222dfc4964cf78cfa3564679ccdb047e308a514c745145233ca496c59b0a960d2c14583470cfa1ae43be8b130e8a075c2558551036e24b40518fb117a9324633e8b7f107a204c42987eb0d721df46208cf11b4208fc514930b1abe0ec42a58c91031a56ec2a68a4099230d2c1458b1916712df65be84278a7e06741888677062e49ec29b933f0ade15cc93080e101aa109c2bb844b004256dc05f817d036d2df60ce834b068e0b8464e8311252e519c9304b678aa24d048a58830968f1544542490781720c44365cb7f16cd) (ReplayFast.packedGroup 6 0x52c21dbc0b9026607bc616867706a215245d8830d0c490d46155831102660d4435a84b086a30aac35a8133087109466429525174d04ce0f7835102660edc12883c5061a19f49378793063208fc4d08a24878b15241868677033a49ec29b848f045e04c49bc959b21c909461db81330a920d440f7867701722ef41288b7f079509461db835101722ef40f781330a9219dc128952f079509461a880b9177a08fc099854903de0c5433b80a5033a49ec29b8fd10aea08bc0a18145066a094470e83ca876f0d4433e80b9187a27d41a880b9187a2f4c33e959b2b0a4c12099c2ab06a20c44872867d076e109c3bd84c9174e2efc47588e917362d7c255855116a243242ce859f108621043f087ed20b20864266934121be0f1409985f489931dec9f184c91941109e0f784270cd6201629f928e8f3b15dc7e2442783de0aac1a8831121ca19f4213877b24c50ede0f782ab06a20c44872830d0cfa029448f891b187e30548af83b71842563c25594b922ca210c42087e10fda20e495d9059099a4d042ce859f078a437c08a85f58392575a1dbc1ef06a230541558311187e24744908677014a067429f927b0a6e15341db85772972301c62f9164876f0c5c60288f103d2453a1a8c1ef0ce20c3433b80b906a20edc47788230bea201446b890f0b361a2c27e90c91086203c3ce87d18aa21f423ced4df170a4f1c3ce490f8b36511246bc5490c4b166c35a8624900b13f42cd86b50dce0d9c7e894a70db202740c681950a9a15e43a288d71afe07a42c28803100a1fb4422928b0a4120be3458827a3662a8a411c351076e23bc41789310172209c5a18b4d167615444114827926220bc27e88ef076e0d4405c8a29121e1a2c413482389fa208a514c59b121e15445e5905329be210c5ff880f278e13e45f74931905e13f41db81ef0ce202e43738367294e15346bf86b50cfa26c2417c31111de0edc1a881ef0cd60c344988b43169a2d04970843b105d24c62cd86b50cfa243c345832315722adc25588392579243e5eb868f06462b121cac6f1216a0e52477c1ef0a7e19ac94783b786a21ad40f7830d0cee0c4c2fa854909fa0edc477890f07962d4ca7d8b62921f243c5158bab16d6562c5ab490f847e549418c8c890f261a2c9bb48ef8a921ad433b83cb09fa19f494d890e8f3b13e45bb47458a9218921dbc3b70d6a19f48cc94ca876f0edc27e86b50cfa1d145e18a3303da498c9c6868d0a9a3fe45e845f586220d4435a867d23321ad42fa43138626109a385c79d173d189633e8dac8a9f4c1447c44458c2e4f64291435183de0d44155854923bd0d4e1b38b691fa10d4615584fd0d6a07bc18686770cfa02e418984450c4a08fc11d8b7116c223cc4778ba9146207b435c87a921ae0df41a98351271a399c2a791e68c4b15242cd86b50cfa51ba222c1ef05560c4c27e86b50ce219ac33e80b917ce291461181ed0e16465c620834f237e1b8c60486d9087652b2189c4fd2abe152418b83150cee40cc0ce85372b3615cc5f19261028a038406a8037041a111405f81b6845f152426d81b908d23fd20f7c3130cb60c4c2a4822f03de1f3431295af12622eba4fcc6b525bd225625a89f88c4b0c4c25a8895045e07bc2a4862516b21a3c18789f993f213e45bc49f98c064c3481b93788c4b0c4c44a859b045e07bc11f95250c4a27e2286c50d0b6d27e627c8c54912b08bc0f780b917621ad418985491261195e35086790b5b16b444a431383de08bc155831129f619f46098bb2845f07bc61581ef168a08bc189868b13f10c4e18986b7045e07bc21cc67d260a2f32189c1ef185e566c60d422f83de02e461641ef8cae08bca7d84390cae0c4c35b822f03de12d42a483cb144b4fbc5af44398cae08bca7d8438936307a49c6492d8fba1d6a2c1c8d5219110e632b83130d6e08bc0f786870a9212d44968583087224c625a83ca925b07bc32b83130d6e08bc33e892d106e42e442284f9207524b60f784fd096a152432b83130d6e08bc33e83cb16a6243e5a78a25297a07b4346938d18de2d72483c4ab11a923c6a5c914c91ab210c42087ed20b249fc290482faa462cfa413c7d121910c8e2cd83229047414c3e8c6f11082212c82c880921be16141a781e91afd195e32b8313045e1adc33e84f9260a2f1441b860328851d1635b8b968dbf32cc2db465b8d0e196a189c6570d0e0c4c32dc549251d195e11784c903dd1896a1b86032289132633e91c2862708bc18994fb06261b0c11783b708c706743129296862708bc0f784630f9a0c4c3e684b50a920f2c7bf86570cb61ad41d88b8c88c707bc11787cd076f13245a1422f81720aac11783b70dbd0f2e33e8822876f1a1c25a85830d6e152433e882f0aa20edc1e5818d08c608fc41b88590fe61d1429044638aa21a1c5de8b610b361a4c3e8828b068a0d3c86888650fda118c94e47d1a9be2e3c21d92af25390f2e33e834717b20d3c34486cc876f1adc34384b50b0620bc2a88c3d17aa1a4c1e5818d0fa20a2c1a2834f21a221943f683b725391f4661e87d1104e537c3f98c0908764a721e5cc3d068e0d2c5ec834f05161a84a8b83ca905f12d42a4867d18822f04411c23f105e20da385c5510d6e2f9c4878a448dbf0aac25a822f0d6e152405c867d0dbe15444118837101620bc432823f0e162dc2411cbe7259e))) (q (ReplayFast.packedGroup 6 0x9465dd823f187108c62cd8616817302e4258854f0646029437982310a8a168c7ca854d23be439412884ab0b060ab22a7c0a50de615142a7881a8963029437985450a9e12c2191c0a501721bcc2a283230a9f19ac36043238b361ad405280b90462206c25883230e161a2c2a785650b3e517c59d459f895643542cd86b50cfa02942a28b51167e167c829456589fe43245bb8843101e54422a7c68b0b36209c5a043238d6a19f48cc80a5103612c4191854f0956435433e85450e6e55548b28fb31816210c1d887ed0e0d153e35a867d23321862191c54f0d160c8c5649525156d153e60c952518f912c605293650de608241a88367068a0e4c180829d1f2a009c86040b9817219ac1b6c899014902e605c823106da118c3bd82ad0cfa46621b6c0b904620db423184b10a9e43542b28b3f29f62e422b2c0a508c6153c35a85648b3f12ac42188d50fc2153410c84410ef1153e5d594fb168512c6118836d0cfa029425884ab21aa04dc9ee87f307620efc5c3854f09fe2faa2a7c0a50a8a1c1a258c2310172118c35a867d2332166c612823f0dbe180c2588d1886db166c05c823106da2e7c4178b4086db08c433e8c130cfa470c60c43138a9a4f2205cc23101720db418982510d6e153c5128b488a9f19f49828c1317a509461288c2086270d4405c8c9d0cfa02942a286b50b36153c25590d50bea0c4c5a888d90b3d0c4e05286ef062517d625586b50cfa4c1409b93dd0fe60ec45c38707178d153e052854f11c2167a2a7c54f1276167a2a7c68f20a60c8c421878b29ee2ae2189d0b70a9e0c4a1b6c23106da168e60a8b9b2a4a31e21b6cc9d014a0db446f859e862741b433282ab06250db611880b9193a0d442fa9593014a1bbc351867d0b462f24982906d06da24e433283128beb30345c9823f1f7631c22d1c67d260a04dc41b883d18c21fcc422882508764d7492f8c7705163fe42d1834a8b3f15ac2c3c69f045d15d61e580a4855b19f4156456d8d661ad46c14231814a1514118866b254d0c861e083208ac715ac7fc451386621ac2213c01b028e553a1f8c56724f508c633e80a5046210e41e583f12a5e109c6ad8d9d07824b0410c44c986ce486a213c23108720fc405284ff014a0f2c21390d5196e33f2213cba919e6351a1f8c231087202945ce8d3d1b020f2c6b3843b0b361ad433e84ff1a160eec41e924510261f3c6c7930a8797158c94b4231887208c46c08c3d177a08fc052850309fe2a5469683b7826a0fc2118c4c9084e166c1db80a50de608c41048b7f138e15147ca854d0a0613fc602818d07962ea46118a852542345a1e5c67d095614843f787e304320efc6988c5d06ca2fe21dbc9ab014a1bcc1188209193a3e542b483cb216a0edc32383930166482a264c42716fe19f4052854508c61b2c2648d9d0956144a264c42708c61b2c05283b709922dfc2b2c545095619f4289c8530f564f72264c0a319ae2ea4611823f0962345c1df930b102e1df49d98b1a896313fc05244398a020292213c0a5193a15ac34f84ff0a02525c11743cb832a519a1dbd07d0882123c83a43b3993a02940ce95352166009c07584430aca40d21a8c36f032a0d1a190c3bf19f90c4e117856d01d602cc9eb42ab86da18e436c422f8dca151493c86d683df144c198413386da53a41a240b9814a1b942a2856724f9029609980a503de369435a80b91b4e309c9f78c8a83df029409981ef1926029405c813303de36e45da8c3107663eea0f7c0a503de04cc15581ef06a20c4c27e822f0ce219ec35a80b90dce0d9ca53854d136235fa155c67b23860aaa189c0a506a20c340f7813306220aac1e586b506260c842a884ab076d0f2e052813303de0c441a882ab252e153429f933f0d16432433b853f033a14dc18b88411096416440490d10b0a0d3c0f48349217630140db80e10f390ede345867b0d6a4324a2888431082208441c90590c2a18443e043538de20e4a1a8c22f0cb608bc118831103de04cc05282ab0626154434586b5064212ac2c1432198224fbc63a43138d6a32049f78c1c85571ad4a8d422f845e07bc09980a50d6a19ec8cc867b186a2ee4acf8237165908be1558311014a04cc0f7959b09fa557c338830d0a9219ec35a822f10161ae49f790cb0f4a1e4c6258b5b1902293409890d7063207b45f1834f297a0df40c686510ca60c82117c67b045d0aae15580a506221a1cacd81ef026612d427e869f293e2f642cb818d0cf61ad440587a510860c4c9f78c4b149a07b486b92632b3e0df41a7865316b60c8635a82a114910c4e8298c80855707bc33d86b502660294117d305179d07be0528133017230cc34082ab03de36f418983510cee0c3433a8315064204cc05280b91b7a0aac2a48687033a49ec2c385370ade2194a13822e86a30c4c09980b9014a07bc6de8c330d020aac11883219b2a3564a6f8d52862704cc05c80a503de36f4619868119c60c8464a869306aa0c4c3818d94864304cc05c80a519c607bc6de8c330d020aac35a87cd1b2a15444058865064107be0528133017227ac4f781ef0dce1a7c1a941ef814a04cc05c8c330d020aac34386b519c635ec27c8d2524e246fc6a94133817204cc0f78c2b1b5e2ebca928c8c83df0f2c1db83510a92166c35a813303de0c3433b874516b21a3c44a43cb82660edc5e683c58d1e) (q (ReplayFast.packedGroup 6 0x1e9c42188410f161f843ca89c715460c3c1be831903d2062c0a4832b105e2eac13b86d097632c641d183e904920af413880530a7e0ec45d48b710a8a1af40ae829f2526210c42087e120b22eac6838219156e2ebea688b7c8eab3cbc7ee8ecb04fa1d5255bcce719a62adca674bab9fd23f1c76a8f3904ea1d525d4cb7106652e9e6078219183523562a888d4973f39e47488e7f1ce52e766578ce90c022b9a5ccc3d50972136a5cbc6a12855117604e809f069510de24e843708ba196488e4b5581422d525c8c57d0d5a2e360f283468da317f4599419b83361b4229ad1bb0a692e169df90eb272d1f0602987c096fb4a4c683884310821f8482c821928d6314c3048aca96f352644a6949702aa20cc1aa892e96ef03948864ab79952182455b4b718d0a22645ae4b6b808a41125b4c1db0252056a5b1d2ad0c8218f49df86a100be0fa41cf84f496c300c492a4b5d814a2cfe1828b3e8c3f2c2c6168daf191e0c3c30f4b5980be17025aac3a1006d2d4e33d923e93eb36144fa8db2969f2c1c12d8d6c968344a400587c2905f34ac12d8af487470e8c342928f035e20bc8058b18938f322410c8c7c905f0e8c342928f0352548c0d7882f138e0dfc59fc6f10c9127d66e28d311abe16946d0461fab1235346d58d8d0876187a4e3c6f1068e0e4c33a8305020e4cb42e2482f87461a1494781a90de2015c84e882e8c4b2c3c3128b34905f092c227c3050c910e8e1d185c7105e0adc1238057089e15241d193bf0136170433985a909b604fc4fa482f80ae271a37fc6ff290a0d546478551105d1e363c683189073434441888389647188c4b94b198d0a0db2585c68125dd2b46172826a959b0ba431e4a418926102a0c9c193036a0754097444f95a2015c22789c78746092c2d585c091b31a4c95946198c322362227c68511322b342d589c7016e02f404d844f149a00dca4c923529f6525a4fad089006e0384520444f817a2b344e385ab016e0e8c9df809b15a20adc32486bd15b2113c336867315be50844fa864495bf4224ac1803695b34fec3224ad18746171a526c53f14992b361d185c0949b13140cd8a4d155b267c29b4a4d8a7e1df4299844b033642224e3c3a30b52170245bd4f522f64aca0cbc1970a65189658d8af30b4a2c021d1c09b0d0a016444c83a30a920f5436088b7123602949cb82b5056e1894322491b8ce25024aa948b78d0a226405286850746152436083d500b2026c45b8247056a0adc3228625062e2ab4aa948b78d0a0e8c1ea889900b2170c33986750b5622dc48d82b906960d1417f819506e1246e1598297148122de2a4908902e704fc0cc812f036a05ccabc487582aa235c45b43a38d0a22641d1939710ea0ad405248758b4e4e5c342889900b2029405e8247056e0fa43228649073e18d4312911f1f95209e42287e3219252bc10c8d8487471a1444c80a500b202f41f48685113216a42e182b70c921af415a8333046600d414f86450c422894312805907d20e8c9638565061a19c402c83e907460e7c96383b1009a145c43a88e90d962b7c56681a50316052427389c711de209c55b48759daa40b47f49021200a246c13c84170a9a29345798ad910c221d41aa8ad10c462b4a566c3b115be06d4098918709ea153456692930712210c3f084d11616188c5864adf8a2e07a40b984f50a9a2b24566caf3161e2c9458d842516012b269498389109620242c28b210c462c8a55bcadf0aa22b72526cb3916662c4458e8a4d166d2ab684480e10c792a9e01d807c9547306410c8c2491af235c750940f1f71089626e84e50449293633d945893eb27d424b81df1493066c2be493181aa035c31e48d79262235a520c63d0c89246e76a9021200a40bc8168fe91236105c13c834f15e620cc57a4a2982aa22da512c2e704d5246e76a90291ffe40148088fe900c603e404c84830586074448d49c79fce407c815902f1da63dbc13e89c693eb125c8dd80e50c790e26345838893d7019c7a349b183da26c23d5c7ab2a6d271e2e7803b20e126c624e8588934317fc4b9493d8b52170a232c49d08c924c613f82731d59247e27e92c6923709e4833490f9daa23c680282791fd123be565855115991bfe37f8cdc91d717f455948e991d22ce469886011b8523a668388e904322c742ff8d9a91d31fa43f387931096413c5fd9055158918768648fd91a0d18666588cbf077233322c5c6ab0c32162c30e48e1817a4e1241cc69119351bfe41c86fe91b333c46758cb1199a33642c590e091af3f5ca078ec2912b01740a3483999ae154466e482f990e31b463d8c5d084a323a413c69328d60d5485e47998f32219a411c125024e19e240dd3170d61205e06b80e704191f360c381ba8f83022c0ff808c83f307fc0fc46cb8d963f5c13e8ec28f5707640da479d836e05f40dc477d8a7e14c23bcd0211daa40b479c8417107d1d1646085ff13ad1cde621946a8e17277c460893d21da275a383c25b21411bfe65e8cd71996109465746df816206da368c4c50a651b2e13d82851d5917462e886fe8c4b0d2c1a281950da11876a238c188c33511c612461181620aea2fac195035203ac16e82ba8b470d8c906459f877e244a2c1c6a10bd9110649b844086470a2c1914565833a14da05cc0b90a9f1a1c1b644b1954e417a191c4330c390ab606a80d306e1) (ReplayFast.packedGroup 6 0x226c59f88da918315444b4489b8d66055433693e30b8225ba3e8c69f09f21a6c33294930052006408d83ea8e8b13e491a44b38d3e1a8434d868909ca12cc4fb85d192462514187844f140a26aca4a807100de009400c94970a0e228c0a385d1252e27222e8c1350d66154449a84ab1ed23de42e887de8967139434f86890ce2113c25989051252432494b89090aa2241a259c155096624bc49c85072ace21fa259c689089e432442181550d36525434f86a1061e1d1444d88c10d6e1f442838963023612ac259896e8fa3210c3f087d1136624d445448c18d12432442187e102aa19b4332899512d2141c448813509a20ec42e09523137a0f044c2489b8cca20123a2d0c910861e2c0aa89a512e6141c539889a8e171a7c038806d097a15c427a444f9182113c4ef81550a0a25b22f9c06d00d63d3c13e8e6a889f17cc4eb868d0e8a48644f286e30e16113c4f286e3101e05544b685f30e8a275c071807100de01ac01488e31eee2754342931b13123d74360853f137211247fb843b13b11c2e2f986a300de0ccc38549e58be61d144f289d701c6038403789d90c7a188c7ae8ffa8be717cc3028f728be701c403785ef225a18844f289d9229a20cc421834f10421a8403780710bde18842f894090cea27541a2828b10d117162f985c496f34a3c8034b6388f643c2591c2c921552b7e0af8e8c95931b9caa342ab8dc60aaa235c0bd08d5159629f8564956f0794741487381e621ca0cdc53f03352a8e340949c84bb1a0412e49f580ce3e4a21ac0990869217616a885c938f019c77d49a180ca506a4bbc41d007e01f20a8c16321e2105c845815100260014921493d812a431a48dc05121b523a633e880a904f0c0c17e80ea8f83013c04447a78c6e49da3cec2dd26250da61b5836901d51de68ba86408dff154441846d181624ef231fc05301191896204861f8c66127a30ec6350c8917d606c80db06e255fa260d553006e04f40cc84c10da1162e2d483d50b8113b63a4870e82e7179433c4141aaa605ca08dcb1902824e5c123811b277e0f941ea85a716e21a1444c84ed12363eb40b944ed8a92553c0a1955e82e715248288173006d0e8e2d582470b85050658c811b0a922dc41d1814109da171c30e85c10492091c15d85a91d0220bc14b87c089db2dc458c81410d0a226408d854907460f541f284fd2abe162c15d829709d9162e17f84ed057a091c49e44ed85321f044174141a932525c0aa8a29134225da08dcb1909da1a140a0811b277d13b60a08b19074613b49df939704920fa41cf85a7048e1a14360858b0c7e53aa276c1410b4e4efc58c939704920fa41cf8247074600a401784ed0b170aec14b911f1f1d13b618382b121e617c42f786710c6617d4747444781aa4bfa0a0c1410d0a226428b41418b162c641d1814105760a5c34288990ef20afc124822104e2027c14584ed292e2dc419987c1105e12fc30f819d0aca111c0fc81b68c3f27d430f86ff0c4a40047ee827b20211de60a087558d7a192230ec2470492187230cc09d0365050658c8619048e09240a084ed292e18762e086750b52117449e46198b8e0506276949716322dc41d18685213e05041198249048e41cc1f48b55255a226430c839f05d6057414f83330aca1de44fa958d173a1bfc7c48c9b18ba180456a461989da2c643428141265e41cc44c8b7105fe0a7c1d186bd0a7e0ccc4fa815d0dfe209c1b8846701ce07945b14141963213b414f8b7107461a1415e82710c3222642e186750cda48bc0a08053037206741a089f502ba0ccc37f88268c332dc42a2853f16320e8c15e82ff09da0a7c34289f50b8619d4336922f0282014c2a2853f04e205741998bab0dfe1d541a0837103ae06ca276c4ed0b170e8c2a5847516321a1408dc3d31132152c470811b21061ab4aca44ed8b160e8c276819d0f3913b658c83a316e21a1430c8249048e13b430e82bb013e22642e085a90f4e2b7a3e0c34106e2075c0db461d8b8219d42318aa289db162c30c8ba916320924119868511320a7c5b883a3076216fc1f492ad258a0e7c2b289c7057609c429283b102ba432442188410fc241642768d070c3a086409881b903760d040f487c10eaa1b2c4748ab716fa1b1c56444ed87d20e7c0ae902120523fa479c90050f3a120404c80f306820d0c808922f09da13947c6902f039e0c94909907e938f08cc0ae829f05d641cc99787791a0e23a429292930c3a210c420884d02621f8482c87a9037608640f489c69547117434288991d1e17040cc85a915bd18662c58685163222640ae829f16e20e8c15e82bf04e20bac2e185c70b520ec41f4814100a606e40dd819d03d20ccc2928bab1a0e43244218841109a1f8482c87a90432271c1be8618938f0ccc1be8ab6904f1d54808458b9632162c4138249048e17042a2853f0cea16a43d3845d15bd25de0aa8b79164625da49ed553006e0664747482f806e0664ab748278b16171a3d3c6750ce6066409e86d182ae04ba2c5c6d1073e0ec458c8ba916e2151429f86bd02ba0a7c1d187a704661924839932f0a4a432442187e1104e2a8c4e388e9061e162a413c5252192210482c88430fc2209c5d78778904f1de46838219156d1e9e49e86d187622ea45b8853f02ba2c6414f83a307d209240a08053057a0afc13882eb1762186429288272192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c88c824b11ea14544688333178123d6016801b0496036c13580dd06ce145456689491406249c47a8a0913f6234411b86231f7d2376ab68cf126e232cc1b3801b005a092c4be88f511ce22ac37086971036180446e4cb399e255b406d80d9013e02741b8834b0f9219c44fd89f3a74a0cbc4f4c381245525d604f809d12e925f604d809f197e25f472f82a11cc525f615182a51d3d23fe3a681908f93036c06e863d005a09ac66c85cf0f9105ae0b588ff13de337467889fa92eb0d2c4b3c6711de524ce78185b31e1d23fe067801b0116145488c48878dc6190221ed4151d3505ae6788cb302d61f242e789fb087a1fd606d80dd0c791f2606d80dd0c7a036c016826b01423acc04f87f482d7036c016826b0142027c0b587c91d661fd66798ebb0b9627ca3e4c5cf13f610f62e780a1005e006c04f850509f625d41f684111d7e3b7c77382cb09020e7430987f482d705ac2e789e913f614143e4416b81b600b4135816b087a27ea3e4c9750c0e232221ec02f0036141427d897507da1044757416b81b600b4135809d1d12036401587c91cfa056c21e81151ce205ac756443d81b600b4135809d1d120284759956d0daa3adc28d81cb08791f2606d802d04d6027474481c702320284759843d0f92103445892e90f651f26017801b0f9217e420889ef1d5e13ec1f647c992fe24cc28484fb110e23fc4be8966887b0284759839d09020274744802f003606443a5875122621f241fb843d081a104422983eb1d5d33de338845c99e73aa43098eba99e3036c04f802d013a1a841a586752ad533ae26c83ec99cf44c41fc4cd78d32270a65fce611d3a0a9c75e4cb3997e172406d802d223e3ac400d8cb3013e3b0413b8cd722661d8266bc09f1d82026c7708e64997f335c6738cbf0bf617e428288b8997f036c00d802d197e2312673c9ef19bb17ec4684bd7805e006c9c58bd70861336677885cd1d61335e46480db003600b465fc26b1d6209dc659c24f1d4532c615982db069607740754c118c0a3042651d1c50dca518a64ec685193932866e98e59082e395a5d6c68f266653d25a2cabb184e08e45a244d389a64a945d64c9d856e0932413c65f06311bd641386f4992311a41f74c8f81ea22c422b8eda991b07343b44c7f8b324d3263ec0fb12ed31ee110899a98ef15e49144c6f8d0a1a1c8e64c6981ce1aec8404c63948a08fc547461b8cd61172222c4450876186c32e9456888b10ec22243bd8d2a0ef2630c6511e86190a62fd58728aa112a62acfe91f1a0c94808452d8d0e43321d5c3ab0a5a1142625d32b0539143611f850c98874aec90c4c13803e47ca34ec2e527e117ae318869d080a17aa608c23b0a191e7624b879c980b1a7c2bd86da97c70ee4301923c971b077c5c645318a7a14c25eccbd9249a3a9a5eccbd904f209d47e14bd99f7a09fc7ed4bd787de142c1f54bd3a4620cea5a8c0f9050a2d420fac58103e9138627093f085e72e2413f82f297a3044c0e09100979b19fc3408a38824f048c093853297971afc0da4bc9a01a173c7ee4bc789123fba1eec2a508b20f725e1c0ef00fd2f065df8fc7200a09cc7f44bbf977e0a0413b8fd6977f3f0413d8fb8977b154482c87eb1a261b22325c6b50c952ece1dd85b495572cac561823f15552d6e11b823918652cee59d8bcf046e2d6a59dc23b04722cea5d8c9ef11ea08fc4934bafa72203aa5c4c03d17112eae1428080975300f403e4b9d823206425c7c48f0a5e4fd25c5c519091e4fd2179d17d05e52e2613f807a970b00e403e4b7d803a2df232ac6b30ca92df601983ea96eb057c7854b5185860be2550c0510b82093a4fbc22705be447a4f2d53703aa06d24efc04f028d276692c83f9002b003c00a8252922b0e844cf47f58b960ff43fa862c86570194033832a8ca30b9c137450d922a19442864915922a1a924ebc68116a1275631885ea87bb0f7455049bd88f2128a1eec9bd171e17fc302860917162e245ba84050d42169c9df83dd272d26f65508a910a0a26f21eec3dd227e17c24decb750c02181c5c58b85171126e68bd94f4934b4ce4868499d891e11221a9c30506a5266e02f8b54931315c481a48f180e61b2c478498580da55bc0948036916f1a4c45b496d8baa1734810495f8d2642f44184907852e029200bc39b0096005a394c0630e5113b601d811501ee0644276807c91c7115435748c1839e1da2458c481073a0fda44dc3850d81220629d8e4e8e8b0d3c4cd45d1833a19dc1a34335866a1d144c584e50ba11d1619a854d0d36174634486a10d3e525c4fb84f90ba112ce34d895a866b12cc01280190d461d1444d8881129a13e419a81471cd9226e25988e30e8b1d142278155120e22c44af889b0a0e23024afc8910aa22672458c689089e432442687a90d4612cc06f80d100de01b4035815d03da435c106837d066a3a447d38f8104f222c2483c9070e89226e34f889a920f19bc95148db88a6112a3a2c7450966236c471c5071299236e3a2869f0d124324420905902aa236c283892e91b7402444dc50713011d16259874502aa034406f820d0d46009400c83351db2051c44d84f92849226e2728faa8e8b1d142598881108e0d5443f47458d3e1a2422784b30e891f460ce83468e8b257c85288a8823b047408984cc896712cc34f87450fa2055427c892f1302) (ReplayFast.packedGroup 6 0x64c0db82b30695064e019801d027a11dc3428687035608346f2857f014e391439187dd094e103420e83ed1c7d005e45586851e7a386c01e815702423804012802b00620bfc14f80e7002e058c7079043035638f46f2911f01de029c718871d04ea0c943b28e76802f039c0ab81211c02048c70481c70d0a3cf470d88ab00c60444019801d004a00ac01886bf0cd20bfc0c981e52086391c2998e09012a1afc3428687036e0acc05e8e3907de11241098e3f1c86005c28d88fe8327380471e911f1c6209d4108873e82af009401586bf0cd619a418382ff02ae064c0754157845e22ac182868302ae0cec3428f3d1c36391407d8033003a1a1c45d83ed1c7e4cc4724422f91560c143418157067622e472280fb00c60444012802b0d7e199418382ff02c205947008e0f025246c40ea8e0908ee205c2c7822f03720acc71c8371221638f20abc1570cd619a435f819282af055c33480250056467433286bb060e18648d28640917722ac01e847700e600cc00e86850d761a1c20688bb00fa1c5c3ee84a308a60fbc21848bb892a190245cc683067637e2455c305060e00743a788ab003a22be283808a91570c14433c6830666372a39ac7590e691d3e88c86ca8c330094015866b0d7619a484081e303be04ba29ad15b0945135e183840d09ae14d430c8e591ca2395420c802d1ba118663a780230a6a135c20686bf0d0a1aec343830705fe190472883e70bea1864238474f89ae396229ac4d70a6a107c72c453589ae14d46e846cb8d060cec6e5466f8d060ccc7244615806a00849a74535881a0c1c045808f009e013435f81850375135e20684d7083610746e9816b1c91135e20684d7009a14d42fa8e53084237322fac05918dd14d665084150842373a26bc6bb0c82103435f86850cd61a1c18385f507ce14d423882bd09ae124430a91a08c3319ac038849501d618565c680ba8beb103472984211b9a05ac71f45358d7e1a1434383e700be11c41d083ec8a3b44244d0843d80260fda213c4271f8e3fa413a8ed4884f109c13e82771d41109e7dc82831d5907be0f786b086cb0d2c0ee8344863f1b2c48743118afa14d4075429397b20a4c478843c86172ac454e8ae085272f64140828304ee3aaa101c417081e3b920b5c10b0312023a0a1c10b005b014c0454023805a006c06780db00461a8c0a1829306220a7c185816b119209ac1258333177d05ae1888203053e006c016816a8623050c1498311063e00bc00d8957156a17d218fc09b013e534c06d80d92ada4dc41a7837105d62ad448c8f8912810c4600d802d04960d92149d16b11ea080a0a1c0230bfe080c46581430bfa22e45d788bb0876168435b867b10a6207c30b94e70c42221c46942038046080c30288af0046080c3029375170e22aa101c293062245ac10143118046231400d802d049e1a8c06d80cf223e0ccc5e093530615080e99d80a48287028404e83110406050c0988023121a109c119831f0f221f9c28e9349277e27142ff88be8a3b266409883b109a1109e011842726a62c620a1c20302860a4a101d38f04050c4629f91b8843b19cc33789d484070a4c27e821d121a0a4c011867b04060c44ad193528623008ca7d831113a5109e4e08605117d0a4e149922a870315148e2429381b2033c14988dd04190d9601188ab0c0a17fc472939711cd0a4eab2802305260d94304860311890d9601189710c0a22e2149d56500360a4c0679119080a2f5a149d36b004505ae1259396804700ac4dc816b004627347aa853f084d087604d8618804705ac4ba80d9019e55744dc80230a3205ac4ba89e301ba036404e922b2ada0e041b38a090afa3e82011c9b912ea05ac35b851913c6037406c80230142026c017801b013e0274493845d2ade557c915868112920c341a7836707060e04504857d0aa220c44af9003204e3cdc7fe886725ea0a8c28e83650e9e087430a8775052505ae27e89b912ea05ac4d789e913e625f40b580dd005e32cc4dc816b175e10144f78cdd13f532ce7fc840a92fb280c017802b003600b44be850727f925f64c989e312fa4d1c4e6497d8b4a25f25d7c0a101360f6423749f389c605aa4f4c9b902d625d44f989e88a6b037406c80a1013a14d24f9c4e3272927a650189e3141226bc33f89cd0aa212ac4f4906b132527a62a59368937305ac017802b003600b44dc850527f926e64ba80cf003603644dc8509041a026c04e81b3005613ec0a349b9805e008c00d809d0a124e9c4f4956e92eb25d49b28563005e006c2fa497d880a25fa4bac16b005e006c016802b09fe4ff24b3c4191dd105ae0b58f6b12ce026c04e89b892cf027c04e956d069619c44f948f184fa0a141418fb682d705ac9b288dda2d602920b5c16b11ba008c06c80dd019e036c5d7809f013a0d2c4b3897c91bb008c06c80dd019e036c5d788d106160ccc47847c98e3a44c4458416b91ba05ac016826912e905ae0b587c911eb006c04f802d013a0d2c12586750b851f2646e88f5013e0274659956d06ce0d2c1bf87c90ce24e944fd4cb392fa1ba467b809b013a1ac44dcc3310302061c0d948f591ea033c00d808b223214544bec09b013e25244fd88d1124e1a5412d830f2ada0d3c15e8327046626e247ac0db019e006c0459119061623d4ab648ddaada33c446e937101b600b413580cf0036)) (q (ReplayFast.packedGroup 6 0x3c14781907b21ea3c041ba8f0c86b3172c20a82c9020211ec0348dd51bb215a41fc87b9226220743fe87d70c1a183c830862f094e23a44298865103e499c3da83590aae437a2b4c2c90202172c20a847b00d2003c1fd87b9226220743fe87d70f6a183c31784a706b2155c42345118b96105423d878309e344c41fd44d782f23c2a0b8c4d71e0205c4277c1291dfe072c276c4e71e2d135e0df8eff02f22da2236c08f05b305d4785428f85420a3a148c6e30f4e191a13bc1570c79090e27484df0cf1065e27784f1215d061e2b98186831f141c19d41878a7e065a0abc6e31809005e2a5846c800b0c14002801702ae1b2c6e38187000a372c0abc0170d7e1a1434183050666383c0c2907905b2478c8e38619117622ac3378e311c8a11d42d9827708b62bea08cc71d0e7a2b7a00bc005060a219c00b868702320c140f480050d7e0c1c8a888af0e9d047e201861e823305fc4ef4005800a0c143418332800b135c28884d7000a04642bf824302ba383c0ab80f71c8a38040e080bd03e644e408f415780da046435f824302ba135c159800500c61aec71c8e0f042603dc722859503c6055c23b84970926392c720818f082e1c345d442438d0e005c26b8ba5060a383c45c8005179604642bf86bf0d7616540ef84e71c02070412181550ad2055a121c16501ee47c45d4411989ae001400b86830d0e0c1470780f702322e9445c81650a2e10347228ba904861c5c39c87dd05222154723429189ce2b7c7004243807a1f4c38680f70d061a1c28b840d00fa21540b18e4709ce380208cc00509da04620c7c2cf012e0a7c3b887c3052206f40e2861302ae391c2478e42823f1a143438ba912ee10341f38e3e8233057470780f7000a135c1598e390426026c01e830705d60a7c03d870d0e1e1c5c3b887470eba1f7412282430232163c09881a51c1240e40df81f106ee1e943c5831b023e063a2c7c03d02ba383c07b807b0e2e1f74039818b00da2f2c0ed85f50b1e38fa2fac6850d761a1c1f3840d1c8a21548408e468233114c2c78e3f0232390c72284790946103420b85f51c81163e2d98e4889db0a0c72444d789ae001401e8683060a0a7c276815d067622ec0778e49050643bc5e144ed89ae0c1414f84ed107e22ea276c4d7053e13b441f81811bc913b626b86bf053e1f3441f8de4800b135c39f80fb0b1e13b415886150d0a4d2400282ff060a1cac45d815d117e232c6f489770e2e1f74251847708fa11ec6f8879f2625232e39586bb0c82163c276868500be093c10f8de30e7e1afc34382b10c2a0fbc2388027060a22ec0ae80fb2692001418382ff092237cc8d88157208609f46ed81bd1eb6379a45fc6850d0e114c45f805f07dd22fe229815d01f637a422a89771bda1c3445f88c58922112a45fd1171bea52d423f92091bd51cae39f858f09da0ac430a86852692001400b830705fe0c1414f88c5117e116c39588ab8d0622aa45fc0fb0d061a1c99e883502ba1c8c19d92f9117d231607d86850d061a1c02f83ef08a64cf441a815d0e460cec44a88bf91721f740b084a31c0211dc8d8473f89ae163c39f8dee91771a0c19d8de48e7f0c1414f873e91570cec71f47518d060cec721473f8d0620fc0ae833b1c8913b62c78305053e378426b84ec8e57057441f46198d0651ca2c7c0050a230acc33581a1069508be35d8640823301643428687045d001617f8305000a03dc0778e0d22b2377a002c4d70232005c342868705fe0c1414f80051c4e394470991590562017c39f8def0c2a3d8c99e40058232005c182829f000a14442c78e11115637a22c7c2b10c2a1a143418687060a0a7c02f83ef08a6163c6ef86192679163e342805f049e087c01382b1002e0c1439f86850d0e18541f784530d7e0a7c0db883f1bc6163c3eb9137010209f46f9458f90aa128c6f8847703be055a288cde109db13b441f400582321a1434382b71c420164002822f87423242002c119056e388402c82b31c32025c1828e0d09da018c00b86bf0d0a1a1c33482ff1c4a11e4395807d000a00ec6fb8895034a02f4702853722160f9c11783ef037e387c288839f0b1e1d443978191059e146c7168eb51c51163e71187bb0fba463442a85c91c5209ac75a858e8e5711e43868717222e1f7442a84a31c52114c271822f1c46463471585c90b9e09ac70b411985fe0c1414f83b1007e1cac45f82b71c4e1074276807d226e1c5c3eb81191192389208cc305056e13b471380170fba2154714848f0232407422641198a3214bc08c8e0489db1a0c45d4119837e1a1c03e84ed0e1a37dc3a38055028e064408c816d1bf922fe14f830505fe1cac01f83b1002e1afc23a88bf1bde378420e82b10e7e185403e87170fba21546f888c5092e23246f684490a5e06da464c455137923166fa847f133e128c22a8dec917f005c182829f09ae00fc34188ab1c4e48e438e913700fa22ee0ae9472915720fc39fc68702ba059497c88b88e5700fc3418e0d1c26456420e8ddf24721c7489b807d0c33057419d8e0e8b1f38ac7168e231c2e0b4c13e8bc6845f1a14343801f0e55064e169827d233d055e3428307233a468404d934a802f1a0c1828157002e04f419d401782ae22ac00b80f701de383c0d58de4802f00940158017233a055c09188ab0d0a3cf470d803d0d7e19ac1838305053e) (q (ReplayFast.packedGroup 6 0x34c00f88af2231065e06980e504563bf40cb911f003e090e16c91188457034c072911f003e087c115815d2232099472e422b81ca447c114822b1bae090c072911f003e034c0cb808b081a012c78089f71e0e025c13785c9037a3c4478a80ff08f60fec28e87b7059a422c78682f3a252077497541979e32065c72e42659e060a0c78c41df9e32183c31080e504ca3c140ef8efd223e09bc11584eb093d09962e6827d05a606f41328efd03aa3c0407b819308320b962758f1084cb0b4c0b18f0103b2075c78b8f0d064a09943b587a110b9077e0b18f0100ca077c07d8f1483bf075c78682d503b23c5c363848b03a63bfc04a81bd01ca1cbc3d0862f0b9209ba0a4cf191cba03944ba81df02923c6c72e80f71e1a06f407380e500c6375c8798f03007a194488f89f700f617242f285e71e0e44dc8578f1111ba493c2438f1307563c5a150c8631dfd077e0728f091cba3c341ba82c701ee3e1c78182f3053e0a8478382270539052672e80f71e1a03940a48f09050a21443c18f87226e2e2478141499cba03dc0a48eff03be0b94072885b12eb0a0c4b8cf871e05216e78b848b21e63c0c42d81e793ee025c783414985ca06f472e809502923c442e5848908321bf40cbc7fd0506087c781414983d205240c681e71bae065c3fec0e5223d0b9607282cf1e0e089c88f40c980e2008c07592ed05ca0b6c7838f051e12025c10b87fd01f2500c06484211e29257e169827d08ee124c246862f1e2e3c54789842101f6104c2ab84a6926703ec394473f859e3c6c1618f090e7e24ca4abc9f71e0d232e46982830c1743cc7814183821a46c2025c04b1e16060c7888f1920f63c0c3058f14830704247858183085a023a433cf0510ce3c2478c827b00973c640848185011e478c78a842d1e06012c78848679e3204240c2808f1e2a10b44658f108097012c4334941881a107c205839f1e1d1ff601185cf0b9a3c448ec8f1a85bf3c6c23f81010b920b042758efd00ca07341338f0505be3c1c99387fd0c5e1b1c2fa4267839a019419289410f6a43743b2801104cd2506005800d1d8d1cfe04b85e71e2201a478c80ed01ae034c06a80cf1282397408488e31e2a3c04784847b05860a841409067038a1cfc78b49418bce3c4478c80ed007a1064141807f0e1a1c544a087851e120b0c15082f492833c544a0847b08fe3c442f38f1a92833c5401e85c9128241c47884941821a3c040768063012e179c78d82cf10b61f0c77e81c50ae524ce0858e5d021a3c0478a80ed01aa24cc7828957128209aa4abc0ed0216397478a810d1e0224cc78280d512be3c444ab826a92bf0434780810b1cba3c54076815092af03b40858e5d1e2a043478089330b1a3c124a0cdd708f611f478881971e2d24ce04b816303820b2c13a885b1eb611f423f8f0b1e1a3c5c78d892786fe401a48cc15d02c61abe0ad8efc851f0b0c147416f839e072c0e28efd1dfe3c040b786af1cb9243e88b905d04e23c442e483fb08323c62486c2eb03d210b408748ff88fa461247ad0f51e0523c62e68f1891cb1f5c3e9873d1681238e035810b01d5237604b82cd0f691cfe0e0873e91b705ac7854189881e3c3c029840d0312023240ec3f90f3f173c78c46af91723c24080827f007a01fc38691170d5e3c1430f881c8d5f22e4784810104fe00f403f87150f0a1c3488b86af0b921e7c40ecf1b092222c4789479f9e1209fc08082c904e20bd41508f068d5f463478984910f3e3c6a306c1092602397445c827f007a234a2c6cdd7045608a4121452b83ae1632025c399117211ec1fb85b300960e643d987af11c61abc78984530a55182e14182811cba232c784452b8f761c5c3dc881d1172234c72e860b11961244784852b0c19234e07d807e8a57172c78d85cf1e0a0b9c03787bb0e2e44c4011847b00d20404923852b1cba042407581bd03ae1ed41638f0c919741e47878185236e3c0c305806b00461e741cc88b908f60fdc3d987af11c602ec789460ba0f23c3c1cc818511723c6c17b85cb22563c243dc91b7103a24cc30586a322da3c2a45fc101094d22e620b840f1cba219e83c8f0e8a57172404a8eff01323c4c04b8f071bae0bdc78d82e3092218f422686e30a561b023e6c2a123791e7e20b875d89120fea3a7c0971dc51cfe2738efc8e5709ec78c46cb85ee3c62278c4f10fad06260c48f0a8c3f04041698279082e2f1a30ac0231e3103262e6827b0ec21dac3d086150c2603247894615a402183e244848b1e2217d62718f168b73173413d81c90ad3025c04a82539e0e0d0477f41c9858a019c1299067041e085c14f95291e0d064e2e685110325032613d85cd019206f478a82f71e2201c424683a721260724786856925da3c1c3b0876b0fba236c65a41c983a2072478b852f1dfd15a678a82f71e22123403885691dfe071c0e5858f9dfa15ce2798f168ad314bc78b81cf038a3bf478080d5004607e42dc4511800600348814413813211e48cf435982e23c2a17bc2c9020211ec03484150a220d64591828504f60a0472e8f0b1e0a3c0c83d90f51e023c340e182f722560e5c007839d08261c94789858108a6267c78b42f78a220d6459182811e060a1472e8f0b20f63c0413d8f0521ea3c340e1810105920bdc14f847b00d244c43da80970f7e3c1a1acc359050a09ec1408e5d1e16) (ReplayFast.packedGroup 6 0x1d242f487b4818b060c0628f0902520b6c16b812b06990316096812b0062375c0e48f05018a3c441d5826c818b072478280f903ee397413781291dfe04ac09680c300620314136426f850a3c620fbc18301aa007412141c98e5603e42738f17091613bc03381291dfe025406187b52262451c87f84eb1e221754a0581f6830704a477f85611e22060c0e58572830700ac012800b06b203ac1378f01260214a478d81831e1211fc37e80ed09c23c3414e8f0502523bfc04a8743039109be2948f1b08da04a477f81bf090a3c4c015802500160d6407580ed053a3c1403380950186044401991a90e9a09ba3a1c5291e360a744788f048ac314a478d86fd00560094005835901d603b414e8f0502523bfc04a80c30baa12242b08f01037e4964a06456181da012c98088b9178e3972242c5291e361214015802500160d6407580ed053a3c1403381291dfe025409580c302221d9c78890970e863c5a294c56106b21384786812d025604a40198dd7159a178c78887671e261784228852916f11d9e015802500160d6407580ed053a3c140948eff0186044424084ed00ce02543a1c1cb23521d34823456180560094005835901d603b42708f0d053a3c1403381291dfe025409680c300661b0c36a8f170396178478984830a3646a43fd85608dfb00ac1ac829d1e0a18562f28f1886b3177c1ac86150c5f123c05d461582523bfc04a80c308ee0a74782806723521d340888f13208e13b22f4c191090214642288f128bcb002c13d827d1e12238c72e45e188a2112c29e85328bbf065c78a44e182520d3c095834688db04ac094848b09123c5c84b8f10875717842f48678818b375c0628f1b0912172404a8f1908320d6437e40c381860b0414ec031223d05ce20b81891cb903162ef817281870b04012802b0062002c78282c505963c2478380c3233a0a72061cf0505a63c6c2488f13092a3c441ce84971e2e009478a82cb1e0e0b1478482d11e1a032c06280c3022200cc00e802b2aa60d0477f90470e9644c47478f0304221bec01e8e5d03122072179c7dd117d0b660e288fe859b1734169827d04c61dac3ee87a112bd0a860cb81e300f909de23f82d50f69099e1fc825fa2621f5c42a41df8942114c0a9906e83bb125400582dd0c2a238a0c9c2c501fa070410882630ece43fc3fd84e31e2e11f49f5858101323c4c84981538a3215720a4c9a107ed002e0c9825f1cba002c2068f1501a605240ae808900a63c3c20d8f188293097c72e800b081a034c0a4846d1df9052678a847d04be39740258f01001610340cb82d91e220524782826703ba3c34168832503be17247a68f130132054a133c25f1cba002c20681491e0a099c16288db1e11099e77f8f1508fa065c49e425f80163c540f1c4211e31002e78a800b08fa064e78b82d9029f138c788400b9e2a065c0de819304be3c040058e5d03c63c340f081dd03ca3bf49758f17029e44a43a187dd10a9053e0a78f15032e0b6478881491e0a06f4069815d16ea10b4987816b1e060d7c78441e39e2a065c0c9814f04be3c040a48f0500ce06f416881df1dfa078c47f8f1683bf05247828f15032e0b44133414f9e2a065c0a48f05012a030c77f81db03ba3bf41338f0c8017097c7808f15032e052478281df012a000c0058eff03b6077477e8f0d02c63bb40a741df9e2a065c0c981491e0a06f478c827d03be467a12fcf15032e064c0a48f05037a219c0e981d71cba3bfc786809505a2467c115c27d1e31065e07d80ff0455064e2e482d91e22064c72e842d032d096611082b10539065e0258f0105b23c4478a81491e0a039c069840b1e9a00841cf83a91e2611bc0448099260e05740ac8efd138e3c340ee81e51dfe14e478b851b19e9064e2e482d91e223c540a48f0500ce06f407381970326102c7a6839f1e2602649838724832f052478282d104be096478682a1059a065a0c9c5c905b23c440a48f05037a039c07284291e323c3c13e8193007e3c6c39480951dfe077413b42d982923c1416c8efd03c23c3416881bd03b63bfc04a8f1503aa3c0407f81e31e2e019c1798e5d082e23fa179c2d91dfa0eac0bb82f2893f103c90443ab9e2a0b6477e81db1dfe02540de81491e0a019c0ea8f0101fe078478682d103c63c5c20688fe85e7034c04742d99e2a0bcc78080ff08f605247828067037a034c0a88e5d07563c340ee8eff012a127c270893d0f6a44c41fd840d05b1138624f8f1505e63c041d58f0d03ca3c5c2c0847b01fe052478282c51e12138420687b107f5138678a82f31e0211ec07f815111b6397224fc1490f3e3c121d5cf1505e63c0423d80ff02923c14168879f04cd0bce78a847b02923c1443381d303ae397477f8f0d01f6213a16cc15d011d077e1688f0d0542077c166d10501010a860eb81e11e02058c77e419384fa0b4c0c9426fa422114207cc0fd01f208ae780804b1cb9077e0de81e103ba0b3477e419783ae07840ee8f0105423bf20a4c149045639720a4c14901ca375c0cb81df1e3609bc2f284e0832f0b640a481d51e0203dc03181e31e2e07847868197037a01ec89b89f71e0e237423e8f1485b3039401e8970829308ac77e814901ca447c78081d703a608a4113834c829339740cb80f702c61ff410f8f03007a01ec3868739029206f417942cda5d644a2115c0e5223e)))) (q (q (ReplayFast.packedGroup 6 0x3c5489b82451e1e07242148f10848b00fc20e88d2848707340e8858e8193032478c412d825a07240a7422783920b920eec0c3001605740a686ae83933c54033816f1e0a0b140258e5d04f203e420b847b0f3e1bda0b7c16f05ce53e4033416f82de3c520b8c1711e1505be037806705d6002c78c802301d607740e48f1105ee05bc13541dd9e32019c17581dd1e22179c32241dd8b9211dc0258e5d0842019c14280f900160bdc78d849709223c5c789918d0f7244c43dd87850fae1c5c45f8855175615fc780815d041a0dcc5a882fb1e0e0a7c3df40679e12019c78c417182e2073c77e419793ee43cc15e4189882e234a0bac9191e0105ce13a8211007a234c122875f0e29019e03385c903ba019c011800b0b9a173c78d8f1105ba0cb2033c04b1cba019c0378f0504fa231c785806702e601c403785ef01c2002c493837f1ff20dc20b9c04b1cba01bc782827d00e23c442ef8f0d05a205cc062c47b1e29019e0258e5d00ce09f4141860b1e09019e0338f1b0046002c0ba81891e0a17bc06291a101d63c1c2ef82db012e1d84786876509c6183c83f8f16831305d4011800b233610247888f15032e0624305417582ea07767a18f048313012c72e8419007a11dc8c4417580ce3c6c0258e5d00160b4c06291a11e0e177c3b0911b0e1a05d4788848902e505d60258e5d1282012c72e807f007e3c3c1cf842908150316169804b1cba11dc2ef81731e22124c2468f151e2e3c4c2108413059a072c0e882171dfe0314786417388321bda033c0230096397400582dd1e2a03ac0cb8477092a124424b8f111e263c5c8c680990f7244c487f806702e6493c01e8f03265e3c1483f87611e1a3c1c1a0833d1d1d05ce0258e5d04fa0a0c782932f1e05019e78a804b1cba124478984951e2246343dd87172262026424b8f1708ee10840cb82dd0c76019c78288cb0096397401e860a80cf012c72e80c3001609f483f80811e1a24641b883831e01012e005806b1e32008c16b8f1b02ea012c0338f0905ba18cc07540679e2a012c0ba85c900ce3c4416b8f1b1e32008c035800b08f610540b982e701d612440c48f130fae0e74673404b9e3203540858f0903ba3c14025828112e1012e0ba8f1902163c2478a80671e22105423d85c900963bf4113824280973c640858f091e2a019c788841508f605d42e4804b048713c445f404b82ea07747828f1502163c2407685c900ce3c4478c804b1e02090c16189568487070420a847b00d2090c88b87c3001e0fe2121c1c1082a11ec3bf82f903da26841fd41dd80ce3c4478c8f15082a11ec0858f0901da035c06a81750b92008c0258f010bca0b14121829c82eb019c7888f190046012c78081751e0a173c0ee80d501ae03b408585e51e123c5414e82c508f61054121c2271f9e27620eec0671e223c640ba8f050b9e0b5c78d802300963c04035800b02e63c2416e82431e2a03ac789847b082a125c1ce82671e2d05ce78280671e32008c035800b04f6077407581731e29077678c827b00ce3c442e782d71e36012c78082e305d23c1c78683ab0ec1060e029911882eb0b5c3288f1a80cf0b5c78d818300ce3c142c68a2480cf3c6416b8f1b03ba3c241ac80671e060a040258f0108da1f6c3c288511e1a060c07c84951bae0b143e682f905ea3c1c1b9829f121a42c4156840b067a0ffa033c1831e320b5c78d81dd1e120d6478a80d501f2012c7808051264a3c1403382c504f611b43ed878502ea3bf40e0842d1e9a0234789815d08f22392236c1831e320b5c78d81dd1e123c5407c8495032610b420541839e320b5c78d81dd1e123c5407c802300d6030c2e485e71e0a0b1413d81830f061e1c3b287dd04c6083c1088f0300a200dc0c9c39f074e3c3c789841b1191060e0c18f0705ae3c6c0ee8f091e32179c782827b058a172478a80f900963c040ba82f51dfa0a7c23681931e0511b6028916e83070b5c78d81dd1e123c642f38f0504f60b142e480f900963c043b087650f0605d477e81c103061d3a1acc2d71e36125478c802300d6002c1ac80ea87571d943c1885086b3012c78082d71e360ba478681c305c63c1c04b81dd1e123c641738f0504f6019c16080f91e2a21443c1877f0eca1f0c87d847d064a163a1a6c2c90f690b5e02586210c821af40dd417580963c0406188511e1a3c2c0ba913c853b0b1423d84150b9e22fc3eb91310eca480a121c49105ba238a113c04b1e021604276418980963c0423d84971e2e06242c088be82e73c4478282c500d2065c23b86cb1e36124424b8f131e2e02641ce8173222a030c00581c5039e3c0477e804b1cba22c43dd8717010207de0ae815a82df0bac78d84911e26125c78b8173073a0264034819708ee087c1138f031e0e0b0c0b7911483933c2407c8495091a3c6c789826b043e089c7818f0705021dca061c0c303323bfa00ac79f24b200541fe40c380560094061818d00660074aa994168307138c096cf1508fa3c5a062c3411e0d030e0618111006604a477f8095030613bc0628f1b05ba0b9c7848f0501f2019c0968f1109e63c5c87c8f13208e120c889412d8306031478d82e71e0a04b41718f07042e030c00e80d505ba3c240e4879f04c5072613c82431cb904b60c180c51e360b9c782806702523bfc16e8f0901f213bc07480950186044401987630eca) (ReplayFast.packedGroup 6 0x9ee11d827a84ff11ec251427b8d0220f435c88130f26209c2db42678d02319a132c6811949098e6a483328247125c0f28265036e027413381bb024609ec131827f0d0e42d41ca810f0302277a13fc265251e099a13dc1e50daa09940db827b033a450213dc265037609ec132925d04cd09ee2818f8282a311ec0a8426f838207ca133c265036e067475a849703760d040cc889909fe41d434386850a0611c497c83e7057a18645e988bb0ea222ac72483dd1c71099629f85451d69098e36a81e505d2482c04e8371036e4d9429f914084c3126c2aa93cc84b30da40ab87a684a70f642e342438bee1a343c042418dce0e441c7879d0db108ae5f583c117d9089e23a853d08a211ba10bc4552269084624192fa83cf016c8aa41e3878209020eed1af159a0d120e4caf50c0a349a0c9c69f197105d624893f6811b014404641718d0241320a7c3e11cf504b611d8b1c81a311c41d0845081970284247931081930c141c740c5ab36046a061c2a923820c6203fc3d1043501ee35b867f2b91019e23e81d10f85013e17493148097041c02b80bf0a964a3c8ac401581fa0d32008c04f2445003607f921c801701645aa400780223c140648efd000e019c00590f31e061cfc4ab400b8096003400540119e16032477e804b1cba0034780816300ce03b40088f0322fe1c5c3ee800705a23c341698f1b1e2a0b147848f19084221544938f168023001c1628f0905963c1c03380d504b100360038067021a3c241618f0705923c6c1628f050196012c72e800d121e1c32006c067021a3c240068f11000e0b1c78682c51e0a183447a400d800e0b0c78382c91e360b1482e8f048017043c0334007800e3c540628f1108fa17d2003c00b000e3c14006804b1cba43d4132400d8016032477e804b1cba00340ae81631e164784780400d801a053c386877101923bf40e38eff0016001c782856900223c241a08f0711ea084c147400d8016001c782856900ce03b40258e5d00c605c487b4007809639740038f030422019c076800b001a0054386911b04c201ec3b8812d1e120a3c783826301923bf42b4834113ea071c77f407b800e3c0c108800d002a1c3488d82610016019c076804b1cba018c0ee85690f8500560038f030096397401e800d01923bf403380ed00f601fc0b18f0103c64c02003c00d01923bf403380d100963974061817502c63c0498081c90e1a091478780070ed643fc3dd8015012e02647838c7b1e2500560258e5d00ce032477e81631e024c0407693eb1e2e138c788841723de0622003c00d00ce032477e804b1cba05d40b18f012602072438682451e1e017c00387d3021a3c2400580ed04c609842e481dd002a3c6478885b9032610a49fd8f1a800f012c72e82451e1e019c06880cf0186083c003803703120e7c78841c98016012c72e80c91dfa05d4006806701da018c88d85690f8607740e390fb04a505d6006806701da04b478481c906e61c44006806701da012c72e807b029e000c0ba41c9825a3c2400580c91dfa019c0258e5d0ad205d40e781c11e2e3c0498081c91e22187c8038f1a8393032477e81cf0be9053e03380c91dfa07047809301039e3c5c076804b1cba020445c814e82eb04b478480c91dfa012c4f58e5c825b003400585690023032477e8067021a3c040e080ed009639740318ef6801b019c06b80d5019e1852005c0c91dfa019c076804b1cba3c340e6800b1e1204347808163001a04b4782400d80163c24786804b1cba43cc781803d00ce032477e810d1e02058c78a81cd01da018c4fb8f0711ba44dc150400b80963974137806701da012c72e806301923bf478681cd001a1ed43b2873d00163c1419281e700224f9a005c04b1cba002c0b8c03d1e06087c033816f81aa447a005c0c91dfa3c340e6804b1cba018c03380ed001a1f0c38680d50186002c87b89191e024c047c3816f1e05003678680c91dfa019c06a80d10186025c04c8003001a3c1c78981711e0608844cd8f0f039205d4386911b03ce3e1c78241e7864a09820e4c06701aa012c72e8279223e3c120bac06701da012c72e80c30016091403d930102e905c60648efd1e1a012c72e827f03ce3c1419288b282df012c72e827f00ce03b40f1807e825b08ac7ad40f98b02157a00ac06701da0052064c0c30016135c0ad406783923c4407c8067092605c478b4067842e3c3407c812d03923c44038804b1cba019c0b78f0504f2002c1138efd038e073c77f8f17013a482c0648f1a842f03e40e482431e2103e678a812d03923c44038806702de3c14162804b1cba09e407c80c30016085c78382671e1e00fc20e82450e5214443868099001a172488d8f131e9a098424692ed1e1a0c9477e850702b5099e10b8f07013e3c5409681c91e2201c4033816f1e0a0b140258e5d01f2018c005839f04ce1ed404c8f13091a4bb40758f0d05c63c6c16f816f1e0a23c444e4267842e3c1c04f8f1503923c4403880670016099c13d840b25da03ac78682e305bd09ee033816f1e0a0b1407c804b1cba018c09681c91e221234789809904f2419c14f80e9042e3c1c6eb84df09d2312a10bcf15025a0724788806702de3c14162804b1cba09e407c8063012e085c3a793270f6a17243ba9137048a3c3c1cf82671e9a4fec7898f1b0c260a52133c04b1cba019c0b78f0504f2)) (q (ReplayFast.packedGroup 6 0x13d2013c0e10402228c37381e90d3e1c2c4e480270706183436d402780de01ac00c80270bca235a306c54d0b0a182e40187e1126a248a2fac0e10dce1a7c36d85ed8a9a16122f3c0e109fe113c01280190a0e051c19b8ed91146223443f85e7159222a22f4c6c7064d179e82988430fda06d40c69341285222422f2d2490d81177e3118bda86fb14ec94a40e186fa0cc407045b9800a2262209c47b07ed0df60aa841306fa14244bd44b38d6e20da060c0c100f9104e070851506650df620980e18bbe03841be85b911190df6283837c81c3177c1be80e1096613fc28383351146179c2a685e50d1e21fa2f2d0c9108241642f288a90e16224435b94788bcf19fc038806d09ea21fc25e90531122210c35b880a8bcb402443f45df82ba0df401280190b72051c27f8e6c8b7313e41bec5b9031604c40709497246a0df48e9920e86fb12cc91a80e1292e055427b84fd284a0df449745b981c2525c25981e902aa24bc91a837da0a621343d48fbb06fa08cc17585b88bab136444a418b80da01ac0c58b9f2b0116e6037806b10e9038628280e101be428c1b884b3214601c40378155125e26041aa86e90baa1ac434c8bc912e512ce25989550b72006401391f7049d16e62dc806f00d6109c45a44b3925612cc2dc806f21da22d22eac06f00da3152259c95b0dd216e425986b08b7325340c7c505031d16de10286de8b2b0174971458f868619e2120c3672ada09022c6c58d0b1e36d43038d288b1f18042fd8d248b1b2bcc59585f91661080e1018ef922ee41222bbc6750ce219dc2f88a712a99080e74a82031ddd0da6630825b1d71096634289172859064e12c8369032515ce22b88348abf4f2c966823089a7134c5a2451d813a4b920a4cd950aa2369a045c051043e157c045400f8a3a003c0a4456b8126026478f45698cfa19fc6bb456188f2115c250915b0155157e217821f0abe3c8a262c6790987131426180368abf014412785a71541150e23f84a68a83015c1274529812a463a0b7d05320b651aa045c16f0115144e5298ac5047208ec5a64511827a06ca279d03112da3fa2278d553162513be0f081d524422dda276c09705861ed2274c3dd234622c2270c6e72821114622883a32769135e33886750bd9128e2fc85991765127e2a88424893719f4489446d88da2fd43048abe890b165ca24447790061e940f690d70e8a1612237c5a1077911b62ff88ea88a311442e0446388c618143048caa88c7541c5704451a50e09242e3443787463192209c6a306651026284851287f319fc3408bdc87c3331c3118cc881e306fc0784203882a080a17bc47f196900c601882f6817316c405c427984f24c721eec48121b1081e210820687a311ec24f401182fe00421d5c0ef17090ea601c8bc2872b1acc9f2435980d6246a1a6c67f086d0cb62478b90864b437c41c42fb814215da17bc01d14990bd6acd846285cf1b8c11e42e58a7e49f2171c603164d0b7e1cf83a909b50b5e33d868118450b2e02d90da81e303c40f942b7923e4ffa025c2b700950a0e151885e842f01641d0846907d5081e01e828311a507460e886c70e5907f61e08c42818b19ec255885927ba1fcc10b851e802f005c06282d7187a2ad46e0401783fa30ac61f80170aa2308429f81fd18560b5c61e82cb187e005c2a892831841005e61f801703fa30ac2c282d717d230f2062c2d7187a03141a7801705c6081a062c0c5187e1a7c371801705ae30f40fe8c2b0f361b6c61b854d0d1a5282062c2d7187a07f461586c305960b9c16b8c3d002e07f4615914f2299005e00b8c3105ae30f4a5b81fd018a305400b8c3105ae30f417a83b107820b9460340c585c62f940fe8c2b03da27c200bc2df0fda1f841718be503fa30ac0f68a4303d20b5c27e8c1505f630dc17b884d0f520c94371869f065a2fdc0628c21095608649af83b1077204c460392d91692005c2a686db069e52ac56040178a3e10cc00b432d83fa30ac1718be503da141c521432583fa30ac1718be503da290c16b82f885f707f461582e317ca07b452182d7156a0be6283811a85bf0b5c61e884305ee30dc55a82de85ef0b5c61e868d21910bd6a0c86aa85af1ba40fe8c2b05ea301c16b849d0a0a2fda16bcf59182a07f461582f5180e1a0c1718be51ea63084255850517ee0ee426587e11006142416b858885eb1a0c83642e78aa24a5c61042e5a03a0292042c0850162043a165c54d187e1a2c1658a430a1230f41728be5187e513442342e58596290c61f86f10a120b92165c2cb05c72cfc17142e5987a53441c442e383fa0292165c1fd18562f9461f82e30596200482c8d4f0d910b8e5f281fd185607b4a3f8c3c859707b42c242a189564d7c29081310cc5081e9f08be483fb0a840fe891d1242161a0fec6ef03fa14b460a41fd987e07f460384ff17ee14041658c3c83fb1bbc2808c3d03fa14b417141fd85420b342a1891d1242081c0fe87a719450b8e61f8c1509fe2fdc351811b1862180c1df914d10861f8410c83cb18410b7e9498c3e85af07b452142d18d0e1502166c6ef0a861652165cbe3023630c2150c6ef0c82140461e854d0c4215ac1c48c3e81931bc4064427195a209c41a2429d838a070c43042958cfa19fc682428f80ba33aa143c10d0419058e7d38f8502c63ab2120c3670482529a142c76d050d) (q (ReplayFast.packedGroup 6 0x183e3798209072518366678c5684870c3c12140c58dc614b4062460b8dc614b22fac5ff1a4117ce406881f10d1053e097814f006d15e62bc80ea8be317c42f9845708aa3cc22f9d01508b63cca2f8cf35204a116480b45eda9ea4db4119813125b2501496545e983c213d228ecb6913c90a5618480e283270d9cab686e729e2038e1738192818b03145f68d05052a01bc41b90b915d208eca7a8c50818b038c06283218d0646fa071c0c52b36147403780e304ca14241908a5a8a3b566c5f98d1109560a540378ab51a42348c2d088532a76315a071cbeb17de038c00b401980321472262c0190989090600c824084b3006412c42cb80320b2a228c01908a113c600c84f0886f006421b40cb8032032a2d6c0190b59179e00c8656832700640c9400b8032002a2f2c0191335013e00c804e8523006414845d1803232c22d1c0190de9162600c9286862300641884587803250b22b3c01918d1158e00c94cc8abf00643d3452b80321e7228fc019105d130600c84c083f300640fc414180320502288c01916a9133600c85a285f7006417d44c38032554a257c0192add12b600c929e88bb00649da444f80324f1221ac01923410ef600c93128717006482143898032467219ac01924ad09f600c920a8317006485a40eb803203aa01bc019006d055600c905081a3006482b40c5818a02cc03893dd2b36345a062c155018a02ce00c869f05560b9c371906d2b36152c335845d06a203ac05980d121c5031614a818b2b3601bc13e8837108a414c5e28c4f018a314a13ec6c50669062e68d8cf917e6566c68880c580de4fbca8780c50a9a3fe462c41558a02140c0c58545270e055413e8563071229a452d838b14c90e260c5838917f2345c09a84ab0779055613e815501710ef614a806f00e250ea13ec01904f90e26037956717ea1a34a84418b9a4a062c1aed56717e50cd69ee8d0e8643299c0718a5e85430f0452d427d8ace161a13bd3350ca651e20c5c50314c50556371906d017a238400294c320e9053634e85ee829718142fb8aee828f10ec2af40e388760f0425582190fca1f7c41287eb0462277428f40e1a9b25102037c6b50d6601bc69740df8ba2159203bc6770ac901c668583211a4901beacd86b70d6a3452036c1990a2101ae00c8fd324f60a642614027870614aa012c019017a4b2c17f83070a964b640dc851d0c5e238200cc077004e1414013898b0a9a01b4070806f00d6009400c833500e24e941978155246a28a4ac084fb1f5225bc4b18293028e08ec09a83871cde09f47b04071804e262c2a6959100db038c06f8233004e01c4036850109f61a6c4c5854d09ea12a40aa888312c624bc47d813502ce4d64a3b40e38a0a009a06fc509004d01de280802680eb0e641e34027804e01d42838a2880eb01d401388cd115a21dc27c9567117901d60138a2880c31bcc8934027804e525c03b844f00c2009c03a815d01c2009400c8337028e08240c5407780c2009c03a815d0afe145a03ac65b01c1018601395810a0601d403b802702aa24bc227920f02aa0384038806d20a6018419a80df0bca13d425484bd12d24d0c46a898081bf0384227820120a6210c3f687e10d1e05542a690a701be1c2c4b484ab04320a8428f854b08aa258206fc0e10402038c06f857d030250a2030d05310821e54424881910861f84347920f02aa21c4038806d00c2052c9af84cd12d212a432e8661095e12b43858981029a1534853947f108e0e2423f80ff06b60d7413b910922620fdc7c5414d8d1e0554038806f00da13d4350897304b617fc1de85e91fcd052e07081310402062a03bc02709fa560203ad581004f141c19b8026805310ec00b402789fe0cd401386bf0d7a113c071806f00da01ac0308029004a00642f3815d09f2051c76c81a323d2152c29f84490b12251449189ab1322272409a8e731ece3d247b6807700ea095c12a814b029a10d22c4c15d01c600a42248019004a13e40a38ed903d217b448288f91202162448445ed82ba038c014844900da006401284f9028e3b640f480e100e217b4829884310961e2c3f08809280e16142a684f50952059c59f88de8bdb3b640f48939127604d49468f6d1ea2146c2c245e789fe009c35f86bd01c2038c01484f90a0e21ec44688a30a9614fc444844911221adc25585e707220d3c43f905313ae21042cb879508e63eb47ab45e79122113c0f491e910fe1626829884310961f84404821926fe1622013c4f9004d09f613e807100de3d7c2f985f11ee11796038806d1f45009e27f844f01c2179c0f480270bca0d9c9a189450a9a51fc346879b127d17960f4844f0bca15344a28c3b129517960f4844f252e25144a5893b0d161544a3f40278bca03842f3820103d213fc2278027114622a434793b928fd009e2f285e703d213fc22780e1004e1a3c829884b101217b4a3f854d252e4d0c4e786a9125117b607089b306ce17d2013c0e1040226ac5028337004d179607085e7040207a427f844f0c1a17944d585ed252e272430592be8bdb1a4c36180e1089e038c06f854d0afa19340ce834f23be0d1a2f2c4ff0bce414c42588090bca07a42f6844e8bcb13fc22785e703d20384100860d20a6212c40492bf10861f84038806d252e26542f284a9099a04d4484460d8d26228ca3f854d0aa24a5c44845e5866a) (ReplayFast.packedGroup 6 0x35bc68489b11a75159e00f868f0d4a210c3c5855314e6136c2b38d7505e22c322b3c01f0d1e1a94421878b10821e54305856706c20bc41aa8dba8acf0f7c59b4553803e1a3c35288430f16136c572855316de158ea0380168aa7136c4ac801f0d1e1a94421878b0d46154c67084bb002e29cc664455389b62b9400f868f0d4a210c3c5801705e308eca7a42898d5621343d488490ede0bc48b18237051205945b945438a9651b416544db803e136a2a0c67b10150d8634794f506c209cc2394525a10602ea288c145027e16220b9d397053e05cc1d1826c82e716c420685c71f8e3fa48fc8ed502e640b225dc5490a5a0b2c04184510746162c12484bb027e0c5c09744ffa03a144447044db8d6a460226bca9d061608e459e44b9945e29cc5cd44af8af615e2235cd7514e62a32114c233076208a21bdc5a106f5052e0a5858c820304042a1428381de0a0a07cc47d01f107d607f81f482a303dc0a842e381ae0b8a018c0330061113e0628d2687a716a41e94405812a15aa201c67b0ad101fe25c807e88031ad493643918d6626920f7c6eb03dd0d361dc834c801b071400640f9838a03e21bdc6812a7507d60e281f4864755b44c242e381ba159a140d56d0ac509a600f8c930a1a2d7a114d107064611aa0e4d19100ba0fba0b7c3bf077629b2035c53f28524ae40f480b70b0a1534035411f88da154c57b408387b6171a00fc1c909f213fc0e48023167e020c22883a3003a00cc00f80e901ce0b9c1b8851e803f072427f802301061144342801f0066007444c8199062e12bc1a58907023e1b8c1a886c4823f2cfc011863d0ef22c4c15686450d7a075c2e881b68107007c35184ff167e0ccc2fb808305d6001417f811f01ce0b9c1b88525072217d444c82e3219221343d4816f06aa52f45578605179d05be0b7900e823f007c041802309fe0e240ab801f09fe020c002889905c6008c1c4819505d62cfc2fb85250bea1de420190c90d7a21343d4811f06920d3c0b7c37b0b02211a08fc2eb056654740db408389fe192432286e302de101200fc4ff0392007c1d1808304d211b2041c1c909fe0e8c32286350501016e02d81b2803f13fc04181c9003e18cc01180d10711020e00f86350c6613fc0e480d1004603ac05882bf22e6020c02f844e803f13fc0e4864505fe047c27f86410d7a19140e48023071208a426b85ef0802008c1b281950566007c1c581b68453191401184ff07120bfc4fb911f04520d92201c2e30a4a17d43548551030e136c3578402880b46bc56690a90a81100e26d8b1481a3101428380d08503447c236411f8806447c2d7811e82df2cfc17385250bea4324420905910861fb42fb903f0c92191435e8621092205bc14092410b25007e011801f09ae0d1a00fc9f704d2007c2b140d181a215de335857681a31a845c683650532034427a81e116d20d1a0abc36f02ad17f625593608bef198c2fb860515c50b8e5b282e289ff029427f81c883a3122c0e845db80b600da2c9c5930c0a325c6408c8b0bb650c428d93408b272b5c47785da88db1a849d4444f880a10c21c8c6b30d6a51f42f34281980631d2097c1990a3e06e41a581b5025e02c42c9838527f2113a0e4c28103921a8c2a48390850317f40e4846d0502341a1c8c2cb02950a060e486a307220b2c29f86cb0bfe01bc0e4828115e22bac2d084ab13ad1b2e03793ef18b1064e18281928bfb1a8c2fe854505960e422fec1c91a0e072435183910d0a046c371915d20da14fc2fe86090d962cbc57e85a5162d0e460e4814a8597457408d4281958e17fc62c41c985021a1c44c82810dee1bf40e4854900460e8c165858b028107261c880c50392118e345806f28f10e461c886fd156a1724231460392ce3dd476e841b1dd5118e30186090dea118c36e81c88dfb2cfc37bc0a505a20a0213bc65904ed1b563c487952141196632c84ca85030a041c8c6a3156a046a140cab505010d763478390850307241ae85c90daa2cfc2319293108621343c587a90dea0d5436e860917e653d414083768dbb4a4c4209059201205bc2458355109a1ea43ca88430f162af446194f511b211cc8ab837703821b7237acacf0c12315a36ac6b30c0618145598ac715d22bc4949859b1082275c82c84ab15d64a5c2a68b3f2012118a1c8c30f26f90d760e483912526210c3c580b906ba1b5455e8b0914e6286236acac70c062b3a1c8c503014906060be81810721015e02b805b03750b2e00e83e50daa162c34280230b8219cc33682ca8dbf07942be445d88ba16242e046db933e02ea36ac0230b8e170c1f285888c7f023431f85c687a70f4c2e044ad8b8e0f4c25646cb8c1217f459046c7887653ba362c0230d630e2432446af8bfe3642354c6a9214e2d92354d0a705c5198e66f85ff15c117d62fa866285c70b8c58f44db8bee18145b285f509b62c5a34ec4b509e9198e59685ff1b6d17d62fb860516650b8e2ff8da2830f12f40c3414b85c6052c17185f515d912a6254877c8caf1f2c55c408583f203ac1c480848c9b1aec32445418572150415d41c9839218243264651800a2dda326c60316590d76302860914c60d7468244db8d16154485342cb8596136a201c633080617ba31dc6b321cd179e35986b51b7512fe25f85e68c5f02dc1f5461f82be2f4230ac0bd0a9606da309d2bf1a35))))) (q (q (q (ReplayFast.packedGroup 6 0x26424087b486170e141858be1046e2db22e2d3fb0c8116f60ce8f530b6b19ac1a543e58cfe20f212cc4b507aa0f9412c44878d023d2a23cc47908aa215a13fc40f04fd10f639c9117090e10f4398458d837616340dc43ed803a0fb22bcd1c70af2023a2cfc06300d23b3a2cecc63146116567f084871fcd0a6614c954887b70f6c288c5110b81164e19a82be8b1b074c14344a98866153425442678d0221643f382671a3a3e622a1c44f0aa234420f1c4ab03c514ee11d8b3089af2ce42fd8dc2899f08fc13344c984763fc211cc6570f9608e45a143938726282c11d8a22897f15240a28595043512be1df8bfc82834a240a044739abe0f046c24393847e2e0a1c2c5b109ad0dae14c90a886571b8c358432981ca039c31e42578092015a065c1990695012600f80488193032c2a140498092152c12b832901920e141c193b7259641b41a0822103ce4922064c3290402095c351833701910ca60248257017a152c0db830506a60d049db4257814a082402482cd017202f41a981232561095601a93ec83fb304c5be800a81c32da40ad8317068d01262d8804903260daa024c65b0de21a8c1c9830504160e3c119834f0092163407040498b621a2c8a6883310c2210c420848b101e1e2c3ca93670b26005c25f830f08e651dc8a190650b7a0cac194825704aa0124089859d0c5a20ac37d89a903fa26321c9c5b106d7093410543678782133a150c4af2685038660c80e1181505be0b782a080d714ec03542d98d6a1b1a0a7c07f029d074616a81d0848303fc16c404b993a012a105c59f0dce1a8c105830522d61b441c7836b0abe4ac2105c0a50992167a0c5c3672ada1b9c34f82e701c6055c120818b066e082c1c9459f803e196c2da859f0b8a16362c6823b0b962aa46ae45cb84762aa40708d828b8b05542f391808b6b56842cf45af8d663c922cfc3df02aa30d45628c0b0c0a038432d8c188b272bfc0708b0c8b1b2c440708b02871f0e4c9aa838e848708ec121458b9c5638dc13a8dd28adb0ee42b6456181ea15822b6c67b0ada210c352864f2b5115b63f0856c8a2319cc288821a880f11ac01b8677080e13d20aacb19167e015a097c4c30a92055401b84d9025d16166078c0117e20ee45d3457b81764e4a2b8c571268515e608582be8aef1a842c3456d8cb2202a2b5c1dd071219122b4d51906fe0d122b3c01f0d55158e6a98d95087636e22a9c5f326cd12fe00f8c9318f203846354071897e01c22a7c67d23a1150e24886d689630f042584189807a062229cc67d18fd14c65b48b130a3f07841a344db971a069c58944c58c424f0a1b2c34506ca0dc2150ca5d0542298a074c0e92949113601080350142131422644c18d6648ea25fc4bf1aee0ee41df8d52897f0eec1df8d3c897b14e4aa885e0846308c47c88616897719c433b81e50bd112e6203857688d72e5c25f803687db00cc1f6436186c23ab220bc9330e5203bc79a43c5878a17342e79022878b3f842e58fea86c33f8420b8fe485f701741f642038c06080a13bc27705f6108420d8ecc85f73b5420e901a851319f42cf4277a05a3b4420f901684d319fc41e8813077e16d432e933482e714fc939406b896e0d841d0853680af01ac26d86a304ee31ac036806b09b605cc27e8c791286007c00b826923a6015c235813121ca1984887802484ef01ac26d817309fa31e400f86a301c2324c25c8c5b02360ee455a8c9921c2210c3f082192b363212035c2772aca01ac1e28017003e1a3c35288430f1602e42a9427780d60292125c65d099d01ae1e2868f003e092c3528843109a1e2c3d4806b0bda005a035c4bb078a1a3c00f86a510861e2c1448277002e263c34793ef00d61adc9d8427782e613f434782fb0d1e007c35288430fc20f140b9801727de09dc1dc850700dd0bee00f86a72b26566c2b6406b803e1a944258809297a2d4c3bd806b1b61092e1e2817309fa3324347801f0d4a0bec65d80bd23fe12ac1258cd485f71a3c1e286a3003e05cc27e8cc90d4a210c3f081fd19c2141c65682cb077214fc10c8cd485eb02ec25e85308557013475642298b364c341149366849712f42b282fb05e901b62a5824b0595015e05e854b0d3e46fc17382ab02ae001424281f9276e015c036822109fd12ee28181728973141c0b943ff8d6a1a9a1a1c2e702ae1a7c15584850492091c342838903f203ac26080b10b520ffc0d98343057512169a98389231603aa129c4510595092e8ea82530b5649942a1824a88d702f4a444361896e2ab44404289a872005a0b9c01f09b605cc5698c4d149e0d845af8289002d0d8626d8173149e005c1b0956718f10d8626d817312861a8c25d84db02e62b4c6088c9282e7136c00f868f0d4a210c3c58173143a0d842b18a2e86c3136c0b98a57143a007c34786a510821e54421878b0972005c53c88a1003e1a3c352884b101221043ca88430f1653d49b6836105e211ac119813106aa1a1454b8381151201ac54186b7095647ac24289d68973228400f8549002e53d49b6836105e208cc098834f151a17145cc83e50a3e0a64140417382e6007c34786a510861e2c26d801714e6153c25c94071619153e0b9854e8aa72ca4a038bb482e7136c00b8553003e1a3c352884d0f52212c40488430f16136c35185ed29ea29cc119856706724d4cab281730976) (ReplayFast.packedGroup 6 0x6267f280d708a6116c7b28fde824f024c0348fe50836090407c8fe508fa106c0938ead02163f5c1618fd509be1f5c3ea91310e3606244588fe283133f9407680d502a621cc7dc9269053e02b20a9c45308b623141d08fde824f07147f2847d083603b406b81270fae1fe4250845308ae116c7f18fdf02a64fd2093c07303d2106c7f29131226e0eac0ae816302ca3d9c09083d1020317547ef40f99fd604047eb810d1f4e01a420d8fe5024e21543eb87d303121fdc31580f88313106c898875c824f3e9c0498fe508360902080c09300d23f9423e841b01da034c164810104821f5c3e98fa7226e1f0c2948109039e3e6c7568f85075604a40fb40b580063f847f380b51fce3f8c1ce81051f4e07140838fd700d23f9423e841b01da049c7ea83f509d9049e7f1810702063f9406a812703120ad493441899d5a235c0c48fb8824f0e747f2847d08363d1205ac1071fae3f9423e841b01da02d43868717222e1f7409384a102020e5c22988c51fd502d67f2847d083603b405a84a6824f106c7f2847d07ed02d60828fa700d23f9423e841b0fae1f4c89880b51dea003205ac1071fae040c7568fe501ae38c416382c91fba3fac05a844b27be0e5c226883b0da617240ee40b5820e3f5c1618fd505923fac0818ead016a3f92001cfe51fce11f400182071fc60e9c0938f270206041c7568fd705920b0c26f8feb1faa1f5c4629137016b02d4234926b1fbe235c12241279fce3f9423e81270e461f7426f41279fce000c1038fe3074e033c0ef8ead021604247eb8fa705920b0c7f58fd5118a114c84988730e8214f47dc8f67024e08842ed41df840e3f8c7f2847d064a3f5c08681de864b0e9c20d82c909be3fac3eb88c5226e114c1d482ed1069077e1038fe3018e3f9423e841b01da0c9438687170fee1f740ef432580e6106c19242079fca11f420d850b0fae1f5489b871b040e3f5c083810d02163c9c756832586a20eaa103c41b1fca38c416382c905863f747f58fd5040e3c9c22b88731f7208845b58fdf00be09e4756810908560c947d3442b81ae033c1cf842b006e102c84885dd104509e613c83a8840f3f547f281031d5a3fa41038fb9056a4262285c41b1fca03b425084571e4e041c45f8fd680073f947f3847d090a3c9c081810509be3ab47d38fe5083603b41a880630fae1f4c89b800d000601f226fc41b1fca03b425344859fca3f9c23e841b01da024c2758f8500ca073c24244899d5a00e40318fd701263f9423e841b01da115c2b084a105461f4c7ea852900ce3e6c1a08fdc890b1f0c06687d30a32128422984570909106e2068fe501ae38c420a8fe90842106c7568fdf0216040c084839f09c63f5c7938fa7081613ac26f8fe70b0207147c2806509120b1c16482c31fba3fac7ea833d0bc512267f2847d012603b47d780cd08a6115c28c8485a0de3f8a20acfe51fc210547f4441f9fbe107c7f44459a4d63f521f8c4e702c50d46275816286870d047ea43258e823d9a18ccfa71d5a058c0b291dd1ecd09466fd86c0827b0a7c052406d8a964b240364133895644ea042c1330d7a09440528dbf010a370c3598dab13f604f46ab83191afa19fc42987eb064a36d41658451006257146cc43259b7e04f46ab83191afa336c29d8c38863336fc09e8d57010a370c35989fb063a36d433e88e910a621943f5831923fa0a2c6df8d57063202146e183431b3214cc819834f0a9a0c921a1c2511b56180c414929c863310cc21d88071b3104f612880a500da36d433e8085187212246e186b30d721e4c40587a519d217b464d413384a236fc0428dc30a5a35f409980a5000a1932099c2511b5619fc8368f531aae4d146cc408584a236ac4fd86e3187214b46be80851b6a1a14a1f8f531aae366435b8dbf014a16941328d291526114409e8342810b0c641a882510dc614b46be8c390d0227ec6df80a50d6a099441e8a9310260fc4332800502660a4406b8085090a34a4119921e87e336fc371852d1afa30e434086b5106e1f8c8368f531d0e08646cc43198dc614b46be866b20da3a1c7a993dd1b31094661c831907e209446cc43f1869e122467487d10cee326c1f883551b850c661288d990a8a122467485b925522eec6da823f06321ad46df43198d02465c35c81e90f263e5ca1442518d021adc22c8d572aca36d435c88370f2620442dc82510632197c2dd8e870776142c69444598dde16e422c460588a2046a301cd570aa230e43408dbf20d6194c38145338a7e12246e18ce901be1f440ce84330cee19d464d8349187214cc1aa8693051615346df90d1188a219411988210b86497c6da45b98b7240fa244cb3f091117de14b82ba863b15241ed82ca84970c74a6a87910b761f9c125448998722eec64d84891b6a1b3c0528681079612cc6cc4489814a1514379927288b350fc05c8db488931acc9e9439b8a5e267208ac041022a02540348489059246a4393874d0e360644054851908a61122108c39b08b2084467280a882472adc09145f584fa026c09145f3849a38ac2f4caab0bd22d6c9288b4a8bdf2d1c54c45e996562d6c5db44b9805e12e423545e18d7239d435345d9899a06742db45d18d260c9c3cc88308b9f0c3c1aa85d8863704d423b878b0fc20c6c33081668b9b19f43408bf2848f092412380368b9703dc040438580d2)) (q (ReplayFast.packedGroup 6 0x34022842d1fc100360ae800c808b116c0228399079207743d6405582ba0152021c47f08fa3fac2958fe68007057400080031d5a010c7c2815f22d23d9a02ac0012231010e7f4815d00063ab47f284eb23f2139c7f08fdf1fce104412f83d0801f471c793400d8002023a001c1e900e6058c275800300e607a40b1800f0a3e01cc0f4800c801f01cc0f483f10b2a05947b3816302ba06947938fe1024217540078fdf24121ecc38d8b6b1fc9003e09085d500e613ac9d7400380063c9c03981e907e205947b38163024203dc0ae8b6902023e6c01c8fe7042202ec7f1400380e607a41f88fe7038a05947b38163024203dc031800d03c2076c7cd84eb0b2a3f8404a8fdd00aa026c71881b1000608b401b839706c20fdc89887b5058e0b547eb92151fd5000e7f08fd522162374009913106c20fda000c0011e4e041c7eb800f1fce000c7d38fe50b0211f420d804305e61d6a021c0011e4e040c0078fe700063e9c0e28fe50b0203b406981f3001b057418c4001801e3f9c0018fa7038a3f942c0847d083603b404980ab09421f543e987d90e361d640fa81f3015205740008043007200347dc8ead236e3f5c17780ac81573f9422d8fdf018e3f9406b845308ae4fd47f14003801e3f9c06b80d301aa0cd40868f271fae000c7b380b50e9602ac08a8f9b0396469a055c0b50e3a034c06a80d7066a3c9c0848ead0072031c7f280ed247215cc0558fdf1fc6114c9fa40b580063d9c06980d501ae0cd479381091d5a003c7f3841b226244dc1d581611f0a13ac7f080b5116203e2001c109021a003c7f3819f1f36072c18f800301a6035406b83351e4e024c0848ead007204347eb8fe5001e3f9c23e841b082e0b1c16181531fb9031e28c8fe5001e3f9c23e841b01da0494793812b1f4e04240868ead1fae031c05a8fe1031213ac7c281df173a070c7cd41df8072018c049874b0e9a44dc38f91a907520bb405341c3821a3f5c0848ead083604540cf883f02c23d9a0c4c00f016a3f847f381cf029f13ac7c240c782563e9c0868109024a3c9c0078fe7029e031c24284891fc203e607c8fe2829f03b47f2841b001e3f9c23e855d0ff61f64253412b824a3c9c7f2800f1fce11f4001841b01da034c0f48581038a04ac7c2814f1fbe15743fc87ff0e7a1d6c56f81f31ece049c0b1414f88b62e045b541259fca003c7f3847d000603b406981051f4e1604092812b825607140ad855d02ba1ffc3ad81f2824b3f940078fe7020a3e9c2c0810301da3e140b1826f0eae44dc0924127885e05fc9e74115800619d433886771c620a8c093400f9fca003c7ef8189022a3ab463e870d222e0f440a74189831204560a7800f1fbe040c79380451fca116c1e887b30e3604520c4c4e7001e3f7c7f284e31fc2035c06980d502c60cd4793845b04fd003e7f2800f08f6053e2718fe0824f163c7ea41259d5a106c1d585cb1e4e041c18f400f80063f9409384e309ce3f847c28125001e3ab45b1908b029d003e0928fe10006106c076810b02123f5c7d381c1001e0b0c0a9c33d1fa904960ae91f902ba000c75681611ece04942ea414fa3b60cfc7cd41279fba033c06b80d5029e3e9c1de8fd7058e049c79381091d5a00e403180930006106c07684e309ce3f847c281cd001e1cbc39481610f76235c7b388b1044604942f28fe2829f3f7420d80ed0386053c756810b1fae0b1c27184e71fc23e14007815d23f1053e0918fe4824f3f9408181051d5a3e9c091c4e303be3f8208ac1031e4e03b405440038006049c7f081f71e4e062408a8fdf021619140348fe508f6116c0a78fdd083603b40918eb50afe0c94250414f82123e9c0858fd70126106c7f280ed058e070c39241239fca116c23d8069083614640918f9b0a5e13a47f14123808a3f9422d81091f4e042c7eb8701058e048c7ee4115831204247d3810b1fae07dc7938fe5024e3f8400180ed01ae014c217814f08a6115c7f183a107360fa47cd84d9037e3d9c08a81531fd5053e0c4810b1fae07dc7938fe5024e3f8423d841b01da053c7dc853510e5053e0c480030836035c06980cf1c6210bc02984e509ce1374112919106b219e42df80c5240a0fac14784f71492053a0c4c1f71e4e3f940938fe108f6000c06b80d5019e3ab41208fa7077a3f5c122818884ff3f94076827f064b1f5c89883d0854f44dc13c424588a6000c0fb8f271fca115c7f1845b122a3f7a120cead03be3f92103cf9b171e3f8a0fbcfe50006049c7f081031d5a04147d381df89ce05447c241dda22e0f42093c4e300073f9406b80d301aa3f9c23e80030b023e9c0848335021a3ab47938fd7024e062620d8fe501da4bc413c4127800602d47f080d301aa035c7f28fe70b023e9c19a8f2708a6115ca5a8fe2816b034c06a80d71fca3f9c2c08fa7066a3c9c0938fe30312034c06a80d71fca16047d383351e4e04347eb80b501a6035406b8fe50b023e9c19a8f2702123ab423e841b01da14d441a41279fca16047d3810d1fae034c06a80d7066a3c9c0848ead0836049c3e48572824f035405ac29f054e0a8c7dc92691fa9000e7f28fe708fa106c0018fe1016a3c9c0938fa7021204347568fd7007203e47f1845709121584176914881f304247568039021a3f5c07c8fe508fa106c0768189094245243ea88d70e3620d414f82a308b1) (q (ReplayFast.packedGroup 6 0x9c007400b80160044793402b89c6004c7f340279fca03d40068f670082009c01c8fe100563f7c83c91f900223e9c0bb8fe31f0a115c56f924b015100ae23d802a807303d40068f670082000c21684e309d63f9c7c2801302261cec38d873316d602a409d8fdf08a6131c02991f48057116c2078044804f3f940068f670082000c756903d1fbe009c01c845700223f8a013cfe500063ab481e8fdf01ea0d8403a84e31fc63f9c97e871d0e7a004e0068f67000613ac039400b88d252d4234800b258e07f427d84d50595002e7f0805908d2000499683a1001a3d9c001840d085e13e47568fe51fd20fbc01d80fb08f60e8c03e800900161c343eb8111222e023c0158f8509ce066a008c3a10142000c0008093004e1034214842f1fc23ab42cf8fe51fd203ec1d5847b00121c343eb911707ee0fec00983c5011e12447c284e71fce00447d3804f2361009e1d0800d1ece000c013807509c613ac7f38f85039e1da439d908b0e361c4c1d58ead00a641e48fc8fa709fa3b5c3a040279fca019c756802709fa47e2033c0f501023f8423d800d1ece01041d0800316c601f43a6870d0e1e1c5c88b871b0fba0fdc009808f1f0a139c7f380111f4e019c7cd81cb27e602a428c845325a100462c0801080cf0e847f0808101ea000c0068f67008201f438b87dd08f61c3488b83f70026023c7c281db09ce3f9c034809301420004053849101d6013e02782c100ce3f72053cfe108f6000c0068f67008203d403e870d222e0fec1e28fe8811f000c5b1908b08f6476c3988f9b1fce464c1cd4027a58e3c9c04083a11fc211ec000805301120fa4229800d1ece000c83c81771f4e3e143a081c1004e1c62040c3a1001a3d9c206836100a60adc83c91f909fa0fa47938fa702ee114c3a081191f0901d62718fe700ea52d4206848d0002114c2348fe51e4e03d423e80811f0a00b40534081812600347b380030002044c0e791090ed20b0439d80190e361d047d3407589c60e84246931e80e723047c2405588a6115c1f480591e4d012e2168185011d00fe63e918308f1003671888990019004607780030756004438987351fcd00e61d580ef242d009e88b873907ee004c894401181fe000c01c83ab0e1e1c4c38d875901524bf40788453040d00360068507002100267f483f31d5a000c8989137075601f40408f2700120c7c213883b078a0b7402540119fca00040138011000600fc7ef8c7d0e261d647d380ff207a3c9c0d28f9b037e07cc2c081231fcd00fe7d3803f00aa3e1201fc00d08523f8421781511d59009e7f2800d081a009c7ef842f08523f9475680fb1fc2000c0d5819f1e4e3e6c01c83ab0e1a1c3c3a3871b01524bf42298fe30baa01540888f85038e10f40c88b8b1fcd009e013817b1d59009e00181ab004d00367b5800c804f40f4793400d804e3f7c00680030a2e41dc0bf8fa71d5a03dc01f807500fa1c5c3ee80731fc901d6006851702fe3ab4013841e80e7048c42a8fe680cb0c3c36a936c804f009c7f081271d5a01940be816d1f4e01cc7c24065801a22540908f85001a0fb40138fe100ca145c83b817f1f4e3ab4039c1511fc9019600180011c62142434d87c110463ab42df8fe9084e10645074027801a01748e6839f00da0fa2006c4f9001900468b48eac801b3f9400884fb09fa0032008c4fd1fca13647ef8011098e000c0008a610f823ab401f8c7d0e1a1c3c39c87af00ea0f1c1e68fe1002616c406284e314d613ac7f3855722523e12008c001081e10747f080111d59003626c8fdf0262000c22d8f2727fe3ab420e8a3513fa29a2001cfe5004e3f8423d800d00063e9c0ae8001035606840d78f671f360194756836102c200ec7c281d500e6083405581cb09ce3f9a055cead012a38c444d922d1fba3f5c163831f126501ce00680031f4e06bc71891e480cb4494006402b9fc222c41fd8fe302ea0f12013c00d02ba471c00680031f4e009c0d58f66804f3ab40b0814e801b0574718800d1fbe00ac7c2802701ce02b475681611ece1364032839f08520bec848840b0b4e208c2ea40659e4e000c7d3802703b23f9c056802b1f0a3ab40b08f6703ae3f74039806501ea024c7188fe9015606b490a40ad801a3f7c0ae8001030502ae7f583c503a1009e0068fdf00e600ac7c280031f4e057471891f91d5a05847b38027246e0a1a013c07300063e9c1c6802b1f0a38c40ae800d1fbe47e475681611ece009c8bc402b89d63c9c0018fa703aa05748ee8f67008201cc0ad801d00023f840158fe3191e103404483608057000c7d381d502ba000407081d502b600ac16d83830716412c074869f0dca0322039c00102ba00347ef818301563e1403980a789d60d82039cf27000205740068fdf03063ab401c8fd700e63ee446b91b522ce234a039cf27000205740068fdf03063ab401c8fd701ea017c13c870f0e360a0c03980a681573c9c000815d001a3f7c0c18ead00723f5c07a81611ece01747f4831f0842234c387871b236a0a0c0538fb900e73f5414f916e80ab04842ea404581ea14d4054400d82ba0004006840d083a023c756400d9e4e000c7d3815d1c62003402280272ad901160018fa70086116c07a853516d500360068ead1fae3c9c153845b0e3a1f5c41a887305ee0a7c1518fb908b23faa006cf2700aa01447dc8fe90b66) (ReplayFast.packedGroup 6 0xfc52380870087095c5228a35141a181c02140878a0a291434586b30d4e007c52240838b62020651f8257148a020427d8a38810328fc12b8a45146e140451f8081010628d2040c2570101020e51e8083093e28ea041c2571a722912040c505148901f6266805680ef4c0ca73407594be299c21d8a5a80e72d642e1405395aa2b9c1aa8b38809f014c377804f014901561e284f280a7013c029805480d32cec5578a9b047e2b3a033c513165a2ee411b8c34801b0e4c00640638d8219ac1a24055833a16d41b640538a7a014c02780550d8219aca9a829b01762e341d940558a5e02ea029c53d0d8219a42b2404f809e02f4749404f85ea110c29780a10a7a01b405e861503b20e2496581e722e5013603b834a80970aec1a081b6808f0a5c1b18348808b18842a94043a592151c29e8a39026628ea01fc03f0dc61922020c25b000100fe01f8057148a05a401fc87d052900ee1738388807302dc15d40118026004200cc08d0af100466398b07002235ac00c8ab51ae6303c013c23b072900660088d6b18e6303c5838d6d0bf608ec4d38d6e8023009c1198019002200ae37486990811009e00886e918e64e5c5a78c6104c6000200cccc31ada2c1c0088c730d2a2d3c00c8c0f061e53d43c7878910321e541938707069e35cc7f986210a2a340c6b7860108dd00666398f23169e0cc40004013827a2cfc5ca4011802600446b5401382aa35c2008c2571ae1003e3108400801b28b451f82371431002e00585c30b5619d49cb800304da109c149800d060a15a2006c0030016170c2d5939704da063c213400b8a0a05540418b0f166a1ad456182670a0e287a001c003085e171a001c50501160144236800b0006036c06e8baf0c7a4d449a3916b00460284199805720522734501843b1325000e00180510d0a162421b836c8017000c028800b0b1210dc22e803504421914320810b0de24bcc140400b80a2033c2839118800710bc001400997924042001c5070116000c019846d00a214148e3911923c6035c5b082270896402c8e38057010a00442f88b0104b631b2001c5070a0a0cda000c001081a0044756800f00163f8c00184291fca3f7c07d8c7d0e2e1f74464400180123f9c0008fdf00223ab400780030026422c3898c7d1fc90026271800e80033f94007814f000600447568fe9084200347b3803b01f601f43868739226e008c007839f00123e9c000876923b6073c7cd8fe70926290401580188023003c0048fa70002012a007c41500123e9c0138f271fca003c01c80fb002100e60058fe31fc222c43dd871700123e9c0138f27001e00347b38003154e00460438eac801f003c0068f671f0a044c0058fe31fc20e74240806900123e9c04c80390e761f1438d83dd087e00447f3851b1f3606847938041015203cc05786f91fae0a7c107828d2a323f52008cf85001e00e439d871b0022010c01f8f9a808700247d3800d1ece02740d0852b1e4e3f5c02080f3015100fe001904080233f840058fe3073a12047c2800f007e0ff401c873b0f8a10fc2d083dd11621034008800d1ece044c0348099000238bc7198feb0ba646b47dc80470df2085402191ab1f35010e034800b1fc602640068f6702260e7402386f9001a3d9c02387330e3600247d38003034204e47938235015d00e60058fe31fc23e14007803f116210341ce8481002200347b3811300d2026400180010e62476c6468fe71f363f748d68fb9008e00e421f87c70df6084c1a140398002027413e800b007100fe0068f670226002c7f1839d0902000c00087b30f6e1f14845843f0e62476c6468fe71f363f7404e827d00730d049d640119f0a3f840058fe3001a3d9c0018ead00760d8400888b0801f3e140078fe480231edc3dd908b0e2e03043b4400f88a6002c7f180091f4e000422b84551e4e3f7c99681a11f36003c07d90791d59003e0e3800d1ece044c7f080091f4e002c7f1800f0e761cf43a4838503220b0428d8fe703b20cd424b8feb05920b3c7eb82b31fa9003e0e3800d1ece000c3b44009801a3d9c001800f038a3f9407f858103e61d5c39e8009007201ca004c00f1fca160407f80271e4e00447ef8001007e114c02c80bf0012026c0f4800b1fc600347b3839f00aa0fac263854924e606d40218f850c3e00ec15540438252130c0978247053100fe0078fe50b0203fc0058fe30906071400184a5125a07ca01cc009004e3c9c7f0803906c205dc9ff403980163f8c1ce913108263f92008c009004e3c9c0078fe50b02002c7f18003007e0aaa004c00f1fca16040058fe3000600247f080111fbe00fc2168eac802300242148fe08013103400880091fbd00460058fe3073a003c7f2858101fe120c22a84a10fae44c42094009881a003c7f2858101fe0714001842f00123b12007cfe709c60044007802706c20134793400f9fce138c7f0800b1fc600340078f668023138c7f0800b1fc600347b3840d001f139c45880391f09002e7f2800f1f4e002c7ef800d1ece004427184e71fc23e1423d840f241200e68468ade8023003c7d38fe501fe000c7f381c50b0207cc0088752801f003c7f2402b81ca3f9475680fb00c600040158fdd039a1874021843511ba3f52015c2e907161912007c00b1fbe000c008870d18fa3ab40c2800e8023002c7ef91170e720f440158fe0801f)))) (q (q (ReplayFast.packedGroup 6 0x12d403f821b006e15240dc80bd00d61dec27c84fd076206d427b8a910672015ca9b8447010a0ca407c80fb18260b7c13580be80ff13f401b84b5097e136432d8a910a9213e427b807f0c1604c402b8089067209da044c075195e34c468f8c5d0b9e2fe203fd08f0112040c0db403780fe06940a284fd0a92182c27c865b006e0c1c17f81970f8213ec16582d100ae0cc4098809d084e0ac4a64409d81022b9c59c8b251586173c56a403780fe069415f8145027e027408380370a5a1ba427c85490596095203fc65b096a086c2a484f709fa027430584f900fe03e405a84f709fa152425a80bd0282163408340b587d603ec157858d057d01fe2a484fd16d213dc27d84b504360ec419c805716fe01fc1ea81090376074c223881700420e941cf8033006a0274343819d0afa3e8c05a836504e246bc04280bf878a14e405f4109814606849ff8b9f00ea29d46bd8a8b0cfa1192083d171057d04064688041129103fe19980850be22c040208c6c81f718bc10d40f989f2152454882ca81eb169c2f540f38d7a079a078c36b014902be29f80af252e15bc2ec40ef84760f0412540eda2824ac2028c2bf00a245ca070c4b706fa085c29b40dd8abe03ac36c82db0c8d035e37080d585fe18e432140cf861e31141aa886d04e61742064d2c9017614fc49b404d833a013205fcaa31aa636546dc82d91b79029e34286e31ea501d653380a70d0601d444c8a6080eb02fc0628a6b00c2029c37486831eb229749c48f5302de297c03a941c818f02e403040c18afe029205fc0a7017e559437480c1277e0ec45358a61014e05cc0368a5f00ea3d64a0e8a5c818302fc53580a70dd229940b9806d14be3d6452d8bcd05b102fe05380bf144e2cfc0b440bf853e10e4053ca69014e01bc062941f14d5029e534801f00de046c55a8a650d1a1a9a040c0a709f6020450c80a70a0a02ac05f86b3018209a450940bf814e288434b80c10d06020450c80bf1422141428080ab09f6285c1dd849d14264aec3de842307e6031c50d86310f3608740a640c7810228641dd84a32982205421987e71312086450a40c1814e1ba428085051eb2285c0558a130182288435980c68183020450c8505015617e406040c7817e284424e8081143219f424f834d190644d42548a1481832ad450d40bfa712029e50f808104ae2862040d56501021ba4342906d142e020405f8a21143a141405580a71426284462f85a51312285205fc0c1018e020437480bf0a0a170405580a71426132c1dc90ad1421031e50e80a7142619fc3f38136817f285c35980810dd21414055869b014e284c43c83b1017e19cc2d485a70b7e286c2e28a1d0182132c3ef9059299e15342a884f5142a12f409484ad19062842060c0a7142612ac50a8d39010102fe04086e9014e284c05f821902e6285205fc7e11006020450b85050156029c05f8a11255a4b147bd854d0aa21df450a40bf81021ba4a1f40a79522020604080a72ae22882053c6c3010221e40534081943e02fc5088685018228843718ab514361a34864884310423d4c50a88870c42020450e40c187be287a05fca1f2b322884949884910321a2c28b944f07b2286c00f91d5000610c42cb8a1d07e6188c2eb404380861b6a05ac6a1080d01ce2d38685074601cc25c8576815702ac56340af830e4a5c2b7819d008e168a055c0ab0a12283c55980ab00de0ed427d8ae881572bcc02b8af301562acc105823300de007c33d85e081572acc579806d003e031457a914d1086208440780610d16143454f822915e101860308b7b17e6173403786b90f261832030c0b5195602bc6928d230d062fcc3788d390a5a02ac6888d050fde1fb425587e3100601840b3832f14c502ae378852d1a0a3d4ca9180ab1a2217f467c40ab913202ac68d40b586e602d402b8d24816b4e2467c86e9089e315c1aa8d231a7214b42808d111a0a346c21d86ff229650c2030c44f060a402c7a9806103d2184c68840af88c6113a055c54d252e150a054c2b10c9102062d0936280ef2d740408bf1015630b400f80af180201dc2b6801080ef02ac03b8c29122202a46138ab5014d02a605580a8815f02ac616806d04ae309a055c08117e202ac0368d39184e306c27d8cb7002102b63038288815734e405580171802306c0408bf10d6a531a040c081184e1414054c2571859020603b8c29014a0e8c08f407780ee02046168abb0c0202a2040c5ff157501de03b8057185901de37485050d06020461780171eb241b47a98c010b0a306c21d8076810343a40408c2c815713ec00840a98a0a2fc2053c3db0235028611e86c4811f0bfc2fb408d8776181c11d8e8505e1022e3c582f0810f08ec58d40838476287a021c04f0a4900fe01f804281031a341ff80168087291c04080870106010c0458a3e8087095c522804304ae1404522408baaca010a040ca47011628dc0438080811713ec43e8a450106095c1eb8511147d020e522811b04ae28fa040c453148e020c51f8a910235010e51c8017147a1a0c374803f148e14140218a35011e28dc2d28f531475010e2828017011628fc02180808117005c0458a3b0dd205ca045ca3d0a0a28d43748a390aa2109451b808b147e4efc1e985c70b8a0234101408f947200fc5238a3d0762013c51d855104321f7c82c94ed0c421b243498a328117) (q (ReplayFast.packedGroup 6 0x40242458355061e1ea43c9870906ee0de4a7a90a101fa071404e40c381922b6c0698cc501860332064c0c919960f7c66640d381aa035a064cccd01a6004406485511a723302064c0c9198e33341f083f90d22130206bc0c9198e035c2fd8ada81af3fc466440d381a62b6a06ac23b17b9034e62385011996559466280c9198e090c5ee40c98192033602b8cca8193032434c81ee81932ad46648ccd0d660324a0f8cca81932b6c0528505194e253c0398cc50c0e13245ee40c38a12428c58c8b3f066102fe63b86e301b902d602b80fe802b41cc0a185c6800f001c00a40b1800e033204ec00706bd02660038e8a812f001c8844095800e419a049c3c1047603bc32f86610b763fb41b3408b869e0e3a028c22b077612ba00cc4390a021b8434b85b105ce4dd406b801903f2055c06e83890162014408740198d8616c49ba860b05ce006406980e3011500663618041081a00642d893750dc21a5c06e83890162043c102808b80fa1a5c370808b181a004453b8c71198211dc3c5809185e22c12045c07d01160244049833119ad024e37086971b12307c18d8cd2812301041df85f90122126c00b40918082022c1df8f99076e1fa411d879314e62b2a045c07d0d2e1b84045807d00820a242fc8ab5150101fe11c83b6808301f403f8041018a14146ca8ab5010a54bc61182d7107a204c0358b1a8117022c00b4041aaca2dc4020806f1a2e2fbc6548d0f0d020244287849914bd02466878bef0d2e1b8c680831b0a1201d2045cd8b19aa359418d8a82808303d43718c6100821a5c40d4041810a2c6c1998041190d020e37180d480ff015c5b8801f00922c546409469183a0c3c421878b2916064c5d1407d80fe368403e85051a3101fe612801f00fe05546cb407f825a2eb4644407d963a01f46d086090d56210c407807f1b2e309411d809080ff01f4206811a80fb309403f807d19120c3c28493bf076213ec0418d6880ff01fc6cb408984b61804045823b050901f6612808900fa365a048d3671b3d022658e8509150e01e46cd8601081a1ba431f83691911020e1f18a8680ff309458e807d184a30446d0407d8a0a34646448b1d0c0e08ec4d38d9e8097007c2f4403180fa00c459f8a58806300fc3408031150a1adc03e807f00961ae43d487930bda294203fc07f00da29d203fc031150a55945458a950d6e00fc34088a70876216442987f3063a29ec25592270bde2ad4042837b14a101f605c8b19151d01ae2fd92d2806300c4acd8a98806301ac58c804f00d61b0c45380310c0901ae027803f009729d45478a9500d6012c53d406b951e2a5453a86b50b3600dc2ce854f077613e4534404b8106336a009c6a30315001e009804b16e201ac37880070122025404c8093012e013c29f819d251e3774172866b1c16381c24787d11f8a01f415a86d080d7210c3f68007012a026432d804900fe26fa025c057000d004e2b38007800e02240098777103e55940354013800e012c479808900262574049956513da4ecc4674089800e04f4479804b800e024404a8099012e28048fe89ed00da192c4e5853f0062094a003c0130a02001a023c1350b9d001e05293890a1234e4ab48047012602240038d39012a026404b8f2b080a0d0405a804b102e06ec7908549017e3d0404e889300f6223a05fc0950132024c04b8f3f0b0226ec32589da8097011c0498099080a025c79583411e76065469c80910afa3d04374852d25920e2402581a31e5a3c841ba89510aa2254a05ac4050d06025404c8093012e1b84a4d8ff30a9a188436081a31e420274449888b088a227a04ec0990126057c2738f1c8113011c0648405034e4b2203fd25b1345011e02386e9017a025404c809701923e74159864880973ed404a809913a226d433f906924b5011e0d492c88027004c280807f008e004c2a282090de60c1402580b1279217d4437407f91e62804492801300fe55944f6407f8126025c93392ab1f61011e492801304120d4c009860f05d6082437980950132024c04b88f3119e08dc15480c30eee198418687eb0fa2272c18985268027024404a8099008e004c03f89cb0112229404e89ad24b61fbc85c80b5124a251c10084e1119e501c479830305fa0a8205ac099012a011c009807f139602744d6925b0fe621ac5038089114a251c37f834f04020d4c052409d808e004c03f809d008e004c03f89250d02272c35b8095013241a494e40898026011c03f89cb124a022432d89ac813b182c503407f8a1201fc04e8099012a02d4291929d0a9a13ec34d94a7136902d637686830132024c3f887cf0a0a13ec4b2906d13061274230409d813a02d4481854b13cd02d604c8095217e0ee428288fc813b026404a925b0fde1f8c85f86ed0d0624d4836888b07721414442407f8a121bb4341890b112613ec282899712d604d403f906d130d01fe04c809300fd004e02389e1137613ec28480770026225c044c135253101fe24e83b909a20f0c22f40478a7e15c404a8099014a067402385b7251e4a043358e0b171a123c188406b93da499c500403789f212d42a484fd006e01fc27b821b037202f403586a1011214743d584f501f20e7c07d40898a9213e454882cb006e152403f81b503f613e403586a1037202f427e84b5043613dc30580fb16fa038416f815b01da1a72035c65b0c16) (ReplayFast.packedGroup 6 0x1e4624801317be0cc40448cd719a5006600d8033000e004c27d801d001200646b18027004a307200cc033002613ec00d845300120f9c00e800700320eec03e86b3167e093411c8fcd0c0e2c1455c84cf15490096187813507721c8200ec035003a0094040403580261424525401d8012009400d8033000e00fc0468a7e8037000400d80130dda41b469980130012350c0198bff000e1424537801d15f1006e27d8012801b006c006802f014a006c00b8ab90026141401b8007015a3032011c6b30d02008a00dc01b004b1424009401b805e04f401280350082011c01b803d1902011c01b801b0026141400380250d66181c13d401b8036009435982651609011e01a8ba30036004c28284fb000e01fc5c940418a02004a01ac013006a1bac6774035804a004c02084fb006901062d88025004e00dc01e40258012004c03e80190036011c35a80410d020c846a192710049011e009807d003200246c9401b808e02e400d4047806e004c023807d0032006a023c0130a02292c01ec30f06aa00f40238a770b5e1e5c3d2886511b242841bb837920120b142aa8099023a044c9bd404786aa173c86b81350f4a1e2c00480911ac500f61aa89b7002229f453981350f121e2c03290590f4a51ac804837706f20b4c0e2848b01fa02c201acb57172628ac0238ba08067141400940258a02361a009c01300ae0092009c02500260f7c03e4025984600246ca80871b3a00246ca802d004a351c66d80371acd00be0008898805b00041b6402580da36544e680b9005a4074017805f00ba0092017c001017a22642a584c3009e11c2016c0b9006a00cc010c02109fd00a6000906c804f00246404023805e016200ec23b076d006e0048a7e801b002460e400580020e0405240018c9a1a14002824d0d060004724804b1c350006002801d0612186c180866700021894075800d037a038c342824d0d7e1aec341837f070e0cdc0ae85030a0e001c00d801f1c56380c70a8e4d00d2019c269818102d60d6c13082511ba6044c07b809680371a14002824d0d0617a400d8e27000e10840b58dc8803b0014328868306661a141268e1b0bd20c2c034800b24ea019c1aa8e3c80371a1434185f280031a140028001013e026c0119349003638ac71d8df300160a943fa88ed11ee239c3118e5a8003000408586bf0d76009c00e802911c610d416d806280530b8c0148ea4803b00040138177212a00740ad40278002042c0028b7701c6039c35d8778801b1a0c0ac833709dd00060138001001900a624a822e801b1a0c0028685049a186402b85e88003009c0028f430d061a141268687066e372c70d80010bd201a4006827500922c241ae8abc804f3d0c00286850d060574013837306020c2430d80e3049a141c0a58dd30b1638ac01e85e900ce39249908e15053a07c2013c6850d0619bc283814a80370014342868300464d245d88e2a800f001c28080070a12006c03a8007004e02ac37686830cfa00a427d8f53005a04d46288d0105e242e4259402d815608ec03784868053001c27d802700ee00b45fd8bed000e1bb43418f5320da2fbc5f5805100525072015c67f0aa2014a013c0070056015462c800900c200b46958bf5004e02aa02cc80b0d72219404e405580aa01bc0048061015617ec02c862304f6005a02cc00900c202ac2fd806f04f6001c69c801717de001c00480610dd21a0c836852d17d601440a34055803600b45fd868100de20f4409806b0155014e2558390805f19f435c8793101621943cb86910b320974a35936d06aa23648cb8449022e18ac314815f013100b600480c48037002403040078036001c030800b0235006e12b800797f2001c59f802e800f31741878009018a34c4030801b1a2e25e465783550156033c11d854d0aa2156c2ac88b70f1a1cdc4168d1f000e07a4168873d059a342c56f802c805f0024063401b803615d2016c09319f9006e5fc86810006031400d8d31195e067429f92810a9a01bc40588652012317200dc97f0de202ba00ac3890c220a42005c01300ad002658c800387462cfcab286850106002c00480030ce219d418b85c10662114412c89c30a2d000e1d18685167e020c001800b00e609c45c680090ad6124c24b94ed0676015402b80848017027c00d802f01b60332004c50901060be2001c3a300064484136956d00e5000e59f805701060e8c00193970016170c2e386730cea19b42d4802d05fe005402c84f508ce14c42848179010a109c029800880b31714374811a805b0ae415f8ad9052e016427a84670645000e04180d326e2000c072802d00660352016d37104922cfc0418247033213c2001c083167e034c9b88073046602ec06b80a9056a1af437480d9000616fc23a80b480072cfc02b8085066600040648b7f0b8200b4001831f27ca2b52016c3330002015c0428ad912da01540538931005a0c7a06cc0330c09035e9b88083167e0d9418b80d588a21d54964811a81a709241d18b3f0d0a0bfc15883650cee19c433a85c1019a0f3c1cf84f508ce0d245b48509023503361b286750ce2161c14080d906e1029e56a8ac315ce1cdc59c4083814e2cfc02b956502ae0b9c04188871d6a55b41954083967e098c85182e702ae020c1d1911f1ff20214080832a81932f5412d8ac2809f013c02180bb27d21a7c196409da8d6))) (q (ReplayFast.packedGroup 5 0x2c0db81b30a9214fc09880070032006c03481e300bd006e0b8803500ce024c0614019801e000c0058307001a027c145834f0032007c03c80750d22006a00fc017001e0acc1a081b3000606dc2a4833d167e0d3c145800d001614fc220809f060e006400f8027000e49d419984db00660344038401f8d121a8400dc0790bbe01d200cc36f0d3e02fa007c00d0006002c2cd8aa30516003c3224017967e075c00b927505fe0c1c001937505ce03aa00bc01b26e2005c0eb8b3f0032083440b8105004a0aec119828b001a007c37180a10106191c022800a803f2cfc1564019a6e2075c0ff8019167e03a40fc401b80060b8404782b9007206849124019a6e20a4200bc6ef0b220062006c02d006e005c0068575000d005e14f80570cfe007c018805d008201bc028801700aa0d54349801b00a600f40b891970d9a18ec02c879501fa07ac2aa862b218a025200dc01b001b015c017801f0082014c33f803100ba4e0402a400b8016003203cc00b010901d600584d680e7002c2394071801601c2037c00b16fd01b60058d3c80d7002c636406980163022033c00b197901960058d4c80c7002c5f3406180162f5202fc00b182d01760058cec80af002c6c040558016327a029c00b1b5d014600589fe809f002c6af404b80163612024c00b188101060058dc4806b002c5734031967e002c0608daf2aca002c05c800c803f00bc00586e30052356cacd8007014a54bc041852d001a55d46c0400b803e002c00180a4803f5594005401b8796001a005c02f0016095c2f3801f014a00c402b801b0de20c1429f8007006a524464b403580ae007c351808b282500c6005801f04ae36a48a688430bce1502012c1d70716164a006c00d19c6004e0178b5c801b004c016800d000e1adc01280311866099401a402589fa35dc006800709561adc371869f0166354c5518db90ac641ac1f2854d104a2ad436b8621046100360068ce3004a1b8c009cdbd005e004a01ac0371aed004e02486b3014a00dc0098403232d004e6d381ed151e30cc27e840303d200d402483730026010430a40139b72354c36686550ca604c4835801280930d5464a404780022382020cda719c6152c0c6819d033200d4003804706ee0bac0208bb7017a4b2c23a81070bca11c2023c7a50f461fb482c94a30a4101063828ce2807f1acc2a8870310a6194c313403d8d02214a01ac57f0a9a4a5c0a44033a032405428d8f9e80030004027402780020722012c0011ea50076000846a80370004947401980021b02009d429000d0036000880480130674003c0090026142400c800d19a2003400c8add001a006452a8033000e) (q (ReplayFast.packedGroup 4 0x1a00ac00f002a037c0038005167e018c017803700be01dc00680030016166c02480610d260d540158b67061a50f200ac00f005e03c400680030016166c00280490866010c05d83ad074e15343569399068e0d2403c8671120e01841ab86930989001600280150dc6190431b864902ae0e2200ac08326e9003e01b8b3f001e005415c82bd05fe4d4c00c802f001a000c00b801b088202dc003836501d249d41998675067e1b7c25d84c3073e0ebc038803280370d9493a833f03ca15ea00bc00f002a0ae49a9836f00750056007801706de000c9ba82e70029005e01782330032003c00b834f001a000c037800b003601e400e818d033a001c012802700ca013c034803d0c462ef200ec06f001a0d2c186801d000e007c31192b7263210ec82c803d00d1007eaa58048803b166c026853f086606dc95b80a3009e01cc9dd401b8006003c00d819d0b7a4274079824e8037003c59f834f005e0064119800d000601bc00f800b1616001c00e818d067e006c01c82eb004a009c8268066804f12ac25840259616004401f804a803b003c00b834b003a02dc02d401f862e032a00ec003062a093a00dc00f00064dd42d6801d043e2cfc1b282e90b05006601780170c2a0cfc023400f802e0d0430a800f05660bac00686b50682005c1a78b3f0006) (ReplayFast.packedGroup 3 0x801304c500067b5802f014a00140178003001600342cd8001002e002433e800f068e19dc00384332905000600080110032000c005800d167e003c00a801b0876019c011806a8037166c33e94828023063400c8001002201942a8803700f601b2008c019001a1acc00887eb007a0052008c43b253a56cc01b80108033000c005867d0002013c007800d0b36006c21d9483031a003401b801913f1006e001800b0012005c0078349068e0a2c33b800d000e10cc8fe40198956012a000c0290dd2003c07888e10002010c18b8020800f14dc00340178a7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37368 : (runProg 6 (evenMask 217) (s37368,get4 s37368 0) p37368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h90 h91 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z7688 u28 28),(R u1 Z3 1)⟩,⟨(R u78 Z796 78),(R Z4715 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1794,(R Z5366 u90 90),Z1794,Z1794⟩,⟨Z2676,(R Z6194 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z166,Z3998,Z166,Z166⟩,⟨Z983,Z4878,Z983,Z983⟩,⟨(R u7 Z1990 7),(R Z5482 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6757,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4270 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1217 120),(R Z5146 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5664,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3326,Z6886,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z588 108),Z4510,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1638,Z5257,Z1638,Z1638⟩,⟨Z2463,(R Z5784 u117 117),Z2463,Z2463⟩,⟨Z3546,(R Z7192 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3803,(R (R Z7752 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4767 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R (R Z5393 u90 90) u117 117),Z1837,Z1837⟩,⟨Z2825,Z6370,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4036 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5062 u84 84),Z1077,Z1077⟩,⟨Z2052,(R (R Z5505 u91 91) u117 117),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4300 u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z5173 u84 84),Z1352,Z1352⟩,⟨(R Z2318 u46 46),Z5693,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z680 78),Z4565,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z5837,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z7359 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7801 u116 116),(R u1 Z40 1)⟩,⟨Z884,(R Z4794 u90 90),Z884,Z884⟩,⟨Z1898,(R Z5417 u90 90),Z1898,Z1898⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6542 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5609,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6822,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4352 u91 91),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u93 Z1487 93),(R Z5198 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2386 126),Z5725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z7024,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z4628,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5312,Z1729,Z1729⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5865 u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3658,(R Z7512 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z938,Z4842,Z938,Z938⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5454 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4222,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5121 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5639 u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3291 126),(R Z6858 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z548,Z4470,Z548,Z548⟩,⟨(R Z1579 u29 29),(R Z5220 u91 91),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2427 u43 43),Z5761,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z7082,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),Z4667,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z5346 u90 90),Z1756,Z1756⟩,⟨Z2655,Z6046,Z2655,Z2655⟩,⟨Z3708,(R Z7590 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7716 u116 116),(R u1 Z7 1)⟩,⟨(R u78 Z800 78),Z4732,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u107 Z1808 107),(R Z5371 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2686,(R Z6254 u28 28),Z2686,Z2686⟩⟩,⟨⟨Z189,Z4006,Z189,Z189⟩,⟨(R Z996 u28 28),(R Z4885 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1996 7),(R Z5487 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6766,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R Z4282 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1228 120),(R Z5151 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5668 u117 117),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z592 108),Z4526,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1650,Z5262,Z1650,Z1650⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5818,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3820,(R (R Z7757 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4773,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),(R Z5398 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2842,Z6390,Z2842,Z2842⟩⟩,⟨⟨(R Z269 u14 14),Z4046,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1097 u30 30),(R (R Z5069 u84 84) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z5590,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6806,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4310 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z5179 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2323,Z5700,Z2323,Z2323⟩,⟨Z3385,(R Z6966 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z687 78),(R Z4575 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),Z5290,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z5842,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7418 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R (R Z7825 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z909,(R Z4802 u91 91),Z909,Z909⟩,⟨Z1919,(R Z5435 u91 91),Z1919,Z1919⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z6562 u28 28) u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4172 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5092 u84 84) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z5613 u117 117),Z2145,Z2145⟩,⟨(R Z3232 u64 64),(R Z6837 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,(R Z4364 u91 91),Z493,Z493⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5204 u90 90) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5731,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3443,(R Z7043 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4642,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5317 u90 90) u91 91),Z1735,Z1735⟩,⟨Z2613,Z5974,Z2613,Z2613⟩,⟨Z3670,Z7532,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z4847,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1957,(R Z5459 u91 91),Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z6729 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4237 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5128 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5645,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6863,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4482,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1588,Z5237,Z1588,Z1588⟩,⟨(R u107 Z2432 107),Z5767,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,Z7104,Z3505,Z3505⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨Z1760,(R Z5351 u90 90),Z1760,Z1760⟩,⟨Z2659,Z6070,Z2659,Z2659⟩,⟨Z3715,(R (R Z7595 u28 28) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R (R Z7739 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4757 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z5376 u90 90),Z1821,Z1821⟩,⟨Z2731,Z6318,Z2731,Z2731⟩⟩,⟨⟨Z194,Z4018,Z194,Z194⟩,⟨Z1046,Z4893,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z5493 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R Z6783 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,(R Z4288 u90 90),Z387,Z387⟩,⟨(R u57 Z1250 57),(R Z5156 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2286 108),Z5681,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩,⟨⟨(R Z625 u29 29),Z4546,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1655 u94 94),Z5267,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2493 108),Z5823,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3569,(R Z7273 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R (R Z7768 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z859,Z4782,Z859,Z859⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5404 u90 90) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2856 120),(R Z6410 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4130 u84 84) u91 91),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1103,(R (R Z5075 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z5597,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3119 u116 116),Z6811,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z440,(R Z4323 u91 91),Z440,Z440⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5185 u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u125 125),Z5707,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,(R Z6993 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z696 78),Z4585,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨Z2560,(R Z5849 u117 117),Z2560,Z2560⟩,⟨Z3642,(R Z7469 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z4811 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1923 u117 117),(R Z5444 u91 91),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6610 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4184 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5626,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3246,(R (R Z6843 u28 28) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z515 u43 43),Z4439,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1558,(R Z5210 u91 91),Z1558,Z1558⟩,⟨Z2404,(R Z5739 u117 117),Z2404,Z2404⟩,⟨Z3449,(R Z7058 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),Z4647,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R (R Z5322 u90 90) u91 91),Z1743,Z1743⟩,⟨Z2629,(R Z6010 u104 104),Z2629,Z2629⟩,⟨Z3677,(R Z7558 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3927,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u91 91),Z4852,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5465 u91 91),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z6735,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4246,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,(R (R Z5134 u84 84) u117 117),Z1193,Z1193⟩,⟨(R u107 Z2232 107),Z5652,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6868,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z578,Z4492,Z578,Z578⟩,⟨(R Z1604 u91 91),Z5245,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u107 Z2439 107),Z5772,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3517,Z7142,Z3517,Z3517⟩⟩,⟨⟨(R Z779 u14 14),(R Z4695 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1764,(R Z5356 u90 90),Z1764,Z1764⟩,⟨(R Z2663 u116 116),Z6090,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3738,(R Z7610 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R Z7745 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z4762 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1828,(R Z5381 u90 90),Z1828,Z1828⟩,⟨(R Z2741 u54 54),Z6354,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4026,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),Z4903,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2032,(R (R Z5499 u91 91) u117 117),Z2032,Z2032⟩,⟨(R u121 Z3046 121),(R Z6791 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4296 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5168 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,Z5686,Z2295,Z2295⟩,⟨Z3372,(R Z6899 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4560,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u1 Z1663 1),Z5272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z5830,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z7290 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R Z7780 u116 116),(R u1 Z36 1)⟩,⟨Z877,(R Z4789 u90 90),Z877,Z877⟩,⟨Z1876,(R Z5410 u90 90),Z1876,Z1876⟩,⟨(R u120 Z2860 120),(R Z6454 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4144 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5080 u84 84) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z5602,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6816 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4330 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5192 u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2347 u125 125),Z5712,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,(R (R Z6999 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4622,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1723,Z5302,Z1723,Z1723⟩,⟨Z2584,(R Z5858 u117 117),Z2584,Z2584⟩,⟨Z3649,(R Z7491 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,Z4836,Z924,Z924⟩,⟨Z1931,(R Z5449 u91 91),Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R (R Z6682 u104 104) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4194 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5115 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2177 108),Z5631,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3259 u125 125),Z6853,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4456 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1563,(R Z5215 u91 91),Z1563,Z1563⟩,⟨Z2415,Z5746,Z2415,Z2415⟩,⟨Z3472,Z7073,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z740 71),(R Z4658 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R Z5340 u90 90),Z1750,Z1750⟩,⟨Z2635,Z6031,Z2635,Z2635⟩,⟨Z3692,(R Z7583 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z161,(R Z3980 u84 84),Z161,Z161⟩,⟨Z976,(R Z4864 u117 117),Z976,Z976⟩,⟨(R u7 Z1981 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6745,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4254 u90 90) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5140 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5657,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3319,(R (R Z6876 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u108 Z582 108),Z4505,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5251,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z5778,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3528,Z7155,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z785 78),Z4703,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1788,(R Z5361 u90 90),Z1788,Z1788⟩,⟨Z2669,(R Z6130 u28 28),Z2669,Z2669⟩,⟨Z3753,(R (R Z7625 u104 104) u116 116),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7694 u28 28),(R u1 Z4 1)⟩,⟨(R u78 Z797 78),(R Z4716 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1797,(R Z5367 u90 90),Z1797,Z1797⟩,⟨Z2680,(R Z6226 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z180,Z4002,Z180,Z180⟩,⟨Z986,(R Z4879 u117 117),Z986,Z986⟩,⟨(R u7 Z1992 7),(R Z5483 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6759 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4271 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5147 u84 84),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5665,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3331,Z6887,Z3331,Z3331⟩⟩,⟨⟨Z589,Z4515,Z589,Z589⟩,⟨Z1640,Z5258,Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5785 u117 117),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7195,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3805,(R Z7753 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4768 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u44 44),(R Z5395 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2836,Z6374,Z2836,Z2836⟩⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,⟨Z1079,(R Z5063 u84 84),Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R Z5508 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,Z6799,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z4306 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,(R (R Z5174 u84 84) u117 117),Z1353,Z1353⟩,⟨(R Z2319 u46 46),(R Z5694 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3380,(R Z6954 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z682 78),Z4567,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1694 65),Z5286,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2524 57),Z5838,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3614,Z7370,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R Z7803 u104 104),(R u1 Z41 1)⟩,⟨Z885,(R (R Z4795 u90 90) u117 117),Z885,Z885⟩,⟨Z1899,(R Z5431 u91 91),Z1899,Z1899⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6546 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4167 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5610,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,(R Z6829 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4356 u91 91) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u93 Z1490 93),(R Z5200 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2388 126),Z5726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R (R Z7029 u104 104) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1730,(R (R Z5314 u90 90) u91 91),Z1730,Z1730⟩,⟨(R (R Z2608 u116 116) u118 118),Z5868,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3661,(R Z7520 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z4843,Z940,Z940⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5456 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2948 57),Z6720,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4226,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5122 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5641,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6860,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z551,Z4474,Z551,Z551⟩,⟨(R u93 Z1581 93),(R Z5221 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2428 107),Z5762,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z7093 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),Z4668,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z5347 u90 90),Z1757,Z1757⟩,⟨Z2656,Z6050,Z2656,Z2656⟩,⟨Z3710,(R Z7591 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R (R Z7725 u104 104) u116 116),(R u1 Z12 1)⟩,⟨Z801,(R Z4751 u84 84),Z801,Z801⟩,⟨Z1814,(R Z5372 u90 90),Z1814,Z1814⟩,⟨(R Z2687 u56 56),Z6270,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4007,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1023,Z4887,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5488 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z6772,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4283 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5152 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2279 108),Z5670,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z593,Z4530,Z593,Z593⟩,⟨Z1651,Z5263,Z1651,Z1651⟩,⟨(R u108 Z2481 108),(R Z5819 u117 117),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3564,(R Z7250 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R (R Z7760 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4776,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R (R Z5399 u90 90) u117 117),Z1848,Z1848⟩,⟨Z2843,(R Z6394 u116 116),Z2843,Z2843⟩⟩,⟨⟨Z270,(R Z4124 u84 84),Z270,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5071 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z5592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6807,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4318 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5181 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,Z5701,Z2330,Z2330⟩,⟨Z3386,Z6976,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z689 78),Z4582,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1703 65),Z5291,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z5845,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7450 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R Z7830 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4805 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5437 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2935 57),(R Z6566 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4176 u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z5094 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5615,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3233 u64 64),(R Z6839 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z496,(R Z4366 u91 91),Z496,Z496⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5206 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5734 u117 117),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3445,Z7046,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z4643,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,(R (R Z5319 u90 90) u91 91),Z1736,Z1736⟩,⟨Z2619,(R Z5990 u28 28),Z2619,Z2619⟩,⟨Z3671,Z7543,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),Z4848,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R (R Z5460 u91 91) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z6731,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4239 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5130 u84 84),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5646,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3302 126),(R Z6864 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z575,Z4483,Z575,Z575⟩,⟨Z1589,Z5239,Z1589,Z1589⟩,⟨(R u107 Z2433 107),Z5768,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3506,(R Z7105 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z768,Z4686,Z768,Z768⟩,⟨Z1761,(R Z5352 u90 90),Z1761,Z1761⟩,⟨(R Z2660 u116 116),Z6074,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R Z7741 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4758 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5377 u90 90),Z1822,Z1822⟩,⟨Z2735,(R Z6330 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4019,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1048 u29 29),Z4896,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u71 Z2021 71),(R (R Z5495 u91 91) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6786,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4290 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R Z5165 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2287 108),Z5682,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z626 78),Z4548,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1656 u94 94),Z5269,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u108 Z2499 108),(R Z5824 u117 117),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3570,Z7275,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,Z7769,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4784 u90 90) u91 91),Z864,Z864⟩,⟨Z1871,(R Z5406 u90 90),Z1871,Z1871⟩,⟨(R u120 Z2857 120),(R Z6411 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4131 u84 84) u91 91),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1105,(R (R Z5076 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z5598,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6812,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z450,(R Z4324 u91 91),Z450,Z450⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5186 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2344 u125 125),Z5709,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R Z6995 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4586,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1713,Z5297,Z1713,Z1713⟩,⟨Z2576,Z5852,Z2576,Z2576⟩,⟨Z3644,(R Z7472 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4812 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,(R Z5446 u91 91),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z6622 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4188 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2164 108),Z5627,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3255,(R Z6845 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z518 u43 43),Z4443,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1559,(R Z5211 u91 91),Z1559,Z1559⟩,⟨Z2405,Z5741,Z2405,Z2405⟩,⟨Z3469,Z7069,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z733 71),Z4648,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1744,Z1744⟩,⟨Z2630,(R Z6022 u116 116),Z2630,Z2630⟩,⟨Z3689,(R (R Z7559 u104 104) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,⟨Z971,Z4853,Z971,Z971⟩,⟨(R Z1975 u118 118),(R Z5466 u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4247,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5136 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2233 107),Z5653,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3306 126),(R Z6869 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4494,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1606,Z5246,Z1606,Z1606⟩,⟨(R u107 Z2440 107),Z5773,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,(R Z7143 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z780 u14 14),(R Z4696 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1765,(R Z5357 u90 90),Z1765,Z1765⟩,⟨(R Z2664 u116 116),(R Z6094 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3739,(R Z7613 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R (R Z7746 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R Z4763 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1830,(R Z5390 u90 90),Z1830,Z1830⟩,⟨(R Z2743 u54 54),(R Z6362 u28 28),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4030,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5058 u84 84) u91 91),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2035,(R Z5501 u91 91),Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6793,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4297 u90 90) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5170 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,Z5687,Z2310,Z2310⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z632 78),Z4561,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1666 1),(R Z5273 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z5831,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,(R Z7322 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,Z7795,(R u1 Z37 1)⟩,⟨Z879,(R Z4791 u90 90),Z879,Z879⟩,⟨Z1879,(R Z5411 u90 90),Z1879,Z1879⟩,⟨Z2868,(R Z6486 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z292,(R Z4148 u84 84),Z292,Z292⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5081 u84 84) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z5604 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z6817,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4338 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5193 u90 90) u91 91),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z5713 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,Z7003,Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4623,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1724,Z5305,Z1724,Z1724⟩,⟨(R Z2585 u54 54),(R Z5859 u117 117),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3651,(R Z7496 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4838,Z926,Z926⟩,⟨Z1937,(R (R Z5450 u91 91) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R Z6710 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4206,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5117 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,(R Z5634 u117 117),Z2187,Z2187⟩,⟨(R Z3260 u125 125),(R Z6854 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z540 u91 91),Z4462,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1571,(R Z5216 u91 91),Z1571,Z1571⟩,⟨Z2417,(R Z5748 u117 117),Z2417,Z2417⟩,⟨Z3475,Z7075,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),(R Z4659 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,(R Z5341 u90 90),Z1752,Z1752⟩,⟨Z2637,Z6034,Z2637,Z2637⟩,⟨Z3694,(R Z7586 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z162,(R Z3986 u90 90),Z162,Z162⟩,⟨Z977,Z4866,Z977,Z977⟩,⟨(R u7 Z1984 7),(R Z5471 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6746 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4266 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1208 u56 56),(R Z5142 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5659 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3321,(R Z6881 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z583,Z4506,Z583,Z583⟩,⟨(R (R Z1631 u28 28) u64 64),Z5252,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2446 107),(R Z5779 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3531,(R Z7156 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z787 78),Z4704,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1790 u43 43),(R Z5362 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2670,(R Z6162 u116 116),Z2670,Z2670⟩,⟨Z3754,(R Z7632 u116 116),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R (R Z7695 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u78 Z798 78),Z4730,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u107 Z1799 107),(R Z5368 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2681,Z6238,Z2681,Z2681⟩⟩,⟨⟨Z185,Z4003,Z185,Z185⟩,⟨Z989,Z4881,Z989,Z989⟩,⟨(R u7 Z1993 7),(R (R Z5484 u91 91) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6761,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4274 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1223 120),(R Z5149 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5666,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩,⟨⟨(R u108 Z590 108),Z4522,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1642,Z5260,Z1642,Z1642⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5788,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R (R Z7754 u28 28) u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4769 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1840 u44 44),(R Z5396 u90 90),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2839,Z6378,Z2839,Z2839⟩⟩,⟨⟨Z263,Z4043,Z263,Z263⟩,⟨Z1082,(R Z5065 u84 84),Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z5587,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6801 u104 104),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5176 u84 84),Z1358,Z1358⟩,⟨(R Z2320 u46 46),Z5696,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,Z6956,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z683 78),Z4570,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1695 65),Z5287,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2525 57),(R Z5839 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3615,(R Z7401 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R Z7810 u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z887,(R Z4797 u90 90),Z887,Z887⟩,⟨Z1902,(R Z5432 u91 91),Z1902,Z1902⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z6550 u28 28) u104 104),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4168 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5611,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3228,Z6832,Z3228,Z3228⟩⟩,⟨⟨(R u78 Z484 78),(R Z4362 u91 91),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5201 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5728 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3439,Z7038,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z714 7),Z4632,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R (R Z5315 u90 90) u91 91),Z1732,Z1732⟩,⟨(R Z2611 u118 118),(R Z5871 u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3663,(R Z7524 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4844,Z942,Z942⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5457 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6724,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5642,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3293 126),(R Z6861 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z557,Z4475,Z557,Z557⟩,⟨(R u93 Z1582 93),Z5235,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2429,(R Z5764 u117 117),Z2429,Z2429⟩,⟨Z3501,Z7096,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),Z4670,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R (R Z5348 u90 90) u117 117),Z1758,Z1758⟩,⟨Z2657,(R Z6062 u28 28),Z2657,Z2657⟩,⟨Z3712,(R (R Z7592 u28 28) u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R Z7734 u28 28),(R u1 Z13 1)⟩,⟨Z809,(R (R Z4752 u84 84) u90 90),Z809,Z809⟩,⟨Z1818,(R Z5374 u90 90),Z1818,Z1818⟩,⟨(R Z2689 u56 56),Z6294,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4010,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1030,(R Z4890 u117 117),Z1030,Z1030⟩,⟨(R u71 Z2016 71),(R (R Z5490 u91 91) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6777 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4284 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R (R Z5153 u84 84) u117 117),Z1235,Z1235⟩,⟨(R u108 Z2282 108),Z5671,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z4539 u117 117),Z599,Z599⟩,⟨Z1652,(R Z5264 u117 117),Z1652,Z1652⟩,⟨(R u108 Z2486 108),Z5821,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3566,(R (R Z7255 u28 28) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4778,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1853 108),(R Z5401 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2848 u56 56),Z6398,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4126 u84 84) u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5072 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),(R Z5594 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u108 Z3107 108),(R Z6808 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4321 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,(R Z5182 u84 84),Z1367,Z1367⟩,⟨Z2332,(R Z5703 u117 117),Z2332,Z2332⟩,⟨Z3388,Z6986,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z691 78),Z4583,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z5846,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7461,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4807 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R (R Z5439 u91 91) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6594 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5616,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3234 u64 64),(R Z6840 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5207 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2401,Z5736,Z2401,Z2401⟩,⟨Z3446,Z7050,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,(R (R Z5320 u90 90) u91 91),Z1738,Z1738⟩,⟨Z2620,Z5998,Z2620,Z2620⟩,⟨Z3672,(R Z7544 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4849,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5462 u91 91),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2955 121),Z6733,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4240 u117 117),Z334,Z334⟩,⟨Z1183,(R Z5132 u84 84),Z1183,Z1183⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5648 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3303 126),Z6866,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4486,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u93 Z1594 93),Z5241,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z5769,Z2435,Z2435⟩,⟨Z3509,(R Z7131 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z777,Z4687,Z777,Z777⟩,⟨Z1762,(R Z5353 u90 90),Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z6078,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,Z7605,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R Z7742 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z819 1),(R Z4760 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1824,(R (R Z5378 u90 90) u117 117),Z1824,Z1824⟩,⟨Z2738,(R Z6342 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4899 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),(R Z5497 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z6788 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4294 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5166 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2288 108),(R Z5683 u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3357,(R Z6896 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4558,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R Z1658 u94 94),Z5270,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2504 u104 104),Z5826,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3572,(R Z7276 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7777 u104 104),(R u65 Z33 65)⟩,⟨Z869,(R Z4787 u90 90),Z869,Z869⟩,⟨Z1873,(R Z5407 u90 90),Z1873,Z1873⟩,⟨(R u120 Z2858 120),Z6438,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z289,(R Z4138 u84 84),Z289,Z289⟩,⟨Z1108,(R (R Z5077 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5600,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6813 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z456,(R Z4325 u91 91),Z456,Z456⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5188 u84 84) u117 117),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2345 u125 125),Z5710,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,(R (R Z6996 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4587,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1717,(R Z5299 u117 117),Z1717,Z1717⟩,⟨(R Z2581 u54 54),Z5855,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3645,(R (R Z7481 u104 104) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z919,Z4830,Z919,Z919⟩,⟨Z1925,(R Z5447 u91 91),Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R Z6634 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4189 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5100 u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2173 108),(R Z5628 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3257,(R (R Z6846 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z519 u43 43),Z4450,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1560,(R Z5212 u91 91),Z1560,Z1560⟩,⟨Z2409,Z5742,Z2409,Z2409⟩,⟨Z3470,Z7071,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z736 71),Z4650,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R (R Z5325 u90 90) u91 91),Z1746,Z1746⟩,⟨Z2632,Z6029,Z2632,Z2632⟩,⟨Z3690,(R Z7568 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z155,Z3947,Z155,Z155⟩,⟨Z973,Z4857,Z973,Z973⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5467 u91 91),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z6741,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z5137 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2241 107),Z5655,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,(R Z6872 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z580,Z4496,Z580,Z580⟩,⟨Z1614,Z5247,Z1614,Z1614⟩,⟨Z2441,(R Z5775 u117 117),Z2441,Z2441⟩,⟨Z3524,Z7145,Z3524,Z3524⟩⟩,⟨⟨(R Z782 u14 14),Z4701,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1768,(R Z5358 u90 90),Z1768,Z1768⟩,⟨Z2665,Z6098,Z2665,Z2665⟩,⟨Z3741,(R Z7616 u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R (R Z7749 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R (R Z4764 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,(R Z5391 u90 90),Z1831,Z1831⟩,⟨(R Z2744 u54 54),(R Z6363 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4031,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5060 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,(R Z5502 u91 91),Z2041,Z2041⟩,⟨(R u121 Z3055 121),Z6794,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4298 u90 90) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1312 u28 28),(R Z5171 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2313,(R Z5689 u117 117),Z2313,Z2313⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4562,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u1 Z1672 1),Z5275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R Z5833 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3610,Z7337,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3840,(R Z7798 u104 104),(R u1 Z38 1)⟩,⟨Z881,(R Z4792 u90 90),Z881,Z881⟩,⟨Z1893,(R (R Z5413 u90 90) u117 117),Z1893,Z1893⟩,⟨(R Z2877 u117 117),(R Z6534 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4150 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5082 u84 84) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5606,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),Z6818,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4342 u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u93 Z1484 93),(R Z5195 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2382 126),Z5715,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7020 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z705,Z4626,Z705,Z705⟩,⟨Z1725,(R Z5308 u117 117),Z1725,Z1725⟩,⟨(R Z2586 u54 54),Z5862,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3653,(R Z7499 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,Z4839,Z930,Z930⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5452 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4208,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5119 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5636,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R Z3261 u125 125),Z6856,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z546,Z4463,Z546,Z546⟩,⟨Z1572,(R Z5217 u91 91),Z1572,Z1572⟩,⟨(R Z2423 u43 43),(R Z5749 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,Z7079,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z4665,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z5342 u90 90),Z1754,Z1754⟩,⟨Z2651,Z6038,Z2651,Z2651⟩,⟨Z3696,(R Z7588 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z3988 u90 90),Z163,Z163⟩,⟨Z980,Z4876,Z980,Z980⟩,⟨(R u7 Z1986 7),(R Z5472 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6751,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4267 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5143 u84 84),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5661,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3322,Z6884,Z3322,Z3322⟩⟩,⟨⟨(R u108 Z585 108),Z4507,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5254 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z5781,Z2451,Z2451⟩,⟨Z3534,(R (R Z7165 u104 104) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z788 78),Z4707,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1791 u43 43),(R Z5363 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2674,Z6178,Z2674,Z2674⟩,⟨Z3756,(R Z7649 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R Z7713 u104 104),(R u1 Z6 1)⟩,⟨(R u78 Z799 78),Z4731,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 Z1805 107),(R (R Z5369 u90 90) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2682,Z6246,Z2682,Z2682⟩⟩,⟨⟨(R Z188 u84 84),Z4004,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z994 u28 28),Z4882,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1995 7),(R Z5486 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4276 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R Z5150 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5667,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z591 108),Z4523,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1649,Z5261,Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),Z5817,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3551,(R Z7222 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R Z7756 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4772,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1844 u44 44),(R Z5397 u90 90),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2840,(R Z6382 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z268 u14 14),Z4044,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1088,(R Z5066 u84 84),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z5588,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6804 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5178 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2321,Z5697,Z2321,Z2321⟩,⟨Z3384,(R Z6961 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z685 78),Z4571,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1698 65),(R Z5288 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7413 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7824 u104 104),(R u1 Z43 1)⟩,⟨Z897,(R Z4798 u90 90),Z897,Z897⟩,⟨Z1908,(R Z5433 u91 91),Z1908,Z1908⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6558 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4170 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z5090 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨Z3231,(R Z6834 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R Z490 u90 90),(R Z4363 u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5202 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z5730,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z7040,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4641,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R (R Z5316 u90 90) u91 91),Z1734,Z1734⟩,⟨(R (R Z2612 u116 116) u118 118),Z5970,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3665,(R (R Z7529 u28 28) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z4845 u117 117),Z943,Z943⟩,⟨Z1955,(R Z5458 u91 91),Z1955,Z1955⟩,⟨(R u121 Z2951 121),(R Z6726 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4236,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5125 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5643 u117 117),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3294 126),Z6862,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4476,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u93 Z1583 93),Z5236,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2430,Z5766,Z2430,Z2430⟩,⟨Z3503,(R Z7097 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z754,Z4675,Z754,Z754⟩,⟨Z1759,(R Z5350 u90 90),Z1759,Z1759⟩,⟨Z2658,Z6066,Z2658,Z2658⟩,⟨Z3713,(R Z7594 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7736 u28 28) u104 104),(R u1 Z14 1)⟩,⟨Z811,(R Z4756 u84 84),Z811,Z811⟩,⟨Z1819,(R Z5375 u90 90),Z1819,Z1819⟩,⟨(R Z2691 u56 56),(R Z6310 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z192 u84 84),Z4011,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1044 u29 29),Z4892,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2018 71),(R Z5492 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6780,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4286 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1239 57),(R Z5155 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2284 108),Z5680,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4540 u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1654 u94 94),Z5266,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2487 108),Z5822,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3568,Z7265,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7766 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z4780 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),(R Z5402 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2850 u56 56),(R Z6409 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4128 u84 84) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),Z5596,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u108 Z3116 108),Z6810,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z436,(R Z4322 u91 91),Z436,Z436⟩,⟨Z1439,(R (R Z5183 u84 84) u117 117),Z1439,Z1439⟩,⟨Z2336,(R Z5704 u117 117),Z2336,Z2336⟩,⟨Z3390,(R Z6992 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z693 78),Z4584,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,(R Z5294 u117 117),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z5848 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7463 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4809 u91 91) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5443 u91 91),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2938 57),Z6602,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4183 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),Z5625,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3235 u64 64),(R Z6841 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z514,Z4432,Z514,Z514⟩,⟨Z1553,(R Z5209 u91 91),Z1553,Z1553⟩,⟨Z2403,Z5737,Z2403,Z2403⟩,⟨Z3447,(R Z7051 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),Z4646,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R (R Z5321 u90 90) u91 91),Z1741,Z1741⟩,⟨Z2623,Z6002,Z2623,Z2623⟩,⟨Z3675,(R Z7550 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4851,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5463 u91 91),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z6734,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4245,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R Z5133 u84 84),Z1184,Z1184⟩,⟨(R u107 Z2226 107),(R Z5649 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6867 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z577,Z4490,Z577,Z577⟩,⟨(R u93 Z1595 93),(R Z5243 u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u107 Z2438 107),(R Z5770 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3512,(R Z7134 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z778,Z4688,Z778,Z778⟩,⟨Z1763,(R Z5355 u90 90),Z1763,Z1763⟩,⟨(R Z2662 u116 116),(R Z6082 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,(R Z7607 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R (R Z7743 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4761 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z5380 u90 90),Z1825,Z1825⟩,⟨(R Z2740 u54 54),Z6350,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4023,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),(R Z4900 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2023 71),(R Z5498 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z6790,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4295 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5167 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2294 108),Z5685,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z629 78),Z4559,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨Z2507,Z5827,Z2507,Z2507⟩,⟨Z3574,(R (R Z7285 u104 104) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,Z7779,(R u65 Z34 65)⟩,⟨Z875,(R Z4788 u90 90),Z875,Z875⟩,⟨Z1874,(R (R Z5408 u90 90) u117 117),Z1874,Z1874⟩,⟨(R u120 Z2859 120),(R Z6442 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4142 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1114,(R (R Z5078 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z5601,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6815,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,(R Z4327 u91 91),Z460,Z460⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5189 u84 84) u117 117),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2346 u125 125),Z5711,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3417,(R Z6998 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4621,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1720,Z5301,Z1720,Z1720⟩,⟨(R Z2582 u54 54),Z5856,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3647,Z7490,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,(R Z4834 u117 117),Z922,Z922⟩,⟨Z1928,(R Z5448 u91 91),Z1928,Z1928⟩,⟨(R u57 Z2942 57),(R Z6646 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5101 u84 84) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2175 108),Z5630,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3258 u125 125),Z6849,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u107 Z523 107),Z4452,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1562,(R Z5214 u91 91),Z1562,Z1562⟩,⟨Z2411,Z5745,Z2411,Z2411⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z739 71),Z4654,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,(R (R Z5326 u90 90) u91 91),Z1749,Z1749⟩,⟨Z2634,Z6030,Z2634,Z2634⟩,⟨Z3691,(R Z7578 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z158,(R Z3978 u84 84),Z158,Z158⟩,⟨Z974,Z4860,Z974,Z974⟩,⟨Z1977,(R Z5468 u91 91),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6743 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4252,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R Z5138 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5656,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3318,(R Z6875 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z581 108),(R Z4498 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5250,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z5777,Z2443,Z2443⟩,⟨Z3527,(R Z7153 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z783,Z4702,Z783,Z783⟩,⟨(R Z1787 u43 43),(R (R Z5359 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,Z6114,Z2668,Z2668⟩,⟨Z3750,(R Z7621 u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7751 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4766 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5392 u90 90),Z1834,Z1834⟩,⟨Z2745,Z6366,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4035 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5061 u84 84),Z1076,Z1076⟩,⟨Z2048,(R (R Z5504 u91 91) u117 117),Z2048,Z2048⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6795,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4299 u90 90) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5172 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),Z5691,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3376,Z6926,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z679 78),Z4563,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),Z5276,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2516 57),(R Z5834 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,(R Z7354 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7800,(R u1 Z39 1)⟩,⟨Z882,(R Z4793 u90 90),Z882,Z882⟩,⟨Z1894,(R (R Z5414 u90 90) u117 117),Z1894,Z1894⟩,⟨(R u120 Z2913 120),(R Z6538 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z296,(R Z4160 u84 84),Z296,Z296⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5083 u84 84) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5607,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3205 126),Z6821,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4350 u91 91),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u93 Z1485 93),(R Z5197 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5716,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3427,(R Z7022 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4627,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5309 u117 117),Z1726,Z1726⟩,⟨Z2596,(R Z5864 u117 117),Z2596,Z2596⟩,⟨Z3656,Z7500,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,Z4841,Z935,Z935⟩,⟨(R Z1946 u46 46),(R Z5453 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2946 57),Z6717,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4214,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5120 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5638,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R Z3263 u125 125),Z6857,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z547,Z4466,Z547,Z547⟩,⟨Z1578,(R (R Z5218 u91 91) u117 117),Z1578,Z1578⟩,⟨(R Z2426 u43 43),Z5752,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3495,(R Z7080 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R Z5344 u90 90),Z1755,Z1755⟩,⟨Z2652,Z6042,Z2652,Z2652⟩,⟨Z3707,(R Z7589 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,(R Z3990 u91 91),Z164,Z164⟩,⟨Z982,Z4877,Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z5481 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4268 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1212 120),(R (R Z5144 u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5662,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z587 108),Z4508,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1637,Z5256,Z1637,Z1637⟩,⟨Z2454,Z5782,Z2454,Z2454⟩,⟨Z3545,(R Z7170 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z795 78),(R Z4713 u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u107 Z1793 107),(R Z5365 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2675,Z6182,Z2675,Z2675⟩,⟨Z3757,(R (R Z7650 u28 28) u116 116),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37368 ok37368)
