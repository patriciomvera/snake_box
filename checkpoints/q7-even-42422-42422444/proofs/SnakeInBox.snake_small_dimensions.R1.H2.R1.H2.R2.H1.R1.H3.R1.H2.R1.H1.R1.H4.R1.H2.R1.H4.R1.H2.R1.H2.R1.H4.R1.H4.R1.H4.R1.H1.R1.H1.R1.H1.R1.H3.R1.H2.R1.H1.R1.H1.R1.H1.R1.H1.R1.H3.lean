import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s11707 : Store4 := (node (node (node (node (node (lf 155653) (lf 121509793849485) (lf 3350935) (lf 155653)) (node (lf 10403111059) (lf 1549291054346977364) (lf 125358016593996) (lf 10403111059)) (node (lf 15436406946) (lf 108203214782563847118798886) (lf 1103472077786349576) (lf 15436406946)) (node (lf 12752142506) (lf 2023543) (lf 6494001601647080685604) (lf 12752142506))) (node (node (lf 9463472261) (lf 14966972619) (lf 3375445) (lf 9463472261)) (node (lf 100066162565266) (lf 14832804045) (lf 126459138850916) (lf 100066162565266)) (node (lf 1400995) (lf 8121032805) (lf 16443179112) (lf 1400995)) (node (lf 13356277955) (lf 206716307046488) (lf 882806693175001126) (lf 13356277955))) (node (node (lf 1207006482650996740) (lf 14430134467) (lf 3391845) (lf 1207006482650996740)) (node (lf 6375612447) (lf 15101313244) (lf 117661435084876) (lf 6375612447)) (node (lf 4228243499) (lf 16108085478) (lf 747672310303211528) (lf 4228243499)) (node (lf 14295801989) (lf 3326217) (lf 999892582744703018) (lf 14295801989))) (node (node (lf 5435957257) (lf 52232775721031) (lf 3375481) (lf 5435957257)) (node (lf 12013838499) (lf 1603338648727339044) (lf 126458199326806) (lf 12013838499)) (node (lf 169328146415636) (lf 974931) (lf 828753600967917590) (lf 169328146415636)) (node (lf 13289160840) (lf 3162395) (lf 13289160840) (lf 13289160840)))) (node (node (node (lf 1204357) (lf 1062970472097415308) (lf 3342661) (lf 1204357)) (node (lf 1220629) (lf 16711885015) (lf 1671244) (lf 1220629)) (node (lf 2617548809) (lf 135805726941383) (lf 134699301863432) (lf 2617548809)) (node (lf 1564855) (lf 7986798679) (lf 747687705076613156) (lf 1564855))) (node (node (lf 10000375941) (lf 16040845519) (lf 3539285) (lf 10000375941)) (node (lf 1269787) (lf 6510338135) (lf 1884262) (lf 1269787)) (node (lf 11476967565) (lf 199018987405386) (lf 134706147213416) (lf 11476967565)) (node (lf 13624729795) (lf 136905573990584) (lf 972878685722574886) (lf 13624729795))) (node (node (lf 647199) (lf 46734814781461) (lf 3359079) (lf 647199)) (node (lf 4228112407) (lf 827491) (lf 9150666036628746534988) (lf 4228112407)) (node (lf 7583703087) (lf 1974385) (lf 8191147077034557440008) (lf 7583703087)) (node (lf 1630279) (lf 3260685) (lf 972874282441506864) (lf 1630279))) (node (node (lf 9731940489) (lf 122610110881991) (lf 3506553) (lf 9731940489)) (node (lf 15235113123) (lf 1099008066820260036) (lf 126458870415456) (lf 15235113123)) (node (lf 105015777091751) (lf 679987) (lf 8191327228716233981974) (lf 105015777091751)) (node (lf 630859) (lf 3178785) (lf 630859) (lf 630859)))) (node (node (node (lf 106663500726404) (lf 6376005711) (lf 3260743) (lf 106663500726404)) (node (lf 14295408787) (lf 1117015867454570708) (lf 125358687682646) (lf 14295408787)) (node (lf 7046750217) (lf 1108012517094375590) (lf 16442523680) (lf 7046750217)) (node (lf 12752191664) (lf 16712130743) (lf 90166933454884) (lf 12752191664))) (node (node (lf 13221666949) (lf 12396716473473078771728) (lf 3342681) (lf 13221666949)) (node (lf 10403094669) (lf 122609909481630) (lf 112162400469046) (lf 10403094669)) (node (lf 15906152589) (lf 16175177957) (lf 6125057697579801018376) (lf 15906152589)) (node (lf 11953868503918561476612) (lf 16376496348) (lf 8191246172719034187814) (lf 11953868503918561476612))) (node (node (lf 1695903) (lf 119311307530437) (lf 3285391) (lf 1695903)) (node (lf 14966579351) (lf 15504023779) (lf 8855446078252865290324) (lf 14966579351)) (node (lf 450611) (lf 1657386792662138960) (lf 1071957875511640072) (lf 450611)) (node (lf 15503843527) (lf 3244303) (lf 999907975907491910) (lf 15503843527))) (node (node (lf 1204243) (lf 8191327264458147414166) (lf 3383707) (lf 1204243)) (node (lf 827429) (lf 1099008066820014244) (lf 126459138850916) (lf 827429)) (node (lf 9076653869361651925158) (lf 2023651) (lf 90166933094432) (lf 9076653869361651925158)) (node (lf 13691871426) (lf 3326241) (lf 13691871426) (lf 13691871426)))) (node (node (node (lf 4630585349) (lf 6375989319) (lf 3211601) (lf 4630585349)) (node (lf 1252030385236402194) (lf 190221015138330) (lf 126458870415456) (lf 1252030385236402194)) (node (lf 7046832137) (lf 7584161895) (lf 134701315325990) (lf 7046832137)) (node (lf 4765294659) (lf 2039929) (lf 828759099599880230) (lf 4765294659))) (node (node (lf 9664798852) (lf 712787) (lf 3408225) (lf 9664798852)) (node (lf 14765162636) (lf 53332689952801) (lf 126456051843126) (lf 14765162636)) (node (lf 129754184581260) (lf 1941733) (lf 8191093033839028895752) (lf 129754184581260)) (node (lf 15369543875) (lf 3178761) (lf 91266445082662) (lf 15369543875))) (node (node (lf 2214731789) (lf 9003002018649834406036) (lf 3391859) (lf 2214731789)) (node (lf 1297089471455674384) (lf 15504007331) (lf 131955623329876) (lf 1297089471455674384)) (node (lf 12282388627) (lf 132507124990128) (lf 999873891047030792) (lf 12282388627)) (node (lf 13356277897) (lf 3326229) (lf 122052770775120) (lf 13356277897))) (node (node (lf 10134659219) (lf 53332287348821) (lf 131953610063926) (lf 10134659219)) (node (lf 1368103) (lf 57731273252903) (lf 131956831289446) (lf 1368103)) (node (lf 16644513974) (lf 1108019663920054450) (lf 6979977248) (lf 16644513974)) (node (lf 44535388921869) (lf 3473717) (lf 44535388921869) (lf 44535388921869))))) (node (node (node (node (lf 548869) (lf 130305886871693) (lf 3547567) (lf 548869)) (node (lf 12013723795) (lf 1549304248956297302) (lf 126457528238156) (lf 12013723795)) (node (lf 126456052375714) (lf 131407143526599) (lf 1103473177297993736) (lf 126456052375714)) (node (lf 12752142490) (lf 8121147495) (lf 828753601907441700) (lf 12752142490))) (node (node (lf 10000343173) (lf 16040714443) (lf 3391829) (lf 10000343173)) (node (lf 117658348609682) (lf 1810645) (lf 131956697071716) (lf 117658348609682)) (node (lf 11879669925) (lf 8121098345) (lf 134702925938750) (lf 11879669925)) (node (lf 13624713411) (lf 136905708437720) (lf 891813892429758502) (lf 13624713411))) (node (node (lf 147339658526733) (lf 14430134419) (lf 3457381) (lf 147339658526733)) (node (lf 2080595991) (lf 15101296856) (lf 123158993305676) (lf 2080595991)) (node (lf 4228243495) (lf 16108085454) (lf 8191102041038283653128) (lf 4228243495)) (node (lf 15369543813) (lf 3178765) (lf 972878686393663536) (lf 15369543813))) (node (node (lf 3288604689) (lf 52232775720983) (lf 3408249) (lf 3288604689)) (node (lf 15235063971) (lf 1603336999258325028) (lf 131955757547606) (lf 15235063971)) (node (lf 1499191) (lf 974899) (lf 7305703369191469744150) (lf 1499191)) (node (lf 14497136776) (lf 3195163) (lf 14497136776) (lf 14497136776)))) (node (node (node (lf 1597573) (lf 1695823) (lf 3162439) (lf 1597573)) (node (lf 5704425491) (lf 15101272277) (lf 131955623329876) (lf 5704425491)) (node (lf 7046750245) (lf 131407143297191) (lf 134699302060040) (lf 7046750245)) (node (lf 1564831) (lf 7986798647) (lf 828759099465662500) (lf 1564831))) (node (node (lf 11074117765) (lf 62128917192781) (lf 3178841) (lf 11074117765)) (node (lf 155033153003538) (lf 123160269340878) (lf 136355548954736) (lf 155033153003538)) (node (lf 11879620749) (lf 199018987405354) (lf 738665108095631368) (lf 11879620749)) (node (lf 14161633475) (lf 2007277) (lf 999900283486847014) (lf 14161633475))) (node (node (lf 1216014783430770704) (lf 48933972254741) (lf 3408231) (lf 1216014783430770704)) (node (lf 6375596055) (lf 843875) (lf 131955086458956) (lf 6375596055)) (node (lf 1450129) (lf 62129856913489) (lf 792708308187611144) (lf 1450129)) (node (lf 1468220762757849154) (lf 3326221) (lf 8191327243009885143088) (lf 1468220762757849154))) (node (node (lf 11879456909) (lf 122610110881943) (lf 3187075) (lf 11879456909)) (node (lf 8338730055520019054755) (lf 1099008066820260004) (lf 131956428636256) (lf 8338730055520019054755)) (node (lf 101717107859607) (lf 1666396739890462770) (lf 972859989864153110) (lf 101717107859607)) (node (lf 113263389532354) (lf 3211553) (lf 113263389532354) (lf 113263389532354)))) (node (node (node (lf 872488965) (lf 7449747535) (lf 3391821) (lf 872488965)) (node (lf 14295408773) (lf 6375956507) (lf 131955757547606) (lf 14295408773)) (node (lf 3288637449) (lf 62129454243941) (lf 134701181108260) (lf 3288637449)) (node (lf 1556656) (lf 16577781975) (lf 999889284209819684) (lf 1556656))) (node (node (lf 13221798021) (lf 12396716473473078755344) (lf 3359067) (lf 13221798021)) (node (lf 10335977612) (lf 1843297) (lf 116560447045686) (lf 10335977612)) (node (lf 129754184630436) (lf 16175177933) (lf 6493992579054663139336) (lf 129754184630436)) (node (lf 11953940561512599404548) (lf 3162371) (lf 8191264187117543702566) (lf 11953940561512599404548))) (node (node (lf 13825720464) (lf 119311307530389) (lf 3457393) (lf 13825720464)) (node (lf 14966841503) (lf 15369789635) (lf 123159530176596) (lf 14966841503)) (node (lf 417827) (lf 1657386792662138928) (lf 972852292208951304) (lf 417827)) (node (lf 15503909063) (lf 3178773) (lf 8781650087062056714310) (lf 15503909063))) (node (node (lf 1543675923) (lf 9076798002144061472918) (lf 112162400469046) (lf 1543675923)) (node (lf 15369281699) (lf 1892455) (lf 9150666049822886068324) (lf 15369281699)) (node (lf 9076653869361651826838) (lf 2023635) (lf 101166210138144) (lf 9076653869361651826838)) (node (lf 13826089154) (lf 3457321) (lf 13826089154) (lf 13826089154)))) (node (node (node (lf 1409392645) (lf 7449731143) (lf 3244369) (lf 1409392645)) (node (lf 1252047977422446610) (lf 15101305045) (lf 131956428636256) (lf 1252047977422446610)) (node (lf 1333122666856742920) (lf 8121032807) (lf 134701583761450) (lf 1333122666856742920)) (node (lf 5033730115) (lf 1693419988264484952) (lf 8191147093527231856678) (lf 5033730115))) (node (node (lf 1155085) (lf 14430150867) (lf 3490145) (lf 1155085)) (node (lf 2214846491) (lf 53332287299617) (lf 131953610063926) (lf 2214846491)) (node (lf 3288719403) (lf 1941709) (lf 738665112659066888) (lf 3288719403)) (node (lf 14295867589) (lf 3211529) (lf 999890383721447462) (lf 14295867589))) (node (node (lf 5435957261) (lf 9003002017000365523092) (lf 3424627) (lf 5435957261)) (node (lf 1297089471455674384) (lf 1876069) (lf 8855446079352376918102) (lf 1297089471455674384)) (node (lf 1466531) (lf 16175186096) (lf 828753600296828940) (lf 1466531)) (node (lf 14564253833) (lf 3162391) (lf 999917871512141912) (lf 14564253833))) (node (node (lf 10403094675) (lf 66526426882133) (lf 1490998) (lf 10403094675)) (node (lf 6912663591) (lf 65428391780423) (lf 136354877866086) (lf 6912663591)) (node (lf 12819259547) (lf 2040053) (lf 999917870841004064) (lf 12819259547)) (node (lf 44535388872717) (lf 3506485) (lf 44535388872717) (lf 44535388872717))))) (node (node (node (node (lf 548883) (lf 1062970472097464516) (lf 3195205) (lf 548883)) (node (lf 14161207443) (lf 14564384981) (lf 131955086458956) (lf 14161207443)) (node (lf 15436529831) (lf 131407143526567) (lf 1103478674856214536) (lf 15436529831)) (node (lf 12752076954) (lf 8121147479) (lf 747687703466000420) (lf 12752076954))) (node (node (lf 11074084997) (lf 14966972615) (lf 3473749) (lf 11074084997)) (node (lf 117659959222418) (lf 1810637) (lf 1867876) (lf 117659959222418)) (node (lf 11879669901) (lf 7449894955) (lf 134703328591940) (lf 11879669901)) (node (lf 14161584323) (lf 136905708437688) (lf 909828290939273254) (lf 14161584323))) (node (node (lf 1187981) (lf 963886882651390098) (lf 3506533) (lf 1187981)) (node (lf 4228112411) (lf 1859683) (lf 9150611993433217990732) (lf 4228112411)) (node (lf 7449600047) (lf 131957436235982) (lf 747672311913824264) (lf 7449600047)) (node (lf 125907840311429) (lf 3195149) (lf 101166881767472) (lf 125907840311429))) (node (node (lf 5436088337) (lf 48934106488855) (lf 3449251) (lf 5436088337)) (node (lf 11476983971) (lf 1603338648727093284) (lf 125359358771296) (lf 11476983971)) (node (lf 11437512784544503578662) (lf 811091) (lf 8191147084731138834454) (lf 11437512784544503578662)) (node (lf 14497120392) (lf 3244315) (lf 14497120392) (lf 14497120392)))) (node (node (node (lf 1597587) (lf 5436465227) (lf 3211591) (lf 1597587)) (node (lf 5704425477) (lf 16711885013) (lf 1736788) (lf 5704425477)) (node (lf 3288653833) (lf 1108016365720846534) (lf 134699570495500) (lf 3288653833)) (node (lf 12819292319) (lf 16712130791) (lf 792723701350400036) (lf 12819292319))) (node (node (lf 13221601413) (lf 12396644407632502292496) (lf 3227993) (lf 13221601413)) (node (lf 1302683) (lf 1008928926440472734) (lf 1966192) (lf 1302683)) (node (lf 15906250917) (lf 199018987208746) (lf 747672307484590088) (lf 15906250917)) (node (lf 1613893) (lf 2007261) (lf 101166210678822) (lf 1613893))) (node (node (lf 1302673) (lf 1531272257522516036) (lf 3457383) (lf 1302673)) (node (lf 10671579287) (lf 6913024067) (lf 8855401042256591503444) (lf 10671579287)) (node (lf 1974449) (lf 62129856716849) (lf 101164197216264) (lf 1974449)) (node (lf 1468229558850871362) (lf 3162383) (lf 1071965575314260038) (lf 1468229558850871362))) (node (node (lf 11879456905) (lf 119311441649815) (lf 3219847) (lf 11879456905)) (node (lf 1351717) (lf 1099004218327990436) (lf 8855473108646722584676) (lf 1351717)) (node (lf 105015642841239) (lf 2023669) (lf 828753601236353050) (lf 105015642841239)) (node (lf 113263389532354) (lf 3244321) (lf 113263389532354) (lf 113263389532354)))) (node (node (node (lf 1409359877) (lf 5302214727) (lf 3490125) (lf 1409359877)) (node (lf 116558232961156) (lf 190221820510282) (lf 1753174) (lf 116558232961156)) (node (lf 7046832165) (lf 66527500755045) (lf 1103478676869480486) (lf 7046832165)) (node (lf 1507504) (lf 16577781943) (lf 1071946878650482724) (lf 1507504))) (node (node (lf 1122313) (lf 5839167571) (lf 3391835) (lf 1122313)) (node (lf 14765211796) (lf 53332690018385) (lf 8855446061760190873654) (lf 14765211796)) (node (lf 129754184630412) (lf 1974509) (lf 828752500516749320) (lf 129754184630412)) (node (lf 11953940565911115702276) (lf 3260675) (lf 972868784883367974) (lf 11953940565911115702276))) (node (node (lf 1187857) (lf 119311307415701) (lf 3482023) (lf 1187857)) (node (lf 158331889238032) (lf 15369789603) (lf 8855473099850629562452) (lf 158331889238032)) (node (lf 1499315) (lf 1657386792259289136) (lf 74773770665992) (lf 1499315)) (node (lf 1035945575865442498) (lf 3195157) (lf 999910174930747466) (lf 1035945575865442498))) (node (node (lf 1812111379) (lf 9076798001593970114710) (lf 117659958689846) (lf 1812111379)) (node (lf 15369281669) (lf 61029942616135) (lf 131956697071716) (lf 15369281669)) (node (lf 9076653868811560468630) (lf 2023603) (lf 91266444738592) (lf 9076653868811560468630)) (node (lf 1679437) (lf 3375413) (lf 1679437) (lf 1679437)))) (node (node (node (lf 4630618117) (lf 7449862223) (lf 3260753) (lf 4630618117)) (node (lf 1252047979033116695) (lf 15101305037) (lf 136354475212896) (lf 1252047979033116695)) (node (lf 1333122667527847944) (lf 66528037642341) (lf 134702523875376) (lf 1333122667527847944)) (node (lf 5033746499) (lf 206716307161192) (lf 792724800862027814) (lf 5033746499))) (node (node (lf 147335631970308) (lf 14295916739) (lf 3514795) (lf 147335631970308)) (node (lf 2214846487) (lf 1585320401457315920) (lf 8486457149184428113996) (lf 2214846487)) (node (lf 4228259887) (lf 7584211047) (lf 6494001586253917896712) (lf 4228259887)) (node (lf 15369609413) (lf 3227913) (lf 8781650069469870669862) (lf 15369609413))) (node (node (lf 2214731785) (lf 9003002018649834291348) (lf 3506547) (lf 2214731785)) (node (lf 11208532131) (lf 57731139018789) (lf 123159664394326) (lf 11208532131)) (node (lf 1466515) (lf 16175169712) (lf 8191102043237306908684) (lf 1466515)) (node (lf 14564237449) (lf 3227927) (lf 1071978764487688286) (lf 14564237449))) (node (node (lf 12013707411) (lf 66526963769431) (lf 117661435084876) (lf 12013707411)) (node (lf 127005875298467) (lf 61029808136231) (lf 136355548954736) (lf 127005875298467)) (node (lf 12819194011) (lf 2007269) (lf 118754235842592) (lf 12819194011)) (node (lf 1495239061920104516) (lf 3522869) (lf 1495239061920104516) (lf 1495239061920104516))))) (node (node (node (node (lf 1161964990027153412) (lf 8707854107422429315212) (lf 3227973) (lf 1161964990027153412)) (node (lf 14161240211) (lf 15101272279) (lf 136353133035596) (lf 14161240211)) (node (lf 3288653861) (lf 127008828350631) (lf 1103489669972656136) (lf 3288653861)) (node (lf 11946770586) (lf 8121147447) (lf 8191102056431446442020) (lf 11946770586))) (node (node (lf 13221568645) (lf 16040714439) (lf 3490133) (lf 13221568645)) (node (lf 117659959279767) (lf 1826911) (lf 131956831289446) (lf 117659959279767)) (node (lf 15906250923) (lf 7449698347) (lf 16442523728) (lf 15906250923)) (node (lf 15235326147) (lf 1121531563521802424) (lf 101166210482214) (lf 15235326147))) (node (node (lf 1679501) (lf 1744981) (lf 3539301) (lf 1679501)) (node (lf 6375596059) (lf 6913040483) (lf 126457528238156) (lf 6375596059)) (node (lf 1450033) (lf 16040902862) (lf 828759097586614280) (lf 1450033)) (node (lf 8412670172895966150788) (lf 3244301) (lf 8191246178216592326704) (lf 8412670172895966150788))) (node (node (lf 5436219409) (lf 52232641372183) (lf 3473785) (lf 5436219409)) (node (lf 12013887651) (lf 130307497435301) (lf 8855473106447699329120) (lf 12013887651)) (node (lf 11437512780695877238806) (lf 811059) (lf 82470352060438) (lf 11437512780695877238806)) (node (lf 1663051) (lf 3277083) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1597603) (lf 5436465223) (lf 3227975) (lf 1597603)) (node (lf 1243039678052057092) (lf 16711950553) (lf 123159664394326) (lf 1243039678052057092)) (node (lf 7046832167) (lf 1108016365720846502) (lf 134700241584150) (lf 7046832167)) (node (lf 12819308721) (lf 16712130775) (lf 101166076461092) (lf 12819308721))) (node (node (lf 11074183301) (lf 12396716465226540220432) (lf 3277145) (lf 11074183301)) (node (lf 1269907) (lf 123160269340830) (lf 2031736) (lf 1269907)) (node (lf 15906250893) (lf 199018181902378) (lf 74773770272776) (lf 15906250893)) (node (lf 55531042086981) (lf 1941725) (lf 1071957877524906022) (lf 55531042086981))) (node (node (lf 1695889) (lf 1531272257522515988) (lf 3391851) (lf 1695889)) (node (lf 14966579355) (lf 6913024035) (lf 117661971955796) (lf 14966579355)) (node (lf 16174686353) (lf 62129454063665) (lf 101164197412872) (lf 16174686353)) (node (lf 1468229559387799623) (lf 3211535) (lf 108858631127110) (lf 1468229559387799623))) (node (node (lf 96766755176584) (lf 122609976533143) (lf 3416479) (lf 96766755176584)) (node (lf 6778298403) (lf 9003074083391570215076) (lf 9150621013826612281444) (lf 6778298403)) (node (lf 7010591510958326464662) (lf 2007267) (lf 747687700647411744) (lf 7010591510958326464662)) (node (lf 13826097355) (lf 3277089) (lf 13826097355) (lf 13826097355)))) (node (node (node (lf 2483101701) (lf 6375989323) (lf 3178833) (lf 2483101701)) (node (lf 1237015) (lf 190221820510234) (lf 125359358771296) (lf 1237015)) (node (lf 7046733833) (lf 7047274597) (lf 134702523793446) (lf 7046733833)) (node (lf 1597507) (lf 16577650871) (lf 828755801064947750) (lf 1597507))) (node (node (lf 145136608681988) (lf 696403) (lf 3440987) (lf 145136608681988)) (node (lf 14765211788) (lf 53332690018337) (lf 123157516910646) (lf 14765211788)) (node (lf 129753781928076) (lf 15906676941) (lf 738665111048454152) (lf 129753781928076)) (node (lf 14295802051) (lf 3482023) (lf 999890383050244134) (lf 14295802051))) (node (node (lf 1140957193) (lf 9003002018649834406084) (lf 3359091) (lf 1140957193)) (node (lf 1297089471455674384) (lf 15504007363) (lf 126458065109076) (lf 1297089471455674384)) (node (lf 12282388643) (lf 16175186156) (lf 8191327221019652587528) (lf 12282388643)) (node (lf 14564253893) (lf 3227925) (lf 118754235842640) (lf 14564253893))) (node (node (lf 1812127763) (lf 1777753) (lf 123157516910646) (lf 1812127763)) (node (lf 125355399856260) (lf 61029942616103) (lf 9150666050922397696102) (lf 125355399856260)) (node (lf 16711622839) (lf 1859795) (lf 12348882976) (lf 16711622839)) (node (lf 44535388921925) (lf 3391797) (lf 44535388921925) (lf 44535388921925)))) (node (node (node (lf 4630683653) (lf 13893198023) (lf 3342673) (lf 4630683653)) (node (lf 118209782145171) (lf 1843421) (lf 1835104) (lf 118209782145171)) (node (lf 1400875) (lf 7584161893) (lf 134701986414640) (lf 1400875)) (node (lf 5570617411) (lf 206716307161176) (lf 855785095410728998) (lf 5570617411))) (node (node (lf 1207006482650996740) (lf 14295916691) (lf 3375461) (lf 1207006482650996740)) (node (lf 4228128799) (lf 1585320401054597152) (lf 116561923440716) (lf 4228128799)) (node (lf 7449485359) (lf 62129856897071) (lf 828753600028393480) (lf 7449485359)) (node (lf 15369674949) (lf 3260681) (lf 1071947978162110502) (lf 15369674949))) (node (node (lf 3288473609) (lf 1761367) (lf 3252619) (lf 3288473609)) (node (lf 11476967587) (lf 1603338648727339076) (lf 125358687682646) (lf 11476967587)) (node (lf 417813) (lf 974947) (lf 828753600833699860) (lf 417813)) (node (lf 14497136836) (lf 3277079) (lf 14497136836) (lf 14497136836))) (node (node (lf 14161191059) (lf 66526963769429) (lf 123158993305676) (lf 14161191059)) (node (lf 12215181474) (lf 108203214782563847118798918) (lf 1103458883646619656) (lf 12215181474)) (node (lf 12013887643) (lf 2007253) (lf 122052770775072) (lf 12013887643)) (node (lf 112713566560397) (lf 3359031) (lf 112713566560397) (lf 112713566560397))))))
set_option maxRecDepth 524288 in
private def p11707 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x197e32f84448017002c01c446186da0dbc186443188621182303c2c70706181a1dac15107160ed234ac2c501da0baa349c1550312060a348c14702651a3e33182e88c8f03c4323468d835e17aa2f8c1df004e078a14cc5f1053118ee21a863a8d1705440b043f985960e0c1fc4689884e11120dec1bd0cc909d60d6866484870da4127409f8486027c13a46878c82118a025c0670095188e19086228d0b002c07b4683829a0d7226bc14b02710bbe19e84d6838b071407a82ee879f118c1cd40c5818a0f3a30fc0610c3d1a0602e80d6801b089c006466986fe19a22f6c05b0bd918b602d862c88ab019422a46118026184231fc01b0c7d174e15285d284db020413640a18102028233fc22b05790a2e14582c2875f03c41d7467d86e617ba33dc0dd02050b8e0d782e28cf30e54168830c8cef048c0c34675857608c216cc2d900210fe61fc839c8ce7032c133809a8c7f016401f463588ce0e8206dc0bd01b50fe61da846082370fe41f9811a8a970b4417545458a9615122e9c33b0c7d174619882e88b7b05340ca45b18c6a00fa1c8c39102ee0e922c2c40503610bf617e85bb0b620bd42de42fd85fa174417b85d285fb0be417e85dc8a97041c2a545378b0a044429b458b821a04242c5455582121552338c2d10621187e1df84110c3e072a136c0cd04da028a337c2a304ad19b60ff866b834607b2334c23b072e0de2333c36702c117d616482de863b0c74333844305c20d7c1b3839d0bea0582333c3f908ce05841b1839c86cb03c40b083f907f6110c21382e106ca093a332c2d105d10ca619e82cb0651198e0dc81c3002119861c683a486d70dac32fc4270499197622183f88cb70b24170465986460e7232bc1e906510ebe18f82e0874f0ebc05b438f871e0e9a074c0e50201039e07380e906f1195608c85ac85c70b24171435386a60edc23346218c42072a329c01303f200fa328c02f012902ae0618077015511ae00f846a8c9f00cc008464d84360bd40e6464b831205540c04649854a011c05c4647858e0b82322c431087d17f616385fc8c870cc41ae46418846110416f8365049918fe023820884eb0e5c13a463d8476096231dc43905790b4e16a82d3002118e60a6819286b305341ac463785920cba31ac3c5081918ce14f80b88c43188401b46318676081a21ec04f0685028606680a0801b003403e807f03aa0c0e181830906f110de15183b0879f05041e74205853a081214ac43d086e0a52317c211080518b600981fb006e0a5e14b803e8c5703440504629801200e230dc0d307510a86142823b0541185e15d822c8c0306640e5403d878a00f22f6c1fb007d178e15d80d688e3026c071800688df0dec1d8446d88061802235c24b011d11960d081d488bf04c41d8445d804a00e222dc1990399069e0de83370bda0ba20d2c1a7034a0de20b9c0c7080505c6051839702e105be0b7837502e5115e030822c88ab084430b445186f6178a226c0bd013507f611581fc887b119422d441388de104a216c45f08590f5e22f83d6880711ac30d43b388d60eca1fec40307f910ee21e843a884f10f42134415887a1052224c4550899110e22a8442876b11c41da443188e21122200c4010861107e200841e88131004204442f88a210ba1f7c45107dd1016236840486d711741b543b588ae0daa003c3b5000d0ece1d980068c4b02ec31242eb86fa0baa12cc37f04b10ba61be82e885e30df417842ed86fa0bb2177c37d05dd09761bf825c84af0dfc12b425b86fe096a1d2c37b07490e9e1bd83a68c4f0e342f7462580ea02aa1f0c46b07c1188e07884da8bff037407b4021804217fa2f4c0250bd118861f183b8879b0bfc22c844a850f0a1c161404b80960f342358417045d187e001803684e70ae4139461d877a106a30dc3cd00951166237845906d5186600c80368c2f0ae4118461581a209ac051440788be101a1e7c04b079e02aa139c04b046209cc1e6461382d2064a205c0dd0815184602b803d006e0a5e1de83c6847308e415482968c1f0aa4272460d846e093204cc05d017a035404c83dd07d9182e01185e88c13107c20083ca87e711541f9443588de10d2211c46f0845181e18a84da8c0b0fb41dec45f07790f1623683c48bfb0b841b585fd087d0f461e8804a881f117c2074603804600e21eec45f07b90f6e23583da881705a407f43e788a20f9a1f1c46b08150f3e1f1846d079d18061f480d68bf3018c06a804b0bf20fa22ffc06900710fae1f583d588da0f522fec47108ad113e237844e8bf7019406a45f988d60f322fbc0dd01fd114e06e8100876f0edc22942a186fe06ec15082568beb118c1fbc46f07ed17ce1c8837b02ee0e9a070c0e100210ffe23883fe874708dc1274289871e0dec14483a282cb054407d816488b7116c1b5443388e210ca2f8c43308e211822f7c37b074517b61b785e08bd708d412645e980da00e20f5c1a903d5179e10f81a903e5179611280d104de0ab21efc41101c711441ef40e181c2038c1bc45e387460e341c781d4875308a402942af86f60ea2155c22d081609ce235841683d7087c0f5427184e60dcc1384051855e014415545e1854a0ec2196c1e90659136e1ce82e109a3118c220c46f088113360f48298847f08fc268827b09b508fe13e827f099908f611e823f0021177e15482390529) (ReplayFast.packedGroup 6 0x15ec2b480990aad0d5e21e867883ab17c40ea83568897170c08785a886ef06dc358435d809a177a0c1c68303050c8603e81e0831b063402942d787560d7212cc2a306ee0b5c12c4135826600ac09a40318062096213dc49504f6123213ec49504fa127a0c1c321089505d60aa81830a8e05d2225c32309e9028605080b4879f113c22542df835e0f3c1af83610cbe0b7a09bc33b008e04da051c07901450d460cc81b0860f083c0e541f3867207ca182c25500fd0a6e19e835084bb0a8c12e42458536091210dc57f057617620e7c21b039d0696264831f0989056610681f9045a010630480408203099413185c681670e14296407d88a601f406e80b3060a1af2059c0b3020217da059c45300fa037418386bc80fb009406e85f702b202cc2fb802508a60e542e280dd034a01f416880f682b305642c740b38b0e0084059458783b200942e280dd0bee114c2c383050b2203da2c3c6790b0d040606e85870cf204022c8c1b90cc6021c0ab458f8cc603da2c3c0250bfd00ae01580f68af3088c0f6406780ce1ad215bc2b70af20ad42be42b7856e15f2025c213009515d6111866a86030b2c180414381e61a3a0a0c1430282165a02cc0bb00b115c6032858e81ab02f406a4333841e1802102c33304090a1e02b86be8273098435940e1866a04e2061c29d050d00be01780e080b3016406b4077818601da16bc09301220b5a1e7c1af04fe0f3a2acc6870741155619a81f28a87053c3214541871a19c42fb854a88cb079423281e289e7097c028430d85a213cc186435386a60e72145c29b051513f619d83b089f713ec19e84fc8a730c643514537858e1b22297c20f045d102600e81b1081200fa296c27d0d11038e10780e28a571b0c31043eb8d720fac235411784560d42085c44107ee199c17041098212042c2958117057214da08bc587022214e2085c52d022e042c2a182b90a81042608485710b260ae42c841098aaa14bc0848575057216ea297c52f057215622aac5550b711a0e19a86828d9306bc16f469b85a21a6a363c1d30ce11b161eb808e830f02bc0c3812901651a5e1b683b083ff07fc34b462f80ca18ba0d2c0dd0349009e01380388d5f088c357445b841e116a361c3ed077a1b02139c0c104e51b0602e8036868b0f741f686b8844f0d241a241d5844e075235ac34f0add012e1a6804a84e7084413946af80da014a327c0bf027a100a0d2c1a50c9d1ab606880a28ceb019c1a78230835708840d5464183ea07aa06ac05d01a918661f780da8b8b0df42ff458f841e19d22c0c033038d15be0fb86b48a9f0184118861d006d14f6304822e8a7700140e545358a6a163c2d681090a9d14d629d8111021614d229dc583022e14fa299c6ad0b8914ae2b781110a5514b608b810b0a5914c629d853d0b0214c429d853d0b0214ca29ec53b022a045c085853c8a63043c29842bf84560afa2c0c1110232045c2c0411b823605822d8c1af0be916761bd84ae8b1b016c31881f90b61162603086188a8b09fc24d44378d5e127a180c38b060107ce1bf8436835706ac0f943cf8c820f3a175c33905d514ee2c485450a7516262c4810d021216322c4c5890226167206cc2b901b108f6151823c806300c412b44f7870e1962279c2290685096e151825a89df13bc18d8321064613b2277c4f709e60c6427744f7862e0c7c27b4017802e00da03bc07701351afe0098036881310241e546bd804a03dc35dc33905d11ae603285e281cb039407f45478102151a011c023012906a610f81a903a90af60d1863a843b087410982bc8d6f01e405246b5841a08ba11ec23d04ad178619d85e08563032c13182b08d6708643004651841e09943004631842a06740e54621856e0304340461f849606c2302c1bf067219922f6c05d01aa181401b459b808e18c20e2c33b038903ce19c80f2889b02f415840e38c3e038c22680050002188226bc44105c90b5632581890246064a022c04509ad03ce16a80f305d5162e05c80b700f619420adc011015e056a120c3970481151e06680a286f300742f642b180e6026a09cc14d027105c602682b082df05c40b74157872a055c1bc435b8a8e14d42c5858282af055c1ad45478d66151a1adc15900210d1e1a3835a8a9315242cd81190a85152608781110a911ace08981070a7d17162a785c5021a16b2358c2a3047a004404882588d5f0aa424a45478b32162c2a3407f8062025203ec07d00fe0de2356c6ad0b3204442a34631854a18c2356c10f023214fa355c29f07611aa611281e28be3078c2f880388d4f047c35342c3853e0b0a353c1e7065d0ac602782b085b30a8c12c42d785ae0b6231ac63505c11a96304822c83fb07a40fe4635888618d2268c4d107411a261cd84d189a2196a171c68905c51a6634c84ea86cb0c7c1b2468d84f21a32351c2cb07160cf4180c0fb06011a860d7860d0d120b9234fc22905591a761548492899f08840f7424184820de21eac3d50819133611c84c1099a133a0b4c16903011a6e0e182ec8d330cf4274463b844207b2188c3930621176e0e981e28623074c18844cd846e13322bec5d70afa0ae42ed4383870e0e0c25c415b82b6060a2efc04f0559056e0ad815d00210dce0f482a90c76177a128c37304a217ba19bc0a9099906f619b81bc8d2f068c0f8466982aa19a21acc33506b1)) (q (ReplayFast.packedGroup 6 0x60e15e85a4827f015401f413d80d201ac29f86550b3104ee12f826b01c6158201dc03b025f156c03480b580d614ca01dc04f008616b40eb85a104d2169c02a81fb00761664036853f055604a42d780b503521694113856e8253084c0e040b58b42169c0fd804300aa145c18181ab0b4a0834116806f85660d7201dc03b028e076c03740438b4e16ac02182b90ae5010e2d5812f0b4604a42ad85730b4e084402a80c1008602d41e882930a7e01b412e8598808704fc2d3821104e614fc0368599027a04ec2cf8597048a10641e2804304861692021c5a700aa010c0fa81fb030509ce09f85a704220154149841b045a07d40fc81fb0b4a060e2ba85a0827f169c10880550b5e04fc2cc806d0a7e060c2d281f9055608b20c1c5af027e1664036853f0ae6169c139818308aa0aae149841a830704fc2cc806d0a7e169c1088055009e0cfc0c185a10526106c152c22d03ea19aa149c3bd050d09ce2b985af0b4e02d41a585ac827f169c09f834d016a15ca094c5ab0ae601ac2cc85a70252165c09d80b504bb0d3c2d6412980d601a4094835a847b15e42d7412f8b5604bc11e85e70b4908f62d38211047a106c1de825d0b3201ac036855b050e14fa12ec13d0276167c121859684b7076429f4243852605f42b6423d8b4e015411681f90ab601ac1218598825f169c2d58211047a156c0358599048a15cc2d3812f082d091612185a6847b08f42b942438cea16b211ec5ab0182169c10880550806105c11681f503f208be0f585a48147028c2b0405f87d2017c2f142298b6a17240868552843311dc0e9c473045611e20e1c489095a08ac24f41c1869608ba0ddc3ed07ba13cc03b41af84520b020c4c37d03a505d633281d70a8105a60aa816902e902e61b383ae80f70984133856a804702e405b807b0045061e30784de830707ec155845a814f08340fb8456814b0f6c1f18267043214ec3394009814a029c004804d007104062e581010aca09842b1415b8b4608642d54093850a056c04981c104b5056e1bb823c82170d0c246404780e2042c02381bb0ba6042a023c10b0c92011c15280b700f60cec03f820882170114076818904ee056c0c1835f073a118c085818709ad056e0d7804501da0b240ad41af86aa062602280ed09a1003e00786848307136c1c3847a82b7136c31a8387048902d6032827281670a9c15b404580e203cc02280b5094a056c26180f1059202cc30386230c6a1304263838704ee090c258415b8aaa0a8c07882c90cb618d426d8445088e09dc1b18385082a0ff40b0808904ba18f40d684e303fa137205ac0450306056a022c28b02b603c40228489053e062426c82c90cb60c7426d843f01120d842198337016906260d783550ab1056e07984a481fb192c09380fc808b0a7c19a86390582011430d835882b3016c0ac4103897e17ac26040f381e6062419c80f30c96048408182f081fb06240c940f383e603cc07e824501e603f434184bb00e20e842338469076e10ec083c4b7043a12c2081c1c30372056a079c1f301e61a0c19c810300e2152c1c3865908c6113c1778353028e04cc18d811f065a12f2079c3390a960ce41be86ab01e609fc341832882071a0c07982770586027a079c0f305da0b44162835700e20e1c1cd8463089e0ce4341810306560bbc08f869106a5040e03883870736118c0a880f305da0b1411b845881e706b41ab833900e20e1c341854b01e60d04081839305de0d4c2ca81070b7d0e4e1c3839b08c6108c30643578d0601c41c3839b08c605441ab81ad05da0b1422c823709b10d5e03883870736118c211860d09b10d5613b82c2868709fc24f432b85de0caa0b4c0e902d10a4614885f08653126424d8327863611da190c1e906520f3c29c431b89ee10c429c430f8d5211920c1c489091a060c24f42ff858e0bfc32282e085df0bbc26c42a9855213a2186c31309550906120825885f30cf4278424185f20aa4189824085530aa427042f989d20c4c27242f587060e7216fc2df05ee0be42e642df8b460bd42d742bf8bba170419385d484b31a74275424384b219a210ec22b022e0afc33f8355043a04fc06085f8830f06b4044825c81fb0df407e418384fe0b7a06cc06501b1057603280a081c70174071404b827e012a0a1c15d030d018e031864e825f030431740d9841e185a050c0c101b1025635b80a080fb04dc353859a80e31a0c038818306721a0c012839905a2181407f854b0286025403e80af02ba19dc2fb81790522112a04ac28b02f20a7c0ca82430a961a6c0978633016e01ec04a42438256162a07fc0f301fe090a122c4b704fe12ca121c3930d8d090615484de847f01e435641d380220b4c12040fd86721aaa04fc545091500963418323063613e40c183390306152c16882e900661a0c012837d0372027c0ab83b10d26021c1224099873e118c21183f704860582042c33902850096012868300e30c8c18d84f8804b060c3028683030600940e18071007207641ab407183061a0c168809f07320a440f181d100e20e541a1830e80e3060c1be802503860b440dc8683013e01f41cc829102ae058c07e801100e2021404c407d864608fa012c1830d06027c168839507320bb414881e5004a00e403e843d061d027e168839503a619c407e83210cc60c3404f432186420bb204cc051086e) (ReplayFast.packedGroup 6 0x42af801b0b4e16a42d281f9003214fc02d803f0796107c106822d04f2163402040398072010e308853e80730774002c5a70b420de41e3840f0c5a14fc000855f003600e42d48005049201540248379078e101c20783c303f6010c0cc833308b606cc1d9838901de0c4c0a985fc80ab00042af807300ea15842b6826d0a8e084c2d1400586f20f1c1eb805b00360154002808e80730de41e383d700b6092c235800500a9009e2d3805b0002157c00d80390b52009c2d0824b06f201541e380050d89009e1a485a70002157c00d80270b4a07e41068062804f009c12d80010abe006c02fc6410031009e01c83490b4e00042af801b0b46083c03181f503f216940d1863b0b4e168c10785a90692000c2d582b50a9e009c29f4057841e00042af801b00c607e42d281f500b60aec2b8841d07de035c060863b0b55010e1078056807300e402483490b4e00042af801b041e010c2d0805783f6018a021c1dd00730d242d380010abe006c29f862d0b420a1c00c83c103ea07e420f85a5007211542b9402982720f54235401d81a201b42b040178b1218740534013844a014a000c0010566004c2ad8029016215cc2b680bb002e16842d3806501ae0fb41de858900be14fa00bc0130ab615cc058856d0176000415985a700ca035c1f683f1077a107c00e85a3041e11b404f853f002e08c40a485830256166200ec25b0026156c2b980b10ada02ec00082b30b4e019406b83ed077a145c00b858302621aaa009c09f003a1684000853f0566169c2d6801300ae006414381f503f20f042d2841f0cd615d410585af069608c2006c0bd01b6099400683e8803b010c00e8003003201fa036c0db0ae500661438057052d00060018603000100361f183db0396001404d40018a7e169c2b980010b5601b42d080190b5201bc2ad80b10ada02ec35c800d03761582037c06500260a1c1dd83c5007e194c0fa8182801b00042d580190bca078a000c00d0002158403c806d00dd00062d380190b52032c13180830a7e01dc1ed809b0ae600042954083803216a413180970b4e0ad4153806d0b420764138848e80ef098c2d6806104220ad420b842b04620c8c141406d80da027c29f406d803206b401a81e480d7089406782ac80a314fc1de806c8033169c001807f00a2168401a85730c5a156c058856d01760062028c57300a201ac2b0405183ae168c0ee80510a7d01b6143855b0a6604ac29a405181c6097c13380510b5500e615e85aa803314fc00c85ec801b01dc006838f0072020c0df85ad0b52169c03685db0ae60aec24b8499062a1272036c00d007201b404140b58902121c18a8482810716a42d385a103be07ac2d281f708fe0aec2b94039854201da006c5a7048e000c12a82530b420a1401c81f5001a01fe301853e805f0c54186400d8a2e018400c858907760f04202841f06a206c40da85a3032e066c2d285ad035204a416e85af0b060034184802e807300e42d3828508fa123c11585bd092500e612a85a10b4e091c04185a3033200e404f853f003201fc2c4409f8006180a01cc2550b42000c0fd855b005215cc058856d013e00e429f409f8176019412f858907720efc1f083ef01ae0ae42d5823f01561582041c28d04aa16842d6808303ee08ba041c071090d01fe2c283ba80ef014421b85aa80df01fc2d0406d8006009a035c079060901a604f82af0955018e02d853d007d017e001803880ab07ec204404d800618a40ee85a10c2a16ac0ed85a702b6019415c804d0042156a021c1fb0b4d000e09780030b5615cc2d382b904220154021822d083a0fbc0ae404d83f61a941bc4003800605c2024c1db0b4500ee0fc81a30b49000e2d3825f0006168401d853f0b120ee41df83e307b60fbc19985a304d209bc2d4856100c6167c064857305761a0201dc0030b42169c02a80690092156c2b985a304d209bc2d48561057600ec30c83c88093000c2d080690ab600742d381fb04be0ccc20683c500dd000e2d380030092083c2d181d70b5207642b9853f0b4e0aec0268059877e0fbc340404d8a7e0a1c05a855a8007169c00185a903ba14fc026857280070164001806b00be1582035c5a70ae602f41a2806384be000c03b817b0ad9017e0b680830c5501662b9859f00b214fc036819080b302fc02f855b0006169c02a8013009a16a415d86c107720efc20183ef028201640bf856c80bf169c034806b0a7e16642b9804d00be16a2026c2690276168a001c04d0ab601ac001853280bf02fc031805e809b01342b940438086169c0fa81c08147145c1d8404d800614fc00980430b4e1b041dd83c5009a16840d5813e809b000c29f80130d820eec1e2803b86f2169a001c0690ab6169c00185a103f600ec2d48573057601b42cc805506f20f2c20f825d0465000e001804183b2168a001c0690ab600ec2d480430b4e01042d081ab0b4e083c2b980690ab600ec2d4804d01b2106c20c840f078a18fc2af806f0006072c12f8265014501be034813f0ab501062b980690ab6169c02a81fb003a010406c403b8b4e015401d85a3027a156c037806d0b32089c2d081fb003a16b41a7852f08320f1409f422783ba01be09e803b0b46010c03785728427097c19941c183f216940fd82bd0b4101be2ad853f0b4e083c02a82930276106c31685a100de08b40d5c1f503f2))) (q (q (ReplayFast.packedGroup 6 0x4940c24017862e191a008c0290741003e147800480170dfc1cb823b0032039c32540058c4e0012004c0dd005500160028021001200bc22e80e080130b0c01381c30be600dc12f800500120b0c00785d70ace098c13285d90b9e00f41ae800a801f12a418c84ac801b003418b831909450036250831f094d00162f9803704be009c1618005001a003c01f80390bde0e040f1830f03920424008400f800a17bc2f9837105d619ec1c0800d0586009c01b81e30392003c008848d04f2070c114401189a611dc24d8499046a054434c82cb06320f32007c2af0bde0dd40c781230301003600685ef06e21744198803704be06e42a181d4801b079400681a103c50036013800503ca00e40e3802d01c1001601d8005054617cc2f7825106ea0dc41c6869705b200c400680210c1606dc0c983a7020a1ac40be80ea801b094416c8091054600c40db82a30bde1a5c1b88375000a17cc008803f01d6049c29840058546001433e804104ad001601d800f004e00cc31380f701ba037c15180ed0be600dc12f8095058617bc12883810d2e0b642aa812d000a0c3c1a08089035a097c0f88035057e097c12c82a900f6061c00b82ff02a2003201ac2410a910016151837b001e009c01986270bde15541a0825105b2022434b812d08be03dc06e80ed0be600dc12f8095058600d422e81d9009e0d740f680050482040417e810f0aba16cc2db81f90905001616185f3000a11dc274815101f6046a020c2e708dd00fe3138104807b089422840238042008a01dc67d0cdd00e6007858103c900de1448494805f013c0a78346805309f4145827a804f0dec2f0401f83d20a5200ec2cb0cad006e0dc8664803308ec0494017863e03c4172865d02c1005614e84fc8027062c0c9400d89760cf425c40058166086c2be40038ae6000600185a70572019400c85a5042e00042af800d0b4600142d0801f033607dc00b822d0a7e106c0ed84070c3e16a2002c00d0b46000c2d382b9018200042af81d9000a14fa006c0030b4e030400c85a5033a00342d080130b520984183841107de1ae2006c0190b4a067400185a70572019410b81f7002e08b429f841b001a103c18340138006169c15c80650182077402883ed01ad0036001826104ce00e42d44005802a0164360400380321694001820d0b4d000e01385af000a16a42d580010abe000c006853f002a017436083bf07de0ea4014801c801b00042af85ab004e16bc00180130b3e006c1d480cf0ada01d40688561017e00142d485a705760fac00680410b4100a615d85a6804f004c2cf8145000a16a42d380bf00ca0aec236401b80ca169a009c0050b52169c00185ab0c3616bc00985a3003216940ce85ad06961934207841b0ae1004e00180d3002500162d580270b4600642d280010abe006c017800504be09ac31880290ac100be000855f0036168400f80190b4a009c2d1819d042a0acc14785a700ca07dc116841b081e101c2d6845b03660bcc16d802f040a02d200dc0190b4a009c2d1819d042a00042af800303ba169c29f85ad00ca005401b805107720f941f181cd05be0ea4067801a800b009c2d080190b4a169c0fb80650b4616b4002856d019e00ec297841b081e116c34f82de8077000c1a583a90b5d001600c85a50b4e07dc03280010abe08540018075000a156c01d8067025216642d7861b0b3e03140928596807702ec20e83ef0bf5009e00c85a50002157c0eb82690b42169c0ed853f002e162415983b907c201ac00dc6250ad9006600d80270ae6169c03281ef044216ac00c80a080530f7c22640198052168400c83ed077a162429f804907d200a42d083ed077a162429f85ab0ae600640528039809a1582014c1ff003700142ad4019803200a400d81d90b41006e00d856d007216ac06380010abe01d42d485a707d615ca014c0390b5616a42d180010abe006c2b68075000a156c01481ff0b41006601c85ab03ce00642d34039899e00142ad802784060804051401b8b4e16a4002855b003616ac110866d0b4200042af80270ac201cc23583d307c619442f385a2804f006c2d580cf0442000c040862b02aa06340b7401b8b4e16a4000855f056a15cc060806501ae0fb41ee82b10ac2033403282b50182035c1f8841f07da10b41f481e7000611540138052803314fc03085a90b4a00042af853f002a169c15a8211006e153c1dc83bf07820f8c217841f045a07d4013801b0031009e1f18211056a169410f82230b4616bc130834b039e0bec1838283067e0e740cf81730531006e2d485a7056a14fc10880010abe005401b83c1083e0a9200cc5a1027207ac2d1400580860014000855f003201cc2b080750ada03342d3801b0b5a07742b985a90576009c1a5834f0b5e166435781590b49009e2d380050002157c0ec85a3041e07742d485730036015c01d8062803300e401381e30002157c00d8019004e017c29f4027800a07642d38005007216a400c80010abe006c2d1803f03ea009c04783d908020af42d58261056a0a02013c5a7004e00e400c8005034600fc0fa80550b5a00f41a5823c807b169c2d1820f00b600042af801b046200f420c4055848e16a4159822b00d100fe2d385a3007216a402d80010abe006c01f83cb083e03642b940198072169c02d80010abe006c2d281f9007e0f1c1eb808f000a) (ReplayFast.packedGroup 5 0x9fc00c84690876119c1db821d098d005618d81d30535004603880130032119c1db844909a6002c00b868305de12cc0d38011022e0c0426a4011860212f2005c0130d06005c0058463089e10d40aa864b0d26069c0088121015202bc07980f50312133400a4017894a011c0048045004a002c231844101da196a00ac6990035004e009800f032a005c0bc4013853e0054096800f002601142574017853e03f400a40098012178200ac0090761004e0048014801b05d4002400986fe00241d680228013002400682d68013002400680130a2a007428f40138012004c08c810d0a31004e0048503003a142a004c00d075600240748133001a0df41d580dd026900260158027002e0df4185850b0a4e14a408985210a260084004840b002614942868523005a143a015c0170056142a016c1fb0192012a015c027002e078401081130a25009e00b800d0a3d005e00b837b001a184c0bc4017801a005c28e40218066171200bc1190a1200341d6837d0756045428080dd0b8a0024019820909fe04d428380e503f6009400b401d801a04440878504802700341be83ab01ba05ac0728134801b167400680710a410036009814b06f600341b68179031e014c00e816880270eb4009401d829600341d6837b06fe074423081af0521005e1be837b03490036006801d002d003601080f902c6097c0a3837b004e063c0b5800d0a46144428780bf095e027400583dd08ce0fb41f980d502390036010837b0019009e010837b001a1482010c59d002e0084022801d01ca04da010c0170bee00761b78310802f05341be837b09de005c0a6837b068213ec294401786fe05341be8071068214a417780170042009c023800b08c611042278537058e047c1d683ab067a0cbc2fa84cb03ce06b400e4027867a13d2010c071068214a41be802100e2047c1bf83410a520bbc1d683ab008e002c2318441089e17d42d88637035a131c0f3801d824a081a00bc14d00e20d04294851b002e0df400e802185f213b200ec37f05de01c4023800b08c611042d884c700e20c94023800b08c6110417080ed0bea06b4227807c802f0df419e84f5008e002c2318441002d006e274801d0985006600582f480230ce4168801b00420df40ab8085010e1a4a005c01100160062010c0f5038a03ca00cc01901860b540224011804a004200cc02502160e82006c025095d000e171868c80031a0c1d2866106e200040ca80030bd20bac00640038d0619841c8800100320414001811106821544253834b0a990066082800305ee04441a08550800319841c881050aee000400c80fb08f5006633084a88027062c0568013016e)) (q (ReplayFast.packedGroup 4 0x1aec12c82c5003d001e1c580fb046e0ce40a8843307fe00741da801102ce022c04682cd059e0324003847107ce02ac11c4013800a1a0c2424005800a005424640058042002400c8089002600140d68022800b002c000817708e60ce400684830716054411b800504ee0b2c1b5401380420ce40068013064212a2011c33905e20ba407a814305a5004e00580090002004c1a48177000a09dc23b821905120dcc23a4021894a002c078831f0012001413b86a109110036005800102ee003200cc00b000a09dc0108019049e0da411a83650512124200cc00b000a09dc212844300321292010c00b0012004c000800502ee09dc19c823707461094210842908460edc1fe8439004205d42544021801600040bb800504ee0c64083801d8d161a541da40018002002a00dc00b000a09dc3064015802a002a00cc0b906c9005e16286ba802b0a34002401187160592005c4af002e07cc009801509a6005c008833900e2002c01483a108c6108c11b82750499002e0088017001603fa00ac0170016004434184ad067201c407f81bd0cca00a40d683a108c6104c21181fd0205004600b81a701e603b400986830022002c038801908ce11241c18015003609fc04c815f046e0fe4253401b89ce1a6418084b4802b005419384e8802b006423383b7002a) (ReplayFast.packedGroup 2 0x16003c00486830016004c00280150916126c00084a301e20a2400184928003001c1fa83fb084e002c0008177000a11e400a848b0672003400d8237094e06b400b83b4800f002c0008177000a11e40a8849b002a122c0098339001a08dc253838b000e108400d81ad0512))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11707 : (runProg 5 (evenMask 217) (s11707,get4 s11707 0) p11707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z4798 u12 12) u63 63) u76 76) u90 90) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u78 := (R (R (R (R (R Z4750 u12 12) u14 14) u63 63) u76 76) u127 127)
  have u86 := (R (R (R (R (R Z4783 u12 12) u22 22) u63 63) u76 76) u127 127)
  have u96 := (R (R (R (R (R Z4837 u12 12) u32 32) u63 63) u76 76) u127 127)
  have good : Claims4 f s11707 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1959,Z3613,(R u1 Z5 1)⟩,⟨(R u65 Z424 65),(R (R Z2264 u12 12) u36 36),(R (R Z4853 u12 12) u76 76),(R u65 Z424 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2635,Z5974,(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z3018,Z7490,(R (R (R u93 Z1495 93) u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z2018 71),Z3707,(R u65 Z62 65)⟩,⟨(R (R Z540 u67 67) u76 76),(R u126 Z2391 126),(R (R Z4889 u12 12) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R u20 Z2681 20),(R (R Z6562 u28 28) u116 116),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R u65 Z1689 65),(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7589 u28 28),(R u65 Z1689 65)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u121 Z2123 121),Z3776,(R (R Z270 u5 5) u22 22)⟩,⟨(R u7 Z714 7),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z5724 u63 63) u127 127),(R u7 Z714 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6813 u104 104),(R u7 Z1143 7)⟩,⟨(R u100 Z1753 100),Z3359,(R Z7685 u116 116),(R u100 Z1753 100)⟩⟩,⟨⟨(R u7 Z341 7),Z2194,Z3858,(R u7 Z341 7)⟩,⟨(R u65 Z845 65),(R (R Z2582 u54 54) u58 58),(R (R Z5810 u63 63) u127 127),(R u65 Z845 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 Z2940 57),(R Z7217 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z3441,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1976 u104 104),Z3641,(R u65 Z21 65)⟩,⟨Z440,(R u100 Z2276 100),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),Z440⟩,⟨(R u20 Z973 20),Z2656,(R Z6010 u104 104),(R u20 Z973 20)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R u57 Z3032 57),(R Z7499 u116 116),(R u96 (R u93 Z1580 93) 96)⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z2023 71),Z3715,(R u65 Z66 65)⟩,⟨Z599,(R u45 Z2402 45),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127),Z599⟩,⟨(R u86 Z1108 86),(R (R (R u53 Z2740 53) u54 54) u61 61),(R Z6710 u116 116),(R u86 Z1108 86)⟩,⟨(R u65 Z1698 65),(R (R Z3123 u116 116) u128 128),(R Z7593 u28 28),(R u65 Z1698 65)⟩⟩,⟨⟨(R u7 Z315 7),Z2145,Z3784,(R u7 Z315 7)⟩,⟨(R u7 Z722 7),(R u57 (R u53 Z2512 53) 57),Z5750,(R u7 Z722 7)⟩,⟨(R u20 Z1189 20),Z2878,Z6836,(R u20 Z1189 20)⟩,⟨Z1765,Z3376,(R Z7723 u104 104),Z1765⟩⟩,⟨⟨(R u71 Z361 71),Z2220,Z3863,(R u71 Z361 71)⟩,⟨(R u65 Z856 65),(R Z2607 u116 116),(R (R Z5846 u63 63) u127 127),(R u65 Z856 65)⟩,⟨Z1372,(R u57 Z2947 57),Z7287,Z1372⟩,⟨(R u53 (R u45 Z1879 45) 53),Z3469,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u7 Z1986 7),Z3647,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u78 Z473 78),(R Z2291 u76 76),(R (R Z4870 u12 12) u76 76),(R u78 Z473 78)⟩,⟨(R u20 Z980 20),(R Z2663 u116 116),(R (R Z6342 u80 80) u116 116),(R u20 Z980 20)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u121 Z3048 121),(R (R Z7559 u104 104) u116 116),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩⟩,⟨⟨(R u65 Z70 65),(R Z2055 u36 36),Z3732,(R u65 Z70 65)⟩,⟨(R u78 Z683 78),(R (R Z2453 u109 109) u127 127),(R (R Z5463 u63 63) u127 127),(R u78 Z683 78)⟩,⟨(R u86 Z1121 86),(R u126 Z2809 126),Z6793,(R u86 Z1121 86)⟩,⟨(R Z1734 u36 36),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7615,(R Z1734 u36 36)⟩⟩,⟨⟨(R u71 Z331 71),Z2164,Z3823,(R u71 Z331 71)⟩,⟨(R u71 Z749 71),(R u121 Z2535 121),Z5771,(R u71 Z749 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z2899 u54 54) u64 64),(R Z6847 u28 28),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u100 Z1797 100),Z3385,(R Z7830 u116 116),(R u100 Z1797 100)⟩⟩,⟨⟨Z387,Z2237,Z3881,Z387⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z2612 u116 116),(R (R Z5856 u63 63) u127 127),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1389,(R u121 Z2955 121),(R (R Z7409 u80 80) u116 116),Z1389⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z3475,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1995 7),Z3690,(R u1 Z39 1)⟩,⟨(R (R Z514 u3 3) u12 12),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z4884 u12 12) u76 76),(R (R Z514 u3 3) u12 12)⟩,⟨(R u20 Z989 20),(R u20 Z2673 20),(R Z6442 u116 116),(R u20 Z989 20)⟩,⟨(R u1 Z1663 1),Z3071,(R Z7578 u28 28),(R u1 Z1663 1)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u57 (R u45 Z2095 45) 57),Z3759,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z2463,(R (R Z5502 u63 63) u127 127),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R u86 Z1128 86) u94 94),(R u126 (R u86 Z2816 86) 126),Z6803,(R (R u86 Z1128 86) u94 94)⟩,⟨(R u100 Z1741 100),Z3351,(R (R Z7625 u104 104) u116 116),(R u100 Z1741 100)⟩⟩,⟨⟨(R u7 Z336 7),Z2185,Z3835,(R u7 Z336 7)⟩,⟨(R (R Z782 u14 14) u32 32),(R u121 Z2548 121),(R (R Z5787 u63 63) u127 127),(R (R Z782 u14 14) u32 32)⟩,⟨(R u121 Z1277 121),(R (R Z2928 u104 104) u128 128),(R Z6881 u116 116),(R u121 Z1277 121)⟩,⟨(R u100 Z1848 100),Z3420,(R (R Z7846 u104 104) u116 116),(R u100 Z1848 100)⟩⟩,⟨⟨(R u65 Z415 65),Z2243,(R (R Z4810 u12 12) u76 76),(R u65 Z415 65)⟩,⟨Z917,Z2623,(R (R Z5867 u63 63) u127 127),Z917⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R u121 Z2964 121) u125 125),(R (R (R Z7481 u80 80) u104 104) u116 116),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z1928,Z3568,Z1928,Z1928⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1960,Z3620,(R u1 Z7 1)⟩,⟨(R u65 Z427 65),(R (R Z2267 u12 12) u36 36),(R (R Z4854 u12 12) u76 76),(R u65 Z427 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z2651,Z5978,(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R u57 Z3020 57),(R Z7491 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z2019 71),Z3708,(R u65 Z63 65)⟩,⟨(R (R Z541 u67 67) u76 76),(R u126 (R u78 Z2393 78) 126),(R (R Z4891 u12 12) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u86 Z1103 86),(R u20 Z2684 20),(R Z6594 u116 116),(R u86 Z1103 86)⟩,⟨(R u65 Z1692 65),(R (R Z3118 u116 116) u128 128),(R Z7590 u28 28),(R u65 Z1692 65)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),(R u121 Z2125 121),Z3780,(R (R (R Z271 u5 5) u14 14) u22 22)⟩,⟨(R u7 Z716 7),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z5737 u63 63) u127 127),(R u7 Z716 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z2875 u87 87) u117 117) u127 127),Z6815,(R u7 Z1146 7)⟩,⟨(R u100 Z1754 100),Z3372,(R Z7693 u28 28),(R u100 Z1754 100)⟩⟩,⟨⟨(R u7 Z342 7),Z2196,Z3859,(R u7 Z342 7)⟩,⟨(R u65 Z847 65),(R (R Z2585 u54 54) u58 58),(R (R Z5815 u63 63) u127 127),(R u65 Z847 65)⟩,⟨Z1341,(R u57 Z2941 57),Z7241,Z1341⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z3443,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1977,Z3642,(R u65 Z23 65)⟩,⟨(R u26 Z450 26),(R u100 Z2279 100),(R (R Z4865 u12 12) u76 76),(R u26 Z450 26)⟩,⟨(R u20 Z974 20),Z2658,(R Z6022 u116 116),(R u20 Z974 20)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R u57 Z3033 57),(R Z7512 u28 28),(R u96 (R u93 Z1582 93) 96)⟩⟩,⟨⟨(R u65 Z67 65),Z2044,Z3725,(R u65 Z67 65)⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R (R Z2448 u109 109) u127 127),(R (R Z4901 u12 12) u76 76),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,⟨(R u86 Z1114 86),(R (R (R u53 Z2741 53) u54 54) u61 61),(R Z6779 u80 80),(R u86 Z1114 86)⟩,⟨(R u65 Z1703 65),(R u126 Z3204 126),(R Z7594 u28 28),(R u65 Z1703 65)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2151,Z3786,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z723 7),(R u57 (R u53 Z2518 53) 57),(R (R Z5751 u63 63) u127 127),(R u7 Z723 7)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2884,(R Z6837 u116 116),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R (R Z1787 u3 3) u36 36),Z3380,Z7727,(R (R Z1787 u3 3) u36 36)⟩⟩,⟨⟨(R u71 Z363 71),Z2222,Z3866,(R u71 Z363 71)⟩,⟨Z859,(R Z2608 u116 116),(R (R Z5851 u63 63) u127 127),Z859⟩,⟨Z1375,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7288 u116 116),Z1375⟩,⟨(R (R Z1919 u69 69) u109 109),Z3470,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1987 7),Z3672,(R u1 Z36 1)⟩,⟨(R u78 Z484 78),(R u45 Z2310 45),(R (R Z4873 u12 12) u76 76),(R u78 Z484 78)⟩,⟨(R u20 Z982 20),Z2667,(R Z6394 u116 116),(R u20 Z982 20)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R u121 Z3058 121),(R Z7564 u116 116),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R Z2056 u36 36),Z3733,(R u65 Z71 65)⟩,⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z2454,(R (R Z5472 u63 63) u127 127),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R u86 Z1124 86) u94 94),(R u126 Z2812 126),Z6795,(R (R u86 Z1124 86) u94 94)⟩,⟨(R Z1735 u36 36),Z3317,Z7620,(R Z1735 u36 36)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z2166,Z3829,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u71 Z751 71),(R u121 Z2541 121),(R (R Z5773 u63 63) u127 127),(R u71 Z751 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z2900 u54 54) u64 64),(R Z6874 u104 104),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u100 Z1799 100),Z3412,Z7831,(R u100 Z1799 100)⟩⟩,⟨⟨(R u1 Z389 1),Z2240,(R (R Z4802 u12 12) u76 76),(R u1 Z389 1)⟩,⟨(R u86 Z897 86),Z2613,Z5860,(R u86 Z897 86)⟩,⟨Z1392,(R u121 Z2956 121),(R (R Z7413 u28 28) u80 80),Z1392⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z3512,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u7 Z1996 7),Z3691,(R u1 Z40 1)⟩,⟨(R (R Z515 u3 3) u12 12),(R u126 Z2386 126),(R (R Z4886 u12 12) u76 76),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R u20 Z994 20) u28 28),(R u20 Z2675 20),(R Z6486 u116 116),(R (R u20 Z994 20) u28 28)⟩,⟨(R u1 Z1666 1),(R (R Z3092 u58 58) u64 64),Z7585,(R u1 Z1666 1)⟩⟩,⟨⟨Z247,(R u121 Z2112 121),Z3762,Z247⟩,⟨(R u7 Z707 7),Z2472,(R (R Z5507 u63 63) u127 127),(R u7 Z707 7)⟩,⟨(R u7 Z1132 7),(R u126 (R u86 Z2818 86) 126),(R Z6804 u116 116),(R u7 Z1132 7)⟩,⟨(R u100 Z1749 100),Z3352,(R Z7630 u116 116),(R u100 Z1749 100)⟩⟩,⟨⟨(R u7 Z338 7),Z2187,Z3837,(R u7 Z338 7)⟩,⟨(R (R Z783 u12 12) u32 32),Z2560,Z5799,(R (R Z783 u12 12) u32 32)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6961 u28 28),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z1853 100),Z3422,(R Z7849 u116 116),(R u100 Z1853 100)⟩⟩,⟨⟨(R u65 Z418 65),Z2245,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),(R u65 Z418 65)⟩,⟨(R u20 Z926 20),Z2630,(R (R Z5868 u63 63) u127 127),(R u20 Z926 20)⟩,⟨(R u93 Z1485 93),(R u126 (R u121 Z2992 121) 126),(R Z7483 u80 80),(R u93 Z1485 93)⟩,⟨Z1937,Z3569,Z1937,Z1937⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1971 u104 104),Z3633,(R u1 Z16 1)⟩,⟨(R u65 Z428 65),(R u100 Z2270 100),(R (R Z4856 u12 12) u76 76),(R u65 Z428 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z2652,Z5986,(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z3021 57),(R Z7496 u104 104),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z2021 71),Z3712,(R u65 Z64 65)⟩,⟨(R (R Z543 u67 67) u76 76),(R u126 (R u78 Z2394 78) 126),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),(R (R Z543 u67 67) u76 76)⟩,⟨(R u86 Z1105 86),(R u53 Z2732 53),(R Z6622 u116 116),(R u86 Z1105 86)⟩,⟨(R u65 Z1694 65),(R (R Z3119 u116 116) u128 128),(R Z7591 u28 28),(R u65 Z1694 65)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R Z2131 u109 109),Z3782,(R u86 (R u78 Z287 78) 86)⟩,⟨(R u7 Z719 7),Z2507,Z5741,(R u7 Z719 7)⟩,⟨(R u7 Z1149 7),(R (R Z2876 u87 87) u127 127),(R Z6816 u116 116),(R u7 Z1149 7)⟩,⟨Z1757,Z3373,(R (R Z7695 u28 28) u116 116),Z1757⟩⟩,⟨⟨(R u7 Z343 7),Z2198,Z3861,(R u7 Z343 7)⟩,⟨(R u65 Z849 65),(R (R Z2586 u54 54) u58 58),(R (R Z5842 u63 63) u127 127),(R u65 Z849 65)⟩,⟨(R Z1363 u28 28),(R u57 Z2945 57),Z7245,(R Z1363 u28 28)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z3445,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1981 7),Z3644,(R u65 Z32 65)⟩,⟨(R u26 Z460 26),(R u100 Z2282 100),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u26 Z460 26)⟩,⟨(R u20 Z976 20),(R Z2660 u116 116),(R Z6094 u116 116),(R u20 Z976 20)⟩,⟨(R u93 Z1591 93),(R u121 Z3046 121),(R Z7520 u116 116),(R u93 Z1591 93)⟩⟩,⟨⟨(R u65 Z68 65),(R Z2052 u36 36),Z3727,(R u65 Z68 65)⟩,⟨(R u93 (R u78 Z628 78) 93),(R Z2449 u109 109),(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u86 Z1115 86),(R (R (R u53 Z2743 53) u54 54) u61 61),(R Z6780 u80 80),(R u86 Z1115 86)⟩,⟨Z1712,(R u126 Z3205 126),(R (R Z7595 u28 28) u116 116),Z1712⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2157 u46 46) u58 58),Z3789,(R u71 Z320 71)⟩,⟨(R u71 Z742 71),(R u57 Z2521 57),Z5758,(R u71 Z742 71)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2888,(R (R Z6843 u28 28) u104 104),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R Z1788 u3 3) u36 36),Z3382,(R Z7753 u28 28),(R (R Z1788 u3 3) u36 36)⟩⟩,⟨⟨(R u71 Z366 71),Z2224,Z3868,(R u71 Z366 71)⟩,⟨Z864,(R Z2610 u116 116),Z5854,Z864⟩,⟨Z1379,(R u121 Z2949 121),(R Z7322 u28 28),Z1379⟩,⟨(R (R Z1920 u69 69) u117 117),Z3471,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1990 7),Z3677,(R u1 Z37 1)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R (R Z490 u76 76) u90 90)⟩,⟨(R u20 Z983 20),Z2668,Z6406,(R u20 Z983 20)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R u121 Z3059 121),(R Z7566 u116 116),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩⟩,⟨⟨Z141,(R u57 Z2086 57),Z3735,Z141⟩,⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z2459,Z5491,(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u126 (R u86 Z2813 86) 126),(R Z6796 u28 28),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z1738 u36 36),Z3323,(R Z7623 u104 104),(R Z1738 u36 36)⟩⟩,⟨⟨Z334,Z2177,Z3830,Z334⟩,⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R u121 Z2542 121),Z5780,(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z2904 u54 54) u64 64),(R (R Z6876 u104 104) u116 116),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z1817 u67 67),Z3413,(R Z7840 u116 116),(R Z1817 u67 67)⟩⟩,⟨⟨(R u1 Z392 1),Z2241,(R (R Z4804 u12 12) u76 76),(R u1 Z392 1)⟩,⟨(R u86 Z909 86),Z2619,(R (R Z5861 u63 63) u127 127),(R u86 Z909 86)⟩,⟨Z1393,(R u121 Z2957 121),(R (R Z7421 u80 80) u116 116),Z1393⟩,⟨Z1924,Z3563,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1997 7),Z3692,(R u1 Z42 1)⟩,⟨(R (R Z518 u3 3) u12 12),(R u126 Z2388 126),(R (R Z4887 u12 12) u76 76),(R (R Z518 u3 3) u12 12)⟩,⟨(R (R u20 Z995 20) u28 28),Z2677,(R Z6494 u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u1 Z1672 1),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7586 u116 116),(R u1 Z1672 1)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R u121 Z2117 121),Z3763,(R (R (R Z268 u5 5) u14 14) u22 22)⟩,⟨(R u7 Z710 7),(R (R Z2475 u46 46) u64 64),Z5712,(R u7 Z710 7)⟩,⟨(R u7 Z1137 7),(R u53 Z2826 53),Z6807,(R u7 Z1137 7)⟩,⟨(R u100 Z1750 100),Z3353,Z7631,(R u100 Z1750 100)⟩⟩,⟨⟨(R u7 Z339 7),Z2188,Z3840,(R u7 Z339 7)⟩,⟨(R u65 Z840 65),Z2576,(R (R Z5801 u63 63) u127 127),(R u65 Z840 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z2930 u104 104) u116 116) u128 128),Z6968,(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u100 Z1859 100),Z3425,(R Z7852 u116 116),(R u100 Z1859 100)⟩⟩,⟨⟨(R u65 Z421 65),Z2248,(R (R Z4850 u12 12) u76 76),(R u65 Z421 65)⟩,⟨Z958,Z2632,(R (R Z5872 u63 63) u127 127),Z958⟩,⟨(R u93 Z1487 93),(R u126 (R u121 Z2996 121) 126),(R (R Z7484 u80 80) u116 116),(R u93 Z1487 93)⟩,⟨(R (R Z1945 u46 46) u54 54),Z3570,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1975,Z3635,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z431 65),(R u100 Z2273 100),(R (R Z4857 u12 12) u76 76),(R u65 Z431 65)⟩,⟨(R u20 Z971 20),Z2655,Z5998,(R u20 Z971 20)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R u57 Z3022 57),Z7498,(R (R (R u93 Z1498 93) u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z2022 71),Z3713,(R u65 Z65 65)⟩,⟨(R (R Z544 u67 67) u76 76),Z2401,(R (R Z4895 u12 12) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u86 Z1106 86),(R u53 Z2735 53),(R (R Z6682 u104 104) u116 116),(R u86 Z1106 86)⟩,⟨(R u65 Z1695 65),(R Z3120 u128 128),(R (R Z7592 u28 28) u104 104),(R u65 Z1695 65)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z2136,Z3783,(R u86 (R u78 Z293 78) 86)⟩,⟨(R u7 Z720 7),(R u57 Z2509 57),(R (R Z5746 u63 63) u127 127),(R u7 Z720 7)⟩,⟨Z1182,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6829 u28 28),Z1182⟩,⟨Z1763,Z3375,Z7715,Z1763⟩⟩,⟨⟨(R u7 Z344 7),Z2207,Z3862,(R u7 Z344 7)⟩,⟨(R u65 Z854 65),Z2605,Z5844,(R u65 Z854 65)⟩,⟨(R Z1365 u28 28),(R u57 Z2946 57),(R (R Z7285 u104 104) u116 116),(R Z1365 u28 28)⟩,⟨Z1871,Z3446,Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1984 7),Z3645,(R u65 Z33 65)⟩,⟨(R (R Z462 u12 12) u14 14),(R u100 Z2285 100),(R (R Z4869 u12 12) u76 76),(R (R Z462 u12 12) u14 14)⟩,⟨(R u20 Z977 20),(R Z2661 u116 116),(R Z6226 u116 116),(R u20 Z977 20)⟩,⟨(R u96 Z1637 96),(R u121 Z3047 121),(R (R Z7529 u28 28) u116 116),(R u96 Z1637 96)⟩⟩,⟨⟨(R u65 Z69 65),(R Z2053 u36 36),Z3729,(R u65 Z69 65)⟩,⟨(R u93 (R u78 Z631 78) 93),(R (R Z2450 u109 109) u127 127),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u86 Z1118 86),(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z6791 u80 80) u116 116),(R u86 Z1118 86)⟩,⟨Z1729,(R u126 Z3207 126),(R Z7596 u28 28),Z1729⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2159 u46 46) u58 58),Z3803,(R u71 Z322 71)⟩,⟨(R u71 Z746 71),(R u57 Z2522 57),(R (R Z5760 u63 63) u127 127),(R u71 Z746 71)⟩,⟨(R u96 Z1228 96),Z2897,(R (R Z6846 u28 28) u116 116),(R u96 Z1228 96)⟩,⟨(R (R Z1790 u3 3) u36 36),Z3384,(R (R Z7825 u104 104) u116 116),(R (R Z1790 u3 3) u36 36)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z2233,Z3875,(R (R Z386 u80 80) u104 104)⟩,⟨(R u26 Z873 26),Z2611,Z5855,(R u26 Z873 26)⟩,⟨Z1388,(R u121 Z2951 121),(R Z7398 u80 80),Z1388⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z3472,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1992 7),Z3689,(R u1 Z38 1)⟩,⟨Z493,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R Z4883 u12 12) u76 76),Z493⟩,⟨(R u20 Z986 20),(R u20 Z2670 20),(R Z6410 u28 28),(R u20 Z986 20)⟩,⟨Z1659,(R u121 Z3060 121),(R Z7568 u28 28),Z1659⟩⟩,⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R u57 (R u45 Z2089 45) 57),Z3737,(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z2461,(R (R Z5493 u63 63) u127 127),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R (R u86 Z1127 86) u94 94),(R u126 Z2815 126),(R Z6801 u104 104),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u100 Z1740 100),Z3335,(R Z7624 u104 104),(R u100 Z1740 100)⟩⟩,⟨⟨(R u7 Z335 7),Z2183,Z3833,(R u7 Z335 7)⟩,⟨(R (R Z780 u12 12) u14 14),(R u121 Z2547 121),(R (R Z5782 u63 63) u127 127),(R (R Z780 u12 12) u14 14)⟩,⟨(R u121 Z1276 121),(R (R (R Z2925 u104 104) u116 116) u128 128),Z6878,(R u121 Z1276 121)⟩,⟨(R u100 Z1846 100),Z3415,(R (R Z7844 u104 104) u116 116),(R u100 Z1846 100)⟩⟩,⟨⟨(R u1 Z398 1),Z2242,(R (R Z4806 u12 12) u76 76),(R u1 Z398 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z2620,Z5866,(R (R Z914 u84 84) u90 90)⟩,⟨(R u96 Z1427 96),(R u121 Z2961 121),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u96 Z1427 96)⟩,⟨Z1925,Z3564,Z1925,Z1925⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z2016 71),Z3696,(R u1 Z44 1)⟩,⟨Z535,(R u126 (R u78 Z2390 78) 126),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),Z535⟩,⟨Z1023,(R u20 Z2679 20),(R Z6526 u116 116),Z1023⟩,⟨(R u1 Z1674 1),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7588 u28 28),(R u1 Z1674 1)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u121 Z2119 121),Z3775,(R (R Z269 u5 5) u14 14)⟩,⟨(R u7 Z713 7),(R (R Z2480 u46 46) u64 64),(R (R Z5716 u63 63) u127 127),(R u7 Z713 7)⟩,⟨(R u7 Z1139 7),Z2832,(R Z6808 u28 28),(R u7 Z1139 7)⟩,⟨(R u100 Z1752 100),Z3355,(R Z7632 u116 116),(R u100 Z1752 100)⟩⟩,⟨⟨(R u7 Z340 7),Z2189,Z3854,(R u7 Z340 7)⟩,⟨(R u65 Z843 65),(R (R Z2581 u54 54) u58 58),(R (R Z5806 u63 63) u127 127),(R u65 Z843 65)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R u57 Z2939 57),(R Z7097 u28 28),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z3427,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z2254,(R (R Z4852 u12 12) u76 76),(R u65 Z422 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2634,Z5954,(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u93 Z1490 93),(R u126 (R u121 Z2997 121) 126),(R (R Z7486 u80 80) u116 116),(R u93 Z1490 93)⟩,⟨Z1957,Z3572,Z1957,Z1957⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11707 ok11707)
